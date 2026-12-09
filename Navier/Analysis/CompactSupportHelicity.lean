import Navier.Problem
import Navier.Analysis.Vorticity
import Navier.Analysis.VectorCalculus
import Navier.Analysis.CurlIdentities
import Navier.Analysis.CutoffIntegrationByParts
import Navier.Analysis.CutoffEnstrophy
import Navier.Analysis.VorticityTransport
import Navier.Analysis.EnergyTimeDerivative
import Navier.Analysis.SpinorMadelungYangMillsBridge
import Mathlib

/-!
# Compact-support helicity carrier and the transport identities (steps 1–2)

This file builds the missing transport for the helicity evolution law
`Navier.Analysis.SpinorMadelungYangMillsBridge.helicityEvolutionLaw`, in the
order fixed by the lane brief:

* **Step 1 — carrier.** `UniformCompactSupport` (uniform-in-time compact
  support of a `VelocityEvolution`), `LocallyDominatedHelicity` (the
  helicity analogue of `CutoffEnstrophy`'s `LocallyDominatedEnstrophy`), and
  the structure `CompactSupportClassicalSolution`, which bundles the repo's
  own `IsClassicalSolution` (carrying `SatisfiesNavierStokes` and
  `Incompressible`) together with `UniformCompactSupport`.  The zero
  evolution inhabits every piece, so none of the hypotheses is vacuous.

* **Step 2 — the three identities on the static carrier.**
  (i) `staticCurl_staticCurl_eq`: `curl ∘ curl = grad div − Δ` as a pointwise
  identity on `staticCurl`/`laplacian` for `ContDiffAt ℝ 2` fields.
  (ii) `integral_transport_dot_curl_eq_zero`: `∫ ((u·∇)u)·ω = 0` for
  compactly supported `C^∞` `u`, via `(u·∇)u = ½∇|u|² + ω×u` pointwise
  (`convection_eq_gradient_add_cross`), `∫ ∇F·ω = 0`
  (`integral_gradient_dot_curl_eq_zero`, by per-component directional IBP
  against `div∘curl = 0`), and `(ω×u)·ω = 0` pointwise
  (`cross_dot_self_eq_zero`).  Note: no divergence-free hypothesis is needed
  for this identity — `div∘curl = 0` is all the integration by parts uses.
  (iii) `integral_curl_ibp`: `∫ a·curl b = ∫ b·curl a` for compactly
  supported `C^∞` fields, via `div(a×b) = b·curl a − a·curl b` and
  `integral_staticDivergence_eq_zero` (the whole-space integral of a
  divergence vanishes, by per-component Mathlib IBP against `1`).

* **Step 3 (not in this file yet).**  With steps 1–2 in place, the discharge
  of `helicityEvolutionLaw` for `CompactSupportClassicalSolution` evolutions
  remains: differentiation under the integral for the helicity, the
  Navier–Stokes substitution, and the viscous identification via (i) with
  `div u = 0`.  What remains is spelled out in the lane report; nothing in
  the original unrestricted `helicityEvolutionLaw` is modified.

Regularity is `ContDiff ℝ ∞` throughout (the repo's slice class), which is
stronger than every `C¹`/`C²` hypothesis the three identities use.
-/

set_option autoImplicit false

noncomputable section

open Navier
open Navier.Analysis.Vorticity
open MeasureTheory
open scoped BigOperators Matrix ContDiff Topology

namespace Navier.Analysis.CompactSupportHelicity

/-!
## Step 1: the compact-support helicity carrier
-/

/-- The helicity density `u · ω` of a time-independent field, matching
`SpinorMadelungYangMillsBridge.helicityDensityOf` by definition. -/
def helicityDensity (w : VelocityField) (x : Space) : ℝ :=
  ∑ i : Fin 3, w x i * staticCurl w x i

/-- The carrier density is definitionally the `Spinor` bridge density. -/
theorem helicityDensity_eq_helicityDensityOf (w : VelocityField) (x : Space) :
    helicityDensity w x =
      Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf w x := rfl

/-- The formal time derivative of the helicity density:
`∂ₜu · ω + u · ∂ₜω`, the pointwise product-rule rate. -/
def helicityTimeRate (u : VelocityEvolution) (t : ℝ) (x : Space) : ℝ :=
  ∑ i : Fin 3, (timeDerivative u t x i * staticCurl (u t) x i +
    u t x i * timeDerivative (fun s => vorticity u s) t x i)

/-- Uniform-in-time compact support: one compact set `K` contains the support
of every time slice. -/
def UniformCompactSupport (u : VelocityEvolution) : Prop :=
  ∃ K : Set Space, IsCompact K ∧ ∀ t x, x ∉ K → u t x = 0

/-- A uniform-in-time compact support bounds every time slice's support. -/
theorem hasCompactSupport_slice (u : VelocityEvolution)
    (hu : UniformCompactSupport u) (t : ℝ) : HasCompactSupport (u t) := by
  obtain ⟨K, hK, hzero⟩ := hu
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hxK
  exact hx (hzero t x hxK)

/-- The zero evolution has uniform compact support: the carrier class is
inhabited, so no theorem over it is vacuous. -/
theorem uniformCompactSupport_zero : UniformCompactSupport (fun _ _ => 0) :=
  ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩

/-- Locally dominated helicity: on every compact time window inside
`[0, T)`, the helicity density and its time-derivative are dominated by a
single integrable function.  This is the helicity analogue of
`CutoffEnstrophy.LocallyDominatedEnstrophy`, and is the domination hypothesis
the under-integral differentiation of the helicity needs. -/
def LocallyDominatedHelicity (u : VelocityEvolution) (T : ℝ) : Prop :=
  ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ico 0 T →
    ∃ g : Space → ℝ, Integrable g ∧
      (∀ t ∈ K, ∀ x, |helicityDensity (u t) x| ≤ g x) ∧
      (∀ t ∈ K, ∀ x, |helicityTimeRate u t x| ≤ g x)

/-- The zero evolution is locally dominated (with dominator `0`). -/
theorem locallyDominatedHelicity_zero (T : ℝ) :
    LocallyDominatedHelicity (fun _ _ => 0) T := by
  intro K _ _
  refine ⟨0, integrable_zero _ _ _, fun t _ x => ?_, fun t _ x => ?_⟩ <;>
    simp [helicityDensity, helicityTimeRate, timeDerivative, vorticity, staticCurl]

/-- A compact-support classical solution: the repo's own
`IsClassicalSolution` (hence `SatisfiesNavierStokes` and `Incompressible`)
together with uniform-in-time compact support of the velocity. -/
structure CompactSupportClassicalSolution (ν : ℝ) (u₀ : SchwartzVelocity)
    (u : VelocityEvolution) (p : PressureEvolution) : Prop where
  sol : IsClassicalSolution ν zeroForce u₀ u p
  uniformSupport : UniformCompactSupport u

/-- The zero evolution is a compact-support classical solution, at every
viscosity: the carrier class is inhabited. -/
theorem compactSupportClassicalSolution_zero (ν : ℝ) :
    CompactSupportClassicalSolution ν 0 (fun _ _ => 0) (fun _ _ => 0) :=
  ⟨ProblemStatements.isClassicalSolution_zero ν, uniformCompactSupport_zero⟩

/-!
## Auxiliary bridges
-/

/-- Component bridge (local copy of the `CurlIdentities` pattern): the
`j`-th component of the Fréchet derivative is the Fréchet derivative of the
`j`-th component function. -/
theorem fderiv_apply_component (w : VelocityField) (x : Space)
    (hw : ∀ k : Fin 3, DifferentiableAt ℝ (fun y => w y k) x)
    (h : Space) (j : Fin 3) :
    (fderiv ℝ w x h) j = fderiv ℝ (fun y => w y j) x h := by
  have hpi' := fderiv_pi (𝕜 := ℝ) (E := Space) (x := x)
    (φ := fun k : Fin 3 => fun y : Space => w y k) hw
  rw [show (fun y : Space => fun k : Fin 3 => w y k) = w from rfl] at hpi'
  rw [hpi']
  rfl

/-- Differentiability of `fderiv` composed with the evaluation CLM. -/
theorem differentiableAt_fderiv_apply {w : VelocityField} {x : Space}
    (hw : DifferentiableAt ℝ (fderiv ℝ w) x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y => fderiv ℝ w y (basisVector i)) x := by
  have heq : (fun y => fderiv ℝ w y (basisVector i)) =
      (ContinuousLinearMap.apply ℝ Space (basisVector i) ∘ fderiv ℝ w) := rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ Space (basisVector i)).differentiableAt.comp x hw

/-- Differentiability of the double component `(fun y => fderiv w y (e_i) j)`. -/
theorem differentiableAt_fderiv_apply_apply {w : VelocityField} {x : Space}
    (hw : DifferentiableAt ℝ (fderiv ℝ w) x) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y => (fderiv ℝ w y (basisVector i)) j) x :=
  differentiableAt_pi.mp (differentiableAt_fderiv_apply hw i) j

/-- The `hg` bridge: differentiating the evaluated derivative field agrees
with evaluating the second derivative. -/
theorem fderiv_fderiv_apply {w : VelocityField} {x : Space}
    (hw : DifferentiableAt ℝ (fderiv ℝ w) x) (i : Fin 3) (h : Space) :
    fderiv ℝ (fun y => fderiv ℝ w y (basisVector i)) x h =
      (fderiv ℝ (fderiv ℝ w) x h) (basisVector i) := by
  let T : (Space →L[ℝ] Space) →L[ℝ] Space :=
    ContinuousLinearMap.apply ℝ Space (basisVector i)
  have hcomp := (HasFDerivAt.comp x T.hasFDerivAt hw.hasFDerivAt).fderiv
  change (fderiv ℝ (⇑T ∘ fderiv ℝ w) x) h = ((fderiv ℝ (fderiv ℝ w) x) h) (basisVector i)
  rw [hcomp]
  rfl

/-- The static Laplacian on a time-independent field; definitionally
`Navier.laplacian` of the constant evolution. -/
def staticLaplacian (w : VelocityField) (x : Space) : Space :=
  ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ w y (basisVector i)) x (basisVector i)

theorem staticLaplacian_eq_laplacian_const (w : VelocityField) :
    staticLaplacian w = laplacian (fun _ => w) 0 := rfl

theorem staticLaplacian_apply {w : VelocityField} {x : Space}
    (hw : DifferentiableAt ℝ (fderiv ℝ w) x) (j : Fin 3) :
    (staticLaplacian w x) j =
      ∑ i : Fin 3, (fderiv ℝ (fderiv ℝ w) x (basisVector i)) (basisVector i) j := by
  show (∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ w y (basisVector i)) x
    (basisVector i)) j = _
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fderiv_apply hw i (basisVector i)]

/-- Differentiating the divergence in the `j`-th coordinate direction is the
`j`-trace contraction of the second derivative. -/
theorem fderiv_staticDivergence_apply {w : VelocityField} {x : Space}
    (hw : DifferentiableAt ℝ (fderiv ℝ w) x) (j : Fin 3) :
    fderiv ℝ (staticDivergence w) x (basisVector j) =
      ∑ i : Fin 3, (fderiv ℝ (fderiv ℝ w) x (basisVector j)) (basisVector i) i := by
  have hdiff : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => fderiv ℝ w y (basisVector i) i) x :=
    fun i => differentiableAt_fderiv_apply_apply hw i i
  have hfun : staticDivergence w = fun y => ∑ i, fderiv ℝ w y (basisVector i) i := rfl
  rw [hfun, fderiv_fun_sum (fun i _ => hdiff i)]
  change (∑ i : Fin 3, (fderiv ℝ (fun y => fderiv ℝ w y (basisVector i) i) x)
      (basisVector j)) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [← fderiv_apply_component (fun y => fderiv ℝ w y (basisVector i)) x
      (fun k => differentiableAt_fderiv_apply_apply hw i k) (basisVector j) i,
    fderiv_fderiv_apply hw i (basisVector j)]

/-- Each cross-product summand of `staticCurl w` is differentiable when
`fderiv w` is (local copy of the `CurlIdentities` summand lemma). -/
theorem differentiableAt_staticCurl_summand {w : VelocityField} {x : Space}
    (hw : DifferentiableAt ℝ (fderiv ℝ w) x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y => basisVector i ⨯₃ fderiv ℝ w y (basisVector i)) x := by
  let L : Space →ₗ[ℝ] Space := crossProduct (basisVector i)
  have hdg := differentiableAt_fderiv_apply hw i
  have heq : (fun y => basisVector i ⨯₃ fderiv ℝ w y (basisVector i)) =
    (L.toContinuousLinearMap ∘ (fun y => fderiv ℝ w y (basisVector i))) := rfl
  rw [heq]
  exact L.toContinuousLinearMap.differentiableAt.comp x hdg

/-- Differentiating the curl in the `k`-th coordinate direction is the
`k`-contraction of cross products with the second derivative. -/
theorem fderiv_staticCurl_apply {w : VelocityField} {x : Space}
    (hw : DifferentiableAt ℝ (fderiv ℝ w) x) (k : Fin 3) :
    fderiv ℝ (fun y => staticCurl w y) x (basisVector k) =
      ∑ i : Fin 3, basisVector i ⨯₃ (fderiv ℝ (fderiv ℝ w) x (basisVector k)) (basisVector i) := by
  change (fderiv ℝ
    (∑ i, (fun y => basisVector i ⨯₃ fderiv ℝ w y (basisVector i))) x) (basisVector k) = _
  rw [fderiv_sum (fun i _ => differentiableAt_staticCurl_summand hw i)]
  change (∑ i : Fin 3, (fderiv ℝ (fun y => basisVector i ⨯₃ fderiv ℝ w y (basisVector i)) x)
      (basisVector k)) = _
  exact Finset.sum_congr rfl (fun i _ =>
    Navier.Analysis.CurlIdentities.fderiv_cross_basisVector_apply w x (basisVector k) i hw)

/-- Component functions of a compactly supported field are compactly
supported. -/
theorem hasCompactSupport_apply {w : VelocityField} (hw : HasCompactSupport w) (i : Fin 3) :
    HasCompactSupport (fun x => w x i) := by
  apply HasCompactSupport.of_support_subset_isCompact hw
  intro x hx
  rw [Function.mem_support] at hx
  exact subset_closure (Function.mem_support.mpr
    (fun h => hx (by rw [h]; rfl)))

/-- The curl of a compactly supported field is compactly supported: the
support of a derivative is contained in the support (on the complement the
field vanishes in a neighbourhood, hence so does every first derivative). -/
theorem hasCompactSupport_staticCurl {w : VelocityField} (hw : HasCompactSupport w) :
    HasCompactSupport (staticCurl w) := by
  apply HasCompactSupport.of_support_subset_isCompact hw
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hxnot
  have hwx : x ∈ (tsupport w)ᶜ := hxnot
  have hcomp : IsCompact (tsupport w) := hw
  have hclosed : IsClosed (tsupport w) := hcomp.isClosed
  haveI := hclosed
  have hopen : IsOpen (tsupport w)ᶜ := IsClosed.isOpen_compl
  have hnhds : (tsupport w)ᶜ ∈ 𝓝 x := hopen.mem_nhds hwx
  have hev : w =ᶠ[𝓝 x] (fun _ => (0 : Space)) := by
    filter_upwards [hnhds] with y hy
    have hwy : w y = 0 := by
      by_contra hne
      exact hy (subset_closure (Function.mem_support.mpr hne))
    exact hwy
  have hder : fderiv ℝ w x = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hev]
    simp [fderiv_const]
  exact hx (by simp [staticCurl, hder])

/-- `C^∞` of the curl of a `C^∞` field, componentwise. -/
theorem contDiff_staticCurl {w : VelocityField} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (staticCurl w) := by
  rw [contDiff_pi]
  intro j
  have h1 : ∀ i : Fin 3, ∀ k : Fin 3,
      ContDiff ℝ ∞ (fun x => (fderiv ℝ w x (basisVector i)) k) := fun i k =>
    (contDiff_pi.mp ((hw.fderiv_right (m := ∞) (by norm_num)).clm_apply
      contDiff_const)) k
  fin_cases j
  · change ContDiff ℝ ∞ fun x => staticCurl w x 0
    have heq : (fun x => staticCurl w x 0) =
        fun x => (fderiv ℝ w x (basisVector 1)) 2 - (fderiv ℝ w x (basisVector 2)) 1 := by
      funext x
      simp [staticCurl, Fin.sum_univ_three, cross_apply, basisVector]
    rw [heq]
    exact (h1 1 2).sub (h1 2 1)
  · change ContDiff ℝ ∞ fun x => staticCurl w x 1
    have heq : (fun x => staticCurl w x 1) =
        fun x => (fderiv ℝ w x (basisVector 2)) 0 - (fderiv ℝ w x (basisVector 0)) 2 := by
      funext x
      simp [staticCurl, Fin.sum_univ_three, cross_apply, basisVector]
    rw [heq]
    exact (h1 2 0).sub (h1 0 2)
  · change ContDiff ℝ ∞ fun x => staticCurl w x 2
    have heq : (fun x => staticCurl w x 2) =
        fun x => (fderiv ℝ w x (basisVector 0)) 1 - (fderiv ℝ w x (basisVector 1)) 0 := by
      funext x
      simp [staticCurl, Fin.sum_univ_three, cross_apply, basisVector]
    rw [heq]
    exact (h1 0 1).sub (h1 1 0)

/-- `C^∞` of each component of the cross product of `C^∞` fields. -/
theorem contDiff_cross_apply {a b : VelocityField}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (i : Fin 3) :
    ContDiff ℝ ∞ (fun x => (a x ⨯₃ b x) i) := by
  have hac : ∀ k : Fin 3, ContDiff ℝ ∞ (fun x => a x k) := contDiff_pi.mp ha
  have hbc : ∀ k : Fin 3, ContDiff ℝ ∞ (fun x => b x k) := contDiff_pi.mp hb
  fin_cases i
  · change ContDiff ℝ ∞ fun x => (a x ⨯₃ b x) 0
    have heq : (fun x => (a x ⨯₃ b x) 0) = fun x => a x 1 * b x 2 - a x 2 * b x 1 := by
      funext x; simp [cross_apply]
    rw [heq]; exact ((hac 1).mul (hbc 2)).sub ((hac 2).mul (hbc 1))
  · change ContDiff ℝ ∞ fun x => (a x ⨯₃ b x) 1
    have heq : (fun x => (a x ⨯₃ b x) 1) = fun x => a x 2 * b x 0 - a x 0 * b x 2 := by
      funext x; simp [cross_apply]
    rw [heq]; exact ((hac 2).mul (hbc 0)).sub ((hac 0).mul (hbc 2))
  · change ContDiff ℝ ∞ fun x => (a x ⨯₃ b x) 2
    have heq : (fun x => (a x ⨯₃ b x) 2) = fun x => a x 0 * b x 1 - a x 1 * b x 0 := by
      funext x; simp [cross_apply]
    rw [heq]; exact ((hac 0).mul (hbc 1)).sub ((hac 1).mul (hbc 0))

/-- The cross product is supported in the first factor's support. -/
theorem hasCompactSupport_cross {a b : VelocityField}
    (ha : HasCompactSupport a) : HasCompactSupport (fun x => a x ⨯₃ b x) := by
  apply HasCompactSupport.of_support_subset_isCompact ha
  intro x hx
  rw [Function.mem_support] at hx
  exact subset_closure (Function.mem_support.mpr
    (fun h => hx (by rw [h]; simp)))

/-!
## Identity (iii): whole-space divergence and curl integration by parts
-/

/-- The whole-space integral of the divergence of a compactly supported
`C^∞` field vanishes: per-component Mathlib integration by parts against the
constant `1`. -/
theorem integral_staticDivergence_eq_zero {G : VelocityField}
    (hG : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x => G x i))
    (hGsupp : HasCompactSupport G) :
    ∫ x : Space, staticDivergence G x = 0 := by
  have hsupp_i : ∀ i : Fin 3, HasCompactSupport (fun x => G x i) :=
    fun i => hasCompactSupport_apply hGsupp i
  have hintD : ∀ i : Fin 3,
      Integrable (fun x => fderiv ℝ (fun y => G y i) x (basisVector i)) := by
    intro i
    apply Continuous.integrable_of_hasCompactSupport _
      (CutoffIntegrationByParts.hasCompactSupport_fderiv_apply (hsupp_i i) _)
    exact ((hG i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hintF : ∀ i : Fin 3, Integrable (fun x => G x i) :=
    fun i => (hG i).continuous.integrable_of_hasCompactSupport (hsupp_i i)
  have hfz : ∀ x : Space, fderiv ℝ (fun _ : Space => (1 : ℝ)) x = 0 :=
    fun x => (hasFDerivAt_const (1 : ℝ) x).fderiv
  have h0 : ∀ i : Fin 3,
      ∫ x : Space, fderiv ℝ (fun y => G y i) x (basisVector i) = 0 := by
    intro i
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := MeasureTheory.volume)
      (f := fun _ : Space => (1 : ℝ)) (g := fun y => G y i) (v := basisVector i)
      (by
        simp only [hfz, ContinuousLinearMap.zero_apply, zero_mul]
        exact integrable_zero _ _ _)
      (by simpa using hintD i)
      (by simpa using hintF i)
      (fun x _ => differentiableAt_const 1)
      (fun x _ => ((hG i).differentiable (by norm_num)).differentiableAt)
    simp only [one_mul, hfz, ContinuousLinearMap.zero_apply, zero_mul,
      MeasureTheory.integral_zero, neg_zero] at h
    exact h
  have hsum : ∫ x : Space, staticDivergence G x =
      ∑ i : Fin 3, ∫ x : Space, fderiv ℝ (fun y => G y i) x (basisVector i) := by
    have hfun : (fun x => staticDivergence G x) =
        fun x => ∑ i : Fin 3, fderiv ℝ (fun y => G y i) x (basisVector i) := by
      funext x
      rw [staticDivergence]
      apply Finset.sum_congr rfl
      intro i _
      exact fderiv_apply_component G x
        (fun k => ((hG k).differentiable (by norm_num)).differentiableAt) _ _
    rw [hfun]
    exact integral_finsetSum _ (fun i _ => hintD i)
  rw [hsum]
  simp [h0]

/-- Assembled curl integration by parts for compactly supported `C^∞`
fields: `∫ a · curl b = ∫ b · curl a`. -/
theorem integral_curl_ibp {a b : VelocityField}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hasupp : HasCompactSupport a) (hbsupp : HasCompactSupport b) :
    ∫ x : Space, (a x ⬝ᵥ staticCurl b x) =
      ∫ x : Space, (b x ⬝ᵥ staticCurl a x) := by
  have hωa : ContDiff ℝ ∞ (staticCurl a) := contDiff_staticCurl ha
  have hωb : ContDiff ℝ ∞ (staticCurl b) := contDiff_staticCurl hb
  have hωasupp : HasCompactSupport (staticCurl a) := hasCompactSupport_staticCurl hasupp
  have hωbsupp : HasCompactSupport (staticCurl b) := hasCompactSupport_staticCurl hbsupp
  have hdivint : ∫ x : Space, staticDivergence (fun y => a y ⨯₃ b y) x = 0 :=
    integral_staticDivergence_eq_zero (fun i => contDiff_cross_apply ha hb i)
      (hasCompactSupport_cross hasupp)
  have hpoint : ∀ x : Space, staticDivergence (fun y => a y ⨯₃ b y) x =
      (b x ⬝ᵥ staticCurl a x) - (a x ⬝ᵥ staticCurl b x) := by
    intro x
    exact Navier.Analysis.CurlIdentities.staticDivergence_cross a b x
      (ha.differentiable (by norm_num) x) (hb.differentiable (by norm_num) x)
  have hintP : Integrable (fun x => b x ⬝ᵥ staticCurl a x) := by
    have hcont : Continuous (fun x => b x ⬝ᵥ staticCurl a x) := by
      have heq : (fun x => b x ⬝ᵥ staticCurl a x) =
          fun x => ∑ i : Fin 3, b x i * staticCurl a x i := funext fun x => rfl
      rw [heq]
      exact continuous_finsetSum Finset.univ (fun i _ =>
        ((contDiff_pi.mp hb) i |>.continuous).mul
          ((contDiff_pi.mp hωa) i |>.continuous))
    apply hcont.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact hωasupp
    intro x hx
    rw [Function.mem_support] at hx
    exact subset_closure (Function.mem_support.mpr
      (fun h => hx (by rw [h]; simp [dotProduct])))
  have hintQ : Integrable (fun x => a x ⬝ᵥ staticCurl b x) := by
    have hcont : Continuous (fun x => a x ⬝ᵥ staticCurl b x) := by
      have heq : (fun x => a x ⬝ᵥ staticCurl b x) =
          fun x => ∑ i : Fin 3, a x i * staticCurl b x i := funext fun x => rfl
      rw [heq]
      exact continuous_finsetSum Finset.univ (fun i _ =>
        ((contDiff_pi.mp ha) i |>.continuous).mul
          ((contDiff_pi.mp hωb) i |>.continuous))
    apply hcont.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact hωbsupp
    intro x hx
    rw [Function.mem_support] at hx
    exact subset_closure (Function.mem_support.mpr
      (fun h => hx (by rw [h]; simp [dotProduct])))
  have hsub : (∫ x : Space, (b x ⬝ᵥ staticCurl a x))
      - (∫ x : Space, (a x ⬝ᵥ staticCurl b x)) = 0 := by
    rw [← integral_sub hintP hintQ]
    have hfun : (fun x => (b x ⬝ᵥ staticCurl a x) - (a x ⬝ᵥ staticCurl b x))
        = fun x => staticDivergence (fun y => a y ⨯₃ b y) x :=
      funext fun x => (hpoint x).symm
    rw [hfun]
    exact hdivint
  exact (sub_eq_zero.mp hsub).symm

/-!
## Identity (i): `curl ∘ curl = grad div − Δ`
-/

set_option maxHeartbeats 2000000 in
/-- **`curl ∘ curl = grad div − Δ` on the static carrier**, under the `C²`
hypothesis giving symmetric mixed partials.  This transports the
Schwartz-CLM `curlCurlSchwartz_eq_neg_laplacian` to a pointwise identity on
`staticCurl`/`staticLaplacian`; for a divergence-free field it reads
`curl curl u = −Δu`. -/
theorem staticCurl_staticCurl_eq {w : VelocityField} {x : Space}
    (hw : ContDiffAt ℝ 2 w x) :
    staticCurl (fun y => staticCurl w y) x =
      staticGradient (staticDivergence w) x - staticLaplacian w x := by
  have hsymm : IsSymmSndFDerivAt ℝ w x :=
    hw.isSymmSndFDerivAt (by simp [minSmoothness])
  have hdiff : DifferentiableAt ℝ (fderiv ℝ w) x := by
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ w) x := hw.fderiv_right le_rfl
    exact h2.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hs : ∀ k i j : Fin 3,
      (fderiv ℝ (fderiv ℝ w) x (basisVector k)) (basisVector i) j =
        (fderiv ℝ (fderiv ℝ w) x (basisVector i)) (basisVector k) j :=
    fun k i j => congrFun (hsymm _ _) j
  have hgrad : ∀ j : Fin 3, (staticGradient (staticDivergence w) x) j =
      fderiv ℝ (staticDivergence w) x (basisVector j) := fun j => rfl
  have hlap : ∀ j : Fin 3, (staticLaplacian w x) j =
      ∑ i : Fin 3, (fderiv ℝ (fderiv ℝ w) x (basisVector i)) (basisVector i) j :=
    fun j => staticLaplacian_apply hdiff j
  have hcurl : ∀ j : Fin 3, (staticCurl (fun y => staticCurl w y) x) j =
      ∑ i : Fin 3, (basisVector i ⨯₃ fderiv ℝ (fun y => staticCurl w y) x (basisVector i)) j := by
    intro j
    rw [staticCurl, Finset.sum_apply]
  ext j
  rw [Pi.sub_apply, hgrad j, hlap j, hcurl j]
  simp only [fderiv_staticCurl_apply hdiff, Finset.sum_apply]
  rw [fderiv_staticDivergence_apply hdiff]
  fin_cases j
  all_goals simp only [basisVector] at hs ⊢
  all_goals simp [cross_apply, Fin.sum_univ_three, Finset.sum_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  all_goals linarith [hs 0 1 0, hs 0 1 1, hs 0 1 2, hs 0 2 0, hs 0 2 1, hs 0 2 2, hs 1 2 0, hs 1 2 1, hs 1 2 2]

/-!
## Identity (ii): the transport dot integral
-/

/-- The cross-product triple-product contraction vanishes pointwise:
`(a × b) · a = 0`. -/
theorem cross_dot_self_eq_zero (a b : Space) :
    ∑ i : Fin 3, (a ⨯₃ b) i * a i = 0 := by
  simp [cross_apply, Fin.sum_univ_three]
  ring

set_option maxHeartbeats 2000000 in
/-- **Pointwise convection identity** `(u·∇)u = ½∇|u|² + ω×u` on the static
carrier.  Pure first-derivative algebra; no second derivatives and no
divergence-free hypothesis. -/
theorem convection_eq_gradient_add_cross {w : VelocityField} {x : Space}
    (hw : DifferentiableAt ℝ w x) :
    fderiv ℝ w x (w x) =
      (1/2 : ℝ) • staticGradient (fun y => ∑ i : Fin 3, w y i ^ 2) x +
        staticCurl w x ⨯₃ (w x) := by
  have hgrad : ∀ j : Fin 3,
      fderiv ℝ (fun y => ∑ i : Fin 3, w y i ^ 2) x (basisVector j) =
        ∑ i : Fin 3, 2 * w x i * (fderiv ℝ w x (basisVector j)) i := by
    intro j
    have hcomp : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => w y i) x :=
      fun i => differentiableAt_pi.mp hw i
    have hmul : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => w y i * w y i) x :=
      fun i => (hcomp i).mul (hcomp i)
    simp only [pow_two]
    rw [fderiv_fun_sum (fun i _ => hmul i)]
    change (∑ i : Fin 3, (fderiv ℝ (fun y => w y i * w y i) x) (basisVector j)) = _
    apply Finset.sum_congr rfl
    intro i _
    rw [fderiv_fun_mul (hcomp i) (hcomp i)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [← fderiv_apply_component w x hcomp (basisVector j) i]
    ring
  have hbasis : w x = ∑ i : Fin 3, (w x i) • basisVector i := by
    rw [show (∑ i : Fin 3, (w x i) • basisVector i) = ∑ i : Fin 3, Pi.single i (w x i) from
      Finset.sum_congr rfl (fun i _ => by
        simp only [basisVector]
        rw [← Pi.single_smul, smul_eq_mul, mul_one])]
    funext j
    exact (Fintype.sum_pi_single j (w x)).symm
  calc fderiv ℝ w x (w x)
      = fderiv ℝ w x (∑ i : Fin 3, (w x i) • basisVector i) := congrArg _ hbasis
    _ = ∑ i : Fin 3, (w x i) • fderiv ℝ w x (basisVector i) := by
          rw [map_sum]
          exact Finset.sum_congr rfl (fun i _ => map_smul _ _ _)
    _ = _ := by
          ext j
          rw [Finset.sum_apply]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, staticGradient]
          rw [hgrad j]
          fin_cases j
          all_goals simp [Fin.sum_univ_three, staticCurl, cross_apply, basisVector,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
          all_goals ring

set_option maxHeartbeats 2000000 in
/-- `∫ ∇F · ω = 0` for compactly supported `C^∞` `w`: per-component
directional integration by parts against `div∘curl = 0`. -/
theorem integral_gradient_dot_curl_eq_zero {w : VelocityField} {F : Space → ℝ}
    (hw : ContDiff ℝ ∞ w) (hF : ContDiff ℝ ∞ F) (hsupp : HasCompactSupport w) :
    ∫ x : Space, (∑ j : Fin 3, fderiv ℝ F x (basisVector j) * staticCurl w x j) = 0 := by
  have hω : ContDiff ℝ ∞ (staticCurl w) := contDiff_staticCurl hw
  have hωsupp : HasCompactSupport (staticCurl w) := hasCompactSupport_staticCurl hsupp
  have hC : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x => staticCurl w x i) :=
    fun i => contDiff_pi.mp hω i
  have hsC : ∀ i : Fin 3, HasCompactSupport (fun x => staticCurl w x i) :=
    fun i => hasCompactSupport_apply hωsupp i
  have hpart : ∀ j : Fin 3,
      ∫ x : Space, fderiv ℝ F x (basisVector j) * staticCurl w x j =
        -∫ x : Space, F x * fderiv ℝ (fun y => staticCurl w y j) x (basisVector j) := by
    intro j
    have h := CutoffIntegrationByParts.integral_cutoff_directional_ibp (hC j) (hsC j) hF
      (basisVector j)
    have heq1 : (fun x => fderiv ℝ F x (basisVector j) * staticCurl w x j)
        = fun x => staticCurl w x j * fderiv ℝ F x (basisVector j) :=
      funext fun x => mul_comm _ _
    have heq2 : (fun x => F x * fderiv ℝ (fun y => staticCurl w y j) x (basisVector j))
        = fun x => fderiv ℝ (fun y => staticCurl w y j) x (basisVector j) * F x :=
      funext fun x => mul_comm _ _
    rw [heq1, heq2]
    exact h
  have hint1 : ∀ j : Fin 3,
      Integrable (fun x => fderiv ℝ F x (basisVector j) * staticCurl w x j) := by
    intro j
    apply Continuous.integrable_of_hasCompactSupport _
      (HasCompactSupport.of_support_subset_isCompact (hsC j) (by
        intro x hx
        rw [Function.mem_support] at hx
        exact subset_closure (Function.mem_support.mpr
          (fun h => hx (by rw [h]; simp)))))
    exact ((CutoffIntegrationByParts.contDiff_fderiv_apply hF _).continuous).mul
      (hC j).continuous
  have hint2 : ∀ j : Fin 3,
      Integrable (fun x => F x * fderiv ℝ (fun y => staticCurl w y j) x (basisVector j)) := by
    intro j
    exact (hF.continuous.mul
      (CutoffIntegrationByParts.contDiff_fderiv_apply (hC j) _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (CutoffIntegrationByParts.hasCompactSupport_fderiv_apply (hsC j) (basisVector j)) (by
        intro x hx
        rw [Function.mem_support] at hx
        exact subset_closure (Function.mem_support.mpr
          (fun h => hx (by simp [h])))))
  have hsum : ∫ x : Space, (∑ j, fderiv ℝ F x (basisVector j) * staticCurl w x j)
      = ∑ j, ∫ x : Space, fderiv ℝ F x (basisVector j) * staticCurl w x j :=
    integral_finsetSum _ (fun j _ => hint1 j)
  have hsum2 : ∑ j : Fin 3, ∫ x : Space, F x * fderiv ℝ (fun y => staticCurl w y j) x (basisVector j) = 0 := by
    rw [← integral_finsetSum _ (fun j _ => hint2 j)]
    have hdiv : (fun x : Space => ∑ j : Fin 3, F x * fderiv ℝ (fun y => staticCurl w y j) x (basisVector j))
        = fun _ => 0 := by
      funext x
      rw [← Finset.mul_sum]
      have h2 : (∑ j : Fin 3, fderiv ℝ (fun y => staticCurl w y j) x (basisVector j))
          = staticDivergence (fun y => staticCurl w y) x := by
        rw [staticDivergence]
        apply Finset.sum_congr rfl
        intro j _
        exact (fderiv_apply_component (fun y => staticCurl w y) x
          (fun k => ((hC k).differentiable (by norm_num)).differentiableAt) _ _).symm
      rw [h2]
      have hcurldiv : staticDivergence (fun y => staticCurl w y) x = 0 :=
        Navier.Analysis.CurlIdentities.staticDivergence_staticCurl_eq_zero w x
          ((ContDiff.of_le hw (by norm_num)).contDiffAt)
      rw [hcurldiv, mul_zero]
    rw [hdiv]
    simp
  rw [hsum, Finset.sum_congr rfl (fun j _ => hpart j)]
  have hz : (∑ j : Fin 3, -∫ x : Space, F x * fderiv ℝ (fun y => staticCurl w y j) x (basisVector j)) = 0 := by
    rw [Finset.sum_neg_distrib]
    rw [hsum2, neg_zero]
  exact hz

/-- **Transport dot**: `∫ ((u·∇)u) · ω = 0` for compactly supported `C^∞`
`u`.  Via the pointwise convection identity, `∫ ∇F·ω = 0`, and the
pointwise vanishing of `(ω×u)·ω`.  No divergence-free hypothesis is used. -/
theorem integral_transport_dot_curl_eq_zero {w : VelocityField}
    (hw : ContDiff ℝ ∞ w) (hsupp : HasCompactSupport w) :
    ∫ x : Space, (∑ i : Fin 3, (fderiv ℝ w x (w x)) i * staticCurl w x i) = 0 := by
  have hF : ContDiff ℝ ∞ (fun y => ∑ i : Fin 3, w y i ^ 2) :=
    ContDiff.sum (fun i _ => ((contDiff_pi.mp hw) i).pow 2)
  have hdiffx : ∀ x : Space, DifferentiableAt ℝ w x :=
    fun x => hw.contDiffAt.differentiableAt (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
  have hpoint : ∀ x : Space,
      (∑ i : Fin 3, (fderiv ℝ w x (w x)) i * staticCurl w x i)
        = (1/2 : ℝ) * (∑ j : Fin 3, fderiv ℝ (fun y => ∑ k : Fin 3, w y k ^ 2) x (basisVector j)
            * staticCurl w x j) := by
    intro x
    have hconv := convection_eq_gradient_add_cross (hdiffx x)
    calc (∑ i, (fderiv ℝ w x (w x)) i * staticCurl w x i)
        = ∑ i, ((1/2 : ℝ) * fderiv ℝ (fun y => ∑ k : Fin 3, w y k ^ 2) x (basisVector i)
            + (staticCurl w x ⨯₃ w x) i) * staticCurl w x i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [congrFun hconv i]
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, staticGradient]
      _ = (∑ i, (1/2 : ℝ) * (fderiv ℝ (fun y => ∑ k : Fin 3, w y k ^ 2) x (basisVector i)
              * staticCurl w x i))
            + ∑ i, (staticCurl w x ⨯₃ w x) i * staticCurl w x i := by
          simp_rw [add_mul, ← mul_assoc, Finset.sum_add_distrib]
      _ = (1/2 : ℝ) * (∑ j : Fin 3, fderiv ℝ (fun y => ∑ k : Fin 3, w y k ^ 2) x (basisVector j)
              * staticCurl w x j) := by
          rw [← Finset.mul_sum, cross_dot_self_eq_zero (staticCurl w x) (w x), add_zero]
  rw [show (fun x : Space => ∑ i, (fderiv ℝ w x (w x)) i * staticCurl w x i)
      = fun x => (1/2 : ℝ) * (∑ j : Fin 3, fderiv ℝ (fun y => ∑ k : Fin 3, w y k ^ 2) x (basisVector j)
          * staticCurl w x j) from funext hpoint]
  rw [integral_const_mul, integral_gradient_dot_curl_eq_zero hw hF hsupp, mul_zero]

end Navier.Analysis.CompactSupportHelicity

