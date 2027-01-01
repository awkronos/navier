import Navier.Analysis.Vorticity
import Navier.Analysis.VectorCalculus
import Navier.Analysis.CutoffIntegrationByParts
import Navier.Analysis.EnergyTimeDerivative
import Navier.Analysis.SpinorMadelungYangMillsBridge
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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
    hw.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField, le_refl])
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


/-!
## Step 3: discharge of the helicity evolution law on the compact-support carrier

This section proves (sub-steps (a)–(f) of the lane brief) that every
`CompactSupportClassicalSolution` with `LocallyDominatedHelicity` satisfies
the `SpinorMadelungYangMillsBridge.helicityEvolutionLaw` conclusion
`dH/dt = -2ν∫ω·curl ω`, plus the Euler corollary `ν = 0 → dH/dt = 0`.

* (a) `helicity_hasDerivAt`: differentiation under the integral for the
  helicity, via `hasDerivAt_integral_of_dominated_loc_of_deriv_le` and the
  pointwise product rule (`velocity_hasDerivAt_time` and the existing
  `CutoffEnstrophy.vorticity_hasDerivAt_time`).
* (b) `helicityRate_eq`: the integrated time rate is `∫ ∂ₜu·ω + ∫ u·∂ₜω`,
  and the second piece equals the first by curl IBP
  (`integral_curl_ibp` with `staticCurl_timeDerivative_comm`).
* (c) `integral_timeDerivative_dot_curl_eq`: the Navier–Stokes substitution
  `∂ₜu = νΔu − ∇p − (u·∇)u` (the pointwise `hsol.equation`, through the
  `vorticityTransportEquation`-style algebra) with
  `continuous_timeDerivative` (the NS time-derivative bridge).
* (d) the transport piece vanishes by `integral_transport_dot_curl_eq_zero`.
* (e) the pressure piece vanishes by `integral_gradient_dot_curl_eq_zero`
  with `F := p t`.
* (f) the viscous piece reduces, via `staticCurl_staticCurl_eq` with
  `div u = 0` as the bridge, to `-∫ ω·curl ω`.

Assembly: `helicity_time_derivative_compactSupport` (the `deriv` of the
integrated helicity density is `-2ν∫ω·curl ω`, i.e. the
`helicityEvolutionLaw` conclusion for this carrier) and
`euler_helicity_time_derivative_zero_of_compactSupport` (Euler, `ν = 0`).
The original unrestricted `helicityEvolutionLaw` in
`SpinorMadelungYangMillsBridge.lean` is not modified; this is a restricted
discharge whose conclusion matches its viscous dissipation integrand
exactly.
-/

/-- At positive times the velocity time curve is differentiable with the
repository's one-sided `timeDerivative` as derivative: the (c)-routed
velocity analogue of `CutoffEnstrophy.vorticity_hasDerivAt_time`. -/
theorem velocity_hasDerivAt_time (u : VelocityEvolution)
    (hu : SmoothVelocityOnNonnegativeTime u) {t : ℝ} (ht : 0 < t) (x : Space) :
    HasDerivAt (fun s => u s x) (timeDerivative u t x) t := by
  have hnhds : Set.Ici (0 : ℝ) ∈ nhds t := Ici_mem_nhds ht
  have hda : DifferentiableAt ℝ (fun s => u s x) t :=
    (differentiableWithinAt_timeSlice_of_smoothVelocity u hu t ht.le x).differentiableAt
      hnhds
  have hval : timeDerivative u t x = fderiv ℝ (fun s : ℝ => u s x) t 1 := by
    unfold timeDerivative
    rw [fderivWithin_of_mem_nhds hnhds]
  rw [hval]
  simpa [fderiv_apply_one_eq_deriv] using hda.hasDerivAt

/-- The helicity density's time derivative along a curve, pointwise at
`(t, x)`: componentwise product rule over the smooth velocity and vorticity
curves, summed over `Fin 3`.  This is the pointwise derivative the
under-integral differentiation (a) differentiates against. -/
theorem helicityDensity_hasDerivAt (u : VelocityEvolution)
    (hu : SmoothVelocityOnNonnegativeTime u) {t : ℝ} (ht : 0 < t) (x : Space) :
    HasDerivAt (fun s => helicityDensity (u s) x) (helicityTimeRate u t x) t := by
  have hU : ∀ i : Fin 3, HasDerivAt (fun s => u s x i) (timeDerivative u t x i) t :=
    fun i => (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t
        (velocity_hasDerivAt_time u hu ht x)
  have hW : ∀ i : Fin 3, HasDerivAt (fun s => vorticity u s x i)
      (timeDerivative (fun s => vorticity u s) t x i) t :=
    fun i => (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t
        (Navier.Analysis.CutoffEnstrophy.vorticity_hasDerivAt_time u hu ht x)
  have hsum : HasDerivAt (fun s => ∑ i : Fin 3, u s x i * vorticity u s x i)
      (∑ i : Fin 3, (timeDerivative u t x i * staticCurl (u t) x i +
        u t x i * timeDerivative (fun s => vorticity u s) t x i)) t :=
    HasDerivAt.fun_sum fun i _ => (hU i).mul (hW i)
  exact hsum

/-- `C^∞` of the convection slice: `fderiv (u t)` has `C^∞` dependence and
the direction field `u t` is `C^∞`. -/
theorem contDiff_convection_slice {ν : ℝ} {u₀ : SchwartzVelocity}
    {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsClassicalSolution ν zeroForce u₀ u p) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (convection u t) := by
  have huAll : ContDiff ℝ ∞ (u t) := contDiff_iff_contDiffAt.mpr fun y =>
    VorticityTransport.contDiffAt_spatial_slice hsol.velocity_smooth ht y
  change ContDiff ℝ ∞ (fun x => fderiv ℝ (u t) x (u t x))
  exact (huAll.fderiv_right (by simp)).clm_apply huAll

/-- `C^∞` of the pressure-gradient slice: `ContDiff.fderiv` applied to the
constant basis direction, componentwise. -/
theorem contDiff_pressureGradient_slice {ν : ℝ} {u₀ : SchwartzVelocity}
    {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsClassicalSolution ν zeroForce u₀ u p) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (pressureGradient p t) := by
  have hpAll : ContDiff ℝ ∞ (p t) := contDiff_iff_contDiffAt.mpr fun y =>
    VorticityTransport.contDiffAt_spatial_slice hsol.pressure_smooth ht y
  change ContDiff ℝ ∞ (fun x i => fderiv ℝ (p t) x (basisVector i))
  refine contDiff_pi.2 fun i => ?_
  exact (hpAll.fderiv_right (by simp)).clm_apply contDiff_const

/-- `C^∞` of the Laplacian slice: the componentwise second derivatives
`fderiv` of the first derivatives. -/
theorem contDiff_laplacian_slice {ν : ℝ} {u₀ : SchwartzVelocity}
    {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsClassicalSolution ν zeroForce u₀ u p) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (laplacian u t) := by
  have huAll : ContDiff ℝ ∞ (u t) := contDiff_iff_contDiffAt.mpr fun y =>
    VorticityTransport.contDiffAt_spatial_slice hsol.velocity_smooth ht y
  have h1 : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y => fderiv ℝ (u t) y (basisVector i)) :=
    fun i => (huAll.fderiv_right (by simp)).clm_apply contDiff_const
  have h2 : ∀ i : Fin 3, ContDiff ℝ ∞
      (fun y => fderiv ℝ (fun z => fderiv ℝ (u t) z (basisVector i)) y (basisVector i)) :=
    fun i => ((h1 i).fderiv_right (by simp)).clm_apply contDiff_const
  change ContDiff ℝ ∞ (fun x => ∑ i : Fin 3,
    fderiv ℝ (fun y => fderiv ℝ (u t) y (basisVector i)) x (basisVector i))
  exact ContDiff.sum fun i _ => (h2 i)

/-- **Navier–Stokes bridge (c).**  The time-derivative slice is a `C^∞`
spatial field: pointwise at every `x`, rearranging the momentum equation
`∂ₜu + (u·∇)u = νΔu − ∇p` (the unforced pointwise `hsol.equation`) gives
`∂ₜu = νΔu − ∇p − (u·∇)u`, each right-hand term `C^∞`. -/
theorem contDiff_timeDerivative {ν : ℝ} {u₀ : SchwartzVelocity}
    {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsClassicalSolution ν zeroForce u₀ u p) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun x => timeDerivative u t x) := by
  have hfun : (fun x => timeDerivative u t x) =
      (fun x => ν • laplacian u t x - pressureGradient p t x - convection u t x) := by
    funext x
    have h := hsol.equation t ht x
    simp only [zeroForce, add_zero] at h
    exact eq_sub_of_add_eq h
  rw [hfun]
  exact ((ContDiff.const_smul ν (contDiff_laplacian_slice hsol ht)).sub
    (contDiff_pressureGradient_slice hsol ht)).sub (contDiff_convection_slice hsol ht)

/-- The Navier–Stokes time-derivative slice is spatially continuous. -/
theorem continuous_timeDerivative {ν : ℝ} {u₀ : SchwartzVelocity}
    {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsClassicalSolution ν zeroForce u₀ u p) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun x => timeDerivative u t x) :=
  (contDiff_timeDerivative hsol ht).continuous

/-- Off the uniform support `K`, the time curve is identically zero, so
`fderivWithin` of the constant curve is `0`: the time-derivative slice is
compactly supported. -/
theorem hasCompactSupport_timeDerivative (u : VelocityEvolution)
    (hu : UniformCompactSupport u) {t : ℝ} :
    HasCompactSupport (fun x => timeDerivative u t x) := by
  obtain ⟨K, hK, hzero⟩ := hu
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hxK
  apply hx
  show timeDerivative u t x = 0
  have hconst : (fun s : ℝ => u s x) = (0 : ℝ → Space) :=
    funext fun s => hzero s x hxK
  unfold timeDerivative
  rw [hconst]
  simp

/-- The vorticity time-derivative slice is compactly supported, through the
curl/time commutator and the curl of the uniform support. -/
theorem hasCompactSupport_timeDerivative_vorticity (u : VelocityEvolution)
    (hu : UniformCompactSupport u) (huSmooth : SmoothVelocityOnNonnegativeTime u)
    {t : ℝ} (ht : 0 ≤ t) :
    HasCompactSupport (fun x => timeDerivative (fun s => vorticity u s) t x) := by
  have hcoe : (fun x => timeDerivative (fun s => vorticity u s) t x) =
      staticCurl (fun y => timeDerivative u t y) := by
    funext x
    exact (VorticityTransport.staticCurl_timeDerivative_comm u huSmooth ht x).symm
  rw [hcoe]
  exact hasCompactSupport_staticCurl (hasCompactSupport_timeDerivative u hu)

/-- The helicity density slice is continuous. -/
theorem continuous_helicityDensity {ν : ℝ} {u₀ : SchwartzVelocity}
    {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsClassicalSolution ν zeroForce u₀ u p) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun x => helicityDensity (u t) x) := by
  have huAll : ContDiff ℝ ∞ (u t) := contDiff_iff_contDiffAt.mpr fun y =>
    VorticityTransport.contDiffAt_spatial_slice hsol.velocity_smooth ht y
  have hω : ContDiff ℝ ∞ (staticCurl (u t)) := contDiff_staticCurl huAll
  show Continuous (fun x : Space => ∑ i : Fin 3, u t x i * staticCurl (u t) x i)
  exact continuous_finsetSum Finset.univ (fun i _ =>
    ((continuous_apply i).comp huAll.continuous).mul
      ((continuous_apply i).comp hω.continuous))

/-- The helicity time-rate slice is continuous. -/
theorem continuous_helicityTimeRate {ν : ℝ} {u₀ : SchwartzVelocity}
    {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsClassicalSolution ν zeroForce u₀ u p) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun x => helicityTimeRate u t x) := by
  have huAll : ContDiff ℝ ∞ (u t) := contDiff_iff_contDiffAt.mpr fun y =>
    VorticityTransport.contDiffAt_spatial_slice hsol.velocity_smooth ht y
  have hω : ContDiff ℝ ∞ (staticCurl (u t)) := contDiff_staticCurl huAll
  show Continuous (fun x : Space => ∑ i : Fin 3,
    (timeDerivative u t x i * staticCurl (u t) x i +
      u t x i * timeDerivative (fun s => vorticity u s) t x i))
  exact continuous_finsetSum Finset.univ (fun i _ =>
    (((continuous_apply i).comp (continuous_timeDerivative hsol ht)).mul
      ((continuous_apply i).comp hω.continuous)).add
    (((continuous_apply i).comp huAll.continuous).mul
      ((continuous_apply i).comp
        (Navier.Analysis.CutoffEnstrophy.continuous_timeDerivative_vorticity hsol ht))))

/-- **(a)** Differentiation under the integral for the helicity:
`HasDerivAt (fun s => ∫ helicityDensity (u s)) (∫ helicityTimeRate u t₀) t₀`,
by the dominated-convergence lemma over the `ε`-window.  The integrand's
pointwise derivative is `helicityDensity_hasDerivAt`; measurability is by
`continuous_helicityDensity`/`continuous_helicityTimeRate`; integrability
and domination are by `LocallyDominatedHelicity` and
`Integrable.mono'`. -/
theorem helicity_hasDerivAt
    {ν : ℝ} {u₀ : SchwartzVelocity} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsClassicalSolution ν zeroForce u₀ u p)
    {T : ℝ} (hdom : LocallyDominatedHelicity u T)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s => ∫ x : Space, helicityDensity (u s) x)
      (∫ x : Space, helicityTimeRate u t₀ x) t₀ := by
  obtain ⟨ht₀pos, ht₀T⟩ := ht₀
  set ε : ℝ := min (t₀ / 2) ((T - t₀) / 2) with hεdef
  have hε1 : ε ≤ t₀ / 2 := min_le_left _ _
  have hε2 : ε ≤ (T - t₀) / 2 := min_le_right _ _
  have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
  have hKsub : Set.Icc (t₀ - ε) (t₀ + ε) ⊆ Set.Ico 0 T := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨g, hgInt, hgDens, hgRate⟩ :=
    hdom (Set.Icc (t₀ - ε) (t₀ + ε)) isCompact_Icc hKsub
  have hpos : ∀ s ∈ Set.Icc (t₀ - ε) (t₀ + ε), (0 : ℝ) < s := fun s hs => by
    have h1 := hs.1
    linarith
  have ht₀K : t₀ ∈ Set.Icc (t₀ - ε) (t₀ + ε) :=
    Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  have hs_nhds : Set.Icc (t₀ - ε) (t₀ + ε) ∈ nhds t₀ :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ t in nhds t₀, AEStronglyMeasurable
      (fun x : Space => helicityDensity (u t) x) volume := by
    filter_upwards [hs_nhds] with t htK
    exact (continuous_helicityDensity hsol (hpos t htK).le).aestronglyMeasurable
  have hFmeas₀ : AEStronglyMeasurable
      (fun x : Space => helicityDensity (u t₀) x) volume :=
    (continuous_helicityDensity hsol ht₀pos.le).aestronglyMeasurable
  have hF_int : Integrable (fun x : Space => helicityDensity (u t₀) x) volume := by
    refine hgInt.mono' hFmeas₀ ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hgDens t₀ ht₀K x
  have hF'_meas : AEStronglyMeasurable (fun x : Space => helicityTimeRate u t₀ x) volume :=
    (continuous_helicityTimeRate hsol ht₀pos.le).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂(volume : Measure Space),
      ∀ t ∈ Set.Icc (t₀ - ε) (t₀ + ε),
      ‖helicityTimeRate u t x‖ ≤ g x := by
    filter_upwards with x t htK
    rw [Real.norm_eq_abs]
    exact hgRate t htK x
  have h_diff : ∀ᵐ x ∂(volume : Measure Space),
      ∀ t ∈ Set.Icc (t₀ - ε) (t₀ + ε),
      HasDerivAt (fun t' => helicityDensity (u t') x) (helicityTimeRate u t x) t := by
    filter_upwards with x t htK
    exact helicityDensity_hasDerivAt u hsol.velocity_smooth (hpos t htK) x
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas
    hF_int hF'_meas h_bound hgInt h_diff).2

/-- A dot-sum of two fields on `Space` is compactly supported in the second
factor's support. -/
theorem hasCompactSupport_dotSum {f g : VelocityField} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x : Space => ∑ i : Fin 3, f x i * g x i) := by
  apply HasCompactSupport.of_support_subset_isCompact hg
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hxnot
  have hgx : g x = 0 := by
    by_contra hne
    exact hxnot (subset_closure (Function.mem_support.mpr hne))
  exact hx (by simp [hgx])

/-- A dot-sum of two continuous fields with the second compactly supported
is integrable, by compact-support integrability. -/
theorem integrable_dotSum {f g : VelocityField} (hf : Continuous f) (hg : Continuous g)
    (hgSupp : HasCompactSupport g) :
    Integrable (fun x : Space => ∑ i : Fin 3, f x i * g x i) :=
  (continuous_finsetSum Finset.univ (fun i _ =>
    ((continuous_apply i).comp hf).mul ((continuous_apply i).comp hg))).integrable_of_hasCompactSupport
      (hasCompactSupport_dotSum hgSupp)

/-- **(b)** The integrated time rate is `2∫ ∂ₜu · ω`: the second piece of
`helicityTimeRate` equals the first by curl integration by parts and the
curl/time commutator. -/
theorem helicityRate_eq
    {ν : ℝ} {u₀ : SchwartzVelocity} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsClassicalSolution ν zeroForce u₀ u p)
    (hu : UniformCompactSupport u) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : Space, helicityTimeRate u t x =
      2 * ∫ x : Space, (∑ i : Fin 3, timeDerivative u t x i * staticCurl (u t) x i) := by
  have huAll : ContDiff ℝ ∞ (u t) := contDiff_iff_contDiffAt.mpr fun y =>
    VorticityTransport.contDiffAt_spatial_slice hsol.velocity_smooth ht y
  have hω : ContDiff ℝ ∞ (staticCurl (u t)) := contDiff_staticCurl huAll
  have hωSupp : HasCompactSupport (staticCurl (u t)) :=
    hasCompactSupport_staticCurl (hasCompactSupport_slice u hu t)
  have hUtC : Continuous (fun x => timeDerivative u t x) := continuous_timeDerivative hsol ht
  have hWtC : Continuous (fun x => timeDerivative (fun s => vorticity u s) t x) :=
    Navier.Analysis.CutoffEnstrophy.continuous_timeDerivative_vorticity hsol ht
  have hintA : Integrable (fun x : Space =>
      ∑ i : Fin 3, timeDerivative u t x i * staticCurl (u t) x i) :=
    integrable_dotSum hUtC hω.continuous hωSupp
  have hintB : Integrable (fun x : Space =>
      ∑ i : Fin 3, u t x i * timeDerivative (fun s => vorticity u s) t x i) :=
    integrable_dotSum huAll.continuous hWtC
      (hasCompactSupport_timeDerivative_vorticity u hu hsol.velocity_smooth ht)
  have hpoint : ∀ x : Space, helicityTimeRate u t x =
      (∑ i : Fin 3, timeDerivative u t x i * staticCurl (u t) x i) +
        (∑ i : Fin 3, u t x i * timeDerivative (fun s => vorticity u s) t x i) := by
    intro x
    unfold helicityTimeRate
    exact Finset.sum_add_distrib
  have hIBP : (∫ x : Space, ∑ i : Fin 3, u t x i * timeDerivative (fun s => vorticity u s) t x i) =
      ∫ x : Space, (∑ i : Fin 3, timeDerivative u t x i * staticCurl (u t) x i) := by
    have h := integral_curl_ibp (a := u t) (b := fun x => timeDerivative u t x) huAll
      (contDiff_timeDerivative hsol ht) (hasCompactSupport_slice u hu t)
      (hasCompactSupport_timeDerivative u hu)
    have h' : (∫ x : Space, (u t x ⬝ᵥ staticCurl (fun y => timeDerivative u t y) x)) =
        ∫ x : Space, (timeDerivative u t x ⬝ᵥ staticCurl (u t) x) := h
    have hL : (fun x : Space => u t x ⬝ᵥ staticCurl (fun y => timeDerivative u t y) x) =
        (fun x => ∑ i : Fin 3, u t x i * timeDerivative (fun s => vorticity u s) t x i) := by
      funext x
      show (∑ i : Fin 3, u t x i * staticCurl (fun y => timeDerivative u t y) x i) = _
      rw [VorticityTransport.staticCurl_timeDerivative_comm u hsol.velocity_smooth ht x]
    have hR : (fun x : Space => timeDerivative u t x ⬝ᵥ staticCurl (u t) x) =
        (fun x => ∑ i : Fin 3, timeDerivative u t x i * staticCurl (u t) x i) :=
      funext fun x => rfl
    rw [hL, hR] at h'
    exact h'
  have hInt : (∫ x : Space, helicityTimeRate u t x) =
      (∫ x : Space, (∑ i : Fin 3, timeDerivative u t x i * staticCurl (u t) x i)) +
        (∫ x : Space, ∑ i : Fin 3, u t x i * timeDerivative (fun s => vorticity u s) t x i) := by
    rw [show (fun x : Space => helicityTimeRate u t x) =
        (fun x => (∑ i : Fin 3, timeDerivative u t x i * staticCurl (u t) x i)) +
          (fun x => (∑ i : Fin 3, u t x i * timeDerivative (fun s => vorticity u s) t x i))
        from funext hpoint]
    exact integral_add hintA hintB
  rw [hInt, hIBP]
  ring

/-- **(c)–(f)** The Navier–Stokes substitution for the first piece of the
integrated rate: `∫ ∂ₜu·ω = ν∫Δu·ω − ∫∇p·ω − ∫(u·∇)u·ω`, the last two
pieces vanish by the transport and gradient--curl identities, and the
viscous piece is `-∫ ω·curl ω` by `staticCurl_staticCurl_eq` with the
divergence-free bridge `staticDivergence_of_incompressible`. -/
theorem integral_timeDerivative_dot_curl_eq
    {ν : ℝ} {u₀ : SchwartzVelocity} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsClassicalSolution ν zeroForce u₀ u p)
    (hu : UniformCompactSupport u) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x : Space, (∑ i : Fin 3, timeDerivative u t x i * staticCurl (u t) x i)) =
      -ν * ∫ x : Space, (∑ i : Fin 3,
        staticCurl (u t) x i * staticCurl (staticCurl (u t)) x i) := by
  have huAll : ContDiff ℝ ∞ (u t) := contDiff_iff_contDiffAt.mpr fun y =>
    VorticityTransport.contDiffAt_spatial_slice hsol.velocity_smooth ht y
  have hpAll : ContDiff ℝ ∞ (p t) := contDiff_iff_contDiffAt.mpr fun y =>
    VorticityTransport.contDiffAt_spatial_slice hsol.pressure_smooth ht y
  have hω : ContDiff ℝ ∞ (staticCurl (u t)) := contDiff_staticCurl huAll
  have hωSupp : HasCompactSupport (staticCurl (u t)) :=
    hasCompactSupport_staticCurl (hasCompactSupport_slice u hu t)
  have hint_lap : Integrable (fun x => ∑ i, laplacian u t x i * staticCurl (u t) x i) :=
    integrable_dotSum (contDiff_laplacian_slice hsol ht).continuous hω.continuous hωSupp
  have hint_pg : Integrable (fun x => ∑ i, pressureGradient p t x i * staticCurl (u t) x i) :=
    integrable_dotSum (contDiff_pressureGradient_slice hsol ht).continuous hω.continuous hωSupp
  have hint_conv : Integrable (fun x => ∑ i, convection u t x i * staticCurl (u t) x i) :=
    integrable_dotSum (contDiff_convection_slice hsol ht).continuous hω.continuous hωSupp
  have hintA : Integrable (fun x => ∑ i, timeDerivative u t x i * staticCurl (u t) x i) :=
    integrable_dotSum (continuous_timeDerivative hsol ht) hω.continuous hωSupp
  have hpoint : ∀ x : Space, (∑ i : Fin 3, timeDerivative u t x i * staticCurl (u t) x i)
      = ν * (∑ i : Fin 3, laplacian u t x i * staticCurl (u t) x i)
        - (∑ i : Fin 3, pressureGradient p t x i * staticCurl (u t) x i)
        - (∑ i : Fin 3, convection u t x i * staticCurl (u t) x i) := by
    intro x
    have h := hsol.equation t ht x
    simp only [zeroForce, add_zero] at h
    have hcomp : ∀ i : Fin 3, timeDerivative u t x i =
        ν * laplacian u t x i - pressureGradient p t x i - convection u t x i := by
      intro i
      have hi := congrFun h i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      linarith [hi]
    rw [Finset.sum_congr rfl (fun i _ => congrArg (· * staticCurl (u t) x i) (hcomp i))]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have htrans : (∫ x : Space, (∑ i : Fin 3, convection u t x i * staticCurl (u t) x i)) = 0 :=
    integral_transport_dot_curl_eq_zero huAll (hasCompactSupport_slice u hu t)
  have hpress : (∫ x : Space, (∑ i : Fin 3, pressureGradient p t x i * staticCurl (u t) x i)) = 0 :=
    integral_gradient_dot_curl_eq_zero huAll hpAll (hasCompactSupport_slice u hu t)
  have hvisc : (∫ x : Space, (∑ i : Fin 3, laplacian u t x i * staticCurl (u t) x i)) =
      -∫ x : Space, (∑ i : Fin 3,
        staticCurl (u t) x i * staticCurl (staticCurl (u t)) x i) := by
    have hpoint2 : ∀ x : Space, (∑ i : Fin 3, laplacian u t x i * staticCurl (u t) x i) =
        - (∑ i : Fin 3, staticCurl (u t) x i * staticCurl (staticCurl (u t)) x i) := by
      intro x
      have h2 : ContDiffAt ℝ 2 (u t) x := (ContDiff.of_le huAll (by norm_num)).contDiffAt
      have hcc := staticCurl_staticCurl_eq h2
      have hdiv : staticGradient (staticDivergence (u t)) x = 0 := by
        have h0 : staticDivergence (u t) = fun _ => (0 : ℝ) := funext fun y =>
          staticDivergence_of_incompressible u hsol.incompressible t ht y
        funext i
        rw [h0]
        show fderiv ℝ (fun _ : Space => (0 : ℝ)) x (basisVector i) = 0
        rw [(hasFDerivAt_const (0 : ℝ) x).fderiv]
        simp
      have h1 : staticCurl (fun y => staticCurl (u t) y) x = - laplacian u t x := by
        rw [hdiv] at hcc
        rw [hcc, zero_sub]
        rfl
      have h1' : staticCurl (staticCurl (u t)) x = staticCurl (fun y => staticCurl (u t) y) x := rfl
      have hlap : laplacian u t x = - staticCurl (staticCurl (u t)) x := by
        rw [h1', h1]
        simp
      rw [hlap, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Pi.neg_apply]
        ring
    have hfun : (fun x : Space => (∑ i : Fin 3, laplacian u t x i * staticCurl (u t) x i)) =
        (fun x => - (∑ i : Fin 3, staticCurl (u t) x i * staticCurl (staticCurl (u t)) x i)) :=
      funext hpoint2
    rw [hfun, integral_neg]
  have hAB : Integrable (fun x : Space =>
      (ν * (∑ i : Fin 3, laplacian u t x i * staticCurl (u t) x i)) -
        (∑ i : Fin 3, pressureGradient p t x i * staticCurl (u t) x i)) :=
    (hint_lap.const_mul ν).sub hint_pg
  have hInt : (∫ x : Space, (∑ i : Fin 3, timeDerivative u t x i * staticCurl (u t) x i)) =
      ν * (∫ x : Space, (∑ i : Fin 3, laplacian u t x i * staticCurl (u t) x i))
        - (∫ x : Space, (∑ i : Fin 3, pressureGradient p t x i * staticCurl (u t) x i))
        - (∫ x : Space, (∑ i : Fin 3, convection u t x i * staticCurl (u t) x i)) := by
    rw [show (fun x : Space => (∑ i : Fin 3, timeDerivative u t x i * staticCurl (u t) x i)) =
        (fun x => (ν * (∑ i : Fin 3, laplacian u t x i * staticCurl (u t) x i)) -
          (∑ i : Fin 3, pressureGradient p t x i * staticCurl (u t) x i) -
          (∑ i : Fin 3, convection u t x i * staticCurl (u t) x i))
        from funext hpoint]
    rw [integral_sub hAB hint_conv, integral_sub (hint_lap.const_mul ν) hint_pg,
      integral_const_mul]
  rw [hInt, htrans, hpress, hvisc]
  ring

/-- **Assembly.**  Every compact-support classical solution with
`LocallyDominatedHelicity` satisfies the bridge's
`helicityEvolutionLaw` conclusion: the derivative of the integrated
helicity is `-2ν∫ω·curl ω`, matching the bridge's
`viscousHelicityDissipationDensity` integrand exactly. -/
theorem helicityEvolutionLaw_of_compactSupport
    {ν : ℝ} {u₀ : SchwartzVelocity} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p)
    {T : ℝ} (hdom : LocallyDominatedHelicity u T)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    Navier.Analysis.SpinorMadelungYangMillsBridge.helicityEvolutionLaw u ν t := by
  have htpos : 0 < t := ht.1
  have hHas := helicity_hasDerivAt hsol.sol hdom ht
  have hder : deriv (fun s => ∫ x : Space,
        Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf (u s) x) t =
      ∫ x : Space, helicityTimeRate u t x := by
    have hfunEq : (fun s => ∫ x : Space, helicityDensity (u s) x) =
        (fun s => ∫ x : Space,
          Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf (u s) x) := by
      funext s
      congr 1
    rw [← hfunEq]
    exact hHas.deriv
  have hrate := helicityRate_eq hsol.sol hsol.uniformSupport htpos.le
  have hNS := integral_timeDerivative_dot_curl_eq hsol.sol hsol.uniformSupport htpos.le
  have hcurlEq : (fun x : Space => (∑ i : Fin 3, staticCurl (u t) x i * staticCurl (staticCurl (u t)) x i)) =
      (fun x => Navier.Analysis.SpinorMadelungYangMillsBridge.curlCurlDensity (u t) x) := rfl
  rw [hcurlEq] at hNS
  have hdis : (∫ x : Space,
        Navier.Analysis.SpinorMadelungYangMillsBridge.viscousHelicityDissipationDensity ν (u t) x) =
      -2 * ν * ∫ x : Space, Navier.Analysis.SpinorMadelungYangMillsBridge.curlCurlDensity (u t) x := by
    have hfun : (fun x : Space => Navier.Analysis.SpinorMadelungYangMillsBridge.viscousHelicityDissipationDensity ν (u t) x) =
        (fun x => (-2 * ν) * (∑ i : Fin 3, staticCurl (u t) x i * staticCurl (staticCurl (u t)) x i)) :=
      funext fun x => Navier.Analysis.SpinorMadelungYangMillsBridge.viscousHelicityDissipationDensity_eq ν (u t) x
    rw [hfun, integral_const_mul, hcurlEq]
  unfold Navier.Analysis.SpinorMadelungYangMillsBridge.helicityEvolutionLaw
  rw [hder, hrate, hNS, hdis]
  ring

/-- The derivative of the integrated helicity density is `-2ν∫ω·curl ω`
for a compact-support classical solution: the
`helicityEvolutionLaw` consequence, discharged on the carrier. -/
theorem helicity_time_derivative_compactSupport
    {ν : ℝ} {u₀ : SchwartzVelocity} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p)
    {T : ℝ} (hdom : LocallyDominatedHelicity u T)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    deriv (fun s => ∫ x : Space,
      Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf (u s) x) t =
        -2 * ν * ∫ x : Space,
          Navier.Analysis.SpinorMadelungYangMillsBridge.curlCurlDensity (u t) x :=
  Navier.Analysis.SpinorMadelungYangMillsBridge.viscous_helicity_time_derivative_of_law u ν t
    (helicityEvolutionLaw_of_compactSupport hsol hdom ht)

/-- **Euler corollary.**  At `ν = 0` the integrated helicity is conserved:
`dH/dt = 0` for a compact-support classical solution. -/
theorem euler_helicity_time_derivative_zero_of_compactSupport
    {u₀ : SchwartzVelocity} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution 0 u₀ u p)
    {T : ℝ} (hdom : LocallyDominatedHelicity u T)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    deriv (fun s => ∫ x : Space,
      Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf (u s) x) t = 0 :=
  Navier.Analysis.SpinorMadelungYangMillsBridge.euler_helicity_time_derivative_zero_of_law u t
    (helicityEvolutionLaw_of_compactSupport hsol hdom ht)

end Navier.Analysis.CompactSupportHelicity

#print axioms Navier.Analysis.CompactSupportHelicity.velocity_hasDerivAt_time
#print axioms Navier.Analysis.CompactSupportHelicity.helicityDensity_hasDerivAt
#print axioms Navier.Analysis.CompactSupportHelicity.contDiff_timeDerivative
#print axioms Navier.Analysis.CompactSupportHelicity.helicity_hasDerivAt
#print axioms Navier.Analysis.CompactSupportHelicity.helicityRate_eq
#print axioms Navier.Analysis.CompactSupportHelicity.integral_timeDerivative_dot_curl_eq
#print axioms Navier.Analysis.CompactSupportHelicity.helicityEvolutionLaw_of_compactSupport
#print axioms Navier.Analysis.CompactSupportHelicity.helicity_time_derivative_compactSupport
#print axioms Navier.Analysis.CompactSupportHelicity.euler_helicity_time_derivative_zero_of_compactSupport
