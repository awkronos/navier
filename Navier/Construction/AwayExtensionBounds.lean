/-
Original work, lane MF-NAVIER-OPEN (campaign MATH-FULLSOLVE-0101, 2027-01-01).

# Jet bounds on compact sets from one-sided extensions away from the endpoint

`JointResidualLimits.AwayExtensions f` records that a spacetime field `f`,
smooth before the terminal time `1`, has a genuine smooth one-sided extension
near every terminal point `(1, x)` with `x ≠ 0`.  This module turns that
qualitative statement into the quantitative one every envelope argument
consumes: on a compact spacetime set inside `{t ≤ 1}` that avoids the endpoint
`(1, 0)`, each jet of `f` is bounded by one constant on the part of the set
with `t < 1`.

The proof is the standard local-to-global compactness argument
(`IsCompact.induction_on`): at an interior point the jet is continuous; at a
terminal point the jet of `f` agrees, on the past side, with the continuous jet
of the extension.

Consumer: `Navier.Analysis.BKMEnvStageZeroPotential` (the far-from-endpoint
half of the stage-zero potential row of the BKM vorticity-rate envelope).
-/
import Navier.Construction.JointResidualLimits
import Navier.Construction.ResidualStability

set_option autoImplicit false

noncomputable section

namespace Navier.Construction.AwayExtensionBounds

open Set Filter ProblemStatement
open scoped Topology ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Local form.**  Near a point `z` with `z.1 ≤ 1` and `z ≠ (1, 0)`, the
`m`-jet of a field that is smooth before time `1` and has one-sided extensions
away from the origin is bounded on the past side by one constant. -/
theorem eventually_jet_bound_of_awayExtensions {f : SpaceTime → V}
    (hf : ContDiffOn ℝ ∞ f (SpacetimeEndpoint.openPast 1))
    (hext : JointResidualLimits.AwayExtensions f)
    {z : SpaceTime} (hz1 : z.1 ≤ 1) (hz0 : z ≠ ((1 : ℝ), (0 : Space))) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 z, y.1 < 1 → ‖iteratedFDeriv ℝ m f y‖ ≤ M := by
  have hm : ((m : ℕ) : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  -- a function `g`, smooth at `z`, whose `m`-jet is the `m`-jet of `f` on the past side
  have key : ∃ g : SpaceTime → V, ContDiffAt ℝ ∞ g z ∧
      ∀ᶠ y in 𝓝 z, y.1 < 1 → iteratedFDeriv ℝ m f y = iteratedFDeriv ℝ m g y := by
    rcases lt_or_eq_of_le hz1 with hlt | heq
    · exact ⟨f, hf.contDiffAt ((SpacetimeEndpoint.openPast_isOpen 1).mem_nhds
        ⟨hlt, mem_univ _⟩), Eventually.of_forall fun _ _ => rfl⟩
    · have hz2 : z.2 ≠ 0 := by
        intro h0
        exact hz0 (Prod.ext heq h0)
      obtain ⟨e⟩ := hext z.2 hz2
      have hzmem : z ∈ e.domain := by
        have hmem := e.mem
        have hzeq : ((1 : ℝ), z.2) = z := Prod.ext heq.symm rfl
        rwa [hzeq] at hmem
      refine ⟨e.value, e.smooth.contDiffAt (e.isOpen.mem_nhds hzmem), ?_⟩
      filter_upwards [e.isOpen.mem_nhds hzmem] with y hy hy1
      have hopen : IsOpen (e.domain ∩ SpacetimeEndpoint.openPast 1) :=
        e.isOpen.inter (SpacetimeEndpoint.openPast_isOpen 1)
      exact (ResidualStability.iteratedFDeriv_eqOn hopen e.agrees m
        ⟨hy, hy1, mem_univ _⟩).symm
  obtain ⟨g, hg, hev⟩ := key
  have hcont : ContinuousAt (iteratedFDeriv ℝ m g) z := hg.continuousAt_iteratedFDeriv hm
  have hbd : ∀ᶠ y in 𝓝 z, ‖iteratedFDeriv ℝ m g y‖ < ‖iteratedFDeriv ℝ m g z‖ + 1 :=
    hcont.norm.eventually_lt continuousAt_const (lt_add_one _)
  refine ⟨‖iteratedFDeriv ℝ m g z‖ + 1, by positivity, ?_⟩
  filter_upwards [hev, hbd] with y hy hyb hy1
  rw [hy hy1]
  exact hyb.le

/-- **Compact form.**  On a compact spacetime set inside `{t ≤ 1}` that avoids
the endpoint `(1, 0)`, the `m`-jet of a field that is smooth before time `1`
and has one-sided smooth extensions away from the origin is bounded, on the
part of the set with `t < 1`, by one constant. -/
theorem exists_jet_bound_of_awayExtensions {f : SpaceTime → V}
    (hf : ContDiffOn ℝ ∞ f (SpacetimeEndpoint.openPast 1))
    (hext : JointResidualLimits.AwayExtensions f)
    {K : Set SpaceTime} (hK : IsCompact K) (hK1 : ∀ z ∈ K, z.1 ≤ 1)
    (hK0 : ((1 : ℝ), (0 : Space)) ∉ K) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, z.1 < 1 → ‖iteratedFDeriv ℝ m f z‖ ≤ M := by
  refine hK.induction_on
    (p := fun s => ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ s, z.1 < 1 → ‖iteratedFDeriv ℝ m f z‖ ≤ M)
    ?_ ?_ ?_ ?_
  · exact ⟨0, le_rfl, fun z hz => ((Set.mem_empty_iff_false z).mp hz).elim⟩
  · rintro s t hst ⟨M, hM, hb⟩
    exact ⟨M, hM, fun z hz => hb z (hst hz)⟩
  · rintro s t ⟨M, hM, hb⟩ ⟨M', _, hb'⟩
    refine ⟨max M M', le_max_of_le_left hM, fun z hz hz1 => ?_⟩
    rcases hz with hs | ht
    · exact (hb z hs hz1).trans (le_max_left _ _)
    · exact (hb' z ht hz1).trans (le_max_right _ _)
  · intro z hz
    have hz0 : z ≠ ((1 : ℝ), (0 : Space)) := fun h => hK0 (by rw [← h]; exact hz)
    obtain ⟨M, hM, hev⟩ :=
      eventually_jet_bound_of_awayExtensions hf hext (hK1 z hz) hz0 m
    exact ⟨{y | y.1 < 1 → ‖iteratedFDeriv ℝ m f y‖ ≤ M},
      mem_nhdsWithin_of_mem_nhds hev, M, hM, fun y hy hy1 => hy hy1⟩

/-- The three lowest jets at once, in the `∀ m ≤ 2` format the envelope
composers consume. -/
theorem exists_jet_bound_le_two_of_awayExtensions {f : SpaceTime → V}
    (hf : ContDiffOn ℝ ∞ f (SpacetimeEndpoint.openPast 1))
    (hext : JointResidualLimits.AwayExtensions f)
    {K : Set SpaceTime} (hK : IsCompact K) (hK1 : ∀ z ∈ K, z.1 ≤ 1)
    (hK0 : ((1 : ℝ), (0 : Space)) ∉ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, z.1 < 1 → ∀ m ≤ 2, ‖iteratedFDeriv ℝ m f z‖ ≤ M := by
  obtain ⟨M0, hM0, hb0⟩ := exists_jet_bound_of_awayExtensions hf hext hK hK1 hK0 0
  obtain ⟨M1, hM1, hb1⟩ := exists_jet_bound_of_awayExtensions hf hext hK hK1 hK0 1
  obtain ⟨M2, hM2, hb2⟩ := exists_jet_bound_of_awayExtensions hf hext hK hK1 hK0 2
  refine ⟨M0 + M1 + M2, by linarith, fun z hz hz1 m hm => ?_⟩
  interval_cases m
  · exact (hb0 z hz hz1).trans (by linarith)
  · exact (hb1 z hz hz1).trans (by linarith)
  · exact (hb2 z hz hz1).trans (by linarith)

end Navier.Construction.AwayExtensionBounds
