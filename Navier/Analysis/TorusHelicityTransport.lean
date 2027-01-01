import Navier.OfficialProblem
import Navier.Analysis.PeriodicQuotientBridge
import Navier.Analysis.Vorticity
import Navier.Analysis.SpinorMadelungYangMillsBridge
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Torus helicity transport: the fundamental-domain integral on the spatial torus

`Navier.Analysis.PeriodicQuotientBridge.SpatialTorus = Space ⧸ integerLattice`
has no `MeasureSpace` instance in Mathlib, and the quotient measurable-space
structure is not the Borel one, so no quotient Haar integral is available.
What is available, and proved here, is the fundamental-domain integral:

* `unitCube = [0, 1)³` is an `IsAddFundamentalDomain` of `↥integerLattice`
  acting on `Space`, with the countable lattice made into an explicit
  instance below.
* `torusIntegral Fbar` is the integral over `unitCube` of the lift of a
  torus density `Fbar`; for the descended helicity density of a periodic
  `C¹` field this equals `torusHelicity w` (the unit-cell integral).
* A measurable periodic scalar density cannot be integrable on the whole
  space unless it vanishes a.e. on the cube (the translates tile `Space`
  with equal positive lintegral mass, whose sum is `∞`).  Hence the
  whole-space Bochner integral of a nonzero periodic helicity density is
  the junk value `0`, while the torus integral is the cube integral.  This
  is the obstruction that makes the whole-space form of
  `helicityEvolutionLaw` meaningless for periodic fields and the torus
  form necessary.

All integral equalities are for the unit cube with Lebesgue volume; the
constant density `1` shows the junk phenomenon with `1 ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

open Navier Navier.Analysis.PeriodicQuotientBridge Navier.Analysis.Vorticity
open MeasureTheory
open scoped BigOperators ContDiff Pointwise Matrix

namespace Navier.Analysis.TorusHelicityTransport

/-- The unit cube `[0, 1)³`, the fundamental domain of the integer lattice. -/
def unitCube : Set Space := Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1)

theorem measurableSet_unitCube : MeasurableSet unitCube :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)

/-- Coordinates of a lattice point are integers. -/
theorem mem_integerLattice_iff {z : Space} :
    z ∈ integerLattice ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = z i := by
  constructor
  · intro hz i
    have hi := hz i (Set.mem_univ i)
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hi
    refine ⟨n, ?_⟩
    simpa [zsmul_one] using hn
  · intro hz i _
    obtain ⟨n, hn⟩ := hz i
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨n, ?_⟩
    simpa [zsmul_one] using hn

/-- The integer lattice is countable, via its coordinate integers. -/
instance instCountableIntegerLattice : Countable (↥integerLattice) := by
  apply Function.Injective.countable
    (f := fun z : ↥integerLattice => fun i =>
      Classical.choose (mem_integerLattice_iff.mp z.property i))
  intro z w h
  apply Subtype.ext
  funext i
  have hz := Classical.choose_spec (mem_integerLattice_iff.mp z.property i)
  have hw := Classical.choose_spec (mem_integerLattice_iff.mp w.property i)
  have hzi : (z : Space) i =
      ((Classical.choose (mem_integerLattice_iff.mp z.property i) : ℤ) : ℝ) := hz.symm
  have hwi : (w : Space) i =
      ((Classical.choose (mem_integerLattice_iff.mp w.property i) : ℤ) : ℝ) := hw.symm
  rw [hzi, hwi]
  exact_mod_cast congrFun h i

/-- The integer lattice is infinite: `n ↦ n • e₀` is injective. -/
instance instInfiniteIntegerLattice : Infinite (↥integerLattice) :=
  Infinite.of_injective
    (fun n : ℤ => (⟨n • basisVector 0, by
      apply mem_integerLattice_iff.mpr
      intro i
      by_cases hi : i = 0
      · subst hi
        exact ⟨n, by simp [basisVector]⟩
      · refine ⟨0, ?_⟩
        simp [basisVector, hi]⟩ : ↥integerLattice))
    (by
      intro m n h
      have hcoord := congrFun (congrArg Subtype.val h) 0
      simp only [basisVector, Pi.smul_apply, Pi.single_eq_same, zsmul_one] at hcoord
      exact_mod_cast hcoord)

/-- Integer coordinate differences in `(-1, 1)` vanish: two lattice translates
that meet over the cube coincide. -/
theorem lattice_eq_of_add_mem {g h y y' : Space}
    (hg : g ∈ integerLattice) (hh : h ∈ integerLattice)
    (hy : y ∈ unitCube) (hy' : y' ∈ unitCube)
    (heq : g + y = h + y') : g = h := by
  funext i
  obtain ⟨m, hm⟩ := mem_integerLattice_iff.mp hg i
  obtain ⟨n, hn⟩ := mem_integerLattice_iff.mp hh i
  have hyi : y i ∈ Set.Ico (0 : ℝ) 1 := hy i (Set.mem_univ i)
  have hy'i : y' i ∈ Set.Ico (0 : ℝ) 1 := hy' i (Set.mem_univ i)
  have hcoord := congrFun heq i
  simp only [Pi.add_apply] at hcoord
  rw [← hm, ← hn] at hcoord
  have hlt : (m : ℝ) - (n : ℝ) < 1 := by linarith [hyi.1, hy'i.2, hcoord]
  have hgt : (-1 : ℝ) < (m : ℝ) - (n : ℝ) := by linarith [hyi.2, hy'i.1, hcoord]
  have hmn : m - n = 0 := by
    have h1 : m - n < 1 := by exact_mod_cast hlt
    have h2 : -1 < m - n := by
      have h3 : ((-1 : ℤ) : ℝ) < ((m - n : ℤ) : ℝ) := by push_cast; exact hgt
      exact_mod_cast h3
    omega
  have hmnR : (m : ℝ) = (n : ℝ) := by
    have h4 : ((m - n : ℤ) : ℝ) = 0 := by rw [hmn]; simp
    push_cast at h4
    linarith
  rw [← hm, ← hn, hmnR]

/-- The unit cube is a fundamental domain for the integer lattice action. -/
theorem isAddFundamentalDomain_unitCube :
    IsAddFundamentalDomain (↥integerLattice) unitCube volume :=
  IsAddFundamentalDomain.mk measurableSet_unitCube.nullMeasurableSet
    (Filter.Eventually.of_forall fun x =>
      ⟨⟨fun i => -((⌊x i⌋ : ℤ) : ℝ), by
        apply mem_integerLattice_iff.mpr
        intro i
        exact ⟨-⌊x i⌋, by simp⟩⟩, by
        intro i _
        show (-⌊x i⌋ : ℝ) + x i ∈ Set.Ico (0 : ℝ) 1
        rw [Set.mem_Ico]
        constructor
        · have h := Int.floor_le (x i)
          linarith
        · have h := Int.lt_floor_add_one (x i)
          linarith⟩)
    (fun g h hgh => by
      have hdisj : Disjoint (g +ᵥ unitCube) (h +ᵥ unitCube) := by
        rw [Set.disjoint_left]
        intro x hxg hxh
        obtain ⟨y, hy, hyx⟩ := hxg
        obtain ⟨y', hy', hy'x⟩ := hxh
        have hyx' : (g : Space) + y = x := hyx
        have hy'x' : (h : Space) + y' = x := hy'x
        apply hgh
        apply Subtype.ext
        apply lattice_eq_of_add_mem g.property h.property hy hy'
        rw [hyx', hy'x']
      have hmeas0 : volume ((g +ᵥ unitCube) ∩ (h +ᵥ unitCube)) = 0 := by
        rw [Set.disjoint_iff_inter_eq_empty.mp hdisj]
        exact measure_empty
      exact hmeas0)

/-- Lattice invariance of a periodic density, in the form the bridge gives. -/
theorem invariant_add {F : Space → ℝ} (hF : SpatiallyPeriodic F)
    (a : ↥integerLattice) (x : Space) : F (x + (a : Space)) = F x :=
  invariant_add_integerLattice hF a.property x

/-- The lintegral of a periodic density over a lattice translate of the cube
equals the lintegral over the cube. -/
theorem lintegral_add_vadd_unitCube {F : Space → ℝ} (_hF : Continuous F)
    (hper : SpatiallyPeriodic F) (a : ↥integerLattice) :
    ∫⁻ x in a +ᵥ unitCube, ‖F x‖ₑ = ∫⁻ x in unitCube, ‖F x‖ₑ := by
  have hcube_a : MeasurableSet (a +ᵥ unitCube) := by
    rw [← Set.image_vadd]
    exact ((measurableEmbedding_const_vadd (a : Space)).measurableSet_image).mpr
      measurableSet_unitCube
  rw [← lintegral_indicator hcube_a, ← lintegral_indicator measurableSet_unitCube]
  have hpoint : ∀ x : Space,
      (a +ᵥ unitCube).indicator (fun x => ‖F x‖ₑ) x =
        unitCube.indicator (fun x => ‖F x‖ₑ) (x - (a : Space)) := by
    intro x
    by_cases hx : x ∈ a +ᵥ unitCube
    · rw [Set.indicator_of_mem hx]
      obtain ⟨y, hy, hyx⟩ := hx
      have hyx' : (a : Space) + y = x := hyx
      have hxy : x - (a : Space) = y := by rw [← hyx']; abel
      have hmem : x - (a : Space) ∈ unitCube := by rw [hxy]; exact hy
      rw [Set.indicator_of_mem hmem]
      have hinv : F x = F (x - (a : Space)) := by
        have h := invariant_add hper a (x - (a : Space))
        rwa [sub_add_cancel] at h
      rw [hinv]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem]
      intro hmem
      apply hx
      refine ⟨x - (a : Space), hmem, by
        show (a : Space) + (x - (a : Space)) = x
        abel⟩
  rw [lintegral_congr hpoint]
  have hshift : (fun x : Space =>
        unitCube.indicator (fun x => ‖F x‖ₑ) (x - (a : Space))) =
      (fun x : Space =>
        unitCube.indicator (fun x => ‖F x‖ₑ) (x + (-(a : Space)))) := by
    funext x
    rw [sub_eq_add_neg]
  rw [hshift]
  exact lintegral_add_right_eq_self _ (-(a : Space))

/-- A periodic continuous density that is integrable on the whole space
vanishes a.e. on the unit cube. -/
theorem eventuallyEq_zero_on_unitCube {F : Space → ℝ} (hF : Continuous F)
    (hper : SpatiallyPeriodic F) (hint : Integrable F (volume : Measure Space)) :
    F =ᵐ[(volume : Measure Space).restrict unitCube] 0 := by
  have hfin : ∫⁻ x, ‖F x‖ₑ ∂(volume : Measure Space) < ⊤ :=
    hasFiniteIntegral_iff_enorm.mp hint.hasFiniteIntegral
  rw [isAddFundamentalDomain_unitCube.lintegral_eq_tsum] at hfin
  have hterm : ∀ a : ↥integerLattice,
      ∫⁻ x in a +ᵥ unitCube, ‖F x‖ₑ = ∫⁻ x in unitCube, ‖F x‖ₑ :=
    fun a => lintegral_add_vadd_unitCube hF hper a
  rw [tsum_congr hterm] at hfin
  have hc0 : (∫⁻ x in unitCube, ‖F x‖ₑ) = 0 := by
    by_contra hcne
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hcne] at hfin
    exact not_top_lt hfin
  have hzero : ∫⁻ x, unitCube.indicator (fun x => ‖F x‖ₑ) x = 0 := by
    rw [lintegral_indicator measurableSet_unitCube]
    exact hc0
  rw [lintegral_eq_zero_iff (hF.enorm.measurable.indicator measurableSet_unitCube)] at hzero
  have h2 : ∀ᵐ x ∂(volume : Measure Space), x ∈ unitCube → F x = 0 := by
    filter_upwards [hzero] with x hx hxmem
    have hx0 : ‖F x‖ₑ = 0 := by simpa [Set.indicator_of_mem hxmem] using hx
    exact (enorm_eq_zero).mp hx0
  exact (ae_restrict_iff' measurableSet_unitCube).mpr h2

/-- Consequently a periodic continuous density that does not vanish a.e. on
the cube is not integrable on the whole space, and its whole-space Bochner
integral is the junk value `0`. -/
theorem wholeSpace_integral_eq_zero {F : Space → ℝ} (hF : Continuous F)
    (hper : SpatiallyPeriodic F)
    (hnz : ¬ F =ᵐ[(volume : Measure Space).restrict unitCube] 0) :
    ∫ x, F x = 0 := by
  have hnot : ¬ Integrable F (volume : Measure Space) := fun h =>
    hnz (eventuallyEq_zero_on_unitCube hF hper h)
  simp [MeasureTheory.integral, hnot]

/-- The constant density `1` is continuous and periodic; its cube integral is
`1` but its whole-space integral is `0`: the junk phenomenon, concretely. -/
theorem wholeSpace_integral_const_one :
    (∫ _x : Space, (1 : ℝ)) = 0 ∧
      (∫ _x in unitCube, (1 : ℝ)) = 1 := by
  have hvol : (volume : Measure Space) unitCube = 1 := by
    rw [unitCube, Real.volume_pi_Ico]
    simp
  have hcube : (∫ _x in unitCube, (1 : ℝ)) = 1 := by
    rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def, hvol]
    simp
  refine ⟨?_, hcube⟩
  apply wholeSpace_integral_eq_zero continuous_const
    (fun _ _ => rfl)
  intro h
  have h0 : (∫ _x in unitCube, (1 : ℝ)) = 0 := by
    rw [integral_congr_ae h]
    exact integral_zero _ _
  rw [hcube] at h0
  exact one_ne_zero h0

/-- The torus integral of a descended density: the integral over the
unit-cube fundamental domain of its lift.  This is the correct integral on
`SpatialTorus` given the absence of a Mathlib quotient measure. -/
def torusIntegral (Fbar : SpatialTorus → ℝ) : ℝ :=
  ∫ x in unitCube, Fbar (torusProjection x)

/-- The torus integral of a descended function is the fundamental-domain
integral of its lift. -/
theorem torusIntegral_eq_fundamentalDomain (F : Space → ℝ)
    (Fbar : SpatialTorus → ℝ) (hFbar : ∀ x, Fbar (torusProjection x) = F x) :
    torusIntegral Fbar = ∫ x in unitCube, F x := by
  unfold torusIntegral
  congr 1
  ext x
  exact hFbar x

/-- The torus helicity of a velocity field: the unit-cell integral of the
helicity density `u · ω`. -/
def torusHelicity (w : VelocityField) : ℝ :=
  ∫ x in unitCube,
    Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf w x

/-- The fundamental-domain integral of the torus helicity. -/
theorem torusHelicity_eq_fundamentalDomain (w : VelocityField) :
    torusHelicity w = ∫ x in unitCube,
      Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf w x := rfl

/-- The Fréchet derivative of a `C¹` periodic field is periodic. -/
theorem fderiv_add_basisVector {w : VelocityField} (hw : SpatiallyPeriodic w)
    (hdiff : Differentiable ℝ w) (i : Fin 3) (x : Space) :
    fderiv ℝ w (x + basisVector i) = fderiv ℝ w x := by
  have hcomp : w ∘ (fun y => y + basisVector i) = w := funext fun y => hw y i
  have hchain : fderiv ℝ (w ∘ (fun y => y + basisVector i)) x =
      (fderiv ℝ w (x + basisVector i)).comp
        (fderiv ℝ (fun y => y + basisVector i) x) :=
    fderiv_comp x (hdiff (x + basisVector i))
      ((differentiable_id.add_const (basisVector i)) x)
  have hderiv : fderiv ℝ (w ∘ (fun y => y + basisVector i)) x = fderiv ℝ w x := by
    rw [hcomp]
  have htrans : fderiv ℝ (fun y : Space => y + basisVector i) x =
      ContinuousLinearMap.id ℝ Space :=
    ((hasFDerivAt_id x).add_const (basisVector i)).fderiv
  rw [hderiv] at hchain
  rw [htrans] at hchain
  rw [hchain, ContinuousLinearMap.comp_id]

/-- The vorticity of a `C¹` periodic field is periodic. -/
theorem staticCurl_periodic {w : VelocityField} (hw : SpatiallyPeriodic w)
    (hcont : ContDiff ℝ 1 w) : SpatiallyPeriodic (staticCurl w) := by
  intro x i
  unfold staticCurl
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_add_basisVector hw (hcont.differentiable (by norm_num)) i x]

/-- The helicity density of a `C¹` periodic field is periodic. -/
theorem helicityDensityOf_periodic {w : VelocityField} (hw : SpatiallyPeriodic w)
    (hcont : ContDiff ℝ 1 w) :
    SpatiallyPeriodic
      (Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf w) := by
  intro x i
  unfold Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf
  apply Finset.sum_congr rfl
  intro j _
  rw [congrFun (hw x i) j, congrFun (staticCurl_periodic hw hcont x i) j]

/-- The torus integral of the descended helicity density is the torus
helicity: the identification that unblocks the torus half of
`helicityEvolutionLaw`. -/
theorem torusHelicity_eq_torusIntegral {w : VelocityField}
    (hw : SpatiallyPeriodic w) (hcont : ContDiff ℝ 1 w) :
    ∃ hbar : SpatialTorus → ℝ,
      (∀ x, hbar (torusProjection x) =
        Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf w x) ∧
      torusIntegral hbar = torusHelicity w := by
  obtain ⟨hbar, hhbar⟩ :=
    (spatiallyPeriodic_iff_factors_through_torus _).mp
      (helicityDensityOf_periodic hw hcont)
  exact ⟨hbar, hhbar, by
    rw [torusIntegral_eq_fundamentalDomain _ hbar hhbar]
    rfl⟩

/-- Continuity of a cross-product field: `⨯₃` is bilinear on a product type. -/
theorem continuous_cross {f g : Space → Space}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x ⨯₃ g x) :=
  (IsModuleTopology.continuous_bilinear_of_pi_fintype (Fin 3) crossProduct).comp
    (hf.prodMk hg)

/-- Continuity of the vorticity of a `C¹` field. -/
theorem continuous_staticCurl {w : VelocityField}
    (hcont : ContDiff ℝ 1 w) : Continuous (staticCurl w) := by
  unfold staticCurl
  apply continuous_finsetSum
  intro i _
  apply continuous_cross continuous_const
  exact (hcont.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- Continuity of the helicity density of a `C¹` field. -/
theorem continuous_helicityDensityOf {w : VelocityField}
    (hcont : ContDiff ℝ 1 w) :
    Continuous
      (Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf w) := by
  unfold Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf
  apply continuous_finsetSum
  intro i _
  apply Continuous.mul
  · exact (continuous_apply i).comp hcont.continuous
  · exact (continuous_apply i).comp (continuous_staticCurl hcont)

/-- A periodic helicity density with nonzero torus helicity is not integrable
on the whole space: its whole-space integral is junk `0`, not the torus
helicity. -/
theorem wholeSpace_helicity_integral_eq_zero {w : VelocityField}
    (hw : SpatiallyPeriodic w) (hcont : ContDiff ℝ 1 w)
    (hne : torusHelicity w ≠ 0) :
    ∫ x, Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf w x = 0 := by
  apply wholeSpace_integral_eq_zero
    (continuous_helicityDensityOf hcont)
    (helicityDensityOf_periodic hw hcont)
  intro hzero
  apply hne
  rw [torusHelicity_eq_fundamentalDomain]
  rw [integral_congr_ae hzero]
  exact integral_zero _ _

/-! ## Sharpening the measure gap: exact constant `1` and two-sided enclosure

Before this section the fundamental-domain picture was exact only in the
identification `torusHelicity = torusIntegral` and in the junk diagnosis
`wholeSpace = 0`.  No integrability witness and no size bound was proved, so
consumers had no way to control `|torusHelicity|` (the whole-space surrogate
error is the full `|torusHelicity|`, i.e. 100% relative error).  The section
below pins the multiplicative constant of the theory — the volume of the
fundamental domain, exactly `1` — and proves the two-sided enclosure
`-|U| ≤ torusHelicity ≤ |U|` with `U = ∫_cube ‖density‖`, hence
`|torusHelicity| ≤ M` whenever the density is bounded by `M` on the cube:
sharp, since constant densities attain equality. -/

/-- The closed unit cube `[0, 1]³`: the compact hull of the fundamental
domain, used to bound and integrate continuous densities. -/
def closedUnitCube : Set Space := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)

theorem unitCube_subset_closedUnitCube : unitCube ⊆ closedUnitCube :=
  Set.pi_mono (fun _ _ => Set.Ico_subset_Icc_self)

theorem isCompact_closedUnitCube : IsCompact closedUnitCube :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

/-- **Pinned constant.**  The volume of the fundamental domain is exactly
`1` (each side has length `1`, in three dimensions). -/
theorem volume_unitCube : (volume : Measure Space) unitCube = 1 := by
  rw [unitCube, Real.volume_pi_Ico]
  simp

theorem measureReal_unitCube : (volume : Measure Space).real unitCube = 1 := by
  rw [MeasureTheory.Measure.real_def, volume_unitCube]
  simp

theorem volume_unitCube_lt_top : (volume : Measure Space) unitCube < ⊤ := by
  rw [volume_unitCube]
  exact ENNReal.one_lt_top

/-- A continuous scalar density is integrable on the unit cube: it is
integrable on the compact closed hull and the cube is a subset. -/
theorem integrableOn_unitCube_of_continuous {F : Space → ℝ} (hF : Continuous F) :
    IntegrableOn F unitCube (volume : Measure Space) :=
  (hF.continuousOn.integrableOn_compact isCompact_closedUnitCube).mono_set
    unitCube_subset_closedUnitCube

/-- The helicity density of a `C¹` field is integrable on the torus,
genuinely (not by junk). -/
theorem integrableOn_helicityDensityOf {w : VelocityField} (hcont : ContDiff ℝ 1 w) :
    IntegrableOn (Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf w)
      unitCube (volume : Measure Space) :=
  integrableOn_unitCube_of_continuous (continuous_helicityDensityOf hcont)

/-- The torus integral of a constant is the constant itself:
`torusIntegral (fun _ => c) = c * 1 = c`, error exactly `0`. -/
theorem torusIntegral_const (c : ℝ) : torusIntegral (fun _ => c) = c := by
  unfold torusIntegral
  rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def, volume_unitCube]
  simp

/-- **Two-sided enclosure (sharp form).**  The torus helicity is bounded by
the `L¹` mass of its density on the cube. -/
theorem torusHelicity_abs_le {w : VelocityField} :
    |torusHelicity w| ≤
      ∫ x in unitCube,
        ‖Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf w x‖ := by
  unfold torusHelicity
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

/-- Two-sided form `L ≤ H ≤ U` with `L = -U`. -/
theorem torusHelicity_enclosure {w : VelocityField} :
    -(∫ x in unitCube,
        ‖Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf w x‖)
      ≤ torusHelicity w ∧
    torusHelicity w ≤
      ∫ x in unitCube,
        ‖Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf w x‖ := by
  exact abs_le.mp torusHelicity_abs_le

/-- **Pinned-constant bound.**  If the helicity density is bounded by `M`
on the cube, then `|torusHelicity w| ≤ M * 1 = M`, the constant being
exactly the fundamental-domain volume `1` (sharp: attained by constant
densities). -/
theorem torusHelicity_abs_le_of_bound {w : VelocityField} {M : ℝ}
    (hb : ∀ x ∈ unitCube,
      ‖Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf w x‖ ≤ M) :
    |torusHelicity w| ≤ M := by
  have h := norm_setIntegral_le_of_norm_le_const_ae' (μ := (volume : Measure Space))
    volume_unitCube_lt_top (f := fun x =>
      Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf w x)
    (ae_of_all _ fun x hx => hb x hx)
  unfold torusHelicity
  rw [← Real.norm_eq_abs] at *
  calc |torusHelicity w| = ‖∫ x in unitCube,
        Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf w x‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ M * (volume : Measure Space).real unitCube := h
    _ = M := by rw [measureReal_unitCube, mul_one]

/-- The same pinned-constant bound for a general descended density. -/
theorem torusIntegral_abs_le_of_bound {Fbar : SpatialTorus → ℝ} {M : ℝ}
    (hb : ∀ x ∈ unitCube, |Fbar (torusProjection x)| ≤ M) :
    |torusIntegral Fbar| ≤ M := by
  have h := norm_setIntegral_le_of_norm_le_const_ae' (μ := (volume : Measure Space))
    volume_unitCube_lt_top (f := fun x => Fbar (torusProjection x))
    (ae_of_all _ fun x hx => by
      rw [Real.norm_eq_abs]
      exact hb x hx)
  unfold torusIntegral
  rw [← Real.norm_eq_abs] at *
  calc |torusIntegral Fbar| = ‖∫ x in unitCube, Fbar (torusProjection x)‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ M * (volume : Measure Space).real unitCube := h
    _ = M := by rw [measureReal_unitCube, mul_one]

/-- Every `C¹` helicity has a finite `M` (the compact bound on the closed
hull) with `|torusHelicity w| ≤ M`: the torus theory is `O(1)`-controlled. -/
theorem exists_torusHelicity_abs_le {w : VelocityField} (hcont : ContDiff ℝ 1 w) :
    ∃ M : ℝ, 0 ≤ M ∧ |torusHelicity w| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_closedUnitCube.exists_bound_of_continuousOn
    (continuous_helicityDensityOf hcont).continuousOn
  refine ⟨|M|, abs_nonneg M, ?_⟩
  apply torusHelicity_abs_le_of_bound
  intro x hx
  exact (hM x (unitCube_subset_closedUnitCube hx)).trans (le_abs_self M)

/-- **Error quantification.**  Replacing the torus helicity by the
whole-space integral errs by the full `|torusHelicity w|`
(`|H - 0| = |H|`); the torus integral errs by exactly `0`. -/
theorem wholeSpace_helicity_error_eq_abs {w : VelocityField}
    (hw : SpatiallyPeriodic w) (hcont : ContDiff ℝ 1 w)
    (hne : torusHelicity w ≠ 0) :
    |torusHelicity w -
      ∫ x, Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf w x| =
      |torusHelicity w| := by
  rw [wholeSpace_helicity_integral_eq_zero hw hcont hne, sub_zero]

#print axioms Navier.Analysis.TorusHelicityTransport.isAddFundamentalDomain_unitCube
#print axioms Navier.Analysis.TorusHelicityTransport.lintegral_add_vadd_unitCube
#print axioms Navier.Analysis.TorusHelicityTransport.eventuallyEq_zero_on_unitCube
#print axioms Navier.Analysis.TorusHelicityTransport.wholeSpace_integral_eq_zero
#print axioms Navier.Analysis.TorusHelicityTransport.wholeSpace_integral_const_one
#print axioms Navier.Analysis.TorusHelicityTransport.torusIntegral_eq_fundamentalDomain
#print axioms Navier.Analysis.TorusHelicityTransport.fderiv_add_basisVector
#print axioms Navier.Analysis.TorusHelicityTransport.staticCurl_periodic
#print axioms Navier.Analysis.TorusHelicityTransport.helicityDensityOf_periodic
#print axioms Navier.Analysis.TorusHelicityTransport.torusHelicity_eq_torusIntegral
#print axioms Navier.Analysis.TorusHelicityTransport.continuous_helicityDensityOf
#print axioms Navier.Analysis.TorusHelicityTransport.wholeSpace_helicity_integral_eq_zero
#print axioms Navier.Analysis.TorusHelicityTransport.volume_unitCube
#print axioms Navier.Analysis.TorusHelicityTransport.measureReal_unitCube
#print axioms Navier.Analysis.TorusHelicityTransport.integrableOn_unitCube_of_continuous
#print axioms Navier.Analysis.TorusHelicityTransport.integrableOn_helicityDensityOf
#print axioms Navier.Analysis.TorusHelicityTransport.torusIntegral_const
#print axioms Navier.Analysis.TorusHelicityTransport.torusHelicity_abs_le
#print axioms Navier.Analysis.TorusHelicityTransport.torusHelicity_enclosure
#print axioms Navier.Analysis.TorusHelicityTransport.torusHelicity_abs_le_of_bound
#print axioms Navier.Analysis.TorusHelicityTransport.torusIntegral_abs_le_of_bound
#print axioms Navier.Analysis.TorusHelicityTransport.exists_torusHelicity_abs_le
#print axioms Navier.Analysis.TorusHelicityTransport.wholeSpace_helicity_error_eq_abs

end Navier.Analysis.TorusHelicityTransport
