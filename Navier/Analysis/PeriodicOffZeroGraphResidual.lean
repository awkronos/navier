import Navier.Analysis.PhysicalPeriodicTotalEnergyControl
import Navier.Analysis.CriticalMildZeroMode
import Navier.Analysis.PeriodicGlobalCriticalControl
import Navier.Analysis.CriticalMildPathFixedPoint
import Navier.Analysis.PhysicalPeriodicHighTailFlux

/-!
# The sole remaining analytic obligation for arbitrary-data periodic B

Status of `ProblemStatements.PeriodicGlobalRegularity` on the lattice route,
after this lane (NAVIER-ALT-B-1207):

* small data: CLOSED (`CriticalMildSmallDataGlobal.smallDataGlobalMild`,
  unconditional, `‖a‖ ≤ ν / 16`);
* zero mode: CLOSED (`CriticalMildZeroMode` — exact conservation, the mixed
  quantity splits as conserved mean + off-zero remainder);
* energy half of the off-zero terminal bound: CLOSED below for physical
  charts (`offZeroSpectralEnergy_chart_terminal_le`, via
  `PhysicalPeriodicTotalEnergyControl.mild_offZeroEnergy_le_initial`);
* half-generator (graph) half: the single OPEN obligation below
  (`PeriodicPhysicalGraphObligation`) — a horizon- and radius-independent
  bound on the terminal half-generator moment of physical mild charts.
  Nothing in this file claims is is discharged.

The all-chart (raw complex carrier) forms of the terminal bounds are
deliberately NOT used: the energy decay `mild_offZeroEnergy_le_initial`
requires physical (anti-Hermitian) data — in the raw carrier the real mean
mode grows exponentially under transport (see
`PhysicalPeriodicGlobalControl` header), so the sharp hypothesis is the
physical-chart restriction.  Wiring the physical terminal bound into a
bounded-chain consumer is the next obligation (§RESULT.json).
-/

set_option autoImplicit false

noncomputable section

namespace Navier.Analysis.PeriodicOffZeroGraphResidual

open Set Navier
open Navier.Analysis.ComplexLerayProjection
open Navier.Analysis.ComplexLerayNorm
open Navier.Analysis.CriticalMildSeries
open Navier.Analysis.CriticalMildWeightedBanach
open Navier.Analysis.CriticalMildDuhamelBochner
open Navier.Analysis.CriticalMildWeightedSpace
open Navier.Analysis.CriticalMildSelfMap
open Navier.Analysis.CriticalMildPathFixedPoint
open Navier.Analysis.CriticalMildHeatFlowLinear
open Navier.Analysis.LeiLinCoerciveTerminal
open Navier.Analysis.CriticalMildZeroMode
open Navier.Analysis.PeriodicGlobalCriticalControl
open Navier.Analysis.PhysicalPeriodicGlobalControl
open Navier.Analysis.PhysicalPeriodicHighTailFlux
open Navier.Analysis.PhysicalPeriodicTotalEnergyControl

/-- The sole remaining analytic obligation for arbitrary-data periodic B:
a horizon- and radius-independent bound `H` on the terminal half-generator
moment of every physical (anti-Hermitian) mild chart from datum `a`.
The energy half of the same terminal estimate is proved below; the
zero-mode half was proved in `CriticalMildZeroMode`. -/
def PeriodicPhysicalGraphObligation (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (H : ℝ) : Prop :=
  ∀ {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R),
    (∀ τ : Set.Icc (0 : ℝ) T, PhysicalAntiHermitian (u.1 τ)) →
    (∀ τ : Set.Icc (0 : ℝ) T,
      u.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1) →
    Summable (fun k : LatticeMode =>
      latticeModeSize k * ‖(u.1 ⟨T, ⟨hT, le_rfl⟩⟩) k‖) ∧
    heatHalfGeneratorMoment (u.1 ⟨T, ⟨hT, le_rfl⟩⟩) ≤ H

/-- Physical-chart form of the off-zero terminal bound: the conclusion is
asked only of charts whose trajectory is anti-Hermitian — the sharp
hypothesis, since the energy certificate requires it. -/
def PhysicalCriticalMildOffZeroTerminalBound (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (K : ℝ) : Prop :=
  ∀ {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R),
    (∀ τ : Set.Icc (0 : ℝ) T, PhysicalAntiHermitian (u.1 τ)) →
    (∀ τ : Set.Icc (0 : ℝ) T,
      u.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1) →
    offZeroMixedCriticalQty ν (u.1 ⟨T, ⟨hT, le_rfl⟩⟩) ≤ K

/-- Physical-chart form of the terminal critical-norm bound consumed by the
bounded-chain continuation consumer (which takes the all-chart form; the
physical bounded-chain consumer is the next obligation). -/
def CriticalMildPhysicalTerminalNormBound (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) : Prop :=
  ∀ {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R),
    (∀ τ : Set.Icc (0 : ℝ) T, PhysicalAntiHermitian (u.1 τ)) →
    (∀ τ : Set.Icc (0 : ℝ) T,
      u.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1) →
    ‖u.1 ⟨T, ⟨hT, le_rfl⟩⟩‖ ≤ M

/-- The chart extension preserves physicality at every (also exterior) time:
the extension is the trajectory clamped into the chart interval
(`Set.projIcc`), and clamped values are chart values. -/
theorem physicalAntiHermitian_criticalMildPathExtension
    {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R)
    (hphys : ∀ τ : Set.Icc (0 : ℝ) T, PhysicalAntiHermitian (u.1 τ))
    (s : ℝ) :
    PhysicalAntiHermitian (criticalMildPathExtension T hT u.1 s) := by
  have hclamp : criticalMildPathExtension T hT u.1 s =
      u.1 (Set.projIcc (0 : ℝ) T hT s) := rfl
  rw [hclamp]
  exact hphys _

/-- Energy half of the terminal estimate for physical charts: the off-zero
spectral energy at the terminal slice is dominated by the datum's total
spectral energy — independent of horizon and chart radius. -/
theorem offZeroSpectralEnergy_chart_terminal_le
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (ha : LatticeDivergenceFree a)
    {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R)
    (hphys : ∀ τ : Set.Icc (0 : ℝ) T, PhysicalAntiHermitian (u.1 τ))
    (hmild : ∀ τ : Set.Icc (0 : ℝ) T,
      u.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1) :
    offZeroSpectralEnergy (u.1 ⟨T, ⟨hT, le_rfl⟩⟩) ≤
      rawHighSpectralEnergy 0 a := by
  have hR : 0 ≤ R :=
    (norm_nonneg (u.1 ⟨T, ⟨hT, le_rfl⟩⟩)).trans
      (criticalMildPathBall_norm_le u ⟨T, ⟨hT, le_rfl⟩⟩)
  have hendpoint : criticalMildPathExtension T hT u.1 T =
      u.1 ⟨T, ⟨hT, le_rfl⟩⟩ :=
    criticalMildPathExtension_apply T hT u.1 ⟨hT, le_rfl⟩
  have hhmild : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T),
      criticalMildPathExtension T hT u.1 s =
        criticalMildImage ν hν a
          (criticalMildPathExtension T hT u.1)
          (criticalMildPathBallExtension_divergenceFree hT u) s hs.1 := by
    intro s hs
    rw [criticalMildPathExtension_apply T hT u.1 hs]
    exact hmild ⟨s, hs⟩
  have h := mild_offZeroEnergy_le_initial ν hν a ha
    (criticalMildPathExtension T hT u.1)
    (continuous_criticalMildPathExtension T hT u.1)
    (criticalMildPathBallExtension_divergenceFree hT u)
    (physicalAntiHermitian_criticalMildPathExtension hT u hphys)
    hR ⟨hT, le_rfl⟩
    (fun s _ => criticalMildPathBallExtension_norm_le hT u s)
    hhmild
  rwa [hendpoint] at h

/-- The off-zero amplitude energy of any field is summable: it is pointwise
dominated by the completed carrier's raw spectral energy density. -/
theorem summable_offZero_amplitudeSq (u : WeightedLatticeBanach) :
    Summable (fun k : LatticeMode => amplitudeOffZero u k ^ 2) := by
  refine (summable_rawSpectralEnergyDensity u).of_nonneg_of_le
    (fun k => sq_nonneg _) (fun k => ?_)
  by_cases hk : k = 0
  · simp [amplitudeOffZero, hk, rawSpectralEnergyDensity]
    exact sq_nonneg _
  · simp [amplitudeOffZero, hk, rawSpectralEnergyDensity]

/-- The off-zero mixed quantity at the terminal slice of a physical chart
is bounded by `(1 + ν) * H`: the low-mode weight sum collapses to zero at
the singleton band `{0}` (mode size `0` has weight `0`), so only the
graph term survives.  The energy input `E` cancels exactly — this is why
the graph obligation is the sole remaining estimate. -/
theorem offZeroMixed_chart_terminal_le
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (ha : LatticeDivergenceFree a)
    {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R)
    (hphys : ∀ τ : Set.Icc (0 : ℝ) T, PhysicalAntiHermitian (u.1 τ))
    (hmild : ∀ τ : Set.Icc (0 : ℝ) T,
      u.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1)
    {H : ℝ}
    (hsumHalf : Summable (fun k : LatticeMode =>
      latticeModeSize k * ‖(u.1 ⟨T, ⟨hT, le_rfl⟩⟩) k‖))
    (hHalfBound : heatHalfGeneratorMoment (u.1 ⟨T, ⟨hT, le_rfl⟩⟩) ≤ H) :
    offZeroMixedCriticalQty ν (u.1 ⟨T, ⟨hT, le_rfl⟩⟩) ≤ (1 + ν) * H := by
  have hnn : 0 ≤ rawHighSpectralEnergy 0 a := by
    unfold rawHighSpectralEnergy
    refine tsum_nonneg fun k => ?_
    split_ifs
    · exact sq_nonneg _
    · exact le_refl 0
  have henergy : offZeroSpectralEnergy (u.1 ⟨T, ⟨hT, le_rfl⟩⟩) ≤
      Real.sqrt (rawHighSpectralEnergy 0 a) ^ 2 := by
    rw [Real.sq_sqrt hnn]
    exact offZeroSpectralEnergy_chart_terminal_le ν hν a ha hT u hphys hmild
  have hsplit := offZeroMixedCriticalQty_le_energy_halfGenerator_split
    ν (Real.sqrt (rawHighSpectralEnergy 0 a)) H 1 hν.le
    (Real.sqrt_nonneg _) one_pos ({0} : Finset LatticeMode)
    (fun k hk => one_le_latticeModeSize_of_ne_zero
      (Finset.mem_singleton.not.mp hk))
    (u.1 ⟨T, ⟨hT, le_rfl⟩⟩)
    (summable_offZero_amplitudeSq _)
    henergy hsumHalf hHalfBound
  have hK : Real.sqrt
      (∑ k ∈ ({0} : Finset LatticeMode),
        ((latticeModeSize k)⁻¹ + ν * latticeModeSize k) ^ 2) *
        Real.sqrt (rawHighSpectralEnergy 0 a) +
      ((1 : ℝ)⁻¹ ^ 3 + ν * (1 : ℝ)⁻¹) * H = (1 + ν) * H := by
    simp [latticeModeSize_zero]
  rwa [hK] at hsplit

/-- The graph obligation closes the physical off-zero terminal bound with
the explicit constant `(1 + ν) * H`, independent of horizon and chart
radius. -/
theorem criticalMildPhysicalOffZeroTerminalBound_of_graphObligation
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (ha : LatticeDivergenceFree a)
    (H : ℝ) (_hH : 0 ≤ H)
    (hg : PeriodicPhysicalGraphObligation ν hν a H) :
    PhysicalCriticalMildOffZeroTerminalBound ν hν a ((1 + ν) * H) := by
  intro T R hT u hphys hmild
  obtain ⟨hsumHalf, hHalfBound⟩ := hg hT u hphys hmild
  exact offZeroMixed_chart_terminal_le ν hν a ha hT u hphys hmild
    hsumHalf hHalfBound

/-- ... and hence the physical terminal critical-norm bound, consuming the
exact zero-mode conservation of `CriticalMildZeroMode`. -/
theorem criticalMildPhysicalTerminalNormBound_of_graphObligation
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (ha : LatticeDivergenceFree a)
    (H : ℝ) (hH : 0 ≤ H)
    (hg : PeriodicPhysicalGraphObligation ν hν a H) :
    CriticalMildPhysicalTerminalNormBound ν hν a
      (coerciveConstant ν * (weightedAmplitude a 0 + (1 + ν) * H)) := by
  have hoff : PhysicalCriticalMildOffZeroTerminalBound ν hν a
      ((1 + ν) * H) :=
    criticalMildPhysicalOffZeroTerminalBound_of_graphObligation
      ν hν a ha H hH hg
  intro T R hT u hphys hmild
  have hmix : mixedCriticalQty ν (u.1 ⟨T, ⟨hT, le_rfl⟩⟩) ≤
      weightedAmplitude a 0 + (1 + ν) * H := by
    rw [mixedCriticalQty_eq_zero_amplitude_add_offZero,
      criticalMildChart_terminal_zero_amplitude_eq_initial ν hν a hT u hmild]
    exact add_le_add (le_refl _) (hoff hT u hphys hmild)
  exact (norm_weightedLattice_le_of_mixed hν _).trans
    (mul_le_mul_of_nonneg_left hmix (coerciveConstant_pos hν).le)

#print axioms Navier.Analysis.PeriodicOffZeroGraphResidual.physicalAntiHermitian_criticalMildPathExtension
#print axioms Navier.Analysis.PeriodicOffZeroGraphResidual.offZeroSpectralEnergy_chart_terminal_le
#print axioms Navier.Analysis.PeriodicOffZeroGraphResidual.summable_offZero_amplitudeSq
#print axioms Navier.Analysis.PeriodicOffZeroGraphResidual.offZeroMixed_chart_terminal_le
#print axioms Navier.Analysis.PeriodicOffZeroGraphResidual.criticalMildPhysicalOffZeroTerminalBound_of_graphObligation
#print axioms Navier.Analysis.PeriodicOffZeroGraphResidual.criticalMildPhysicalTerminalNormBound_of_graphObligation

end Navier.Analysis.PeriodicOffZeroGraphResidual
