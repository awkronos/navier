import Navier.Analysis.ComplexFrequencyHeatLeray
import Mathlib.Tactic

/-!
# Exact negative controls for marked heat transport

The first fixture uses the actual complex heat–Leray symbol and one projected
quadratic coefficient. The disk fixture checks the polynomial boundary data,
not the analytic construction of a Leray projector or a Stokes domain.
-/

set_option autoImplicit false

noncomputable section

namespace Navier.Analysis.MarkedTransportObstructions

open Navier Matrix
open Navier.Analysis.OfficialABEncoding
open Navier.Analysis.ComplexLerayProjection
open Navier.Analysis.ComplexLerayNorm
open Navier.Analysis.ComplexFrequencyHeatLeray

/-- Scalar phase commutes with the native complex-linear heat–Leray operator. -/
theorem heatLeray_smul (ν t : ℝ) (q : Space) (z : ComplexSpace) (a : ℂ) :
    complexFrequencyHeatLeray ν t q (a • z) =
      a • complexFrequencyHeatLeray ν t q z := by
  exact map_smul (complexFrequencyHeatLeray ν t q) a z

/-- One isolated pair of Fourier modes; the overall derivative factor i is
common to both sides and is not included here. -/
def projectedPair (p q : Space) (a b : ComplexSpace) : ComplexSpace :=
  complexLeray (p + q)
    ((∑ j, a j * (q j : ℂ)) • b + (∑ j, b j * (p j : ℂ)) • a)

theorem projectedPair_fixture :
    projectedPair ![1,0,0] ![1,1,0] ![0,1,0] ![-1,1,0] =
      (![(-1/5 : ℂ), 2/5, 0] : ComplexSpace) := by
  funext i
  unfold projectedPair
  rw [complexLeray_formula]
  fin_cases i <;>
    norm_num [Fin.sum_univ_three, dotProduct,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Phase signs +1, -1, +1 on the two inputs and their sum reverse a nonzero
coefficient, despite commuting with heat at each frequency. -/
theorem projectedPair_heatPhase_not_equivariant :
    projectedPair ![1,0,0] ![1,1,0] ![0,1,0] ![1,-1,0] ≠
      projectedPair ![1,0,0] ![1,1,0] ![0,1,0] ![-1,1,0] := by
  intro h
  rw [projectedPair_fixture] at h
  have h0 := congrFun h 0
  unfold projectedPair at h0
  rw [complexLeray_formula] at h0
  norm_num [Fin.sum_univ_three, dotProduct,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0

/-- The formal three-triad splice. The existence of an active helper for a
specific lattice is a separate geometric lemma, not assumed from heat. -/
theorem phase_recover_pair {G H : Type*} [AddSemigroup G] [Group H]
    (σ : G → H) (p q m : G)
    (hq : σ (q + m) = σ q * σ m)
    (hp : σ (p + (q + m)) = σ p * σ (q + m))
    (hs : σ ((p + q) + m) = σ (p + q) * σ m) :
    σ (p + q) = σ p * σ q := by
  apply mul_right_cancel (b := σ m)
  calc
    σ (p + q) * σ m = σ ((p + q) + m) := hs.symm
    _ = σ (p + (q + m)) := congrArg σ (add_assoc p q m)
    _ = (σ p * σ q) * σ m := by rw [hp, hq, mul_assoc]

/-- Boundary velocity of the polynomial disk fixture. -/
def diskVelocity (x y : ℝ) : ℝ × ℝ :=
  (4*x*y*(1-x^2-y^2), (1-x^2-y^2)^2-4*x^2*(1-x^2-y^2))

/-- Polynomial Laplacian obtained by differentiating the disk fixture. -/
def diskDelta (x y : ℝ) : ℝ × ℝ :=
  (-48*x*y, 72*x^2+24*y^2-16)

theorem diskVelocity_wall (x y : ℝ) (h : x^2+y^2 = 1) :
    diskVelocity x y = (0,0) := by
  have H : 1-x^2-y^2 = 0 := by linarith only [h]
  simp only [diskVelocity, H, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]

theorem diskDelta_wallNormal (x y : ℝ) (h : x^2+y^2 = 1) :
    x * (diskDelta x y).1 + y * (diskDelta x y).2 = 8*y := by
  unfold diskDelta
  dsimp only
  linear_combination 24*y*h

theorem diskDelta_pressureCorrection_tangent (x y : ℝ) (h : x^2+y^2 = 1) :
    x * (diskDelta x y).1 + y * ((diskDelta x y).2 - 8) = 0 := by
  have H := diskDelta_wallNormal x y h
  linarith only [H]

#print axioms heatLeray_smul
#print axioms projectedPair_fixture
#print axioms projectedPair_heatPhase_not_equivariant
#print axioms phase_recover_pair
#print axioms diskVelocity_wall
#print axioms diskDelta_wallNormal
#print axioms diskDelta_pressureCorrection_tangent

end Navier.Analysis.MarkedTransportObstructions
