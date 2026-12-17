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

/-! #### A sparse exact 2D Galerkin mask with a nontranslation sign -/

abbrev PlaneMode := ℤ × ℤ

def symmetrizeModes (ks : List PlaneMode) : List PlaneMode :=
  ks ++ ks.map Neg.neg

/-- Fourteen representative wavevectors, with their negatives. -/
def torsionMask : List PlaneMode :=
  symmetrizeModes [(0,1),(0,2),(0,3),(0,4),(1,0),(1,2),(1,4),(2,-4),
    (2,0),(2,1),(2,2),(4,-4),(4,-1),(4,2)]

def bridgeMask : List PlaneMode := torsionMask ++ symmetrizeModes [(1,3)]

def sqLength (p : PlaneMode) : ℤ := p.1^2 + p.2^2

/-- In 2D the symmetric coefficient is nonzero exactly on these retained pairs. -/
def activePair (ks : List PlaneMode) (p q : PlaneMode) : Bool :=
  ks.contains (p+q) && decide (p.1*q.2-p.2*q.1 ≠ 0) &&
    decide (sqLength p ≠ sqLength q)

/-- true means a phase of -1. Unlisted modes have phase +1. -/
def torsionSign (p : PlaneMode) : Bool :=
  (symmetrizeModes [(0,3),(4,-1)]).contains p

def passesMarkedPairs (ks : List PlaneMode) (phase : PlaneMode → Bool) : Bool :=
  ks.all fun p => ks.all fun q =>
    !activePair ks p q || (phase (p+q) == Bool.xor (phase p) (phase q))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem torsionSign_preserves_retained_pairs :
    passesMarkedPairs torsionMask torsionSign = true := by decide

theorem bridge_inputs_are_active :
    activePair bridgeMask (1,0) (0,3) = true ∧
      activePair bridgeMask (0,1) (1,2) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem bridge_rejects_both_sign_extensions :
    passesMarkedPairs bridgeMask (fun p =>
      if (symmetrizeModes [(1,3)]).contains p then false else torsionSign p) = false ∧
    passesMarkedPairs bridgeMask (fun p =>
      if (symmetrizeModes [(1,3)]).contains p then true else torsionSign p) = false := by
  decide

/-- The two active routes to the new frequency demand opposite output signs. -/
theorem no_binary_extension_at_bridge (phase : PlaneMode → Bool)
    (h : ∀ k ∈ torsionMask, phase k = torsionSign k)
    (hEC : phase (1,3) = Bool.xor (phase (1,0)) (phase (0,3)))
    (hAF : phase (1,3) = Bool.xor (phase (0,1)) (phase (1,2))) : False := by
  rw [h (1,0) (by decide), h (0,3) (by decide)] at hEC
  rw [h (0,1) (by decide), h (1,2) (by decide)] at hAF
  have h₁ : phase (1,3) = true := hEC
  have h₀ : phase (1,3) = false := hAF
  exact Bool.noConfusion (h₁.symm.trans h₀)

/-- The witness is not a character of the full frequency lattice. -/
theorem torsionSign_not_lattice_character
    (phase : PlaneMode → Bool)
    (h : ∀ k ∈ torsionMask, phase k = torsionSign k)
    (hm : ∀ p q, phase (p+q) = Bool.xor (phase p) (phase q)) : False := by
  have hA : phase (0,1) = false := h (0,1) (by decide)
  have hB : phase (0,2) = false := by
    have hx := hm (0,1) (0,1)
    rw [hA] at hx
    exact hx
  have hC : phase (0,3) = false := by
    have hx := hm (0,1) (0,2)
    rw [hA, hB] at hx
    exact hx
  have hC' : phase (0,3) = true := h (0,3) (by decide)
  exact Bool.noConfusion (hC.symm.trans hC')

/-- Eliminate the active-triad relations over an arbitrary additive abelian
phase group without saturating away the 2-torsion. Letters denote phases. -/
theorem finite_phase_binary_obstruction {G : Type*} [AddCommGroup G]
    (a b c d e f g i j k l m n o : G)
    (hAJ : a+j=k) (hAK : a+k=l) (hBE : b+e=f) (hBF : b+f=g)
    (hBJ : b+j=l) (hCM : c+m=n) (hCN : c+n=o) (hDE : d+e=g)
    (hDI : d+i=j) (hIM : i+j=m) (hJL : j+l=o) :
    b = a+a ∧ (c-(a+a+a)) + (c-(a+a+a)) = 0 := by
  have hb : b = a+a := by
    apply add_right_cancel (b := j)
    calc
      b+j = l := hBJ
      _ = a+k := hAK.symm
      _ = a+a+j := by rw [←hAJ]; abel
  have hd : d = b+b := by
    apply add_right_cancel (b := e)
    calc
      d+e = g := hDE
      _ = b+f := hBF.symm
      _ = b+b+e := by rw [←hBE]; abel
  have hi : i = j-d := by
    apply add_left_cancel (a := d)
    rw [hDI]
    abel
  have hh : c+(c+((j-d)+j)) = j+(b+j) := by
    rw [←hi, hIM, hCM, hCN, hBJ, hJL]
  refine ⟨hb, ?_⟩
  calc
    (c-(a+a+a))+(c-(a+a+a)) = (c+(c+((j-d)+j)))-(j+(b+j)) := by
      rw [hd, hb]
      abel
    _ = 0 := sub_eq_zero.mpr hh

/-- The two bridge interactions eliminate the remaining binary parameter. -/
theorem finite_phase_bridge_kills_obstruction {G : Type*} [AddCommGroup G]
    (a b c e f p : G) (hb : b=a+a) (hBE : b+e=f)
    (hEC : e+c=p) (hAF : a+f=p) : c=a+a+a := by
  apply add_left_cancel (a := e)
  calc
    e+c = p := hEC
    _ = a+f := hAF.symm
    _ = e+(a+a+a) := by rw [←hBE, hb]; abel

#print axioms finite_phase_binary_obstruction
#print axioms finite_phase_bridge_kills_obstruction

#print axioms torsionSign_preserves_retained_pairs
#print axioms bridge_inputs_are_active
#print axioms bridge_rejects_both_sign_extensions
#print axioms no_binary_extension_at_bridge
#print axioms torsionSign_not_lattice_character

#print axioms heatLeray_smul
#print axioms projectedPair_fixture
#print axioms projectedPair_heatPhase_not_equivariant
#print axioms phase_recover_pair
#print axioms diskVelocity_wall
#print axioms diskDelta_wallNormal
#print axioms diskDelta_pressureCorrection_tangent

end Navier.Analysis.MarkedTransportObstructions
