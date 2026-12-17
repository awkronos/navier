module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Navier.Analysis.TwistedStarStrain

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Coordinates for the two sectors after using the star to represent the
graded pair on two copies of the degree-one bundle. Common rescaling
by √2 gives the isometric sum/difference convention. -/
noncomputable def plus (a b : V) : V := (1/2 : ℝ) • (a+b)
noncomputable def minus (a b : V) : V := (1/2 : ℝ) • (a-b)

noncomputable def skew (A AT : V →ₗ[ℝ] V) (x : V) : V :=
  (1/2 : ℝ) • (A x - AT x)

noncomputable def strain (A AT : V →ₗ[ℝ] V) (x : V) : V :=
  (1/2 : ℝ) • (A x + AT x)

/-- Diagonal velocity-gradient actions A and −Aᵀ in degree-one
coordinates become a skew self-block and strain off-block. This is
linear algebra; the geometric Lie-derivative identification is separate. -/
theorem strain_off_blocks (A AT : V →ₗ[ℝ] V) (a b : V) :
    plus (A a) (-AT b) =
      skew A AT (plus a b) + strain A AT (minus a b) ∧
    minus (A a) (-AT b) =
      strain A AT (plus a b) + skew A AT (minus a b) := by
  constructor
  · simp only [plus, minus, skew, strain, map_smul, map_add, map_sub]
    module
  · simp only [plus, minus, skew, strain, map_smul, map_add, map_sub]
    module

/-- A common diffusion operator has zero off-diagonal sector block. -/
theorem common_diffusion (D : V →ₗ[ℝ] V) (a b : V) :
    plus (D a) (D b) = D (plus a b) ∧
    minus (D a) (D b) = D (minus a b) := by
  simp [plus, minus]

open scoped InnerProductSpace

theorem skew_no_energy (A AT : V →ₗ[ℝ] V)
    (h : ∀ x y, ⟪A x,y⟫_ℝ = ⟪x,AT y⟫_ℝ) (x : V) :
    ⟪x,skew A AT x⟫_ℝ = 0 := by
  have hw : ⟪x,A x⟫_ℝ = ⟪x,AT x⟫_ℝ := (real_inner_comm _ _).trans (h x x)
  simp [skew, inner_sub_right,real_inner_smul_right,hw]

theorem shear_leaks (a : ℝ) :
    ((0 : ℝ), a/2) = ((0 : ℝ),0) ↔ a=0 := by
  simp

theorem guard_band_exact (K m : ℕ) (hk : 1 ≤ K) (hm : m ≤ K-1) : m+1 ≤ K := by omega
theorem edge_mode_leaks (K : ℕ) : ¬ K+1 ≤ K := by omega

#print axioms strain_off_blocks
#print axioms common_diffusion
#print axioms skew_no_energy
#print axioms shear_leaks
#print axioms guard_band_exact
#print axioms edge_mode_leaks

end Navier.Analysis.TwistedStarStrain
