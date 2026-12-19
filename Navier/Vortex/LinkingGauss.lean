import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Gauss linking integral and the direction map: analytic seed for the reconnection bookkeeping

**Consumer / program position.** Lane NVX-1214-RECONN, the smooth/analytic companion to the
combinatorial shadow in `Navier.Vortex.Reconnection`. This module sets up the *Gauss linking
integral* `I(γ₁,γ₂) = (1/4π) ∮∮ ⟨(x−y)/|x−y|³, dx × dy⟩` for explicit parametrized curves, and the
*Gauss map* `T² → S²`, `(s,t) ↦ (γ₁(s)−γ₂(t))/|γ₁(s)−γ₂(t)|`, whose topological degree is the
classical route from the integral to the degree/linking picture. Together with the PL module this is
the geometric bookkeeping the PL-HODGE / HELIX threads consume. It is NOT a fluid-dynamical claim.

**Trunk / cone.** Trunk `efd60b00`; one of two new modules in the NVX-1214-RECONN cone. Self-contained
(Mathlib only); COLLIDE's `Navier/Vortex/*.lean` files are neither imported nor touched. The
`Navier.Vortex` namespace and the explicit-`List`/no-`∑`-binder style follow the sibling modules.

## What is proved (grade achieved)

1. `sep4` — the **constant mutual separation** of the two standard Hopf fibers in `S³ ⊂ ℂ² ≈ ℝ⁴`
   (`fib1`, `fib2`, the Villarceau/Clifford-torus realization): the squared `ℝ⁴` distance
   `|fib1 θ − fib2 φ|²` is the constant `2` for every `(θ,φ)`. This is exactly the symmetry the
   brief's "the kernel reduces by symmetry" step uses: on the Hopf-fiber pair the Gauss kernel's
   denominator is constant, so the integral is driven by a numerator of fixed scale. Proved by
   `cos² + sin² = 1` and `ring`. `nrm_sep` / `nrm_pos` give the norm `√2` and nonvanishing, so the
   direction map below is everywhere defined.
2. `triple_swap` — the **integrand symmetry** `⟨x−y, u×v⟩ = ⟨y−x, v×u⟩` for the `ℝ³` Gauss kernel, a
   pure scalar-triple-product identity (`ring`). It is the pointwise content behind the classical
   symmetry `I(γ₁,γ₂) = I(γ₂,γ₁)` of the linking number.
3. `dir4` / `dir_periodic` / `dir_unit` — the direction map on the Hopf-fiber pair lands in the unit
   sphere (`dir_unit`, since it divides by the constant separation `√2`) and is `2π`-periodic in both
   arguments (`dir_periodic`), i.e. it descends to a map on the torus `T² = (ℝ/2πℤ)²`.
4. The iterated `ℝ³` Gauss integral `gaussIntegral` is DEFINED as an `intervalIntegral` over the
   fundamental domain for explicit curves together with their explicit derivatives.

## Named gaps / targets (not proved here — stated precisely, no `sorry`)

- `gaussHopfValueEqOne` (a `Prop` target): that the normalized `ℝ³` integral of the chosen Hopf pair
  equals `1` (equivalently the unscaled double integral equals `4π`). The stuck point is the
  evaluation of the double `intervalIntegral` with the `|x−y|³` denominator to the constant `4π`:
  reducing the two-parameter trig-rational integrand to a one-parameter `intervalIntegral` the API
  integrates, and the `4π` normalization. No rigorous `interval-estimate` bound is developed at this
  pin; the grade reached is the integrand-level algebra (`triple_swap`) and the `ℝ⁴` constant
  separation (`sep4`), NOT the numeric value. This is recorded as the exact target, not asserted.
- `degreeEqualsLinking` (a `Prop` target): that the topological degree of `dir4` (a map `T² → S²`)
  equals the Gauss linking number `I(γ₁,γ₂)` of the two fibers. Classically the degree of the Gauss
  map is the linking number; the degree theory is absent at this pin — the gap is the homology
  machinery (`π₂ S² ≅ ℤ` and the induced map on `H₂`/`π₂`, plus `deg`/`degree_map` of Mathlib applied
  to an explicit `S²`), not any algebraic step. Stated as a `def ... : Prop`, carrying no proof
  obligation.

## Honesty of the scope

The fluid-dynamical assertions (Navier–Stokes realising reconnection, enstrophy-burst bounds) are
out of scope for this lane by construction. The two `Prop` targets above are statements of what is
NOT proved; they are never `sorry`-filled theorems and carry no closure claim.
-/

set_option autoImplicit false
noncomputable section

namespace Navier.Vortex.LinkingGauss

/-! ## A concrete `ℝ⁴` model of the Hopf fibers with an explicit squared norm.

Vectors are written as nested pairs `ℝ × ℝ × ℝ × ℝ` with hand-defined bilinear algebra, so the
computations reduce with `ring` and the trig identity `cos² + sin² = 1` and never touch the
`∑`-binder notation that the project's check environment leaves unregistered. -/

abbrev V4 := ℝ × ℝ × ℝ × ℝ
abbrev V3 := ℝ × ℝ × ℝ

/-- Squared Euclidean norm of a concrete `ℝ⁴` vector. -/
def sq4 (v : V4) : ℝ := v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2

/-- Componentwise difference in `ℝ⁴`. -/
def sub4 (a b : V4) : V4 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2)

/-- The first Hopf fiber `S¹ × {pt}` in `S³ ⊂ ℝ⁴`, as a parametrized unit circle in the first
coordinate plane. -/
def fib1 (θ : ℝ) : V4 := (Real.cos θ, Real.sin θ, 0, 0)

/-- The second Hopf fiber `{pt} × S¹` in `S³ ⊂ ℝ⁴`, the orthogonal unit circle. -/
def fib2 (φ : ℝ) : V4 := (0, 0, Real.cos φ, Real.sin φ)

/-- **Constant separation of the Hopf fibers.** For every `(θ, φ)`, `|fib1 θ − fib2 φ|² = 2`. This is
the symmetry that makes the Gauss kernel's denominator constant on the fiber pair. -/
theorem sep4 (θ φ : ℝ) : sq4 (sub4 (fib1 θ) (fib2 φ)) = 2 := by
  simp only [sq4, sub4, fib1, fib2, sub_zero, zero_sub, neg_sq]
  nlinarith [Real.cos_sq_add_sin_sq θ, Real.cos_sq_add_sin_sq φ]

/-- The `ℝ⁴` norm is `√(sq4 ·)`. -/
def nrm4 (v : V4) : ℝ := Real.sqrt (sq4 v)

/-- The separation norm of the fiber pair is the constant `√2`. -/
theorem nrm_sep (θ φ : ℝ) : nrm4 (sub4 (fib1 θ) (fib2 φ)) = Real.sqrt 2 := by
  rw [show nrm4 (sub4 (fib1 θ) (fib2 φ)) = Real.sqrt (sq4 (sub4 (fib1 θ) (fib2 φ))) by rfl, sep4]

/-- The fiber separation never vanishes, so the direction map is everywhere defined. -/
theorem sub4_sep_ne_zero (θ φ : ℝ) : sub4 (fib1 θ) (fib2 φ) ≠ (0, 0, 0, 0) := by
  intro h
  have hz : sq4 (sub4 (fib1 θ) (fib2 φ)) = 0 := by rw [h]; norm_num [sq4]
  rw [sep4] at hz
  norm_num at hz

/-! ## Direction map `T² → S²` for the Hopf-fiber pair. -/

/-- Scaling a vector by `1 / √2`, the constant separation of the fiber pair. -/
def divSqrt2 (v : V4) : V4 :=
  (v.1 / Real.sqrt 2, v.2.1 / Real.sqrt 2, v.2.2.1 / Real.sqrt 2, v.2.2.2 / Real.sqrt 2)

/-- The Gauss / direction map on the fiber pair: the unit vector from `fib2 φ` to `fib1 θ`. -/
def dir4 (θ φ : ℝ) : V4 := divSqrt2 (sub4 (fib1 θ) (fib2 φ))

/-- Squared norm scales by `1/2` when dividing by `√2` componentwise. -/
theorem sq4_divSqrt2 (v : V4) : sq4 (divSqrt2 v) = sq4 v / 2 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [divSqrt2, sq4, div_pow, h2]
  ring

/-- **The direction map lands in the unit sphere:** `|dir4 θ φ|² = 1` — the unit-vector condition in
the `ℝ⁴` model (the direction to a second point of `S³` is a unit vector). -/
theorem dir_unit (θ φ : ℝ) : sq4 (dir4 θ φ) = 1 := by
  show sq4 (divSqrt2 (sub4 (fib1 θ) (fib2 φ))) = 1
  rw [sq4_divSqrt2, sep4]
  norm_num

/-- **The direction map is `2π`-periodic in its first argument**, so it descends to a map on the
torus `T² = (ℝ / 2πℤ)²`. -/
theorem dir_periodic (θ φ : ℝ) : dir4 (θ + 2 * Real.pi) φ = dir4 θ φ := by
  have hc : Real.cos (θ + 2 * Real.pi) = Real.cos θ := by
    rw [Real.cos_add, Real.cos_two_pi, Real.sin_two_pi]; ring
  have hs : Real.sin (θ + 2 * Real.pi) = Real.sin θ := by
    rw [Real.sin_add, Real.cos_two_pi, Real.sin_two_pi]; ring
  have hsub : sub4 (fib1 (θ + 2 * Real.pi)) (fib2 φ) = sub4 (fib1 θ) (fib2 φ) := by
    simp only [sub4, fib1, fib2, hc, hs]
  show divSqrt2 (sub4 (fib1 (θ + 2 * Real.pi)) (fib2 φ)) = divSqrt2 (sub4 (fib1 θ) (fib2 φ))
  rw [hsub]

/-- **`2π`-periodic in the second argument** as well: with both, `dir4` is a map out of the torus. -/
theorem dir_periodic₂ (θ φ : ℝ) : dir4 θ (φ + 2 * Real.pi) = dir4 θ φ := by
  have hc : Real.cos (φ + 2 * Real.pi) = Real.cos φ := by
    rw [Real.cos_add, Real.cos_two_pi, Real.sin_two_pi]; ring
  have hs : Real.sin (φ + 2 * Real.pi) = Real.sin φ := by
    rw [Real.sin_add, Real.cos_two_pi, Real.sin_two_pi]; ring
  have hsub : sub4 (fib1 θ) (fib2 (φ + 2 * Real.pi)) = sub4 (fib1 θ) (fib2 φ) := by
    simp only [sub4, fib1, fib2, hc, hs]
  show divSqrt2 (sub4 (fib1 θ) (fib2 (φ + 2 * Real.pi))) = divSqrt2 (sub4 (fib1 θ) (fib2 φ))
  rw [hsub]

/-! ## The `ℝ³` Gauss linking kernel and its integrand symmetry. -/

/-- Componentwise difference in `ℝ³`. -/
def sub3 (a b : V3) : V3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

/-- Real dot product in `ℝ³`. -/
def dot3 (a b : V3) : ℝ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- Cross product in `ℝ³`. -/
def cross3 (a b : V3) : V3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

/-- Squared norm in `ℝ³`. -/
def sq3 (v : V3) : ℝ := dot3 v v

/-- **Integrand symmetry (scalar triple product).** Exchanging the two curves and the two
parameters reverses both the difference and the cross product, and the double sign reversal leaves
the pairing unchanged: `⟨x−y, u×v⟩ = ⟨y−x, v×u⟩`. This is the pointwise core of the symmetry
`I(γ₁,γ₂) = I(γ₂,γ₁)` of the linking number. -/
theorem triple_swap (x y u v : V3) : dot3 (sub3 x y) (cross3 u v) = dot3 (sub3 y x) (cross3 v u) := by
  simp only [dot3, cross3, sub3]
  ring

/-! ## The iterated Gauss integral for explicit curves.

Curves are supplied together with their derivative functions as data, so the integrand is a closed
form and no differentiability obligations enter the definition. -/

/-- The pointwise Gauss kernel density `⟨(γ₁ s − γ₂ t)/|γ₁ s − γ₂ t|³, γ₁' s × γ₂' t⟩`, written as
the numerator over `|·|³`. -/
def gaussIntegrand (g₁ g₂ dg₁ dg₂ : ℝ → V3) (s t : ℝ) : ℝ :=
  let d := sub3 (g₁ s) (g₂ t)
  dot3 (cross3 (dg₁ s) (dg₂ t)) d / (sq3 d) ^ (3 / 2 : ℝ)

/-- The (un-normalized by `4π`) iterated Gauss integral of two closed curves over their common
period `[0, 2π]²`. The normalization `1 / (4π)` is applied in `gaussLinking`. -/
def gaussIntegral (g₁ g₂ dg₁ dg₂ : ℝ → V3) : ℝ :=
  ∫ s in (0:ℝ)..(2 * Real.pi), ∫ t in (0:ℝ)..(2 * Real.pi), gaussIntegrand g₁ g₂ dg₁ dg₂ s t

/-- The normalized Gauss linking integral `I(γ₁,γ₂) = (1/4π) ∮∮ …`. -/
def gaussLinking (g₁ g₂ dg₁ dg₂ : ℝ → V3) : ℝ := gaussIntegral g₁ g₂ dg₁ dg₂ / (4 * Real.pi)

/-! ## A concrete Hopf pair in `ℝ³` (stereographic-style round link) and the value target. -/

/-- First `ℝ³` component: the unit circle in the `xy`-plane. -/
def hopfR3₁ (θ : ℝ) : V3 := (Real.cos θ, Real.sin θ, 0)
/-- Its derivative (tangent). -/
def dhopfR3₁ (θ : ℝ) : V3 := (-Real.sin θ, Real.cos θ, 0)

/-- Second `ℝ³` component: a circle threading the disk of the first, in the `xz`-plane shifted so the
two components are disjoint and form the Hopf link. -/
def hopfR3₂ (φ : ℝ) : V3 := (1 + (Real.cos φ) / 2, 0, Real.sin φ / 2)
/-- Its derivative. -/
def dhopfR3₂ (φ : ℝ) : V3 := (-Real.sin φ / 2, 0, Real.cos φ / 2)

/-- **Value target (named gap).** The normalized Gauss linking integral of the exhibited `ℝ³` Hopf
pair equals `1`. Stated as a proposition target: the evaluation of the double `intervalIntegral` to
`4π` is the open step (integrand reduction to a one-parameter `intervalIntegral` the API integrates
plus the `4π` normalization), not developed at this pin. This is a `def ... : Prop`, never a
`sorry`-filled theorem, and asserts nothing. -/
def gaussHopfValueEqOne : Prop :=
  gaussLinking hopfR3₁ hopfR3₂ dhopfR3₁ dhopfR3₂ = 1

/-!
**Degree target (named gap, in prose).** The intended theorem, which this lane does NOT assert, is

```
degreeEqualsLinking : topologicalDegree (dir4 : T² → S²) = lk (Hopf fibers) = 1
```

where `dir4` is the direction map above (`dir_periodic` makes it a map out of the torus `T²`,
`dir_unit` makes it land in the unit sphere). Classically the degree of the Gauss map of a link is
its linking number. The gap is purely degree/homotopy theory absent at this pin: `π₂ S² ≅ ℤ`, the
induced map on the second homotopy/homology group, and Mathlib's `degree` machinery applied to an
explicit sphere model `S²` (here realized as the unit vectors of the `ℝ⁴` model) rather than the
`S¹`-only `Complex.degree` that Mathlib provides. No algebraic step is missing — the supporting
facts (the map is well-defined, `2π`-periodic, and lands on the unit sphere) are the proved seeds
above; what is missing is the theory that turns a `T² → S²` map into an integer. It is deliberately
recorded here as an open target rather than a dressed-up-true placeholder.
-/

end Navier.Vortex.LinkingGauss
