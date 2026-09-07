/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda, Claude
-/
module

public import LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.BoundaryMobius
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The cone extension of the boundary Möbius transformation and its Jacobian

This file is a Mathlib upstream candidate and has no dependencies on the rest of the
`LeanRidgelet` project.

The involution `σ_a = -φ_a` of the ball restricts to a conformal self-map of the boundary sphere
with multiplier the Poisson kernel `P(a,·)`
(`LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.BoundaryMobius`). The transformation law of the
surface measure under it, `d(σ_a u) = P(a,u)^{m-1} du`, is a statement about the Hausdorff measure
of the sphere, for which Mathlib has no change-of-variables theorem. The route around that is to
extend the boundary map along the rays: the *cone extension*

`Ψ_a(x) = ‖x‖ σ_a(x/‖x‖)`

is a self-map of `E ∖ {0}` preserving the norm, and Mathlib's ambient change of variables
applies to it. This file computes its Jacobian,

`|det DΨ_a(x)| = P(a, x/‖x‖)^{m-1}`,

which does not depend on `‖x‖`. At `x = ru` the derivative is `Dσ_a(u)` on the tangent space
`u^⊥` and `w ↦ ⟨u,w⟩σ_a(u)` in the radial direction; since `Dσ_a(u)` is `λ` times a linear isometry
(`λ = P(a,u)`) and its *normal derivative* is `Dσ_a(u)u = λσ_a(u)` — the sphere is mapped to the
sphere — the derivative factors as `Dσ_a(u) ∘ (1 + (λ^{-1} - 1) u ⊗ u*)`, whose determinant is
`±λ^m · λ^{-1}`. The rank-one determinant is the matrix determinant lemma, and the normal derivative
is read off the identity `1 - ‖φ_a(tu)‖² = (1-‖a‖²)(1-t²)/[tu,a]²` differentiated at `t = 1`, which
needs the conformal identities of `φ_a` on a neighbourhood of the closed ball
(`HyperbolicSpace.mobiusBracketSq_pos_of_mul_lt`).

## Main definitions

* `HyperbolicSpace.radialMobius`: the cone extension `Ψ_a(x) = ‖x‖ σ_a(x/‖x‖)`.

## Main results

* `HyperbolicSpace.det_id_add_smul_smulRight_inner`: `det(1 + c u ⊗ u*) = 1 + c` for a unit vector.
* `HyperbolicSpace.fderiv_mobius_apply_self`: **the normal derivative**, `Dφ_a(u)u = λ_a(u) φ_a(u)`
  at a boundary point.
* `HyperbolicSpace.hasFDerivAt_radialMobius_smul`: the derivative of the cone extension.
* `HyperbolicSpace.abs_det_fderiv_radialMobius`: **`|det DΨ_a(ru)| = P(a,u)^{m-1}`.**
* `HyperbolicSpace.radialMobius_radialMobius`, `HyperbolicSpace.image_radialMobius_ball_diff`:
  `Ψ_a` is an involution of `E ∖ {0}` preserving the punctured ball.
-/

@[expose] public section

noncomputable section

open Metric Set Filter Topology

namespace HyperbolicSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## A rank-one determinant -/

/-- **The matrix determinant lemma for a unit vector**: `det(1 + c u ⊗ u*) = 1 + c`, where
`u ⊗ u*` is the orthogonal projection onto the line `ℝu`. -/
theorem det_id_add_smul_smulRight_inner [FiniteDimensional ℝ E] {u : E} (hu : ‖u‖ = 1) (c : ℝ) :
    (ContinuousLinearMap.id ℝ E + c • (innerSL ℝ u).smulRight u).det = 1 + c := by
  classical
  set b := Module.finBasis ℝ E with hb
  have hS : LinearMap.toMatrix b b ((innerSL ℝ u).smulRight u : E →ₗ[ℝ] E)
      = Matrix.vecMulVec (fun i => b.repr u i) (fun j => (inner ℝ u (b j) : ℝ)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.vecMulVec_apply]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    ring
  have hcoe : ((ContinuousLinearMap.id ℝ E + c • (innerSL ℝ u).smulRight u : E →L[ℝ] E) :
      E →ₗ[ℝ] E) = LinearMap.id + c • ((innerSL ℝ u).smulRight u : E →ₗ[ℝ] E) := rfl
  rw [ContinuousLinearMap.det, hcoe, ← LinearMap.det_toMatrix b, map_add, map_smul,
    LinearMap.toMatrix_id, hS, ← Matrix.smul_vecMulVec, Matrix.vecMulVec_eq (Fin 1),
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  have h := congrArg (fun v : E => (inner ℝ u v : ℝ)) (b.sum_repr u)
  simp only [inner_sum, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow] at h
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  calc ∑ j, (inner ℝ u (b j) : ℝ) * (c * b.repr u j)
      = c * ∑ j, b.repr u j * (inner ℝ u (b j) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = c := by rw [h, mul_one]

/-! ## The normal derivative at a boundary point -/

/-- The radial derivative of `‖φ_a‖²` at a boundary point: `⟨φ_a(u), Dφ_a(u)u⟩ = λ_a(u)`, from
`1 - ‖φ_a(tu)‖² = (1-‖a‖²)(1-t²)/[tu,a]²` differentiated at `t = 1`. -/
theorem inner_mobius_fderiv_mobius_apply_self {u a : E} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1) :
    (inner ℝ (mobius a u) (fderiv ℝ (mobius a) u u) : ℝ) = mobiusFactor a u := by
  have hua : ‖u‖ * ‖a‖ < 1 := by rw [hu, one_mul]; exact ha
  have hB : mobiusBracketSq u a ≠ 0 := (mobiusBracketSq_pos_of_mul_lt hua).ne'
  -- the curve `t ↦ φ_a(tu)` and the norm squared along it
  have hl : HasDerivAt (fun t : ℝ => t • u) u 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const u
  have hcurve : HasDerivAt (fun t : ℝ => mobius a (t • u)) (fderiv ℝ (mobius a) u u) 1 := by
    have h := HasFDerivAt.comp_hasDerivAt_of_eq
      (hl := (differentiableAt_mobius_of_ne hB).hasFDerivAt) (hf := hl) (hy := by simp)
    simpa [Function.comp_def] using h
  have h1 : HasDerivAt (fun t : ℝ => ‖mobius a (t • u)‖ ^ 2)
      (2 * (inner ℝ (mobius a u) (fderiv ℝ (mobius a) u u) : ℝ)) 1 := by
    simpa using hcurve.norm_sq
  -- the explicit formula near `t = 1`
  set B : ℝ → ℝ := fun t => 1 - 2 * (inner ℝ u a : ℝ) * t + t ^ 2 * ‖a‖ ^ 2 with hBdef
  have hBt : ∀ t : ℝ, mobiusBracketSq (t • u) a = B t := by
    intro t
    simp only [mobiusBracketSq, hBdef, real_inner_smul_left, norm_smul, Real.norm_eq_abs, hu,
      mul_one, sq_abs]
    ring
  have hB1 : B 1 ≠ 0 := by
    rw [← hBt, one_smul]
    exact hB
  have hBd : HasDerivAt B (-(2 * (inner ℝ u a : ℝ)) + 2 * 1 * ‖a‖ ^ 2) 1 := by
    have h := (((hasDerivAt_id (1 : ℝ)).const_mul (2 * (inner ℝ u a : ℝ))).const_sub 1).add
      ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖a‖ ^ 2))
    refine h.congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun t : ℝ => 1 - (1 - ‖a‖ ^ 2) * ((1 - t ^ 2) / B t))
      (2 * mobiusFactor a u) 1 := by
    have h := ((((hasDerivAt_pow 2 (1 : ℝ)).const_sub 1).div hBd hB1).const_mul
      (1 - ‖a‖ ^ 2)).const_sub 1
    refine h.congr_deriv ?_
    rw [mobiusFactor, ← one_smul ℝ u, hBt, one_smul]
    field_simp
    ring
  have heq : (fun t : ℝ => ‖mobius a (t • u)‖ ^ 2)
      =ᶠ[𝓝 (1 : ℝ)] fun t => 1 - (1 - ‖a‖ ^ 2) * ((1 - t ^ 2) / B t) := by
    have hcont : ContinuousAt (fun t : ℝ => ‖t • u‖ * ‖a‖) 1 := by fun_prop
    filter_upwards [hcont.eventually_lt continuousAt_const (by simpa [hu] using ha)] with t ht
    have hBt' : mobiusBracketSq (t • u) a ≠ 0 := (mobiusBracketSq_pos_of_mul_lt ht).ne'
    have h := one_sub_norm_sq_mobius_of_ne hBt'
    rw [hBt, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs, mul_div_assoc] at h
    linarith
  have := (h2.congr_of_eventuallyEq heq).unique h1
  linarith

/-- **The normal derivative of the Möbius transformation at a boundary point is normal**:
`Dφ_a(u)u = λ_a(u) φ_a(u)`. Its norm is `λ_a(u)` by conformality and its inner product with the
unit vector `φ_a(u)` is `λ_a(u)` by the previous lemma, so equality holds in Cauchy--Schwarz. -/
theorem fderiv_mobius_apply_self {u a : E} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1) :
    fderiv ℝ (mobius a) u u = mobiusFactor a u • mobius a u := by
  have hua : ‖u‖ * ‖a‖ < 1 := by rw [hu, one_mul]; exact ha
  have h1 : ‖fderiv ℝ (mobius a) u u‖ = mobiusFactor a u := by
    rw [norm_fderiv_mobius_apply_of_mul_lt hua ha, hu, mul_one]
  have h2 : ‖mobius a u‖ = 1 := norm_mobius_eq_one hu ha
  have h3 := inner_mobius_fderiv_mobius_apply_self hu ha
  have h4 : ‖fderiv ℝ (mobius a) u u - mobiusFactor a u • mobius a u‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h1, h2,
      real_inner_comm, h3]
    ring
  rw [← sub_eq_zero, ← norm_eq_zero]
  exact pow_eq_zero_iff two_ne_zero |>.1 h4

/-! ## The cone extension -/

/-- **The cone extension** of the boundary involution `σ_a = -φ_a`: `Ψ_a(x) = ‖x‖ σ_a(x/‖x‖)`, a
norm-preserving involution of `E ∖ {0}` that restricts to `σ_a` on the unit sphere. -/
def radialMobius (a x : E) : E := ‖x‖ • mobiusInvol a (‖x‖⁻¹ • x)

theorem norm_norm_inv_smul {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

theorem norm_smul_norm_inv_smul (x : E) : ‖x‖ • (‖x‖⁻¹ • x) = x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

theorem radialMobius_smul {a u : E} {r : ℝ} (hr : 0 < r) (hu : ‖u‖ = 1) :
    radialMobius a (r • u) = r • mobiusInvol a u := by
  have hn : ‖r • u‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one]
  rw [radialMobius, hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

theorem norm_mobiusInvol_of_norm_eq_one {a u : E} (ha : ‖a‖ < 1) (hu : ‖u‖ = 1) :
    ‖mobiusInvol a u‖ = 1 := by
  rw [norm_mobiusInvol]
  exact norm_mobius_eq_one hu ha

theorem norm_radialMobius {a x : E} (ha : ‖a‖ < 1) (hx : x ≠ 0) : ‖radialMobius a x‖ = ‖x‖ := by
  have h1 := norm_mobiusInvol_of_norm_eq_one ha (norm_norm_inv_smul hx)
  rw [radialMobius, norm_smul, h1, mul_one, norm_norm]

/-- The normalization of `Ψ_a(x)` is `σ_a` of the normalization of `x`. -/
theorem norm_inv_smul_radialMobius {a x : E} (ha : ‖a‖ < 1) (hx : x ≠ 0) :
    ‖radialMobius a x‖⁻¹ • radialMobius a x = mobiusInvol a (‖x‖⁻¹ • x) := by
  rw [norm_radialMobius ha hx, radialMobius, smul_smul,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

theorem radialMobius_radialMobius {a x : E} (ha : ‖a‖ < 1) (hx : x ≠ 0) :
    radialMobius a (radialMobius a x) = x := by
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := norm_norm_inv_smul hx
  have h1 := norm_inv_smul_radialMobius ha hx
  have h2 := norm_radialMobius ha hx
  rw [radialMobius, h1, h2, mobiusInvol_mobiusInvol hu.le ha, norm_smul_norm_inv_smul]

theorem radialMobius_ne_zero {a x : E} (ha : ‖a‖ < 1) (hx : x ≠ 0) : radialMobius a x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_radialMobius ha hx]
  exact norm_ne_zero_iff.2 hx

theorem injOn_radialMobius {a : E} (ha : ‖a‖ < 1) : InjOn (radialMobius a) {(0 : E)}ᶜ := by
  intro x hx y hy hxy
  have hx' : x ≠ 0 := hx
  have hy' : y ≠ 0 := hy
  rw [← radialMobius_radialMobius ha hx', hxy, radialMobius_radialMobius ha hy']

/-- `Ψ_a` maps the punctured unit ball onto itself. -/
theorem image_radialMobius_ball_diff {a : E} (ha : ‖a‖ < 1) :
    radialMobius a '' (ball (0 : E) 1 \ {0}) = ball (0 : E) 1 \ {0} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx1, hx0⟩, rfl⟩
    have hx : x ≠ 0 := hx0
    refine ⟨?_, radialMobius_ne_zero ha hx⟩
    rw [mem_ball_zero_iff, norm_radialMobius ha hx]
    exact mem_ball_zero_iff.1 hx1
  · rintro ⟨hy1, hy0⟩
    have hy : y ≠ 0 := hy0
    refine ⟨radialMobius a y, ⟨?_, radialMobius_ne_zero ha hy⟩, radialMobius_radialMobius ha hy⟩
    rw [mem_ball_zero_iff, norm_radialMobius ha hy]
    exact mem_ball_zero_iff.1 hy1

/-! ## The derivative of the cone extension -/

/-- The derivative of the norm away from the origin, `D‖·‖(x) = ⟨x/‖x‖, ·⟩`. -/
theorem hasFDerivAt_norm_of_ne_zero {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun y : E => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have h := (Real.hasDerivAt_sqrt hne).comp_hasFDerivAt x hsq
  have hfun : (Real.sqrt ∘ fun y : E => ‖y‖ ^ 2) = fun y => ‖y‖ :=
    funext fun y => Real.sqrt_sq (norm_nonneg y)
  rw [hfun] at h
  refine h.congr_fderiv ?_
  rw [Real.sqrt_sq (norm_nonneg x)]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  ext w
  simp
  field_simp

/-- **The derivative of the cone extension** at `x = ru`, `r > 0`, `‖u‖ = 1`:
`DΨ_a(ru) = Dσ_a(u) ∘ (1 + (λ_a(u)^{-1} - 1) u ⊗ u*)`, with `Dσ_a(u) = -Dφ_a(u)`. On `u^⊥` it is
`Dσ_a(u)`, and in the radial direction it is `w ↦ ⟨u,w⟩σ_a(u) = λ_a(u)^{-1} Dσ_a(u)(⟨u,w⟩u)` by
the normal derivative `Dσ_a(u)u = λ_a(u)σ_a(u)`. -/
theorem hasFDerivAt_radialMobius_smul {a u : E} (ha : ‖a‖ < 1) (hu : ‖u‖ = 1) {r : ℝ}
    (hr : 0 < r) :
    HasFDerivAt (radialMobius a)
      ((-(fderiv ℝ (mobius a) u)).comp (ContinuousLinearMap.id ℝ E +
        ((mobiusFactor a u)⁻¹ - 1) • (innerSL ℝ u).smulRight u)) (r • u) := by
  have hx : r • u ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one]
    exact hr.ne'
  have hn : ‖r • u‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one]
  have hU0 : ‖r • u‖⁻¹ • (r • u) = u := by rw [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  set A := fderiv ℝ (mobius a) u with hA
  set lam := mobiusFactor a u with hlam
  have hlam_pos : 0 < lam := mobiusFactor_pos hu.le ha
  have hAu : A u = lam • mobius a u := fderiv_mobius_apply_self hu ha
  -- the pieces
  have hN : HasFDerivAt (fun y : E => ‖y‖) (innerSL ℝ u) (r • u) := by
    have h := hasFDerivAt_norm_of_ne_zero hx
    rwa [hn, map_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h
  have hNi : HasFDerivAt (fun y : E => ‖y‖⁻¹) (-(r ^ 2)⁻¹ • innerSL ℝ u) (r • u) := by
    have hne : ‖r • u‖ ≠ 0 := by rw [hn]; exact hr.ne'
    have h : HasFDerivAt ((fun s : ℝ => s⁻¹) ∘ fun y : E => ‖y‖)
        (-(‖r • u‖ ^ 2)⁻¹ • innerSL ℝ u) (r • u) :=
      (hasDerivAt_inv hne).comp_hasFDerivAt (r • u) hN
    rwa [hn] at h
  have hU : HasFDerivAt (fun y : E => ‖y‖⁻¹ • y)
      (r⁻¹ • ContinuousLinearMap.id ℝ E + (-(r ^ 2)⁻¹ • innerSL ℝ u).smulRight (r • u))
      (r • u) := by
    have h := hNi.smul (hasFDerivAt_id (r • u))
    rwa [hn] at h
  have hσ : HasFDerivAt (mobiusInvol a) (-A) u :=
    ((differentiableAt_mobius hu.le ha).hasFDerivAt).neg
  have hσ' : HasFDerivAt (mobiusInvol a) (-A) (‖r • u‖⁻¹ • (r • u)) := by rwa [hU0]
  have hΨ := hN.smul (hσ'.comp (f := fun y : E => ‖y‖⁻¹ • y) (r • u) hU)
  have hΨ' : HasFDerivAt (radialMobius a)
      (‖r • u‖ • ((-A).comp (r⁻¹ • ContinuousLinearMap.id ℝ E +
          (-(r ^ 2)⁻¹ • innerSL ℝ u).smulRight (r • u))) +
        (innerSL ℝ u).smulRight (mobiusInvol a (‖r • u‖⁻¹ • (r • u)))) (r • u) := hΨ
  rw [hU0, hn] at hΨ'
  refine hΨ'.congr_fderiv ?_
  ext w
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
    innerSL_apply_apply, map_add, map_smul, smul_smul, smul_neg, smul_add]
  rw [hAu, ← neg_mobiusInvol a u]
  have hr0 : r ≠ 0 := hr.ne'
  have hlam0 : lam ≠ 0 := hlam_pos.ne'
  have hr2 : r ^ 2 * (r ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hr0)
  have hl2 : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam0
  match_scalars
  · rw [mul_inv_cancel₀ hr0]
    ring
  · simp only [smul_eq_mul]
    linear_combination (-(inner ℝ u w * lam)) * hr2 + (-(inner ℝ u w)) * hl2

/-- `Ψ_a` is differentiable away from the origin. -/
theorem hasFDerivAt_radialMobius {a x : E} (ha : ‖a‖ < 1) (hx : x ≠ 0) :
    HasFDerivAt (radialMobius a)
      ((-(fderiv ℝ (mobius a) (‖x‖⁻¹ • x))).comp (ContinuousLinearMap.id ℝ E +
        ((mobiusFactor a (‖x‖⁻¹ • x))⁻¹ - 1) •
          (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (‖x‖⁻¹ • x))) x := by
  have h := hasFDerivAt_radialMobius_smul ha (norm_norm_inv_smul hx)
    (norm_pos_iff.2 hx)
  rwa [norm_smul_norm_inv_smul] at h

/-- **The Jacobian of the cone extension**, `|det DΨ_a(ru)| = P(a,u)^{m-1}`: the determinant of
`Dσ_a(u)` is `±λ^m`, that of `1 + (λ^{-1}-1)u ⊗ u*` is `λ^{-1}`, and `λ = λ_a(u) = P(a,u)` on the
sphere. It does not depend on `r`. -/
theorem abs_det_fderiv_radialMobius [FiniteDimensional ℝ E] {a u : E} (ha : ‖a‖ < 1)
    (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) :
    |(fderiv ℝ (radialMobius a) (r • u)).det|
      = poissonKernel a u ^ (Module.finrank ℝ E - 1) := by
  haveI : Nontrivial E := ⟨⟨u, 0, by rintro rfl; simp at hu⟩⟩
  rw [(hasFDerivAt_radialMobius_smul ha hu hr).fderiv]
  set A := fderiv ℝ (mobius a) u with hA
  set lam := mobiusFactor a u with hlam
  set T : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + (lam⁻¹ - 1) • (innerSL ℝ u).smulRight u
    with hT
  have hlam_pos : 0 < lam := mobiusFactor_pos hu.le ha
  have hdetA : |A.det| = lam ^ Module.finrank ℝ E :=
    abs_det_fderiv_mobius_of_mul_lt (by rw [hu, one_mul]; exact ha) ha
  have hdetT : T.det = lam⁻¹ := by
    rw [hT, det_id_add_smul_smulRight_inner hu]
    ring
  have h1 : |LinearMap.det ((-A : E →L[ℝ] E) : E →ₗ[ℝ] E)| = lam ^ Module.finrank ℝ E := by
    rw [ContinuousLinearMap.toLinearMap_neg, show (-(A : E →ₗ[ℝ] E)) = (-1 : ℝ) • (A : E →ₗ[ℝ] E) by
      rw [neg_one_smul], LinearMap.det_smul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul]
    exact hdetA
  have h2 : |LinearMap.det ((T : E →L[ℝ] E) : E →ₗ[ℝ] E)| = lam⁻¹ := by
    rw [← ContinuousLinearMap.det, hdetT, abs_of_pos (inv_pos.2 hlam_pos)]
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, abs_mul,
    h1, h2,
    hlam, mobiusFactor_eq_poissonKernel hu]
  have hm : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hP : poissonKernel a u ≠ 0 := (poissonKernel_pos ha hu).ne'
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank ℝ E = k + 1 := ⟨Module.finrank ℝ E - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel, pow_succ, mul_assoc, mul_inv_cancel₀ hP, mul_one]

end HyperbolicSpace

end

end
