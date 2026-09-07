/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda, Claude
-/
module

public import LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.MobiusMeasure

/-!
# The Cayley transform and the half-space model of hyperbolic space

This file is a Mathlib upstream candidate and has no dependencies on the rest of the
`LeanRidgelet` project.

Horospheres are Euclidean spheres in the ball model but *hyperplanes* in the half-space model, and
that is what makes the half-space model the right place for the Abel transform. This file carries
the ball model of `LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.BallModel` over to the half-space
model along the Cayley transform, without any manifold theory.

Fix a boundary point `e`, `‖e‖ = 1`. The Cayley transform used here is the inversion in the sphere
of radius `√2` centred at `e`,

`C_e(x) = e + 2(x - e)/‖x - e‖²`.

It is an involution, and three identities about it are the whole file.

* *Height.* `-⟪C_e(x), e⟫ = P(x,e)`, the Poisson kernel of the ball with pole `e`. So `C_e` maps the
  ball onto the half-space `{y : ⟪y,e⟫ < 0}`, and the height above the boundary hyperplane is the
  exponential of the composite distance: the horospheres with normal `e` are the level sets of the
  height, that is, the hyperplanes parallel to the boundary.
* *Conformal distortion.* `‖C_e(x) - C_e(y)‖² = λ(x)λ(y)‖x - y‖²` with `λ(x) = 2/‖x - e‖²`, the
  classical identity for an inversion. As in
  `LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.MobiusMeasure` this gives `‖DC_e(x)v‖ = λ(x)‖v‖`
  from a slope limit, hence conformality of the derivative and `|det DC_e(x)| = λ(x)^m`, and the
  derivative itself is never computed.
* *The measure.* The Jacobian and the height combine into the density of the invariant measure,
  `λ(x)^m · P(x,e)^{-m} = (2/(1 - ‖x‖²))^m`, so the invariant measure of the ball is carried to
  `h(y)^{-m} dy` on the half-space, `h(y) = -⟪y,e⟫` — the familiar `y^{-m} dx dy`.

## Main definitions

* `HyperbolicSpace.cayley`: the Cayley transform `C_e`.
* `HyperbolicSpace.halfSpace`: the half-space `{y : ⟪y,e⟫ < 0}`.
* `HyperbolicSpace.halfSpaceHeight`: the height `h(y) = -⟪y,e⟫` above the boundary hyperplane.

## Main results

* `HyperbolicSpace.cayley_cayley`: `C_e` is an involution off `e`.
* `HyperbolicSpace.halfSpaceHeight_cayley`: the height of `C_e(x)` is the Poisson kernel `P(x,e)`.
* `HyperbolicSpace.image_cayley_ball`: `C_e` maps the ball onto the half-space.
* `HyperbolicSpace.abs_det_fderiv_cayley`: `|det DC_e(x)| = (2/‖x - e‖²)^m`.
* `HyperbolicSpace.lintegral_invariantMeasure_eq_lintegral_halfSpace`: **the half-space model**,
  `∫ f dμ = ∫_{⟪y,e⟫<0} f(C_e y) h(y)^{-m} dy`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace HyperbolicSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## The Cayley transform -/

/-- The Cayley transform with pole `e`: the inversion in the sphere of radius `√2` centred at `e`,
`C_e(x) = e + 2(x - e)/‖x - e‖²`. For `‖e‖ = 1` it carries the unit ball onto the half-space
`{y : ⟪y,e⟫ < 0}` and the boundary sphere onto the hyperplane `e^⊥`. -/
def cayley (e x : E) : E := e + (2 / ‖x - e‖ ^ 2) • (x - e)

/-- The conformal factor of the Cayley transform, `λ(x) = 2/‖x - e‖²`. -/
def cayleyFactor (e x : E) : ℝ := 2 / ‖x - e‖ ^ 2

/-- The half-space `{y : ⟪y,e⟫ < 0}`, the image of the unit ball under `C_e`. -/
def halfSpace (e : E) : Set E := {y | (inner ℝ y e : ℝ) < 0}

/-- The height `h(y) = -⟪y,e⟫` of a point of the half-space above the boundary hyperplane. -/
def halfSpaceHeight (e y : E) : ℝ := -(inner ℝ y e : ℝ)

theorem mem_halfSpace_iff {e y : E} : y ∈ halfSpace e ↔ 0 < halfSpaceHeight e y := by
  simp [halfSpace, halfSpaceHeight]

omit [InnerProductSpace ℝ E] in
theorem norm_sub_ne_zero_of_ne {x e : E} (hx : x ≠ e) : ‖x - e‖ ≠ 0 :=
  norm_ne_zero_iff.2 (sub_ne_zero.2 hx)

omit [InnerProductSpace ℝ E] in
theorem cayleyFactor_pos {e x : E} (hx : x ≠ e) : 0 < cayleyFactor e x := by
  have := norm_sub_ne_zero_of_ne hx
  unfold cayleyFactor
  positivity

theorem cayley_sub (e x : E) : cayley e x - e = (2 / ‖x - e‖ ^ 2) • (x - e) := by
  simp [cayley]

theorem norm_cayley_sub {e x : E} (hx : x ≠ e) : ‖cayley e x - e‖ = 2 / ‖x - e‖ := by
  have h := norm_sub_ne_zero_of_ne hx
  rw [cayley_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

theorem cayley_ne {e x : E} (hx : x ≠ e) : cayley e x ≠ e := by
  intro h
  have h1 := norm_cayley_sub hx
  rw [h, sub_self, norm_zero] at h1
  have h2 : (0 : ℝ) < 2 / ‖x - e‖ := by
    have := norm_sub_ne_zero_of_ne hx
    positivity
  linarith

/-- The Cayley transform is an involution off its pole. -/
theorem cayley_cayley {e x : E} (hx : x ≠ e) : cayley e (cayley e x) = x := by
  have h := norm_sub_ne_zero_of_ne hx
  conv_lhs => rw [cayley]
  rw [norm_cayley_sub hx, cayley_sub, smul_smul]
  have : 2 / (2 / ‖x - e‖) ^ 2 * (2 / ‖x - e‖ ^ 2) = 1 := by
    field_simp
  rw [this, one_smul, add_sub_cancel]

/-! ## The height is the Poisson kernel -/

/-- `-⟪C_e(x), e⟫ = P(x,e)`: the height of the image of `x` above the boundary hyperplane is the
Poisson kernel of the ball with pole `e`. This is the identity that makes the horospheres with
normal `e` into the hyperplanes parallel to the boundary. -/
theorem halfSpaceHeight_cayley {e x : E} (he : ‖e‖ = 1) (hx : x ≠ e) :
    halfSpaceHeight e (cayley e x) = poissonKernel x e := by
  have h0 : ‖x - e‖ ≠ 0 := norm_sub_ne_zero_of_ne hx
  have h : ‖x - e‖ ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have hn : ‖x - e‖ ^ 2 = ‖x‖ ^ 2 - 2 * (inner ℝ x e : ℝ) + 1 := by
    rw [norm_sub_sq_real, he]; ring
  have key : halfSpaceHeight e (cayley e x)
      = -(1 + 2 / ‖x - e‖ ^ 2 * ((inner ℝ x e : ℝ) - 1)) := by
    rw [halfSpaceHeight, cayley, inner_add_left, real_inner_smul_left, inner_sub_left,
      real_inner_self_eq_norm_sq, he, one_pow]
  have h2 : 2 / ‖x - e‖ ^ 2 * ((inner ℝ x e : ℝ) - 1) * ‖x - e‖ ^ 2
      = 2 * ((inner ℝ x e : ℝ) - 1) := by
    field_simp
  rw [key, poissonKernel, eq_div_iff h]
  linear_combination (-1 : ℝ) * h2 - hn

theorem inner_cayley_left {e x : E} (he : ‖e‖ = 1) (hx : x ≠ e) :
    (inner ℝ (cayley e x) e : ℝ) = -poissonKernel x e := by
  rw [← halfSpaceHeight_cayley he hx, halfSpaceHeight, neg_neg]

/-- A point other than the pole maps into the half-space exactly when it lies in the ball. -/
theorem cayley_mem_halfSpace_iff {e x : E} (he : ‖e‖ = 1) (hx : x ≠ e) :
    cayley e x ∈ halfSpace e ↔ ‖x‖ < 1 := by
  rw [mem_halfSpace_iff, halfSpaceHeight_cayley he hx, poissonKernel]
  have hden : 0 < ‖x - e‖ ^ 2 := by
    have := norm_sub_ne_zero_of_ne hx
    positivity
  rw [div_pos_iff_of_pos_right hden]
  constructor
  · intro h
    nlinarith [norm_nonneg x]
  · intro h
    exact one_sub_norm_sq_pos h

theorem ne_of_mem_halfSpace {e y : E} (he : ‖e‖ = 1) (hy : y ∈ halfSpace e) : y ≠ e := by
  rintro rfl
  rw [mem_halfSpace_iff, halfSpaceHeight, real_inner_self_eq_norm_sq, he] at hy
  norm_num at hy

/-- The Cayley transform carries the unit ball onto the half-space. -/
theorem image_cayley_ball {e : E} (he : ‖e‖ = 1) : cayley e '' ball (0 : E) 1 = halfSpace e := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    exact (cayley_mem_halfSpace_iff he (ne_of_mem_ball_of_mem_sphere hx' he)).2 hx'
  · intro hy
    have hne : y ≠ e := ne_of_mem_halfSpace he hy
    refine ⟨cayley e y, ?_, cayley_cayley hne⟩
    rw [mem_ball_zero_iff, ← cayley_mem_halfSpace_iff he (cayley_ne hne), cayley_cayley hne]
    exact hy

/-- The Cayley transform carries the half-space into the ball. -/
theorem norm_cayley_lt_one_of_mem_halfSpace {e y : E} (he : ‖e‖ = 1) (hy : y ∈ halfSpace e) :
    ‖cayley e y‖ < 1 := by
  have hne : y ≠ e := ne_of_mem_halfSpace he hy
  rw [← cayley_mem_halfSpace_iff he (cayley_ne hne), cayley_cayley hne]
  exact hy

theorem injOn_cayley (e : E) : InjOn (cayley e) {e}ᶜ := by
  intro x hx y hy hxy
  have hx' : x ≠ e := hx
  have hy' : y ≠ e := hy
  rw [← cayley_cayley hx', hxy, cayley_cayley hy']

theorem injOn_cayley_ball {e : E} (he : ‖e‖ = 1) : InjOn (cayley e) (ball (0 : E) 1) :=
  (injOn_cayley e).mono fun _ hx => ne_of_mem_ball_of_mem_sphere (mem_ball_zero_iff.1 hx) he

/-! ## Conformal distortion -/

/-- **The conformal distortion identity of the inversion**,
`‖C_e(x) - C_e(y)‖² = λ(x)λ(y)‖x - y‖²` with `λ(x) = 2/‖x - e‖²`. -/
theorem norm_sq_cayley_sub {e x y : E} (hx : x ≠ e) (hy : y ≠ e) :
    ‖cayley e x - cayley e y‖ ^ 2 = cayleyFactor e x * cayleyFactor e y * ‖x - y‖ ^ 2 := by
  have hu : ‖x - e‖ ≠ 0 := norm_sub_ne_zero_of_ne hx
  have hv : ‖y - e‖ ≠ 0 := norm_sub_ne_zero_of_ne hy
  have hdiff : cayley e x - cayley e y
      = (2 / ‖x - e‖ ^ 2) • (x - e) - (2 / ‖y - e‖ ^ 2) • (y - e) := by
    simp only [cayley]; abel
  have key : ∀ (u v : E) (a b : ℝ), ‖a • u - b • v‖ ^ 2
      = a ^ 2 * ‖u‖ ^ 2 - 2 * (a * b) * (inner ℝ u v : ℝ) + b ^ 2 * ‖v‖ ^ 2 := by
    intro u v a b
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have key2 : ‖x - y‖ ^ 2
      = ‖x - e‖ ^ 2 - 2 * (inner ℝ (x - e) (y - e) : ℝ) + ‖y - e‖ ^ 2 := by
    rw [show x - y = (x - e) - (y - e) by abel, norm_sub_sq_real]
  rw [hdiff, key, key2, cayleyFactor, cayleyFactor]
  field_simp
  ring

/-! ## Differentiability and the Jacobian -/

theorem differentiableAt_cayley {e x : E} (hx : x ≠ e) : DifferentiableAt ℝ (cayley e) x := by
  have hsub : DifferentiableAt ℝ (fun y : E => y - e) x :=
    differentiableAt_id.sub_const e
  have hnsq : DifferentiableAt ℝ (fun y : E => ‖y - e‖ ^ 2) x := by
    have h : ContDiff ℝ 1 (fun z : E => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
    exact (h.differentiable one_ne_zero).differentiableAt.comp x hsub
  have hne : ‖x - e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_sub_ne_zero_of_ne hx)
  unfold cayley
  have hinv : DifferentiableAt ℝ (fun y : E => 2 / ‖y - e‖ ^ 2) x := by
    have h : (fun y : E => 2 / ‖y - e‖ ^ 2) = fun y : E => 2 * (‖y - e‖ ^ 2)⁻¹ := by
      funext y; rw [div_eq_mul_inv]
    rw [h]
    exact (hnsq.inv hne).const_mul 2
  exact (hinv.smul hsub).const_add e

theorem continuous_cayley_factor_curve {e x : E} (hx : x ≠ e) (v : E) :
    ContinuousAt (fun t : ℝ => cayleyFactor e (x + t • v)) 0 := by
  have hne : ‖x + (0 : ℝ) • v - e‖ ^ 2 ≠ 0 := by
    simpa using pow_ne_zero 2 (norm_sub_ne_zero_of_ne hx)
  unfold cayleyFactor
  exact continuousAt_const.div (by fun_prop) hne

/-- `‖DC_e(x)v‖ = λ(x)‖v‖`, read off the distortion identity along a line through `x` without
computing the derivative. -/
theorem norm_fderiv_cayley_apply {e x : E} (hx : x ≠ e) (v : E) :
    ‖fderiv ℝ (cayley e) x v‖ = cayleyFactor e x * ‖v‖ := by
  have hdiff : HasFDerivAt (cayley e) (fderiv ℝ (cayley e) x) x :=
    (differentiableAt_cayley hx).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    have h : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    simpa using h.const_add x
  have hcurve : HasDerivAt (fun t : ℝ => cayley e (x + t • v)) (fderiv ℝ (cayley e) x v) 0 := by
    have h : HasDerivAt (cayley e ∘ fun t : ℝ => x + t • v) (fderiv ℝ (cayley e) x v) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (hl := hdiff) (hf := hline) (hy := by simp)
    simpa [Function.comp_def] using h
  have hslope := hasDerivAt_iff_tendsto_slope.1 hcurve
  have hsq : Tendsto (fun t : ℝ => ‖slope (fun s : ℝ => cayley e (x + s • v)) 0 t‖ ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (‖fderiv ℝ (cayley e) x v‖ ^ 2)) := hslope.norm.pow 2
  have hnear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • v ≠ e := by
    have hcont : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
    have h0 : x + (0 : ℝ) • v ≠ e := by simpa using hx
    exact hcont.eventually_ne h0
  have hEq : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      ‖slope (fun s : ℝ => cayley e (x + s • v)) 0 t‖ ^ 2
        = cayleyFactor e (x + t • v) * cayleyFactor e x * ‖v‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with t ht hne
    have ht0 : t ≠ 0 := by simpa using ht
    have hslope_eq : slope (fun s : ℝ => cayley e (x + s • v)) 0 t
        = t⁻¹ • (cayley e (x + t • v) - cayley e x) := by
      simp [slope, vsub_eq_sub]
    have hv : ‖x + t • v - x‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hslope_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_cayley_sub hne hx, hv]
    field_simp
  have hfacCont : Tendsto (fun t : ℝ => cayleyFactor e (x + t • v) * cayleyFactor e x * ‖v‖ ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (cayleyFactor e x * cayleyFactor e x * ‖v‖ ^ 2)) := by
    have h0 : ContinuousAt
        (fun t : ℝ => cayleyFactor e (x + t • v) * cayleyFactor e x * ‖v‖ ^ 2) 0 :=
      ((continuous_cayley_factor_curve hx v).mul continuousAt_const).mul continuousAt_const
    have h1 := h0.continuousWithinAt (s := {(0 : ℝ)}ᶜ)
    simpa [ContinuousWithinAt] using h1
  have hlim : ‖fderiv ℝ (cayley e) x v‖ ^ 2 = (cayleyFactor e x * ‖v‖) ^ 2 := by
    have := tendsto_nhds_unique (hsq.congr' hEq) hfacCont
    rw [this]; ring
  have hnn : 0 ≤ cayleyFactor e x * ‖v‖ := by
    have := cayleyFactor_pos hx
    positivity
  nlinarith [norm_nonneg (fderiv ℝ (cayley e) x v), hnn, hlim]

/-- The derivative of the Cayley transform is a conformal linear map. -/
theorem isConformalMap_fderiv_cayley {e x : E} (hx : x ≠ e) :
    IsConformalMap (fderiv ℝ (cayley e) x) := by
  have hfac : 0 < cayleyFactor e x := cayleyFactor_pos hx
  refine (isConformalMap_iff _).2 ⟨cayleyFactor e x ^ 2, by positivity, fun u w => ?_⟩
  have hnorm : ∀ z : E, ‖fderiv ℝ (cayley e) x z‖ ^ 2 = cayleyFactor e x ^ 2 * ‖z‖ ^ 2 := by
    intro z
    rw [norm_fderiv_cayley_apply hx z]
    ring
  have hadd : fderiv ℝ (cayley e) x u + fderiv ℝ (cayley e) x w
      = fderiv ℝ (cayley e) x (u + w) := (map_add _ _ _).symm
  have hpolar : ∀ p q : E, (inner ℝ p q : ℝ) = (‖p + q‖ ^ 2 - ‖p‖ ^ 2 - ‖q‖ ^ 2) / 2 := by
    intro p q
    rw [norm_add_sq_real]
    ring
  rw [hpolar (fderiv ℝ (cayley e) x u) (fderiv ℝ (cayley e) x w), hpolar u w, hadd,
    hnorm (u + w), hnorm u, hnorm w]
  ring

/-- **The Jacobian of the Cayley transform**, `|det DC_e(x)| = (2/‖x - e‖²)^m`. -/
theorem abs_det_fderiv_cayley [FiniteDimensional ℝ E] {e x : E} (he : e ≠ 0) (hx : x ≠ e) :
    |(fderiv ℝ (cayley e) x).det| = cayleyFactor e x ^ Module.finrank ℝ E := by
  obtain ⟨c, hc, li, hli⟩ := isConformalMap_fderiv_cayley hx
  have hvpos : 0 < ‖e‖ := norm_pos_iff.2 he
  have hcv : |c| = cayleyFactor e x := by
    have h1 : ‖fderiv ℝ (cayley e) x e‖ = |c| * ‖e‖ := by
      rw [hli]
      simp [norm_smul, Real.norm_eq_abs]
    have h2 := norm_fderiv_cayley_apply hx e
    exact mul_right_cancel₀ (ne_of_gt hvpos) (h1.symm.trans h2)
  have hdet : ((fderiv ℝ (cayley e) x : E →ₗ[ℝ] E)) = c • li.toLinearMap := by
    rw [hli]; rfl
  rw [ContinuousLinearMap.det, ← LinearMap.normDet_eq_abs_det, hdet,
    LinearMap.normDet_smul, li.normDet_eq_one, mul_one, Real.norm_eq_abs, hcv]

/-! ## The half-space model of the invariant measure -/

/-- The Jacobian of the Cayley transform and the height combine into the density of the invariant
measure: `λ(x)^m P(x,e)^{-m} = (2/(1 - ‖x‖²))^m`. -/
theorem cayleyFactor_pow_mul_inv_poissonKernel_pow [FiniteDimensional ℝ E] {e x : E}
    (he : ‖e‖ = 1) (hx : ‖x‖ < 1) :
    cayleyFactor e x ^ Module.finrank ℝ E * (poissonKernel x e)⁻¹ ^ Module.finrank ℝ E
      = volumeDensity x := by
  have hne : ‖x - e‖ ≠ 0 := norm_sub_ne_zero_of_ne (ne_of_mem_ball_of_mem_sphere hx he)
  have hsx : (1 : ℝ) - ‖x‖ ^ 2 ≠ 0 := ne_of_gt (one_sub_norm_sq_pos hx)
  rw [volumeDensity, ← mul_pow]
  congr 1
  rw [cayleyFactor, poissonKernel]
  field_simp

theorem measurable_cayley [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (e : E) :
    Measurable (cayley e) := by
  unfold cayley
  fun_prop

theorem measurable_halfSpaceHeight [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (e : E) : Measurable (halfSpaceHeight e) := by
  unfold halfSpaceHeight
  fun_prop

theorem measurableSet_halfSpace [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (e : E) : MeasurableSet (halfSpace e) :=
  measurableSet_lt (by fun_prop) measurable_const

/-- The change of variables along the Cayley transform, from the half-space back to the ball. -/
theorem lintegral_halfSpace_eq_lintegral_ball [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {e : E} (he : ‖e‖ = 1) (g : E → ℝ≥0∞) :
    ∫⁻ y in halfSpace e, g y
      = ∫⁻ x in ball (0 : E) 1,
          ENNReal.ofReal (cayleyFactor e x ^ Module.finrank ℝ E) * g (cayley e x) := by
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at he
  have hs : MeasurableSet (ball (0 : E) 1) := measurableSet_ball
  have hf' : ∀ x ∈ ball (0 : E) 1,
      HasFDerivWithinAt (cayley e) (fderiv ℝ (cayley e) x) (ball (0 : E) 1) x := fun x hx =>
    ((differentiableAt_cayley
      (ne_of_mem_ball_of_mem_sphere (mem_ball_zero_iff.1 hx) he)).hasFDerivAt).hasFDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure E)) hs hf'
    (injOn_cayley_ball he) g
  rw [image_cayley_ball he] at h
  rw [h]
  refine setLIntegral_congr_fun hs fun x hx => ?_
  rw [abs_det_fderiv_cayley he0 (ne_of_mem_ball_of_mem_sphere (mem_ball_zero_iff.1 hx) he)]

/-- **The half-space model.** Under the Cayley transform the invariant measure of the ball becomes
`h(y)^{-m} dy` on the half-space `{⟪y,e⟫ < 0}`, `h(y) = -⟪y,e⟫`:

`∫ f dμ = ∫_{⟪y,e⟫ < 0} f(C_e y) h(y)^{-m} dy`.

The Jacobian of `C_e` and its height cancel against each other into the density
`(2/(1 - ‖x‖²))^m`, which is the same computation as the invariance under the Möbius
transformations read in the other direction. -/
theorem lintegral_invariantMeasure_eq_lintegral_halfSpace [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {e : E} (he : ‖e‖ = 1) {f : E → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂(invariantMeasure E)
      = ∫⁻ y in halfSpace e,
          ENNReal.ofReal ((halfSpaceHeight e y)⁻¹ ^ Module.finrank ℝ E) * f (cayley e y) := by
  have hdens : ∫⁻ x, f x ∂(invariantMeasure E)
      = ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (volumeDensity x) * f x ∂(volume : Measure E) := by
    rw [invariantMeasure, poincareBall,
      lintegral_withDensity_eq_lintegral_mul _ measurable_ofReal_volumeDensity hf]
    rfl
  rw [hdens, lintegral_halfSpace_eq_lintegral_ball he]
  refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  have hne : x ≠ e := ne_of_mem_ball_of_mem_sphere hx' he
  rw [cayley_cayley hne, halfSpaceHeight_cayley he hne, ← mul_assoc, ← ENNReal.ofReal_mul
    (le_of_lt (pow_pos (cayleyFactor_pos hne) _)),
    cayleyFactor_pow_mul_inv_poissonKernel_pow he hx']

end HyperbolicSpace

end

end
