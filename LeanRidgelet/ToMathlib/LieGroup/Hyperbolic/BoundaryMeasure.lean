/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda, Claude
-/
module

public import LeanRidgelet.ToMathlib.PolarCoordinates
public import LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.RadialMobius
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Quasi-invariance of the boundary measure under the Möbius transformations

This file is a Mathlib upstream candidate and has no dependencies on the rest of the
`LeanRidgelet` project.

The uniform measure `du` of the boundary sphere `𝕊^{m-1}` of the ball is not invariant under the
boundary involution `σ_a = -φ_a`, but *quasi-invariant* with the `(m-1)`-st power of the Poisson
kernel as Radon--Nikodym derivative:

`∫_{𝕊^{m-1}} G(σ_a u) du = ∫_{𝕊^{m-1}} G(u) P(a,u)^{m-1} du`,   i.e.
`(σ_a)_* du = P(a,·)^{m-1} du`.

This is the transformation law that moves the Helgason--Fourier inversion formula from the origin
to an arbitrary point of the ball. Mathlib has no change-of-variables theorem for the surface
measure of a sphere, so the proof goes through the ambient space: the surface measure is the
angular part of Lebesgue measure in polar coordinates, and the cone extension
`Ψ_a(x) = ‖x‖σ_a(x/‖x‖)` of `LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.RadialMobius` is an
involution of the punctured ball with Jacobian `P(a, x/‖x‖)^{m-1}`. For a function `G` on the
sphere, extended to the ball as `x ↦ G(x/‖x‖)`, the ambient change of variables along `Ψ_a` reads

`∫_{ball} G(x/‖x‖) dx = ∫_{ball} P(a, x/‖x‖)^{m-1} G(σ_a(x/‖x‖)) dx`,

and both sides are `(1/m)` times the corresponding integral over the sphere. The identity
`P(a, σ_a u) P(a, u) = 1` — the cocycle at the origin — converts this into the pushforward form.

## Main definitions

* `HyperbolicSpace.boundaryMobiusInvol`: `σ_a` as a self-map of the boundary sphere.

## Main results

* `HyperbolicSpace.lintegral_indicator_ball_radial`: the integral over the ball of a function of
  `x/‖x‖` alone is `(1/m)` times its integral over the sphere.
* `HyperbolicSpace.lintegral_toSphere_eq_lintegral_mobiusInvol_mul`: **the change of variables
  along `Ψ_a`, read on the sphere.**
* `HyperbolicSpace.poissonKernel_mobiusInvol_mul`: `P(a, σ_a u) P(a, u) = 1`.
* `HyperbolicSpace.map_boundaryMobiusInvol_boundaryMeasure`: **the quasi-invariance**,
  `(σ_a)_* du = P(a,·)^{m-1} du`.
* `HyperbolicSpace.integral_comp_boundaryMobiusInvol`: the same for Bochner integrals,
  `∫ G(σ_a u) du = ∫ P(a,u)^{m-1} G(u) du`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace HyperbolicSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## Polar coordinates for functions of the direction alone -/

/-- `∫_0^1 r^n dr = 1/(n+1)` as a lower Lebesgue integral. -/
theorem lintegral_Ioi_pow_mul_indicator (n : ℕ) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) * (Iio (1 : ℝ)).indicator 1 r
      = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  have h1 : ∀ r : ℝ, ENNReal.ofReal (r ^ n) * (Iio (1 : ℝ)).indicator 1 r
      = (Iio (1 : ℝ)).indicator (fun r => ENNReal.ofReal (r ^ n)) r := by
    intro r
    by_cases hr : r ∈ Iio (1 : ℝ)
    · simp [indicator_of_mem hr]
    · simp [indicator_of_notMem hr]
  simp_rw [h1]
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi, ← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  · simp
  · exact (continuous_pow n).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => pow_nonneg hr.1.le n

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On the ray through a unit vector `u`, the indicator of the ball times a function of `x/‖x‖`
is the indicator of `r < 1` times the value at `u`. -/
theorem indicator_ball_comp_smul {u : E} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) (K : E → ℝ≥0∞) :
    (ball (0 : E) 1).indicator (fun x => K (‖x‖⁻¹ • x)) (r • u)
      = (Iio (1 : ℝ)).indicator (fun _ => K u) r := by
  have hn : ‖r • u‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one]
  have hU : ‖r • u‖⁻¹ • (r • u) = u := by rw [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  by_cases h : r < 1
  · rw [indicator_of_mem (by rw [mem_ball_zero_iff, hn]; exact h), hU,
      indicator_of_mem (mem_Iio.2 h)]
  · rw [indicator_of_notMem (by rw [mem_ball_zero_iff, hn]; exact h),
      indicator_of_notMem (by simpa using h)]

/-- **Polar coordinates for a function of the direction alone**: the integral over the unit ball
of `x ↦ K(x/‖x‖)` is `(1/m)` times the integral of `K` over the sphere. -/
theorem lintegral_indicator_ball_radial [Nontrivial E] {K : E → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ x, (ball (0 : E) 1).indicator (fun x => K (‖x‖⁻¹ • x)) x
      = ENNReal.ofReal (1 / (Module.finrank ℝ E : ℝ)) *
        ∫⁻ u : sphere (0 : E) 1, K u ∂(volume : Measure E).toSphere := by
  have hF : Measurable fun x : E => (ball (0 : E) 1).indicator (fun x => K (‖x‖⁻¹ • x)) x :=
    (hK.comp (measurable_norm.inv.smul measurable_id)).indicator measurableSet_ball
  rw [lintegral_eq_lintegral_toSphere_lintegral_Ioi (volume : Measure E) hF,
    ← lintegral_const_mul (f := fun u : sphere (0 : E) 1 => K u) _
      (hK.comp measurable_subtype_coe)]
  refine lintegral_congr fun u => ?_
  have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  calc ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        (ball (0 : E) 1).indicator (fun x => K (‖x‖⁻¹ • x)) (r • (u : E))
      = ∫⁻ r in Ioi (0 : ℝ), (ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
          (Iio (1 : ℝ)).indicator 1 r) * K u := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        rw [indicator_ball_comp_smul hu hr, mul_assoc]
        congr 1
        by_cases h : r ∈ Iio (1 : ℝ)
        · simp [indicator_of_mem h]
        · simp [indicator_of_notMem h]
    _ = ENNReal.ofReal (1 / (Module.finrank ℝ E : ℝ)) * K u := by
        have hmeas : Measurable fun r : ℝ =>
            ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * (Iio (1 : ℝ)).indicator 1 r :=
          (measurable_id.pow_const _).ennreal_ofReal.mul
            (measurable_one.indicator measurableSet_Iio)
        rw [lintegral_mul_const _ hmeas, lintegral_Ioi_pow_mul_indicator]
        congr 3
        have hm : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
        rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel]

/-! ## The change of variables along the cone extension -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_poissonKernel_right (a : E) : Measurable fun y : E => poissonKernel a y := by
  unfold poissonKernel
  have h1 : Continuous fun y : E => ‖a - y‖ ^ 2 := by fun_prop
  exact measurable_const.div h1.measurable

theorem measurable_mobiusInvol (a : E) : Measurable (mobiusInvol a) :=
  (measurable_mobius a).neg

/-- **The change of variables along `Ψ_a`, read on the sphere**: for every measurable
`G : E → ℝ≥0∞`,

`∫_{𝕊^{m-1}} G(u) du = ∫_{𝕊^{m-1}} G(σ_a u) P(a,u)^{m-1} du`

for the surface measure `du`. Both sides are `m` times an integral over the punctured ball of a
function of `x/‖x‖`, and `Ψ_a` carries one integrand to the other with Jacobian
`P(a, x/‖x‖)^{m-1}`. -/
theorem lintegral_toSphere_eq_lintegral_mobiusInvol_mul [Nontrivial E] {a : E} (ha : ‖a‖ < 1)
    {G : E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ u : sphere (0 : E) 1, G u ∂(volume : Measure E).toSphere
      = ∫⁻ u : sphere (0 : E) 1,
          G (mobiusInvol a u) * ENNReal.ofReal (poissonKernel a u ^ (Module.finrank ℝ E - 1))
        ∂(volume : Measure E).toSphere := by
  set m := Module.finrank ℝ E with hm
  set K₂ : E → ℝ≥0∞ := fun y => G (mobiusInvol a y) * ENNReal.ofReal (poissonKernel a y ^ (m - 1))
    with hK₂
  have hK₂m : Measurable K₂ :=
    (hG.comp (measurable_mobiusInvol a)).mul
      (((measurable_poissonKernel_right a).pow_const _).ennreal_ofReal)
  have h₁ := lintegral_indicator_ball_radial hG
  have h₂ := lintegral_indicator_ball_radial hK₂m
  -- the two ambient integrals agree by the change of variables along `Ψ_a`
  have hs : MeasurableSet (ball (0 : E) 1 \ {0}) :=
    measurableSet_ball.diff (measurableSet_singleton (0 : E))
  have hae : (ball (0 : E) 1 \ {0} : Set E) =ᵐ[(volume : Measure E)] (ball (0 : E) 1 : Set E) :=
    sdiff_ae_eq_self.2 (measure_mono_null inter_subset_right (measure_singleton (0 : E)))
  have hderiv : ∀ x ∈ ball (0 : E) 1 \ {0}, HasFDerivWithinAt (radialMobius a)
      (fderiv ℝ (radialMobius a) x) (ball (0 : E) 1 \ {0}) x :=
    fun x hx => (hasFDerivAt_radialMobius ha hx.2).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (radialMobius a) (ball (0 : E) 1 \ {0}) :=
    (injOn_radialMobius ha).mono fun x hx => hx.2
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure E)) hs
    hderiv hinj fun x => G (‖x‖⁻¹ • x)
  rw [image_radialMobius_ball_diff ha] at hcov
  have hamb : ∫⁻ x, (ball (0 : E) 1).indicator (fun x => G (‖x‖⁻¹ • x)) x
      = ∫⁻ x, (ball (0 : E) 1).indicator (fun x => K₂ (‖x‖⁻¹ • x)) x := by
    rw [lintegral_indicator measurableSet_ball, lintegral_indicator measurableSet_ball,
      ← Measure.restrict_congr_set hae, hcov]
    refine setLIntegral_congr_fun hs fun x hx => ?_
    have hx0 : x ≠ 0 := hx.2
    have hu : ‖‖x‖⁻¹ • x‖ = 1 := norm_norm_inv_smul hx0
    have hxr : x = ‖x‖ • (‖x‖⁻¹ • x) := (norm_smul_norm_inv_smul x).symm
    have hdet : |(fderiv ℝ (radialMobius a) x).det| = poissonKernel a (‖x‖⁻¹ • x) ^ (m - 1) := by
      conv_lhs => rw [hxr]
      exact abs_det_fderiv_radialMobius ha hu (norm_pos_iff.2 hx0)
    rw [hdet, norm_inv_smul_radialMobius ha hx0, hK₂]
    ring
  rw [h₁, h₂] at hamb
  have hc : ENNReal.ofReal (1 / (m : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < 1 / (m : ℝ) := by
      have : (0 : ℝ) < m := by exact_mod_cast Module.finrank_pos
      positivity
    exact (ENNReal.ofReal_pos.2 this).ne'
  exact (ENNReal.mul_right_inj hc ENNReal.ofReal_ne_top).1 hamb

/-! ## The boundary involution and the transformation law -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The cocycle at the origin**: `P(a, σ_a u) P(a, u) = 1` for a boundary point `u`. -/
theorem poissonKernel_mobiusInvol_mul {u a : E} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1) :
    poissonKernel a (mobiusInvol a u) * poissonKernel a u = 1 := by
  have h := poissonKernel_mobius (x := (0 : E)) (by simp) hu ha
  rw [mobius_zero_right, poissonKernel_origin hu] at h
  have hneg : poissonKernel (-a) (mobius a u) = poissonKernel a (mobiusInvol a u) := by
    simp only [poissonKernel, mobiusInvol, norm_neg]
    rw [show -a - mobius a u = -(a - -mobius a u) by abel, norm_neg]
  rw [hneg] at h
  rw [h, one_div, inv_mul_cancel₀ (poissonKernel_pos ha hu).ne']

/-- The boundary involution `σ_a` as a self-map of the boundary sphere. -/
def boundaryMobiusInvol (a : E) (ha : ‖a‖ < 1) (u : sphere (0 : E) 1) : sphere (0 : E) 1 :=
  ⟨mobiusInvol a u, mem_sphere_zero_iff_norm.2
    (norm_mobiusInvol_of_norm_eq_one ha (mem_sphere_zero_iff_norm.1 u.2))⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem coe_boundaryMobiusInvol {a : E} (ha : ‖a‖ < 1) (u : sphere (0 : E) 1) :
    (boundaryMobiusInvol a ha u : E) = mobiusInvol a u := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem boundaryMobiusInvol_boundaryMobiusInvol {a : E} (ha : ‖a‖ < 1) (u : sphere (0 : E) 1) :
    boundaryMobiusInvol a ha (boundaryMobiusInvol a ha u) = u := by
  refine Subtype.ext ?_
  rw [coe_boundaryMobiusInvol, coe_boundaryMobiusInvol,
    mobiusInvol_mobiusInvol (le_of_eq (mem_sphere_zero_iff_norm.1 u.2)) ha]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_boundaryMobiusInvol {a : E} (ha : ‖a‖ < 1) :
    Continuous (boundaryMobiusInvol a ha) := by
  have h : Continuous fun u : sphere (0 : E) 1 => mobiusInvol a (u : E) := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    have hu : ‖(u : E)‖ ≤ 1 := le_of_eq (mem_sphere_zero_iff_norm.1 u.2)
    exact ((differentiableAt_mobius hu ha).continuousAt).neg.comp
      continuous_subtype_val.continuousAt
  exact h.subtype_mk _

omit [FiniteDimensional ℝ E] in
theorem measurable_boundaryMobiusInvol {a : E} (ha : ‖a‖ < 1) :
    Measurable (boundaryMobiusInvol a ha) :=
  (continuous_boundaryMobiusInvol ha).measurable

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The Radon--Nikodym derivative `u ↦ P(a,u)^{m-1}`, as a measurable function on the sphere. -/
theorem measurable_poissonKernel_pow_sphere (a : E) (k : ℕ) :
    Measurable fun u : sphere (0 : E) 1 => ENNReal.ofReal (poissonKernel a u ^ k) :=
  (((measurable_poissonKernel_right a).comp measurable_subtype_coe).pow_const k).ennreal_ofReal

open scoped Classical in
/-- Extension by zero of a function on the sphere to the ambient space. -/
def sphereExtend (f : sphere (0 : E) 1 → ℝ≥0∞) (y : E) : ℝ≥0∞ :=
  if h : y ∈ sphere (0 : E) 1 then f ⟨y, h⟩ else 0

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem sphereExtend_coe (f : sphere (0 : E) 1 → ℝ≥0∞) (u : sphere (0 : E) 1) :
    sphereExtend f u = f u := by
  unfold sphereExtend
  rw [dif_pos u.2]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_sphereExtend {f : sphere (0 : E) 1 → ℝ≥0∞} (hf : Measurable f) :
    Measurable (sphereExtend f) := by
  classical
  unfold sphereExtend
  exact Measurable.dite hf (measurable_const (a := (0 : ℝ≥0∞))) isClosed_sphere.measurableSet

/-- The pushforward form of the change of variables on the sphere: for measurable
`f : 𝕊^{m-1} → ℝ≥0∞`, `∫ f(σ_a u) du = ∫ f(u) P(a,u)^{m-1} du`. -/
theorem lintegral_toSphere_comp_boundaryMobiusInvol [Nontrivial E] {a : E} (ha : ‖a‖ < 1)
    {f : sphere (0 : E) 1 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f (boundaryMobiusInvol a ha u) ∂(volume : Measure E).toSphere
      = ∫⁻ u, f u * ENNReal.ofReal (poissonKernel a u ^ (Module.finrank ℝ E - 1))
          ∂(volume : Measure E).toSphere := by
  set G : E → ℝ≥0∞ := fun y =>
    sphereExtend f y * ENNReal.ofReal (poissonKernel a y ^ (Module.finrank ℝ E - 1)) with hG
  have hGm : Measurable G :=
    (measurable_sphereExtend hf).mul
      (((measurable_poissonKernel_right a).pow_const _).ennreal_ofReal)
  have h := lintegral_toSphere_eq_lintegral_mobiusInvol_mul ha hGm
  simp only [hG, sphereExtend_coe] at h
  rw [h]
  refine lintegral_congr fun u => ?_
  have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  have hP := poissonKernel_mobiusInvol_mul hu ha
  have hpos : 0 ≤ poissonKernel a (mobiusInvol a u) ^ (Module.finrank ℝ E - 1) :=
    pow_nonneg (poissonKernel_pos ha (norm_mobiusInvol_of_norm_eq_one ha hu)).le _
  rw [show sphereExtend f (mobiusInvol a u) = f (boundaryMobiusInvol a ha u) from
    sphereExtend_coe f (boundaryMobiusInvol a ha u), mul_assoc, ← ENNReal.ofReal_mul hpos,
    ← mul_pow, hP, one_pow, ENNReal.ofReal_one, mul_one]

/-- **Quasi-invariance of the surface measure under `σ_a`**: `(σ_a)_* du = P(a,·)^{m-1} du`. -/
theorem map_boundaryMobiusInvol_toSphere [Nontrivial E] {a : E} (ha : ‖a‖ < 1) :
    Measure.map (boundaryMobiusInvol a ha) (volume : Measure E).toSphere
      = ((volume : Measure E).toSphere).withDensity
          fun u => ENNReal.ofReal (poissonKernel a u ^ (Module.finrank ℝ E - 1)) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (measurable_boundaryMobiusInvol ha),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_poissonKernel_pow_sphere a _) hf,
    lintegral_toSphere_comp_boundaryMobiusInvol ha hf]
  refine lintegral_congr fun u => ?_
  simp only [Pi.mul_apply]
  ring

/-- **Quasi-invariance of the boundary measure under `σ_a`**: for the uniform probability measure
`du` of `∂ℍ^m`, `(σ_a)_* du = P(a,·)^{m-1} du`. -/
theorem map_boundaryMobiusInvol_boundaryMeasure [Nontrivial E] {a : E} (ha : ‖a‖ < 1) :
    Measure.map (boundaryMobiusInvol a ha) (boundaryMeasure E)
      = (boundaryMeasure E).withDensity
          fun u => ENNReal.ofReal (poissonKernel a u ^ (Module.finrank ℝ E - 1)) := by
  rw [boundaryMeasure, Measure.map_smul, map_boundaryMobiusInvol_toSphere ha,
    withDensity_smul_measure]

/-- **Quasi-invariance of the boundary measure, for Bochner integrals**: for a measurable
`G : 𝕊^{m-1} → ℂ`,

`∫_{𝕊^{m-1}} G(σ_a u) du = ∫_{𝕊^{m-1}} P(a,u)^{m-1} G(u) du`. -/
theorem integral_comp_boundaryMobiusInvol [Nontrivial E] {a : E} (ha : ‖a‖ < 1)
    {G : sphere (0 : E) 1 → ℂ} (hG : Measurable G) :
    ∫ u, G (boundaryMobiusInvol a ha u) ∂(boundaryMeasure E)
      = ∫ u, (poissonKernel a u ^ (Module.finrank ℝ E - 1)) • G u ∂(boundaryMeasure E) := by
  rw [← integral_map (measurable_boundaryMobiusInvol ha).aemeasurable hG.aestronglyMeasurable,
    map_boundaryMobiusInvol_boundaryMeasure ha,
    integral_withDensity_eq_integral_toReal_smul (measurable_poissonKernel_pow_sphere a _)
      (Eventually.of_forall fun u => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  simp only []
  rw [ENNReal.toReal_ofReal (pow_nonneg (poissonKernel_pos ha hu).le _)]

end HyperbolicSpace

end

end
