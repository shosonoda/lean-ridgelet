/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda, Claude
-/
module

public import LeanRidgelet.ToMathlib.ContDiffParametricIntegral
public import LeanRidgelet.ToMathlib.PolarCoordinates
public import LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.SphericalFunction

/-!
# The radial average of a function on the ball and the boundary average of its transform

This file is a Mathlib upstream candidate and has no dependencies on the rest of the
`LeanRidgelet` project.

The inversion formula for the spherical transform is a statement about *radial* functions, while
the Helgason--Fourier inversion formula at the origin concerns the boundary average
`∫_{𝕊^{m-1}} f̂(λ,u) du` of the transform of an arbitrary `f`. The bridge is the radialization

`f°(r) = ∫_{𝕊^{m-1}} f(r u) du`,

the average of `f` over the sphere of radius `r`. Two facts about it are proved here.

* *Regularity.* If `f` is smooth then `f°` is smooth (`contDiff_radialAverage`), by differentiation
  under the integral sign over the compact sphere
  (`MeasureTheory.contDiff_infty_integral_of_compactSpace`). This is where the smoothness of the
  test function enters the inversion formula: it is what makes the Abel transform of `f°` a smooth
  compactly supported function, whose Fourier transform decays fast enough for the Plancherel
  density to be integrable against it.
* *The boundary average of `f̂` is the transform of the radialization*
  (`integral_helgasonFourier_boundaryMeasure`):
  `∫_{𝕊^{m-1}} f̂(λ,u) du = (f° ∘ ‖·‖)^(λ, e)` at any boundary point `e`. The boundary measure is
  the orbit measure of `e` under the orthogonal group, so the left side is
  `∫_{O(m)} f̂(λ, Qe) dQ`; rotating the variable of integration of `f̂` by `Q` moves the rotation
  from the boundary point onto `f`, and averaging `f ∘ Q` over the group is the radialization.

The file also records the integrability estimates that the Helgason--Fourier integrals of a bounded
function supported in a smaller ball need: the Poisson kernel is bounded on
`closedBall 0 r × 𝕊^{m-1}` for `r < 1`, and the invariant measure of `closedBall 0 r` is finite.

## Main definitions

* `HyperbolicSpace.radialAverage`: `f°(r) = ∫_{𝕊^{m-1}} f(r u) du`.

## Main results

* `HyperbolicSpace.contDiff_radialAverage`: the radialization of a smooth function is smooth.
* `HyperbolicSpace.radialAverage_zero`, `HyperbolicSpace.radialAverage_neg`,
  `HyperbolicSpace.radialAverage_eq_zero_of_lt`: `f°(0) = f(0)`, `f°` is even, and `f°` vanishes
  beyond the radius of the support of `f`.
* `HyperbolicSpace.integral_orthogonalHaar_eq_radialAverage`: `∫_{O(m)} f(Qy) dQ = f°(‖y‖)`.
* `HyperbolicSpace.integral_helgasonFourier_boundaryMeasure`: **the boundary average of the
  Helgason--Fourier transform is the transform of the radialization.**
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace HyperbolicSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## Bounds on a smaller ball -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On `closedBall 0 r`, `r < 1`, the Poisson kernel is bounded by `(1 - r)⁻²`. -/
theorem poissonKernel_le_of_norm_le {x e : E} {r : ℝ} (hx : ‖x‖ ≤ r) (hr : r < 1) (he : ‖e‖ = 1) :
    poissonKernel x e ≤ ((1 - r)⁻¹) ^ 2 := by
  have h1r : 0 < 1 - r := by linarith
  have hxe : 1 - r ≤ ‖x - e‖ := by
    have := norm_sub_norm_le e x
    rw [he, norm_sub_rev] at this
    linarith
  have hden : (1 - r) ^ 2 ≤ ‖x - e‖ ^ 2 := by
    exact pow_le_pow_left₀ h1r.le hxe 2
  have hnum : 1 - ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  rw [poissonKernel, inv_pow, ← one_div]
  calc (1 - ‖x‖ ^ 2) / ‖x - e‖ ^ 2 ≤ 1 / ‖x - e‖ ^ 2 := by
        gcongr
      _ ≤ 1 / (1 - r) ^ 2 := by
        gcongr

omit [MeasurableSpace E] [BorelSpace E] in
/-- On `closedBall 0 r`, `r < 1`, the Helgason--Fourier kernel is bounded by `(1-r)^{-2ϱ}`,
uniformly in the frequency. -/
theorem norm_horosphericalCharacter_compositeDistance_le [Nontrivial E] (lam : ℝ) {x e : E}
    {r : ℝ} (hx : ‖x‖ ≤ r) (hr : r < 1) (he : ‖e‖ = 1) :
    ‖SymmetricSpace.horosphericalCharacter (rho E) lam (compositeDistance x e)‖
      ≤ (((1 - r)⁻¹) ^ 2) ^ (rho E) := by
  have hx1 : ‖x‖ < 1 := lt_of_le_of_lt hx hr
  have hρ : 0 ≤ rho E := by
    rw [rho]
    have : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
    linarith
  rw [norm_horosphericalCharacter_compositeDistance (rho E) lam hx1 he]
  exact Real.rpow_le_rpow (poissonKernel_pos hx1 he).le (poissonKernel_le_of_norm_le hx hr he) hρ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On `closedBall 0 r`, `r < 1`, the density of the invariant measure is bounded by
`(2/(1 - r²))^m`. -/
theorem volumeDensity_le_of_norm_le {x : E} {r : ℝ} (hr0 : 0 ≤ r) (hx : ‖x‖ ≤ r) (hr : r < 1) :
    volumeDensity x ≤ (2 / (1 - r ^ 2)) ^ Module.finrank ℝ E := by
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hx2 : 1 - r ^ 2 ≤ 1 - ‖x‖ ^ 2 := by
    have : ‖x‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    linarith
  unfold volumeDensity
  gcongr
  exact div_nonneg two_pos.le (by linarith)

/-- The invariant measure of a closed ball of radius `r < 1` is finite. -/
theorem invariantMeasure_closedBall_lt_top {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    invariantMeasure E (closedBall (0 : E) r) < ∞ := by
  set D : ℝ := (2 / (1 - r ^ 2)) ^ Module.finrank ℝ E with hD
  have hle : invariantMeasure E (closedBall (0 : E) r)
      ≤ ENNReal.ofReal D * volume (closedBall (0 : E) r) := by
    rw [invariantMeasure, withDensity_apply _ measurableSet_closedBall, Measure.restrict_restrict
      measurableSet_closedBall]
    calc ∫⁻ x in closedBall (0 : E) r ∩ poincareBall E, ENNReal.ofReal (volumeDensity x)
        ≤ ∫⁻ x in closedBall (0 : E) r ∩ poincareBall E, ENNReal.ofReal D := by
          refine setLIntegral_mono measurable_const fun x hx => ?_
          exact ENNReal.ofReal_le_ofReal
            (volumeDensity_le_of_norm_le hr0 (mem_closedBall_zero_iff.1 hx.1) hr)
      _ = ENNReal.ofReal D * volume (closedBall (0 : E) r ∩ poincareBall E) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal D * volume (closedBall (0 : E) r) := by
          gcongr
          exact inter_subset_left
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top)

omit [InnerProductSpace ℝ E] in
theorem measurable_compositeDistance_left (e : E) :
    Measurable fun x : E => compositeDistance x e := by
  have h : Measurable fun x : E => poissonKernel x e := by
    unfold poissonKernel
    have h1 : Continuous fun x : E => ‖x - e‖ ^ 2 := by fun_prop
    have h2 : Continuous fun x : E => 1 - ‖x‖ ^ 2 := by fun_prop
    exact h2.measurable.div h1.measurable
  exact h.log

omit [InnerProductSpace ℝ E] in
theorem measurable_horosphericalCharacter_compositeDistance_left (t lam : ℝ) (e : E) :
    Measurable fun x : E =>
      SymmetricSpace.horosphericalCharacter t lam (compositeDistance x e) :=
  (continuous_horosphericalCharacter t lam).measurable.comp (measurable_compositeDistance_left e)

/-- A measurable function bounded by `C` and vanishing outside `closedBall 0 r₁`, `r₁ < 1`, is
integrable against the Helgason--Fourier kernel: the kernel is bounded on that ball and the ball
has finite invariant measure. -/
theorem integrable_mul_horosphericalCharacter_compositeDistance [Nontrivial E] {f : E → ℂ}
    (hf : Measurable f) {C r₁ : ℝ} (hr₀ : 0 ≤ r₁) (hr₁ : r₁ < 1) (hC : ∀ x, ‖f x‖ ≤ C)
    (hsupp : ∀ x, r₁ < ‖x‖ → f x = 0) {e : E} (he : ‖e‖ = 1) (lam : ℝ) :
    Integrable (fun x => f x *
      SymmetricSpace.horosphericalCharacter (rho E) lam (compositeDistance x e))
      (invariantMeasure E) := by
  set M : ℝ := (((1 - r₁)⁻¹) ^ 2) ^ (rho E) with hM
  have hmeas : Measurable fun x : E =>
      SymmetricSpace.horosphericalCharacter (rho E) lam (compositeDistance x e) :=
    measurable_horosphericalCharacter_compositeDistance_left _ _ e
  have hbound : ∀ x : E, ‖f x * SymmetricSpace.horosphericalCharacter (rho E) lam
      (compositeDistance x e)‖ ≤ (closedBall (0 : E) r₁).indicator (fun _ => C * M) x := by
    intro x
    by_cases hx : x ∈ closedBall (0 : E) r₁
    · rw [indicator_of_mem hx, norm_mul]
      have hx' : ‖x‖ ≤ r₁ := mem_closedBall_zero_iff.1 hx
      have h0C : 0 ≤ C := le_trans (norm_nonneg _) (hC x)
      exact mul_le_mul (hC x) (norm_horosphericalCharacter_compositeDistance_le lam hx' hr₁ he)
        (norm_nonneg _) h0C
    · rw [indicator_of_notMem hx, hsupp x (by simpa [mem_closedBall_zero_iff] using hx), zero_mul,
        norm_zero]
  have hint : Integrable ((closedBall (0 : E) r₁).indicator fun _ : E => C * M)
      (invariantMeasure E) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (invariantMeasure_closedBall_lt_top hr₀ hr₁).ne)
  exact hint.mono' (hf.mul hmeas).aestronglyMeasurable (Eventually.of_forall hbound)

/-! ## The radial average -/

/-- **The radial average** of `f : E → ℂ`, `f°(r) = ∫_{𝕊^{m-1}} f(r u) du`, against the uniform
probability measure of the sphere. As a function of the signed radius it is even, and
`x ↦ f°(‖x‖)` is the radialization of `f`. -/
def radialAverage (f : E → ℂ) (r : ℝ) : ℂ :=
  ∫ v : sphere (0 : E) 1, f (r • (v : E)) ∂(boundaryMeasure E)

theorem radialAverage_zero [Nontrivial E] (f : E → ℂ) : radialAverage f 0 = f 0 := by
  simp [radialAverage]

/-- The radial average is even, by the invariance of the sphere measure under the antipodal
map. -/
theorem radialAverage_neg [Nontrivial E] (f : E → ℂ) (r : ℝ) :
    radialAverage f (-r) = radialAverage f r := by
  have h := integral_sphereNeg (volume : Measure E) (fun v : sphere (0 : E) 1 => f (r • (v : E)))
  simp only [radialAverage, boundaryMeasure, integral_smul_measure]
  congr 1
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp [sphereNeg, neg_smul, smul_neg]

/-- The radial average of a function vanishing outside `closedBall 0 r₁` vanishes for
`|r| > r₁`. -/
theorem radialAverage_eq_zero_of_lt {f : E → ℂ} {r₁ : ℝ} (hsupp : ∀ x, r₁ < ‖x‖ → f x = 0)
    {r : ℝ} (hr : r₁ < |r|) : radialAverage f r = 0 := by
  simp only [radialAverage]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun v => ?_)
  apply hsupp
  rw [norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one, Real.norm_eq_abs]
  exact hr

theorem continuous_radialAverage [Nontrivial E] {f : E → ℂ} (hf : Continuous f) :
    Continuous (radialAverage f) :=
  continuous_integral_of_compactSpace (boundaryMeasure E) continuous_subtype_val
    (g := fun p : ℝ × E => f (p.1 • p.2)) (hf.comp (continuous_fst.smul continuous_snd))

/-- **The radial average of a smooth function is smooth**, by differentiation under the integral
sign over the compact sphere. -/
theorem contDiff_radialAverage [Nontrivial E] {f : E → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radialAverage f) :=
  contDiff_infty_integral_of_compactSpace (boundaryMeasure E) continuous_subtype_val
    (g := fun p : ℝ × E => f (p.1 • p.2)) (hf.comp (contDiff_fst.smul contDiff_snd))

theorem norm_radialAverage_le [Nontrivial E] (f : E → ℂ) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (r : ℝ) :
    ‖radialAverage f r‖ ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := boundaryMeasure E)
    (f := fun v : sphere (0 : E) 1 => f (r • (v : E))) (C := C)
    (Eventually.of_forall fun v => hC (r • (v : E)))
  simpa [radialAverage, probReal_univ] using h

/-! ## Averaging over the orthogonal group -/

/-- **Averaging `f ∘ Q` over the orthogonal group is the radial average**:
`∫_{O(m)} f(Qy) dQ = f°(‖y‖)`. The orbit of `y/‖y‖` under the group carries the boundary measure. -/
theorem integral_orthogonalHaar_eq_radialAverage [Nontrivial E] {f : E → ℂ} (hf : Continuous f)
    (y : E) :
    ∫ Q : unitary (E →L[ℝ] E), f ((Q : E →L[ℝ] E) y) ∂ContinuousLinearMap.orthogonalHaar
      = radialAverage f ‖y‖ := by
  by_cases hy : y = 0
  · subst hy
    simp [radialAverage]
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  set u : sphere (0 : E) 1 := ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hny]⟩ with hu
  have hyu : y = ‖y‖ • (u : E) := by
    simp only [hu, smul_smul, mul_inv_cancel₀ hny, one_smul]
  have hQ : ∀ Q : unitary (E →L[ℝ] E),
      (Q : E →L[ℝ] E) y = ‖y‖ • ((sphereAct Q u : sphere (0 : E) 1) : E) := by
    intro Q
    rw [coe_sphereAct, ← map_smul, ← hyu]
  have hcont : Continuous fun v : sphere (0 : E) 1 => f (‖y‖ • (v : E)) :=
    hf.comp (continuous_const.smul continuous_subtype_val)
  simp_rw [hQ]
  rw [radialAverage, boundaryMeasure_eq_sphereOrbitMeasure u, sphereOrbitMeasure,
    integral_map (continuous_sphereAct_left u).measurable.aemeasurable hcont.aestronglyMeasurable]

/-! ## The boundary average of the Helgason--Fourier transform -/

theorem measurable_helgasonFourier_kernel (f : E → ℂ) (hf : Measurable f) (lam : ℝ) :
    Measurable fun p : E × sphere (0 : E) 1 =>
      f p.1 * SymmetricSpace.horosphericalCharacter (rho E) (-lam) (boundaryDistance p.1 p.2) := by
  refine (hf.comp measurable_fst).mul ?_
  refine (continuous_horosphericalCharacter (rho E) (-lam)).measurable.comp ?_
  have h : Measurable fun p : E × sphere (0 : E) 1 => poissonKernel p.1 (p.2 : E) := by
    unfold poissonKernel
    exact (measurable_const.sub ((measurable_norm.comp measurable_fst).pow_const 2)).div
      ((measurable_fst.sub (measurable_subtype_coe.comp measurable_snd)).norm.pow_const 2)
  exact h.log

/-- The Helgason--Fourier transform of a measurable function is a measurable function of the
boundary point. -/
theorem measurable_helgasonFourier (f : E → ℂ) (hf : Measurable f) (lam : ℝ) :
    Measurable fun u : sphere (0 : E) 1 => helgasonFourier f lam u := by
  have h := (measurable_helgasonFourier_kernel f hf lam).stronglyMeasurable.integral_prod_left'
    (μ := invariantMeasure E)
  exact h.measurable

/-- Rotating the boundary point of the Helgason--Fourier transform rotates the function:
`f̂(λ, Qe) = (f ∘ Q)^(λ, e)`. -/
theorem helgasonFourier_sphereAct (f : E → ℂ) (lam : ℝ) (Q : unitary (E →L[ℝ] E))
    (u : sphere (0 : E) 1) :
    helgasonFourier f lam (sphereAct Q u)
      = helgasonFourier (fun x => f ((Q : E →L[ℝ] E) x)) lam u := by
  set R : E ≃ₗᵢ[ℝ] E := Unitary.linearIsometryEquiv Q with hR
  rw [helgasonFourier_eq, helgasonFourier_eq, ← integral_invariantMeasure_comp_isometryEquiv R]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h2 : boundaryDistance (R x) (sphereAct Q u) = boundaryDistance x u :=
    boundaryDistance_sphereAct Q x u
  simp only [h2]
  rfl

/-- **The boundary average of the Helgason--Fourier transform is the transform of the
radialization**: for a continuous `f` bounded by `C` and vanishing outside `closedBall 0 r₁`,
`r₁ < 1`, and any boundary point `e`,

`∫_{𝕊^{m-1}} f̂(λ,u) du = (f° ∘ ‖·‖)^(λ, e)`.

The boundary measure is the orbit measure of `e` under `O(m)`, so the left side is
`∫_{O(m)} f̂(λ, Qe) dQ = ∫_{O(m)} (f ∘ Q)^(λ, e) dQ`; Fubini and
`HyperbolicSpace.integral_orthogonalHaar_eq_radialAverage` finish. -/
theorem integral_helgasonFourier_boundaryMeasure [Nontrivial E] {f : E → ℂ} (hf : Continuous f)
    {C r₁ : ℝ} (hr₀ : 0 ≤ r₁) (hr₁ : r₁ < 1) (hC : ∀ x, ‖f x‖ ≤ C)
    (hsupp : ∀ x, r₁ < ‖x‖ → f x = 0) {e : E} (he : ‖e‖ = 1) (lam : ℝ) :
    ∫ u : sphere (0 : E) 1, helgasonFourier f lam u ∂(boundaryMeasure E)
      = helgasonFourier (fun y => radialAverage f ‖y‖) lam ⟨e, mem_sphere_zero_iff_norm.2 he⟩ := by
  set ê : sphere (0 : E) 1 := ⟨e, mem_sphere_zero_iff_norm.2 he⟩ with hê
  set M : ℝ := (((1 - r₁)⁻¹) ^ 2) ^ (rho E) with hM
  -- the integrand on the product `O(m) × E`
  set F : unitary (E →L[ℝ] E) × E → ℂ := fun p => f ((p.1 : E →L[ℝ] E) p.2) *
    SymmetricSpace.horosphericalCharacter (rho E) (-lam) (compositeDistance p.2 e) with hF
  have hcontQ : Continuous fun p : unitary (E →L[ℝ] E) × E => (p.1 : E →L[ℝ] E) p.2 :=
    isBoundedBilinearMap_apply.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hmeasK : Measurable fun x : E =>
      SymmetricSpace.horosphericalCharacter (rho E) (-lam) (compositeDistance x e) :=
    measurable_horosphericalCharacter_compositeDistance_left _ _ e
  have hFmeas : AEStronglyMeasurable F
      (ContinuousLinearMap.orthogonalHaar.prod (invariantMeasure E)) :=
    ((hf.comp hcontQ).measurable.mul (hmeasK.comp measurable_snd)).aestronglyMeasurable
  have hbound : ∀ p : unitary (E →L[ℝ] E) × E,
      ‖F p‖ ≤ (closedBall (0 : E) r₁).indicator (fun _ => C * M) p.2 := by
    rintro ⟨Q, x⟩
    by_cases hx : x ∈ closedBall (0 : E) r₁
    · rw [indicator_of_mem hx, hF]
      simp only [norm_mul]
      have hx' : ‖x‖ ≤ r₁ := mem_closedBall_zero_iff.1 hx
      have h0C : 0 ≤ C := le_trans (norm_nonneg _) (hC x)
      exact mul_le_mul (hC _) (norm_horosphericalCharacter_compositeDistance_le (-lam) hx' hr₁ he)
        (norm_nonneg _) h0C
    · have hx' : r₁ < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
      have hQx : r₁ < ‖(Q : E →L[ℝ] E) x‖ := by
        rwa [(Q : E →L[ℝ] E).norm_map_of_mem_unitary Q.property]
      rw [indicator_of_notMem hx, hF]
      simp [hsupp _ hQx]
  have hind : Integrable ((closedBall (0 : E) r₁).indicator fun _ : E => C * M)
      (invariantMeasure E) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (invariantMeasure_closedBall_lt_top hr₀ hr₁).ne)
  have hFint : Integrable F (ContinuousLinearMap.orthogonalHaar.prod (invariantMeasure E)) := by
    have h := (integrable_const (1 : ℝ)).mul_prod
      (μ := (ContinuousLinearMap.orthogonalHaar : Measure (unitary (E →L[ℝ] E)))) hind
    simp only [one_mul] at h
    exact h.mono' hFmeas (Eventually.of_forall hbound)
  -- the boundary average as an integral over the group
  have hmeasF : AEStronglyMeasurable (fun u : sphere (0 : E) 1 => helgasonFourier f lam u)
      (Measure.map (fun Q : unitary (E →L[ℝ] E) => sphereAct Q ê)
        ContinuousLinearMap.orthogonalHaar) :=
    (measurable_helgasonFourier f hf.measurable lam).aestronglyMeasurable
  calc ∫ u : sphere (0 : E) 1, helgasonFourier f lam u ∂(boundaryMeasure E)
      = ∫ Q : unitary (E →L[ℝ] E), helgasonFourier f lam (sphereAct Q ê)
          ∂ContinuousLinearMap.orthogonalHaar := by
        rw [boundaryMeasure_eq_sphereOrbitMeasure ê, sphereOrbitMeasure,
          integral_map (continuous_sphereAct_left ê).measurable.aemeasurable hmeasF]
    _ = ∫ Q : unitary (E →L[ℝ] E), (∫ x : E, F (Q, x) ∂(invariantMeasure E))
          ∂ContinuousLinearMap.orthogonalHaar := by
        refine integral_congr_ae (Eventually.of_forall fun Q => ?_)
        beta_reduce
        rw [helgasonFourier_sphereAct, helgasonFourier_eq]
        rfl
    _ = ∫ x : E, (∫ Q : unitary (E →L[ℝ] E), F (Q, x) ∂ContinuousLinearMap.orthogonalHaar)
          ∂(invariantMeasure E) :=
        integral_integral_swap hFint
    _ = ∫ x : E, radialAverage f ‖x‖ *
          SymmetricSpace.horosphericalCharacter (rho E) (-lam) (compositeDistance x e)
          ∂(invariantMeasure E) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hF]
        rw [integral_mul_const, integral_orthogonalHaar_eq_radialAverage hf x]
    _ = helgasonFourier (fun y => radialAverage f ‖y‖) lam ê := rfl

end HyperbolicSpace

end

end
