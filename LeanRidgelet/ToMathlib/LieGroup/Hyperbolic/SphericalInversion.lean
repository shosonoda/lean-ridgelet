/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda, Claude
-/
module

public import LeanRidgelet.ToMathlib.FourierSecondMoment
public import LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.AbelRadial
public import LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.RadialAverage

/-!
# The Helgason--Fourier inversion formula on `ℍ³` at the origin

This file is a Mathlib upstream candidate and has no dependencies on the rest of the
`LeanRidgelet` project.

The three inputs of the inversion formula for `ℍ³` meet here, at the origin of the ball:

* the boundary average of the Helgason--Fourier transform is the transform of the radialization
  `f°` of `f` (`LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.RadialAverage`), and that transform is
  the one-dimensional Fourier transform of the Abel transform `𝒜(f° ∘ ‖·‖)`
  (`LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.AbelTransform`);
* on `ℍ³` the Plancherel density is `(|W| |c(λ)|²)^{-1} = λ²/(|W| π²)`
  (`LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.CFunction`);
* the second moment of a one-dimensional Fourier transform is the second derivative at the origin,
  `∫ λ² ĝ(λ) dλ = -2π g''(0)` (`LeanRidgelet.ToMathlib.FourierSecondMoment`), and the Abel transform
  of a radial function on `ℍ³` has `(𝒜(f° ∘ ‖·‖))''(0) = -2π f(0)`
  (`LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.AbelRadial`).

Putting them together,

`∫_ℝ (λ²/(|W|π²)) ∫_{𝕊²} f̂(λ,u) du dλ = (|W| π²)^{-1} · (-2π) · (-2π f(0)) = (4/|W|) f(0)`,

so **the inversion formula holds at the origin with `|W| = 4`** in the normalization of this
development (`dλ` Lebesgue on `ℝ`, `dn` Lebesgue on `e^⊥`, boundary measure of mass one,
`c(λ) = π/(iλ)`). This is the constant derived, not copied: with the Weyl group order `|W| = 2`
one would have to renormalize `c` by `1/√2`, equivalently `dn̄` by `1/2`. The test functions are
the smooth compactly supported functions on the ball, the class the classical theorem is stated for.

What is not here is the transport of the formula from the origin to the other points of the ball,
which needs the quasi-invariance of the boundary measure under the Möbius transformations.

## Main results

* `HyperbolicSpace.exists_lt_one_forall_eq_zero_of_tsupport_subset`: a compactly supported
  function supported in the open ball vanishes outside a smaller closed ball.
* `HyperbolicSpace.helgasonInversionIntegral_zero_of_finrank_eq_three`: **the Helgason--Fourier
  inversion formula on `ℍ³` at the origin, with `|W| = 4`.**
* `HyperbolicSpace.integral_sq_mul_integral_helgasonFourier_of_finrank_eq_three`: the same in the
  form `∫ λ² ∫ f̂(λ,u) du dλ = 4π² f(0)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter

namespace HyperbolicSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A compactly supported function whose support lies in the open unit ball vanishes outside a
closed ball of some radius `r₁ < 1`. -/
theorem exists_lt_one_forall_eq_zero_of_tsupport_subset {f : E → ℂ} (hsupp : HasCompactSupport f)
    (hball : tsupport f ⊆ poincareBall E) :
    ∃ r₁ : ℝ, 0 ≤ r₁ ∧ r₁ < 1 ∧ ∀ x, r₁ < ‖x‖ → f x = 0 := by
  by_cases hne : (tsupport f).Nonempty
  · obtain ⟨x₀, hx₀, hmax⟩ := hsupp.exists_isMaxOn hne continuous_norm.continuousOn
    have hx₀1 : ‖x₀‖ < 1 := mem_ball_zero_iff.1 (hball hx₀)
    refine ⟨‖x₀‖, norm_nonneg _, hx₀1, fun x hx => ?_⟩
    by_contra h
    have hxs : x ∈ tsupport f := subset_tsupport f h
    exact absurd (hmax hxs) (not_le.2 hx)
  · refine ⟨0, le_rfl, one_pos, fun x _ => ?_⟩
    rw [not_nonempty_iff_eq_empty] at hne
    exact image_eq_zero_of_notMem_tsupport (by simp [hne])

/-- **The Helgason--Fourier inversion formula on `ℍ³` at the origin.** For a smooth compactly
supported `f` on the ball,

`∫_ℝ ∫_{𝕊²} f̂(λ,u) (4 |c(λ)|²)^{-1} e^{(iλ+ϱ)⟨0,u⟩} du dλ = f(0)`,

with `c(λ) = π/(iλ)` the `c`-function of this development, so that the density is `λ²/(4π²)`.
The Weyl group order in this normalization is `|W| = 4`. -/
theorem helgasonInversionIntegral_zero_of_finrank_eq_three (h3 : Module.finrank ℝ E = 3)
    {f : E → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hsupp : HasCompactSupport f)
    (hball : tsupport f ⊆ poincareBall E) :
    SymmetricSpace.helgasonInversionIntegral (volume : Measure ℝ) (boundaryMeasure E)
      boundaryDistance (rho E) (helgasonFourier f)
      (SymmetricSpace.plancherelDensity 4 fun t : ℝ => cFunction E t) 0 = f 0 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [h3]; norm_num)
  obtain ⟨r₁, hr₀, hr₁, hsupp'⟩ := exists_lt_one_forall_eq_zero_of_tsupport_subset hsupp hball
  obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hsupp
  -- a boundary point
  obtain ⟨v, hv⟩ : ∃ v : E, v ≠ 0 := exists_ne 0
  set e : E := ‖v‖⁻¹ • v with he_def
  have he : ‖e‖ = 1 := by
    rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  set ê : sphere (0 : E) 1 := ⟨e, mem_sphere_zero_iff_norm.2 he⟩ with hê
  -- the radialization and its Abel transform
  set F₀ : ℝ → ℂ := radialAverage f with hF₀
  have hF₀c : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₀ := contDiff_radialAverage hf
  have heven : ∀ r, F₀ (-r) = F₀ r := radialAverage_neg f
  have hF₀supp : ∀ r, r₁ < |r| → F₀ r = 0 := fun r hr => radialAverage_eq_zero_of_lt hsupp' hr
  have hF₀0 : F₀ 0 = f 0 := radialAverage_zero f
  have hF₀C : ∀ r, ‖F₀ r‖ ≤ C := norm_radialAverage_le f hC
  set H : ℝ → ℂ := abelTransform e fun x => F₀ ‖x‖ with hH
  have hHc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H :=
    contDiff_abelTransform_radial h3 he hF₀c heven hr₀ hr₁ hF₀supp
  have hHs : HasCompactSupport H := hasCompactSupport_abelTransform_radial h3 he hr₀ hr₁ hF₀supp
  have hH'' : deriv (deriv H) 0 = -(2 * Real.pi) * F₀ 0 :=
    deriv_deriv_abelTransform_radial_zero h3 he hF₀c heven hr₀ hr₁ hF₀supp
  -- the integrability of the radialization against the Helgason--Fourier kernel
  have hradsupp : ∀ x : E, r₁ < ‖x‖ → F₀ ‖x‖ = 0 := fun x hx =>
    hF₀supp _ (by rwa [abs_of_nonneg (norm_nonneg x)])
  have hint : ∀ lam : ℝ, Integrable (fun x => F₀ ‖x‖ *
      SymmetricSpace.horosphericalCharacter (rho E) (-lam) (compositeDistance x e))
      (invariantMeasure E) := fun lam =>
    integrable_mul_horosphericalCharacter_compositeDistance
      ((continuous_radialAverage hf.continuous).comp continuous_norm).measurable hr₀ hr₁
      (fun x => hF₀C _) hradsupp he (-lam)
  -- the boundary average at each frequency is the Fourier transform of the Abel transform
  have hinner : ∀ lam : ℝ,
      ∫ u : sphere (0 : E) 1, helgasonFourier f lam u ∂(boundaryMeasure E)
        = ∫ t : ℝ, Complex.exp (-(Complex.I * lam * t)) * H t := by
    intro lam
    rw [integral_helgasonFourier_boundaryMeasure hf.continuous hr₀ hr₁ hC hsupp' he lam,
      helgasonFourier_eq_integral_abelTransform he _ lam (hint lam)]
  -- almost every frequency is nonzero
  have hae : ∀ᵐ lam : ℝ ∂volume, lam ≠ 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with lam hlam
    simpa using hlam
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  calc SymmetricSpace.helgasonInversionIntegral (volume : Measure ℝ) (boundaryMeasure E)
        boundaryDistance (rho E) (helgasonFourier f)
        (SymmetricSpace.plancherelDensity 4 fun t : ℝ => cFunction E t) 0
      = ∫ lam : ℝ, ((4 * Real.pi ^ 2)⁻¹ : ℂ) *
          ((lam : ℂ) ^ 2 * ∫ t : ℝ, Complex.exp (-(Complex.I * lam * t)) * H t) := by
        simp only [SymmetricSpace.helgasonInversionIntegral]
        refine integral_congr_ae (hae.mono fun lam hlam => ?_)
        simp only [boundaryDistance_origin, SymmetricSpace.horosphericalCharacter_zero_right,
          mul_one]
        rw [integral_mul_const, hinner lam,
          plancherelDensity_cFunction_of_finrank_eq_three E h3 4 hlam]
        push_cast
        ring
    _ = ((4 * Real.pi ^ 2)⁻¹ : ℂ) * (-(2 * Real.pi) * deriv (deriv H) 0) := by
        rw [integral_const_mul, Real.integral_sq_mul_integral_exp_neg_I_mul_mul hHc hHs]
    _ = f 0 := by
        rw [hH'', hF₀0]
        field_simp
        ring

/-- The inversion formula at the origin in its bare form: for a smooth compactly supported `f` on
`ℍ³`, `∫_ℝ λ² ∫_{𝕊²} f̂(λ,u) du dλ = 4π² f(0)`. -/
theorem integral_sq_mul_integral_helgasonFourier_of_finrank_eq_three (h3 : Module.finrank ℝ E = 3)
    {f : E → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hsupp : HasCompactSupport f)
    (hball : tsupport f ⊆ poincareBall E) :
    ∫ lam : ℝ, (lam : ℂ) ^ 2 * ∫ u : sphere (0 : E) 1, helgasonFourier f lam u ∂(boundaryMeasure E)
      = 4 * Real.pi ^ 2 * f 0 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [h3]; norm_num)
  have h := helgasonInversionIntegral_zero_of_finrank_eq_three h3 hf hsupp hball
  have hae : ∀ᵐ lam : ℝ ∂volume, lam ≠ 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with lam hlam
    simpa using hlam
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hrw : SymmetricSpace.helgasonInversionIntegral (volume : Measure ℝ) (boundaryMeasure E)
      boundaryDistance (rho E) (helgasonFourier f)
      (SymmetricSpace.plancherelDensity 4 fun t : ℝ => cFunction E t) 0
      = ((4 * Real.pi ^ 2)⁻¹ : ℂ) * ∫ lam : ℝ, (lam : ℂ) ^ 2 *
          ∫ u : sphere (0 : E) 1, helgasonFourier f lam u ∂(boundaryMeasure E) := by
    rw [← integral_const_mul]
    simp only [SymmetricSpace.helgasonInversionIntegral]
    refine integral_congr_ae (hae.mono fun lam hlam => ?_)
    simp only [boundaryDistance_origin, SymmetricSpace.horosphericalCharacter_zero_right, mul_one]
    rw [integral_mul_const, plancherelDensity_cFunction_of_finrank_eq_three E h3 4 hlam]
    push_cast
    ring
  rw [hrw] at h
  have h4 : (4 * Real.pi ^ 2 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)
  calc ∫ lam : ℝ, (lam : ℂ) ^ 2 *
        ∫ u : sphere (0 : E) 1, helgasonFourier f lam u ∂(boundaryMeasure E)
      = (4 * Real.pi ^ 2) * (((4 * Real.pi ^ 2)⁻¹ : ℂ) * ∫ lam : ℝ, (lam : ℂ) ^ 2 *
          ∫ u : sphere (0 : E) 1, helgasonFourier f lam u ∂(boundaryMeasure E)) := by
        rw [← mul_assoc, mul_inv_cancel₀ h4, one_mul]
    _ = 4 * Real.pi ^ 2 * f 0 := by rw [h]

end HyperbolicSpace

end

end
