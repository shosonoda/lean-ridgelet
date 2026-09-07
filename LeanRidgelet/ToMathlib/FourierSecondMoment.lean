/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda, Claude
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion

/-!
# The second moment of the Fourier transform is the second derivative at the origin

This file is a Mathlib upstream candidate and has no dependencies on the rest of the
`LeanRidgelet` project.

For a smooth compactly supported `g : ℝ → ℂ`, Fourier inversion at the origin reads
`g(0) = ∫ 𝓕g(w) dw`; differentiating twice under the integral — or, equivalently, applying the
same identity to `g''` and using `𝓕(g'') = (2πiw)² 𝓕g` — gives the *second moment* form

`∫_ℝ (2πw)² 𝓕g(w) dw = -g''(0)`,   i.e.   `∫_ℝ λ² ĝ(λ) dλ = -2π g''(0)`

for the angular transform `ĝ(λ) = ∫ e^{-iλt} g(t) dt = 𝓕g(λ/2π)`. This is the one-dimensional
Fourier input of the inversion formula for the spherical transform on odd-dimensional hyperbolic
space, where the Plancherel density is a polynomial in the frequency: on `ℍ³` it is a multiple of
`λ²`, and the inversion formula reduces to this identity applied to the Abel transform.

Nothing is assumed beyond smoothness and compact support. The hypotheses of Mathlib's
`Real.fourier_deriv` are integrability of `g`, `g'` and differentiability, all automatic here, and
the integrability of `𝓕(g'')` that Fourier inversion needs comes from the fact that a smooth
compactly supported function is a Schwartz function, whose Fourier transform is again Schwartz.

## Main results

* `Real.integral_exp_neg_I_mul_mul_eq_fourier`: `∫ e^{-iλt} g(t) dt = 𝓕g(λ/2π)`.
* `Real.integral_two_pi_mul_sq_mul_fourier`: `∫ (2πw)² 𝓕g(w) dw = -g''(0)`.
* `Real.integral_sq_mul_integral_exp_neg_I_mul_mul`: `∫ λ² (∫ e^{-iλt} g(t) dt) dλ = -2π g''(0)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped FourierTransform ContDiff

namespace Real

/-- The angular Fourier transform `∫ e^{-iλt} g(t) dt` is Mathlib's `𝓕g` at the rescaled frequency
`λ/2π`. -/
theorem integral_exp_neg_I_mul_mul_eq_fourier (g : ℝ → ℂ) (lam : ℝ) :
    ∫ t : ℝ, Complex.exp (-(Complex.I * lam * t)) * g t = 𝓕 g (lam / (2 * π)) := by
  rw [Real.fourier_real_eq]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [Real.fourierChar_apply, Circle.smul_def, smul_eq_mul]
  congr 2
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

/-- Fourier inversion at the origin, `∫ 𝓕g(w) dw = g(0)`, for a continuous integrable `g` with
integrable Fourier transform. -/
theorem integral_fourier_eq_apply_zero {g : ℝ → ℂ} (hg : Continuous g) (hint : Integrable g)
    (hint' : Integrable (𝓕 g)) : ∫ w : ℝ, 𝓕 g w = g 0 := by
  have h := congrFun (hg.fourierInv_fourier_eq hint hint') 0
  rw [Real.fourierInv_eq_fourier_neg, neg_zero, Real.fourier_real_eq] at h
  simpa using h

/-- The Fourier transform of a smooth compactly supported function is integrable: such a function
is a Schwartz function, and the Fourier transform of a Schwartz function is Schwartz. -/
theorem integrable_fourier_of_hasCompactSupport {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hsupp : HasCompactSupport g) : Integrable (𝓕 g) := by
  set ψ : SchwartzMap ℝ ℂ := hsupp.toSchwartzMap hg with hψ
  have h : Integrable (SchwartzMap.fourierTransformCLM ℂ ψ) volume := SchwartzMap.integrable _
  have hcoe : ⇑(SchwartzMap.fourierTransformCLM ℂ ψ) = 𝓕 g := by
    rw [SchwartzMap.fourierTransformCLM_apply]
    rfl
  rwa [hcoe] at h

/-- **The second moment of the Fourier transform**: for a smooth compactly supported `g : ℝ → ℂ`,
`∫ (2πw)² 𝓕g(w) dw = -g''(0)`. Two applications of `𝓕(g') = 2πiw 𝓕g` turn the integrand into
`-𝓕(g'')`, and Fourier inversion at the origin evaluates its integral. -/
theorem integral_two_pi_mul_sq_mul_fourier {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hsupp : HasCompactSupport g) :
    ∫ w : ℝ, ((2 * π * w : ℝ) : ℂ) ^ 2 * 𝓕 g w = -deriv (deriv g) 0 := by
  have hg_int : Integrable g := hg.continuous.integrable_of_hasCompactSupport hsupp
  have hg_d : Differentiable ℝ g := hg.differentiable (by simp)
  have hg1 : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have hs1 : HasCompactSupport (deriv g) := hsupp.deriv
  have hg1_int : Integrable (deriv g) := hg1.continuous.integrable_of_hasCompactSupport hs1
  have hg1_d : Differentiable ℝ (deriv g) := hg1.differentiable (by simp)
  have hg2 : ContDiff ℝ ∞ (deriv (deriv g)) := (contDiff_infty_iff_deriv.1 hg1).2
  have hs2 : HasCompactSupport (deriv (deriv g)) := hs1.deriv
  have hg2_int : Integrable (deriv (deriv g)) :=
    hg2.continuous.integrable_of_hasCompactSupport hs2
  have hF1 := Real.fourier_deriv hg_int hg_d hg1_int
  have hF2 := Real.fourier_deriv hg1_int hg1_d hg2_int
  have hF2_int : Integrable (𝓕 (deriv (deriv g))) :=
    integrable_fourier_of_hasCompactSupport hg2 hs2
  have h0 : ∫ w : ℝ, 𝓕 (deriv (deriv g)) w = deriv (deriv g) 0 :=
    integral_fourier_eq_apply_zero hg2.continuous hg2_int hF2_int
  calc ∫ w : ℝ, ((2 * π * w : ℝ) : ℂ) ^ 2 * 𝓕 g w
      = ∫ w : ℝ, -(𝓕 (deriv (deriv g)) w) := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        rw [hF2, hF1]
        simp only [smul_eq_mul]
        push_cast
        linear_combination ((4 : ℂ) * π ^ 2 * w ^ 2 * 𝓕 g w) * Complex.I_sq
    _ = -deriv (deriv g) 0 := by rw [integral_neg, h0]

/-- **The second moment in the angular normalization**: for a smooth compactly supported
`g : ℝ → ℂ` and `ĝ(λ) = ∫ e^{-iλt} g(t) dt`,

`∫_ℝ λ² ĝ(λ) dλ = -2π g''(0)`.

The factor `2π` is the Jacobian of the frequency rescaling `λ = 2πw` between the angular and the
Mathlib normalizations. -/
theorem integral_sq_mul_integral_exp_neg_I_mul_mul {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hsupp : HasCompactSupport g) :
    ∫ lam : ℝ, (lam : ℂ) ^ 2 * (∫ t : ℝ, Complex.exp (-(Complex.I * lam * t)) * g t)
      = -(2 * π) * deriv (deriv g) 0 := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hpi' : (2 * π : ℝ) ≠ 0 := hpi.ne'
  calc ∫ lam : ℝ, (lam : ℂ) ^ 2 * (∫ t : ℝ, Complex.exp (-(Complex.I * lam * t)) * g t)
      = ∫ lam : ℝ, ((2 * π * (lam / (2 * π)) : ℝ) : ℂ) ^ 2 * 𝓕 g (lam / (2 * π)) := by
        refine integral_congr_ae (Eventually.of_forall fun lam => ?_)
        beta_reduce
        rw [integral_exp_neg_I_mul_mul_eq_fourier, mul_div_cancel₀ _ hpi']
    _ = |2 * π| • ∫ w : ℝ, ((2 * π * w : ℝ) : ℂ) ^ 2 * 𝓕 g w :=
        MeasureTheory.Measure.integral_comp_div
          (fun w : ℝ => ((2 * π * w : ℝ) : ℂ) ^ 2 * 𝓕 g w) (2 * π)
    _ = -(2 * π) * deriv (deriv g) 0 := by
        rw [integral_two_pi_mul_sq_mul_fourier hg hsupp, abs_of_pos hpi, Complex.real_smul]
        push_cast
        ring

end Real

end

end
