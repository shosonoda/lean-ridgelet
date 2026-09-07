/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda, Claude
-/
module

public import LeanRidgelet.ToMathlib.FourierPlancherel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Convolution with a quadratic chirp is unitary up to a constant

This file is a Mathlib upstream candidate and depends on the rest of the `LeanRidgelet` project
only through the Plancherel bridge `MeasureTheory.Integrable.lintegral_enorm_fourier_sq`, itself an
upstream candidate.

For a self-adjoint invertible `A` on a finite-dimensional real inner product space `E` of
dimension `m` and a real `α ≠ 0`, the *quadratic chirp* is `y ↦ exp(i α ⟪y, A y⟫)`.  Convolution
with it is, up to the constant `π^m / (|α|^m |det A|)`, an isometry of `L²`: this is the
unitarity of the Fresnel transform.  The proof needs no Fresnel integral.  Expanding the square,

`exp(i α ⟪x - y, A (x - y)⟫) = exp(i α ⟪x, A x⟫) · exp(-2 i α ⟪y, A x⟫) · exp(i α ⟪y, A y⟫)`,

so the convolution at `x` is a unit phase times the Fourier transform of the chirped function
`y ↦ f(y) exp(i α ⟪y, A y⟫)` at the frequency `(α / π) A x`; Plancherel and the linear change of
variables `x ↦ (α / π) A x` do the rest.

The identity matters for a reconstruction constant computed by a Fourier multiplier: the modulus of
the Fourier transform of a chirp does not depend on the frequency, so pairing against level shifts
of a quadratic profile produces a multiplier that is *constant* in the frequency.

## Main results

* `MeasureTheory.integral_mul_cexp_quadratic_eq`: the pointwise identity above.
* `MeasureTheory.lintegral_enorm_integral_mul_cexp_quadratic_sq`: the `L²` identity, for
  `f ∈ L¹ ∩ L²`.
* `MeasureTheory.integral_integral_mul_cexp_quadratic_mul_conj`: its polarized form, the `L²`
  inner product of the chirp convolutions of two functions in `L¹ ∩ L²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform Complex
open scoped InnerProductSpace ENNReal Real ComplexConjugate

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Expansion of the quadratic form of a self-adjoint operator at a difference. -/
theorem inner_sub_selfAdjoint_sub (A : E →L[ℝ] E) (hA : IsSelfAdjoint A) (x y : E) :
    ⟪x - y, A (x - y)⟫_ℝ = ⟪x, A x⟫_ℝ - 2 * ⟪y, A x⟫_ℝ + ⟪y, A y⟫_ℝ := by
  have hsym : ⟪x, A y⟫_ℝ = ⟪y, A x⟫_ℝ := by
    have h : ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA x y
    rw [← h, real_inner_comm]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym]
  ring

variable [MeasurableSpace E] [BorelSpace E]

/-- **The chirp convolution is a phase times a Fourier transform.**  At `x`, the convolution of
`f` with the quadratic chirp `y ↦ exp(i α ⟪y, A y⟫)` is `exp(i α ⟪x, A x⟫)` times the Fourier
transform of the chirped function `y ↦ f(y) exp(i α ⟪y, A y⟫)` at the frequency `(α / π) A x`. -/
theorem integral_mul_cexp_quadratic_eq (A : E →L[ℝ] E) (hA : IsSelfAdjoint A) (α : ℝ)
    (f : E → ℂ) (x : E) :
    ∫ y, f y * cexp ((α * ⟪x - y, A (x - y)⟫_ℝ : ℝ) * I) =
      cexp ((α * ⟪x, A x⟫_ℝ : ℝ) * I) *
        𝓕 (fun y ↦ f y * cexp ((α * ⟪y, A y⟫_ℝ : ℝ) * I)) ((α / π) • A x) := by
  rw [Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul, real_inner_smul_right]
  rw [inner_sub_selfAdjoint_sub A hA]
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hfreq : (-2 * π * (α / π * ⟪y, A x⟫_ℝ) : ℝ) = -(2 * (α * ⟪y, A x⟫_ℝ)) := by
    field_simp
  rw [hfreq]
  have hd : (((α * (⟪x, A x⟫_ℝ - 2 * ⟪y, A x⟫_ℝ + ⟪y, A y⟫_ℝ) : ℝ) : ℂ) * I) =
      ((α * ⟪x, A x⟫_ℝ : ℝ) : ℂ) * I + ((-(2 * (α * ⟪y, A x⟫_ℝ)) : ℝ) : ℂ) * I +
        ((α * ⟪y, A y⟫_ℝ : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [hd, Complex.exp_add, Complex.exp_add]
  ring

/-- **Convolution with a quadratic chirp is unitary up to a constant.**  For `f ∈ L¹ ∩ L²`,
`∫ ‖∫ f(y) exp(i α ⟪x - y, A (x - y)⟫) dy‖² dx = π^m / (|α|^m |det A|) · ∫ ‖f‖²`, where `m` is the
dimension.  In particular the left side does not depend on anything but the `L²` norm of `f`. -/
theorem lintegral_enorm_integral_mul_cexp_quadratic_sq (A : E →L[ℝ] E) (hA : IsSelfAdjoint A)
    (hdet : A.det ≠ 0) {α : ℝ} (hα : α ≠ 0) {f : E → ℂ} (hf : Integrable f)
    (h2 : MemLp f 2 volume) :
    ∫⁻ x, ‖∫ y, f y * cexp ((α * ⟪x - y, A (x - y)⟫_ℝ : ℝ) * I)‖ₑ ^ 2 =
      ENNReal.ofReal (π ^ Module.finrank ℝ E / (|α| ^ Module.finrank ℝ E * |A.det|)) *
        ∫⁻ y, ‖f y‖ₑ ^ 2 := by
  set h : E → ℂ := fun y ↦ f y * cexp ((α * ⟪y, A y⟫_ℝ : ℝ) * I) with hh
  have hcont : Continuous fun y : E ↦ cexp ((α * ⟪y, A y⟫_ℝ : ℝ) * I) := by fun_prop
  have hnorm : ∀ y, ‖h y‖ = ‖f y‖ := fun y ↦ by
    have h1 : ‖cexp ((α * ⟪y, A y⟫_ℝ : ℝ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    simp only [hh, norm_mul, h1, mul_one]
  have hmeas : AEStronglyMeasurable h volume :=
    hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have hh1 : Integrable h := hf.mono hmeas (Filter.Eventually.of_forall fun y ↦ (hnorm y).le)
  have hh2 : MemLp h 2 volume :=
    h2.of_le hmeas (Filter.Eventually.of_forall fun y ↦ (hnorm y).le)
  set L : E →ₗ[ℝ] E := (α / π) • (A : E →ₗ[ℝ] E) with hL
  have hLdet : LinearMap.det L = (α / π) ^ Module.finrank ℝ E * A.det := by
    rw [hL, LinearMap.det_smul]
  have hLdet0 : LinearMap.det L ≠ 0 := by
    rw [hLdet]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero hα Real.pi_ne_zero)) hdet
  have hLmeas : Measurable L := L.continuous_of_finiteDimensional.measurable
  have hG : Measurable fun ξ : E ↦ ‖𝓕 h ξ‖ₑ ^ 2 := by
    have hc : Continuous (𝓕 h) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by exact continuous_inner) hh1
    exact hc.measurable.enorm.pow_const 2
  have hpt : ∀ x, ‖∫ y, f y * cexp ((α * ⟪x - y, A (x - y)⟫_ℝ : ℝ) * I)‖ₑ ^ 2 =
      ‖𝓕 h (L x)‖ₑ ^ 2 := by
    intro x
    rw [integral_mul_cexp_quadratic_eq A hA, enorm_mul, ← ofReal_norm,
      Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one, one_mul]
    rfl
  have hconst : |(LinearMap.det L)⁻¹| =
      π ^ Module.finrank ℝ E / (|α| ^ Module.finrank ℝ E * |A.det|) := by
    rw [hLdet, abs_inv, abs_mul, abs_pow, abs_div, abs_of_pos Real.pi_pos, div_pow]
    field_simp
  calc ∫⁻ x, ‖∫ y, f y * cexp ((α * ⟪x - y, A (x - y)⟫_ℝ : ℝ) * I)‖ₑ ^ 2
      = ∫⁻ x, ‖𝓕 h (L x)‖ₑ ^ 2 := lintegral_congr hpt
    _ = ∫⁻ ξ, ‖𝓕 h ξ‖ₑ ^ 2 ∂(volume.map L) := (lintegral_map hG hLmeas).symm
    _ = ENNReal.ofReal |(LinearMap.det L)⁻¹| * ∫⁻ ξ, ‖𝓕 h ξ‖ₑ ^ 2 := by
        rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hLdet0, lintegral_smul_measure,
          smul_eq_mul]
    _ = ENNReal.ofReal |(LinearMap.det L)⁻¹| * ∫⁻ y, ‖h y‖ₑ ^ 2 := by
        rw [hh1.lintegral_enorm_fourier_sq hh2]
    _ = ENNReal.ofReal (π ^ Module.finrank ℝ E / (|α| ^ Module.finrank ℝ E * |A.det|)) *
        ∫⁻ y, ‖f y‖ₑ ^ 2 := by
        rw [hconst]
        congr 1
        refine lintegral_congr fun y ↦ ?_
        rw [← ofReal_norm, hnorm, ofReal_norm]

/-- **The polarized chirp identity.**  For `f, h ∈ L¹ ∩ L²` and `α ≠ 0`,
`∫ (∫ f(y) e^{iα⟪x-y,A(x-y)⟫} dy) conj(∫ h(y) e^{iα⟪x-y,A(x-y)⟫} dy) dx
  = π^m / (|α|^m |det A|) · ∫ f conj h`.
The two unit phases cancel, and Parseval with the same linear change of variables as in
`MeasureTheory.lintegral_enorm_integral_mul_cexp_quadratic_sq` finishes; no polarization identity
is invoked. -/
theorem integral_integral_mul_cexp_quadratic_mul_conj (A : E →L[ℝ] E) (hA : IsSelfAdjoint A)
    (hdet : A.det ≠ 0) {α : ℝ} (hα : α ≠ 0) {f h : E → ℂ} (hf : Integrable f)
    (hf2 : MemLp f 2 volume) (hh : Integrable h) (hh2 : MemLp h 2 volume) :
    ∫ x, (∫ y, f y * cexp ((α * ⟪x - y, A (x - y)⟫_ℝ : ℝ) * I)) *
        conj (∫ y, h y * cexp ((α * ⟪x - y, A (x - y)⟫_ℝ : ℝ) * I)) =
      ((π ^ Module.finrank ℝ E / (|α| ^ Module.finrank ℝ E * |A.det|) : ℝ) : ℂ) *
        ∫ y, f y * conj (h y) := by
  set chirp : E → ℂ := fun y ↦ cexp ((α * ⟪y, A y⟫_ℝ : ℝ) * I) with hchirp
  have hcont : Continuous chirp := by fun_prop
  have hunit : ∀ y, ‖chirp y‖ = 1 := fun y ↦ Complex.norm_exp_ofReal_mul_I _
  have hmulconj : ∀ y, chirp y * conj (chirp y) = 1 := fun y ↦ by
    rw [RCLike.mul_conj, hunit]; simp
  set f' : E → ℂ := fun y ↦ f y * chirp y with hf'
  set h' : E → ℂ := fun y ↦ h y * chirp y with hh'
  have hnormf : ∀ y, ‖f' y‖ = ‖f y‖ := fun y ↦ by simp only [hf', norm_mul, hunit, mul_one]
  have hnormh : ∀ y, ‖h' y‖ = ‖h y‖ := fun y ↦ by simp only [hh', norm_mul, hunit, mul_one]
  have hf'm : AEStronglyMeasurable f' volume :=
    hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have hh'm : AEStronglyMeasurable h' volume :=
    hh.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have hf'1 : Integrable f' := hf.mono hf'm (Filter.Eventually.of_forall fun y ↦ (hnormf y).le)
  have hf'2 : MemLp f' 2 volume :=
    hf2.of_le hf'm (Filter.Eventually.of_forall fun y ↦ (hnormf y).le)
  have hh'1 : Integrable h' := hh.mono hh'm (Filter.Eventually.of_forall fun y ↦ (hnormh y).le)
  have hh'2 : MemLp h' 2 volume :=
    hh2.of_le hh'm (Filter.Eventually.of_forall fun y ↦ (hnormh y).le)
  set L : E →ₗ[ℝ] E := (α / π) • (A : E →ₗ[ℝ] E) with hL
  have hLdet : LinearMap.det L = (α / π) ^ Module.finrank ℝ E * A.det := by
    rw [hL, LinearMap.det_smul]
  have hLdet0 : LinearMap.det L ≠ 0 := by
    rw [hLdet]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero hα Real.pi_ne_zero)) hdet
  have hLmeas : Measurable L := L.continuous_of_finiteDimensional.measurable
  have hcf : Continuous (𝓕 f') :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hf'1
  have hch : Continuous (𝓕 h') :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hh'1
  have hpt : ∀ x, (∫ y, f y * cexp ((α * ⟪x - y, A (x - y)⟫_ℝ : ℝ) * I)) *
      conj (∫ y, h y * cexp ((α * ⟪x - y, A (x - y)⟫_ℝ : ℝ) * I)) =
      𝓕 f' (L x) * conj (𝓕 h' (L x)) := by
    intro x
    rw [integral_mul_cexp_quadratic_eq A hA, integral_mul_cexp_quadratic_eq A hA, map_mul]
    have hx := hmulconj x
    simp only [hchirp] at hx
    change (chirp x * 𝓕 f' (L x)) * (conj (chirp x) * conj (𝓕 h' (L x))) =
      𝓕 f' (L x) * conj (𝓕 h' (L x))
    calc (chirp x * 𝓕 f' (L x)) * (conj (chirp x) * conj (𝓕 h' (L x)))
        = (chirp x * conj (chirp x)) * (𝓕 f' (L x) * conj (𝓕 h' (L x))) := by ring
      _ = 𝓕 f' (L x) * conj (𝓕 h' (L x)) := by rw [hmulconj, one_mul]
  have hconst : |(LinearMap.det L)⁻¹| =
      π ^ Module.finrank ℝ E / (|α| ^ Module.finrank ℝ E * |A.det|) := by
    rw [hLdet, abs_inv, abs_mul, abs_pow, abs_div, abs_of_pos Real.pi_pos, div_pow]
    field_simp
  calc ∫ x, (∫ y, f y * cexp ((α * ⟪x - y, A (x - y)⟫_ℝ : ℝ) * I)) *
        conj (∫ y, h y * cexp ((α * ⟪x - y, A (x - y)⟫_ℝ : ℝ) * I))
      = ∫ x, 𝓕 f' (L x) * conj (𝓕 h' (L x)) := integral_congr_ae (.of_forall hpt)
    _ = ∫ ξ, 𝓕 f' ξ * conj (𝓕 h' ξ) ∂(volume.map L) := by
        rw [integral_map hLmeas.aemeasurable]
        exact (hcf.mul (RCLike.continuous_conj.comp hch)).aestronglyMeasurable
    _ = ((|(LinearMap.det L)⁻¹| : ℝ) : ℂ) * ∫ ξ, 𝓕 f' ξ * conj (𝓕 h' ξ) := by
        rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hLdet0, integral_smul_measure,
          ENNReal.toReal_ofReal (abs_nonneg _), Complex.real_smul]
    _ = ((|(LinearMap.det L)⁻¹| : ℝ) : ℂ) * ∫ y, f' y * conj (h' y) := by
        rw [hf'1.integral_fourier_mul_conj_fourier hf'2 hh'1 hh'2]
    _ = ((π ^ Module.finrank ℝ E / (|α| ^ Module.finrank ℝ E * |A.det|) : ℝ) : ℂ) *
        ∫ y, f y * conj (h y) := by
        rw [hconst]
        congr 1
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp only [hf', hh', map_mul]
        calc f y * chirp y * (conj (h y) * conj (chirp y))
            = (chirp y * conj (chirp y)) * (f y * conj (h y)) := by ring
          _ = f y * conj (h y) := by rw [hmulconj, one_mul]

end MeasureTheory
