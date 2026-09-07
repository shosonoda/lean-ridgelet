/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda, Claude
-/
module

public import LeanRidgelet.ToMathlib.QuadraticChirp

/-!
# The energy of a level-shifted radial family

This file is a Mathlib upstream candidate; it depends on the rest of the `LeanRidgelet` project
only through the upstream candidates it imports.

Fix a profile `g : ℝ → ℂ`, a scalar function `q : X → ℝ` on a measure space, and a datum
`f : X → ℂ`.  The *level-shift pairing* is

`F(s) = ∫ g(q(y) + s) f(y) dy`,

the pairing of `f` against the family of all level shifts of the composite `g ∘ q`.  Plancherel in
the level `s` turns its energy into a frequency integral against `‖𝓕 g‖²`, with the frequency
profile of `f` along `q` as the weight:

`∫ ‖F(s)‖² ds = ∫ ‖𝓕 g(ζ)‖² ‖∫ f(y) exp(2πi ζ q(y)) dy‖² dζ`

(`MeasureTheory.lintegral_enorm_levelShiftPairing_sq`).  Nothing about `q` is used beyond
measurability.

When `q` is a nondegenerate quadratic form `y ↦ ⟪y - x₀, A (y - x₀)⟫` and the center `x₀` is
integrated out as well, the inner weight is a chirp convolution, whose energy
`LeanRidgelet.ToMathlib.QuadraticChirp` computes to `π^m / (|2πζ|^m |det A|) · ‖f‖²`, independent
of everything but the `L²` norm of `f`.  The result is the **energy identity of the level-shifted
radial family** (`MeasureTheory.lintegral_lintegral_enorm_quadraticLevelShift_sq`):

`∫∫ ‖∫ g(⟪y - x₀, A (y - x₀)⟫ + s) f(y) dy‖² ds dx₀
  = (∫ ‖𝓕 g(ζ)‖² π^m / (|2πζ|^m |det A|) dζ) · ‖f‖²`.

Read as a statement about the analysis transform of a quadratic-form network at a fixed symmetric
coefficient `A`, it says two things.  The transform is, up to the constant in front, an isometry
into `L²` of the translation-and-level parameters -- the weight `|ζ|^{-m}` being the same one that
governs admissibility for hyperplane level sets -- and the constant scales like `|det A|⁻¹`, so
that against a parameter measure whose `A`-marginal is the invariant measure of the cone of
positive definite operators, the total energy is that measure's total mass times the constant:
infinite unless the constant vanishes, which for `g ≠ 0` it does not.

## Main results

* `MeasureTheory.integrable_levelShiftPairing`, `MeasureTheory.memLp_two_levelShiftPairing`: the
  pairing is in `L¹ ∩ L²` when `g` is bounded and integrable and `f` is integrable.
* `MeasureTheory.fourier_levelShiftPairing`: its Fourier transform is `𝓕 g` times the frequency
  profile of `f` along `q`.
* `MeasureTheory.lintegral_enorm_levelShiftPairing_sq`: Plancherel for the pairing.
* `MeasureTheory.lintegral_lintegral_enorm_quadraticLevelShift_sq`: the energy identity of the
  level-shifted radial family.
* `MeasureTheory.lintegral_enorm_fourier_sq_mul_quadraticWeight_pos`: its constant is positive for
  every nonzero profile, by Plancherel alone.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform Complex
open scoped InnerProductSpace ENNReal Real

namespace MeasureTheory

section LevelShift

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- The pairing of a datum `f` against all level shifts of the composite `g ∘ q`. -/
def levelShiftPairing (g : ℝ → ℂ) (q : X → ℝ) (f : X → ℂ) (μ : Measure X) (s : ℝ) : ℂ :=
  ∫ y, g (q y + s) * f y ∂μ

/-- The integrand of the level-shift pairing is integrable on the product of the level line with
the base. -/
theorem integrable_levelShift_prod {g : ℝ → ℂ} (hgm : Measurable g) (hg1 : Integrable g volume)
    {q : X → ℝ} (hq : Measurable q) {f : X → ℂ} (hf : Integrable f μ) :
    Integrable (fun p : ℝ × X ↦ g (q p.2 + p.1) * f p.2) ((volume : Measure ℝ).prod μ) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × X ↦ g (q p.2 + p.1) * f p.2)
      ((volume : Measure ℝ).prod μ) := by
    refine AEStronglyMeasurable.mul ?_ hf.aestronglyMeasurable.comp_snd
    exact (hgm.comp ((hq.comp measurable_snd).add measurable_fst)).aestronglyMeasurable
  refine (integrable_prod_iff' hmeas).2 ⟨Filter.Eventually.of_forall fun y ↦ ?_, ?_⟩
  · exact (hg1.comp_add_left (q y)).mul_const (f y)
  · have heq : (fun y ↦ ∫ s, ‖g (q y + s) * f y‖ ∂(volume : Measure ℝ)) =
        fun y ↦ (∫ s, ‖g s‖ ∂(volume : Measure ℝ)) * ‖f y‖ := by
      funext y
      simp_rw [norm_mul]
      rw [integral_mul_const, integral_add_left_eq_self (fun s ↦ ‖g s‖) (q y)]
    rw [heq]
    exact hf.norm.const_mul _

/-- The level-shift pairing is integrable. -/
theorem integrable_levelShiftPairing {g : ℝ → ℂ} (hgm : Measurable g) (hg1 : Integrable g volume)
    {q : X → ℝ} (hq : Measurable q) {f : X → ℂ} (hf : Integrable f μ) :
    Integrable (levelShiftPairing g q f μ) volume :=
  (integrable_levelShift_prod hgm hg1 hq hf).integral_prod_left

omit [SFinite μ] in
/-- The level-shift pairing is bounded by `M ‖f‖₁` when `‖g‖ ≤ M`. -/
theorem norm_levelShiftPairing_le {g : ℝ → ℂ} {M : ℝ} (hgM : ∀ u, ‖g u‖ ≤ M) {q : X → ℝ}
    {f : X → ℂ} (hf : Integrable f μ) (s : ℝ) :
    ‖levelShiftPairing g q f μ s‖ ≤ M * ∫ y, ‖f y‖ ∂μ := by
  rw [levelShiftPairing, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hf.norm.const_mul M)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hgM _) (norm_nonneg _)

/-- The level-shift pairing is square-integrable, being bounded and integrable. -/
theorem memLp_two_levelShiftPairing {g : ℝ → ℂ} (hgm : Measurable g) (hg1 : Integrable g volume)
    {M : ℝ} (hgM : ∀ u, ‖g u‖ ≤ M) {q : X → ℝ} (hq : Measurable q) {f : X → ℂ}
    (hf : Integrable f μ) :
    MemLp (levelShiftPairing g q f μ) 2 volume := by
  have hF1 := integrable_levelShiftPairing hgm hg1 hq hf
  refine (memLp_two_iff_integrable_sq_norm hF1.aestronglyMeasurable).2 ?_
  refine Integrable.mono' (hF1.norm.const_mul (M * ∫ y, ‖f y‖ ∂μ))
    (hF1.aestronglyMeasurable.norm.pow 2) (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right (norm_levelShiftPairing_le hgM hf s) (norm_nonneg _)

/-- **The Fourier transform of the level-shift pairing** is `𝓕 g` times the frequency profile of
`f` along `q`: `𝓕 F(ζ) = 𝓕 g(ζ) ∫ f(y) exp(2πi ζ q(y)) dy`.  A translation of the level is a
phase on the frequency side, and the phase is the profile. -/
theorem fourier_levelShiftPairing {g : ℝ → ℂ} (hgm : Measurable g) (hg1 : Integrable g volume)
    {q : X → ℝ} (hq : Measurable q) {f : X → ℂ} (hf : Integrable f μ) (ζ : ℝ) :
    𝓕 (levelShiftPairing g q f μ) ζ =
      𝓕 g ζ * ∫ y, f y * cexp ((2 * π * ζ * q y : ℝ) * I) ∂μ := by
  have hprod := integrable_levelShift_prod hgm hg1 hq hf
  have hphase : Integrable (fun p : ℝ × X ↦
      cexp ((-2 * π * p.1 * ζ : ℝ) * I) * (g (q p.2 + p.1) * f p.2))
      ((volume : Measure ℝ).prod μ) := by
    have hcont : Continuous fun t : ℝ ↦ cexp ((-2 * π * t * ζ : ℝ) * I) := by fun_prop
    exact hprod.bdd_mul (c := 1) (hcont.measurable.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [levelShiftPairing, smul_eq_mul, ← integral_const_mul]
  rw [integral_integral_swap hphase]
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hshift := integral_add_left_eq_self (μ := (volume : Measure ℝ))
    (fun t : ℝ ↦ cexp ((-2 * π * (t - q y) * ζ : ℝ) * I) * (g t * f y)) (q y)
  simp only [add_sub_cancel_left] at hshift
  rw [hshift]
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  have hd : (((-2 * π * (t - q y) * ζ : ℝ) : ℂ) * I) =
      ((-2 * π * t * ζ : ℝ) : ℂ) * I + ((2 * π * ζ * q y : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [hd, Complex.exp_add]
  ring

/-- **Plancherel for the level-shift pairing**:
`∫ ‖F(s)‖² ds = ∫ ‖𝓕 g(ζ)‖² ‖∫ f(y) exp(2πi ζ q(y)) dy‖² dζ`. -/
theorem lintegral_enorm_levelShiftPairing_sq {g : ℝ → ℂ} (hgm : Measurable g)
    (hg1 : Integrable g volume) {M : ℝ} (hgM : ∀ u, ‖g u‖ ≤ M) {q : X → ℝ} (hq : Measurable q)
    {f : X → ℂ} (hf : Integrable f μ) :
    ∫⁻ s, ‖levelShiftPairing g q f μ s‖ₑ ^ 2 =
      ∫⁻ ζ, ‖𝓕 g ζ‖ₑ ^ 2 * ‖∫ y, f y * cexp ((2 * π * ζ * q y : ℝ) * I) ∂μ‖ₑ ^ 2 := by
  rw [← (integrable_levelShiftPairing hgm hg1 hq hf).lintegral_enorm_fourier_sq
    (memLp_two_levelShiftPairing hgm hg1 hgM hq hf)]
  refine lintegral_congr fun ζ ↦ ?_
  rw [fourier_levelShiftPairing hgm hg1 hq hf, enorm_mul, mul_pow]

end LevelShift

section Quadratic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The energy identity of the level-shifted radial family.**  For a self-adjoint invertible `A`
on a space of dimension `m`, a bounded integrable profile `g`, and `f ∈ L¹ ∩ L²`,

`∫∫ ‖∫ g(⟪y - x₀, A (y - x₀)⟫ + s) f(y) dy‖² ds dx₀
  = (∫ ‖𝓕 g(ζ)‖² π^m / (|2πζ|^m |det A|) dζ) · ∫ ‖f‖²`.

The weight `|ζ|^{-m}` is the one of the hyperplane case, and the constant scales like
`|det A|⁻¹`. -/
theorem lintegral_lintegral_enorm_quadraticLevelShift_sq (A : E →L[ℝ] E) (hA : IsSelfAdjoint A)
    (hdet : A.det ≠ 0) {g : ℝ → ℂ} (hgm : Measurable g) (hg1 : Integrable g volume) {M : ℝ}
    (hgM : ∀ u, ‖g u‖ ≤ M) {f : E → ℂ} (hf : Integrable f volume) (h2 : MemLp f 2 volume) :
    ∫⁻ x₀, ∫⁻ s, ‖∫ y, g (⟪y - x₀, A (y - x₀)⟫_ℝ + s) * f y‖ₑ ^ 2 =
      (∫⁻ ζ, ‖𝓕 g ζ‖ₑ ^ 2 *
          ENNReal.ofReal (π ^ Module.finrank ℝ E /
            (|2 * π * ζ| ^ Module.finrank ℝ E * |A.det|))) *
        ∫⁻ y, ‖f y‖ₑ ^ 2 := by
  set m := Module.finrank ℝ E with hm
  -- the frequency profile of `f` along the quadratic form centered at `x₀`
  set G : E → ℝ → ℂ := fun x₀ ζ ↦
    ∫ y, f y * cexp ((2 * π * ζ * ⟪y - x₀, A (y - x₀)⟫_ℝ : ℝ) * I) with hG
  have hstep1 : ∀ x₀, ∫⁻ s, ‖∫ y, g (⟪y - x₀, A (y - x₀)⟫_ℝ + s) * f y‖ₑ ^ 2 =
      ∫⁻ ζ, ‖𝓕 g ζ‖ₑ ^ 2 * ‖G x₀ ζ‖ₑ ^ 2 := by
    intro x₀
    have hq : Measurable fun y : E ↦ ⟪y - x₀, A (y - x₀)⟫_ℝ := by fun_prop
    exact lintegral_enorm_levelShiftPairing_sq (μ := volume) hgm hg1 hgM hq hf
  simp_rw [hstep1]
  -- measurability of the profile in both variables, for Tonelli
  have hGmeas : AEMeasurable (fun p : E × ℝ ↦ ‖𝓕 g p.2‖ₑ ^ 2 * ‖G p.1 p.2‖ₑ ^ 2)
      ((volume : Measure E).prod (volume : Measure ℝ)) := by
    have hc : Continuous (𝓕 g) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by exact continuous_inner) hg1
    have hker : AEStronglyMeasurable (fun r : (E × ℝ) × E ↦
        f r.2 * cexp ((2 * π * r.1.2 * ⟪r.2 - r.1.1, A (r.2 - r.1.1)⟫_ℝ : ℝ) * I))
        (((volume : Measure E).prod (volume : Measure ℝ)).prod (volume : Measure E)) :=
      hf.aestronglyMeasurable.comp_snd.mul (Continuous.aestronglyMeasurable (by fun_prop))
    have hGm : AEStronglyMeasurable (fun p : E × ℝ ↦ G p.1 p.2)
        ((volume : Measure E).prod (volume : Measure ℝ)) := hker.integral_prod_right'
    exact ((hc.comp continuous_snd).measurable.enorm.pow_const 2).aemeasurable.mul
      (hGm.aemeasurable.enorm.pow_const 2)
  rw [lintegral_lintegral_swap hGmeas]
  -- the chirp identity, at every nonzero frequency
  have hchirp : ∀ ζ : ℝ, ζ ≠ 0 → ∫⁻ x₀, ‖G x₀ ζ‖ₑ ^ 2 =
      ENNReal.ofReal (π ^ m / (|2 * π * ζ| ^ m * |A.det|)) * ∫⁻ y, ‖f y‖ₑ ^ 2 := by
    intro ζ hζ
    have hα : (2 * π * ζ : ℝ) ≠ 0 := by positivity
    have hGeq : ∀ x₀, G x₀ ζ =
        ∫ y, f y * cexp (((2 * π * ζ) * ⟪x₀ - y, A (x₀ - y)⟫_ℝ : ℝ) * I) := by
      intro x₀
      simp only [hG]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [← neg_sub x₀ y, map_neg, inner_neg_neg]
    simp_rw [hGeq]
    exact lintegral_enorm_integral_mul_cexp_quadratic_sq A hA hdet hα hf h2
  have hae : ∀ᵐ ζ ∂(volume : Measure ℝ), ‖𝓕 g ζ‖ₑ ^ 2 * ∫⁻ x₀, ‖G x₀ ζ‖ₑ ^ 2 =
      ‖𝓕 g ζ‖ₑ ^ 2 * ENNReal.ofReal (π ^ m / (|2 * π * ζ| ^ m * |A.det|)) *
        ∫⁻ y, ‖f y‖ₑ ^ 2 := by
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) (0 : ℝ)] with ζ hζ
    rw [hchirp ζ hζ]
    ring
  have hmeasw : Measurable fun ζ : ℝ ↦
      ‖𝓕 g ζ‖ₑ ^ 2 * ENNReal.ofReal (π ^ m / (|2 * π * ζ| ^ m * |A.det|)) := by
    have hc : Continuous (𝓕 g) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by exact continuous_inner) hg1
    exact (hc.measurable.enorm.pow_const 2).mul
      (ENNReal.measurable_ofReal.comp (by fun_prop))
  calc ∫⁻ ζ, ∫⁻ x₀, ‖𝓕 g ζ‖ₑ ^ 2 * ‖G x₀ ζ‖ₑ ^ 2
      = ∫⁻ ζ, ‖𝓕 g ζ‖ₑ ^ 2 * ∫⁻ x₀, ‖G x₀ ζ‖ₑ ^ 2 := by
        refine lintegral_congr fun ζ ↦ ?_
        exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)
    _ = ∫⁻ ζ, ‖𝓕 g ζ‖ₑ ^ 2 * ENNReal.ofReal (π ^ m / (|2 * π * ζ| ^ m * |A.det|)) *
          ∫⁻ y, ‖f y‖ₑ ^ 2 := lintegral_congr_ae hae
    _ = (∫⁻ ζ, ‖𝓕 g ζ‖ₑ ^ 2 * ENNReal.ofReal (π ^ m / (|2 * π * ζ| ^ m * |A.det|))) *
          ∫⁻ y, ‖f y‖ₑ ^ 2 := lintegral_mul_const _ hmeasw

end Quadratic

section Positivity

/-- **The constant of the energy identity is positive** for a nonzero profile: if
`∫ ‖𝓕 g(ζ)‖² π^m / (|2πζ|^m c) dζ = 0` then `𝓕 g` vanishes almost everywhere, hence so does `g`
by Plancherel.  No inversion theorem is needed. -/
theorem lintegral_enorm_fourier_sq_mul_quadraticWeight_pos (m : ℕ) {c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume)
    (hg0 : ¬ g =ᵐ[volume] 0) :
    0 < ∫⁻ ζ, ‖𝓕 g ζ‖ₑ ^ 2 * ENNReal.ofReal (π ^ m / (|2 * π * ζ| ^ m * c)) := by
  rw [pos_iff_ne_zero]
  intro h
  have hc' : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hg1
  have hmeas : Measurable fun ζ : ℝ ↦
      ‖𝓕 g ζ‖ₑ ^ 2 * ENNReal.ofReal (π ^ m / (|2 * π * ζ| ^ m * c)) :=
    (hc'.measurable.enorm.pow_const 2).mul (ENNReal.measurable_ofReal.comp (by fun_prop))
  have hae := (lintegral_eq_zero_iff hmeas).1 h
  have hF : 𝓕 g =ᵐ[volume] 0 := by
    filter_upwards [hae, Measure.ae_ne (volume : Measure ℝ) (0 : ℝ)] with ζ hζ hζ0
    have h1 : 0 < |2 * π * ζ| := abs_pos.2 (by positivity)
    have hw : ENNReal.ofReal (π ^ m / (|2 * π * ζ| ^ m * c)) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact div_pos (pow_pos Real.pi_pos m) (mul_pos (pow_pos h1 m) hc)
    have h2 : ‖𝓕 g ζ‖ₑ ^ 2 = 0 := (mul_eq_zero.1 hζ).resolve_right hw
    simpa using h2
  have hg : ∫⁻ x, ‖g x‖ₑ ^ 2 = 0 := by
    rw [← hg1.lintegral_enorm_fourier_sq hg2]
    refine (lintegral_congr_ae (hF.mono fun ζ hζ ↦ ?_)).trans lintegral_zero
    rw [hζ]
    simp
  apply hg0
  have h3 := (lintegral_eq_zero_iff' (hg2.aestronglyMeasurable.aemeasurable.enorm.pow_const 2)).1 hg
  filter_upwards [h3] with x hx
  simpa using hx

end Positivity

end MeasureTheory
