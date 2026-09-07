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
* `MeasureTheory.memLp_two_quadraticLevelShift`: for a profile with finite constant, the pairing
  is square-integrable in the center and the level jointly.
* `MeasureTheory.integral_integral_quadraticLevelShift_mul_conj` and
  `MeasureTheory.integral_quadraticLevelShift_mul_conj`: **the polarized energy identity**,

  `∫∫ F₁(x₀, s) conj(F₂(x₀, s)) ds dx₀
    = (∫ 𝓕 g₁(ζ) conj(𝓕 g₂(ζ)) π^m / (|2πζ|^m |det A|) dζ) · ∫ f conj h`

  for two profiles and two data, in iterated form under a finite weighted cross energy and in
  the `L²(E × ℝ)` inner-product form when both profiles have finite constants.  It is obtained
  directly — Parseval in the level, Fubini, and the polarized chirp identity of
  `LeanRidgelet.ToMathlib.QuadraticChirp` — rather than by polarizing the energy identity.  Read
  for the quadratic-form network at a fixed symmetric coefficient, it says that the composite of
  the analysis transform against `g₁` with the synthesis against `g₂` is the constant in
  parentheses times the identity: the Fourier multiplier of the composite is constant in the
  frequency, because the modulus of the Fourier transform of a chirp is.
* `Real.fourierIntegral_conj`, `MeasureTheory.lintegral_comp_neg_eq_self`,
  `ENNReal.mul_le_sq_add_sq`: three small general lemmas the polarized identity and its consumers
  need.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform Complex
open scoped InnerProductSpace ENNReal Real ComplexConjugate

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


section Polarization

/-- `a * b ≤ a ^ 2 + b ^ 2` in `ℝ≥0∞`. -/
theorem _root_.ENNReal.mul_le_sq_add_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  calc a * b ≤ max a b * max a b := mul_le_mul' (le_max_left _ _) (le_max_right _ _)
    _ = max a b ^ 2 := (sq _).symm
    _ ≤ a ^ 2 + b ^ 2 := by
      rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · exact le_self_add
      · exact le_add_self

/-- A Lebesgue integral over the line is invariant under reflection. -/
theorem lintegral_comp_neg_eq_self {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ζ, F (-ζ) = ∫⁻ ζ, F ζ := by
  rw [← lintegral_map hF measurable_neg, Measure.map_neg_eq_self]

/-- **The Fourier transform of a conjugate** is the reflected conjugate of the Fourier transform:
`𝓕 (conj g) ζ = conj (𝓕 g (-ζ))`. -/
theorem _root_.Real.fourierIntegral_conj (g : ℝ → ℂ) (ζ : ℝ) :
    𝓕 (fun t ↦ conj (g t)) ζ = conj (𝓕 g (-ζ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  push_cast
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The polarized energy identity of the level-shifted radial family.**  For a self-adjoint
invertible `A` on a space of dimension `m`, bounded integrable profiles `g₁`, `g₂` whose weighted
cross energy `∫ ‖𝓕 g₁‖ ‖𝓕 g₂‖ π^m / (|2πζ|^m |det A|) dζ` is finite, and `f, h ∈ L¹ ∩ L²`,

`∫ (∫ F₁(x₀, s) conj(F₂(x₀, s)) ds) dx₀
  = (∫ 𝓕 g₁(ζ) conj(𝓕 g₂(ζ)) π^m / (|2πζ|^m |det A|) dζ) · ∫ f conj h`,

where `Fᵢ(x₀, s) = ∫ gᵢ(⟪y - x₀, A (y - x₀)⟫ + s) fᵢ(y) dy` with `f₁ = f`, `f₂ = h`.  Parseval in
the level at each center, Fubini between the center and the frequency, and the polarized chirp
identity at each nonzero frequency; the frequency integrand is dominated by the arithmetic mean of
the two energies, so only the cross energy is assumed finite. -/
theorem integral_integral_quadraticLevelShift_mul_conj (A : E →L[ℝ] E) (hA : IsSelfAdjoint A)
    (hdet : A.det ≠ 0) {g₁ g₂ : ℝ → ℂ} (hg₁m : Measurable g₁) (hg₁1 : Integrable g₁ volume)
    {M₁ : ℝ} (hg₁M : ∀ u, ‖g₁ u‖ ≤ M₁) (hg₂m : Measurable g₂) (hg₂1 : Integrable g₂ volume)
    {M₂ : ℝ} (hg₂M : ∀ u, ‖g₂ u‖ ≤ M₂)
    (hadm : ∫⁻ ζ, ‖𝓕 g₁ ζ‖ₑ * ‖𝓕 g₂ ζ‖ₑ *
      ENNReal.ofReal (π ^ Module.finrank ℝ E / (|2 * π * ζ| ^ Module.finrank ℝ E * |A.det|)) ≠ ∞)
    {f h : E → ℂ} (hf : Integrable f volume) (hf2 : MemLp f 2 volume) (hh : Integrable h volume)
    (hh2 : MemLp h 2 volume) :
    ∫ x₀, ∫ s, (∫ y, g₁ (⟪y - x₀, A (y - x₀)⟫_ℝ + s) * f y) *
        conj (∫ y, g₂ (⟪y - x₀, A (y - x₀)⟫_ℝ + s) * h y) =
      (∫ ζ, 𝓕 g₁ ζ * conj (𝓕 g₂ ζ) *
          ((π ^ Module.finrank ℝ E / (|2 * π * ζ| ^ Module.finrank ℝ E * |A.det|) : ℝ) : ℂ)) *
        ∫ y, f y * conj (h y) := by
  set m := Module.finrank ℝ E with hm
  set w : ℝ → ℝ := fun ζ ↦ π ^ m / (|2 * π * ζ| ^ m * |A.det|) with hw
  -- the frequency profile of a datum along the quadratic form centered at `x₀`
  set G : (E → ℂ) → E → ℝ → ℂ := fun u x₀ ζ ↦
    ∫ y, u y * cexp ((2 * π * ζ * ⟪y - x₀, A (y - x₀)⟫_ℝ : ℝ) * I) with hG
  set Φ : E → ℝ → ℂ := fun x₀ ζ ↦ (𝓕 g₁ ζ * G f x₀ ζ) * conj (𝓕 g₂ ζ * G h x₀ ζ) with hΦ
  have hc₁ : Continuous (𝓕 g₁) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hg₁1
  have hc₂ : Continuous (𝓕 g₂) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hg₂1
  -- Step 1: Parseval in the level, at each center
  have hstep1 : ∀ x₀, ∫ s, (∫ y, g₁ (⟪y - x₀, A (y - x₀)⟫_ℝ + s) * f y) *
      conj (∫ y, g₂ (⟪y - x₀, A (y - x₀)⟫_ℝ + s) * h y) = ∫ ζ, Φ x₀ ζ := by
    intro x₀
    have hq : Measurable fun y : E ↦ ⟪y - x₀, A (y - x₀)⟫_ℝ := by fun_prop
    have h1 := integrable_levelShiftPairing (μ := volume) hg₁m hg₁1 hq hf
    have h1' := memLp_two_levelShiftPairing (μ := volume) hg₁m hg₁1 hg₁M hq hf
    have h2 := integrable_levelShiftPairing (μ := volume) hg₂m hg₂1 hq hh
    have h2' := memLp_two_levelShiftPairing (μ := volume) hg₂m hg₂1 hg₂M hq hh
    change ∫ s, levelShiftPairing g₁ (fun y ↦ ⟪y - x₀, A (y - x₀)⟫_ℝ) f volume s *
      conj (levelShiftPairing g₂ (fun y ↦ ⟪y - x₀, A (y - x₀)⟫_ℝ) h volume s) = _
    rw [← h1.integral_fourier_mul_conj_fourier h1' h2 h2']
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    simp only [hΦ, hG]
    rw [fourier_levelShiftPairing hg₁m hg₁1 hq hf, fourier_levelShiftPairing hg₂m hg₂1 hq hh]
  -- measurability of the profiles
  have hGm : ∀ u : E → ℂ, Integrable u volume →
      AEStronglyMeasurable (fun p : E × ℝ ↦ G u p.1 p.2) (volume.prod volume) := by
    intro u hu
    have hker : AEStronglyMeasurable (fun r : (E × ℝ) × E ↦
        u r.2 * cexp ((2 * π * r.1.2 * ⟪r.2 - r.1.1, A (r.2 - r.1.1)⟫_ℝ : ℝ) * I))
        (((volume : Measure E).prod (volume : Measure ℝ)).prod (volume : Measure E)) :=
      hu.aestronglyMeasurable.comp_snd.mul (Continuous.aestronglyMeasurable (by fun_prop))
    exact hker.integral_prod_right'
  have hGx : ∀ u : E → ℂ, Integrable u volume → ∀ ζ : ℝ,
      AEStronglyMeasurable (fun x₀ ↦ G u x₀ ζ) volume := by
    intro u hu ζ
    have hker : AEStronglyMeasurable (fun r : E × E ↦
        u r.2 * cexp ((2 * π * ζ * ⟪r.2 - r.1, A (r.2 - r.1)⟫_ℝ : ℝ) * I))
        ((volume : Measure E).prod (volume : Measure E)) :=
      hu.aestronglyMeasurable.comp_snd.mul (Continuous.aestronglyMeasurable (by fun_prop))
    exact hker.integral_prod_right'
  have hΦm : AEStronglyMeasurable (Function.uncurry Φ) (volume.prod volume) :=
    ((hc₁.comp continuous_snd).aestronglyMeasurable.mul (hGm f hf)).mul
      (RCLike.continuous_conj.comp_aestronglyMeasurable
        ((hc₂.comp continuous_snd).aestronglyMeasurable.mul (hGm h hh)))
  -- the chirp identities, at every nonzero frequency
  have hGeq : ∀ (u : E → ℂ) (x₀ : E) (ζ : ℝ), G u x₀ ζ =
      ∫ y, u y * cexp (((2 * π * ζ) * ⟪x₀ - y, A (x₀ - y)⟫_ℝ : ℝ) * I) := by
    intro u x₀ ζ
    simp only [hG]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← neg_sub x₀ y, map_neg, inner_neg_neg]
  have hchirp : ∀ (u : E → ℂ), Integrable u volume → MemLp u 2 volume → ∀ ζ : ℝ, ζ ≠ 0 →
      ∫⁻ x₀, ‖G u x₀ ζ‖ₑ ^ 2 = ENNReal.ofReal (w ζ) * ∫⁻ y, ‖u y‖ₑ ^ 2 := by
    intro u hu hu2 ζ hζ
    have hα : (2 * π * ζ : ℝ) ≠ 0 := by positivity
    simp_rw [hGeq u]
    exact lintegral_enorm_integral_mul_cexp_quadratic_sq A hA hdet hα hu hu2
  have hpolar : ∀ ζ : ℝ, ζ ≠ 0 →
      ∫ x₀, G f x₀ ζ * conj (G h x₀ ζ) = ((w ζ : ℝ) : ℂ) * ∫ y, f y * conj (h y) := by
    intro ζ hζ
    have hα : (2 * π * ζ : ℝ) ≠ 0 := by positivity
    simp_rw [hGeq f, hGeq h]
    exact integral_integral_mul_cexp_quadratic_mul_conj A hA hdet hα hf hf2 hh hh2
  -- Step 2: the integrand is integrable on the product, by the energy identities
  have hf2' : ∫⁻ y, ‖f y‖ₑ ^ 2 < ∞ := by
    simpa using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) two_ne_zero
      ENNReal.ofNat_ne_top hf2.eLpNorm_lt_top
  have hh2' : ∫⁻ y, ‖h y‖ₑ ^ 2 < ∞ := by
    simpa using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) two_ne_zero
      ENNReal.ofNat_ne_top hh2.eLpNorm_lt_top
  set K : ℝ≥0∞ := (∫⁻ y, ‖f y‖ₑ ^ 2) + ∫⁻ y, ‖h y‖ₑ ^ 2 with hK
  have hKtop : K ≠ ∞ := by
    rw [hK]
    exact ENNReal.add_ne_top.2 ⟨hf2'.ne, hh2'.ne⟩
  have hfin : HasFiniteIntegral (Function.uncurry Φ) (volume.prod volume) := by
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hΦm.enorm]
    have hinner : ∀ᵐ ζ ∂(volume : Measure ℝ), ∫⁻ x₀, ‖Φ x₀ ζ‖ₑ ≤
        ‖𝓕 g₁ ζ‖ₑ * ‖𝓕 g₂ ζ‖ₑ * ENNReal.ofReal (w ζ) * K := by
      filter_upwards [Measure.ae_ne (volume : Measure ℝ) (0 : ℝ)] with ζ hζ
      calc ∫⁻ x₀, ‖Φ x₀ ζ‖ₑ
          = ∫⁻ x₀, (‖𝓕 g₁ ζ‖ₑ * ‖𝓕 g₂ ζ‖ₑ) * (‖G f x₀ ζ‖ₑ * ‖G h x₀ ζ‖ₑ) := by
            refine lintegral_congr fun x₀ ↦ ?_
            simp only [hΦ, enorm_mul, RCLike.enorm_conj]
            ring
        _ = (‖𝓕 g₁ ζ‖ₑ * ‖𝓕 g₂ ζ‖ₑ) * ∫⁻ x₀, ‖G f x₀ ζ‖ₑ * ‖G h x₀ ζ‖ₑ :=
            lintegral_const_mul' _ _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)
        _ ≤ (‖𝓕 g₁ ζ‖ₑ * ‖𝓕 g₂ ζ‖ₑ) * ∫⁻ x₀, (‖G f x₀ ζ‖ₑ ^ 2 + ‖G h x₀ ζ‖ₑ ^ 2) := by
            gcongr with x₀
            exact ENNReal.mul_le_sq_add_sq _ _
        _ = (‖𝓕 g₁ ζ‖ₑ * ‖𝓕 g₂ ζ‖ₑ) * ((∫⁻ x₀, ‖G f x₀ ζ‖ₑ ^ 2) + ∫⁻ x₀, ‖G h x₀ ζ‖ₑ ^ 2) := by
            rw [lintegral_add_left' ((hGx f hf ζ).enorm.pow_const 2)]
        _ = ‖𝓕 g₁ ζ‖ₑ * ‖𝓕 g₂ ζ‖ₑ * ENNReal.ofReal (w ζ) * K := by
            rw [hchirp f hf hf2 ζ hζ, hchirp h hh hh2 ζ hζ, hK]
            ring
    calc ∫⁻ ζ, ∫⁻ x₀, ‖Function.uncurry Φ (x₀, ζ)‖ₑ
        ≤ ∫⁻ ζ, ‖𝓕 g₁ ζ‖ₑ * ‖𝓕 g₂ ζ‖ₑ * ENNReal.ofReal (w ζ) * K := lintegral_mono_ae hinner
      _ = (∫⁻ ζ, ‖𝓕 g₁ ζ‖ₑ * ‖𝓕 g₂ ζ‖ₑ * ENNReal.ofReal (w ζ)) * K :=
          lintegral_mul_const' _ _ hKtop
      _ < ∞ := ENNReal.mul_lt_top hadm.lt_top hKtop.lt_top
  have hΦint : Integrable (Function.uncurry Φ) (volume.prod volume) := ⟨hΦm, hfin⟩
  -- Step 3: swap, and evaluate the inner integral by the polarized chirp identity
  calc ∫ x₀, ∫ s, (∫ y, g₁ (⟪y - x₀, A (y - x₀)⟫_ℝ + s) * f y) *
        conj (∫ y, g₂ (⟪y - x₀, A (y - x₀)⟫_ℝ + s) * h y)
      = ∫ x₀, ∫ ζ, Φ x₀ ζ := integral_congr_ae (.of_forall hstep1)
    _ = ∫ ζ, ∫ x₀, Φ x₀ ζ := integral_integral_swap hΦint
    _ = ∫ ζ, 𝓕 g₁ ζ * conj (𝓕 g₂ ζ) * ((w ζ : ℝ) : ℂ) * ∫ y, f y * conj (h y) := by
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_ne (volume : Measure ℝ) (0 : ℝ)] with ζ hζ
        have hsplit : ∀ x₀, Φ x₀ ζ =
            (𝓕 g₁ ζ * conj (𝓕 g₂ ζ)) * (G f x₀ ζ * conj (G h x₀ ζ)) := by
          intro x₀
          simp only [hΦ, map_mul]
          ring
        simp_rw [hsplit]
        rw [integral_const_mul, hpolar ζ hζ]
        ring
    _ = (∫ ζ, 𝓕 g₁ ζ * conj (𝓕 g₂ ζ) * ((w ζ : ℝ) : ℂ)) * ∫ y, f y * conj (h y) :=
        integral_mul_const _ _

/-- Two profiles with finite weighted energies have finite weighted cross energy. -/
theorem lintegral_enorm_fourier_mul_enorm_fourier_mul_ne_top {g₁ g₂ : ℝ → ℂ}
    (hg₁1 : Integrable g₁ volume) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) (h₁ : ∫⁻ ζ, ‖𝓕 g₁ ζ‖ₑ ^ 2 * w ζ ≠ ∞) (h₂ : ∫⁻ ζ, ‖𝓕 g₂ ζ‖ₑ ^ 2 * w ζ ≠ ∞) :
    ∫⁻ ζ, ‖𝓕 g₁ ζ‖ₑ * ‖𝓕 g₂ ζ‖ₑ * w ζ ≠ ∞ := by
  have hc₁ : Continuous (𝓕 g₁) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hg₁1
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩) ?_
  have hmeas : AEMeasurable (fun ζ ↦ ‖𝓕 g₁ ζ‖ₑ ^ 2 * w ζ) volume :=
    ((hc₁.measurable.enorm.pow_const 2).mul hw).aemeasurable
  rw [← lintegral_add_left' hmeas]
  refine lintegral_mono fun ζ ↦ ?_
  rw [← add_mul]
  gcongr
  exact ENNReal.mul_le_sq_add_sq _ _

/-- The level-shift pairing, as a function of the center and the level jointly, is measurable. -/
theorem aestronglyMeasurable_quadraticLevelShift (A : E →L[ℝ] E) {g : ℝ → ℂ}
    (hgm : Measurable g) {f : E → ℂ} (hf : Integrable f volume) :
    AEStronglyMeasurable (fun p : E × ℝ ↦ ∫ y, g (⟪y - p.1, A (y - p.1)⟫_ℝ + p.2) * f y)
      (volume : Measure (E × ℝ)) := by
  have hker : AEStronglyMeasurable (fun r : (E × ℝ) × E ↦
      g (⟪r.2 - r.1.1, A (r.2 - r.1.1)⟫_ℝ + r.1.2) * f r.2)
      ((volume : Measure (E × ℝ)).prod (volume : Measure E)) := by
    refine AEStronglyMeasurable.mul ?_ hf.aestronglyMeasurable.comp_snd
    exact (hgm.comp (by fun_prop)).aestronglyMeasurable
  exact hker.integral_prod_right'

/-- **The energy identity on the product**: the same as
`MeasureTheory.lintegral_lintegral_enorm_quadraticLevelShift_sq`, with the center and the level
integrated jointly. -/
theorem lintegral_enorm_quadraticLevelShift_sq (A : E →L[ℝ] E) (hA : IsSelfAdjoint A)
    (hdet : A.det ≠ 0) {g : ℝ → ℂ} (hgm : Measurable g) (hg1 : Integrable g volume) {M : ℝ}
    (hgM : ∀ u, ‖g u‖ ≤ M) {f : E → ℂ} (hf : Integrable f volume) (h2 : MemLp f 2 volume) :
    ∫⁻ p : E × ℝ, ‖∫ y, g (⟪y - p.1, A (y - p.1)⟫_ℝ + p.2) * f y‖ₑ ^ 2 =
      (∫⁻ ζ, ‖𝓕 g ζ‖ₑ ^ 2 *
          ENNReal.ofReal (π ^ Module.finrank ℝ E /
            (|2 * π * ζ| ^ Module.finrank ℝ E * |A.det|))) *
        ∫⁻ y, ‖f y‖ₑ ^ 2 := by
  rw [Measure.volume_eq_prod, lintegral_prod _
    ((aestronglyMeasurable_quadraticLevelShift A hgm hf).enorm.pow_const 2)]
  exact lintegral_lintegral_enorm_quadraticLevelShift_sq A hA hdet hgm hg1 hgM hf h2

/-- **The level-shift pairing is square-integrable in the center and the level** for an admissible
profile. -/
theorem memLp_two_quadraticLevelShift (A : E →L[ℝ] E) (hA : IsSelfAdjoint A)
    (hdet : A.det ≠ 0) {g : ℝ → ℂ} (hgm : Measurable g) (hg1 : Integrable g volume) {M : ℝ}
    (hgM : ∀ u, ‖g u‖ ≤ M)
    (hadm : ∫⁻ ζ, ‖𝓕 g ζ‖ₑ ^ 2 *
      ENNReal.ofReal (π ^ Module.finrank ℝ E / (|2 * π * ζ| ^ Module.finrank ℝ E * |A.det|)) ≠ ∞)
    {f : E → ℂ} (hf : Integrable f volume) (h2 : MemLp f 2 volume) :
    MemLp (fun p : E × ℝ ↦ ∫ y, g (⟪y - p.1, A (y - p.1)⟫_ℝ + p.2) * f y) 2
      (volume : Measure (E × ℝ)) := by
  refine ⟨aestronglyMeasurable_quadraticLevelShift A hgm hf, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [lintegral_enorm_quadraticLevelShift_sq A hA hdet hgm hg1 hgM hf h2]
  have hf2' : ∫⁻ y, ‖f y‖ₑ ^ 2 < ∞ := by
    simpa using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) two_ne_zero
      ENNReal.ofNat_ne_top h2.eLpNorm_lt_top
  exact ENNReal.mul_lt_top hadm.lt_top hf2'

/-- **The polarized energy identity, in the `L²` inner product of the center and the level.** -/
theorem integral_quadraticLevelShift_mul_conj (A : E →L[ℝ] E) (hA : IsSelfAdjoint A)
    (hdet : A.det ≠ 0) {g₁ g₂ : ℝ → ℂ} (hg₁m : Measurable g₁) (hg₁1 : Integrable g₁ volume)
    {M₁ : ℝ} (hg₁M : ∀ u, ‖g₁ u‖ ≤ M₁) (hg₂m : Measurable g₂) (hg₂1 : Integrable g₂ volume)
    {M₂ : ℝ} (hg₂M : ∀ u, ‖g₂ u‖ ≤ M₂)
    (hadm₁ : ∫⁻ ζ, ‖𝓕 g₁ ζ‖ₑ ^ 2 *
      ENNReal.ofReal (π ^ Module.finrank ℝ E / (|2 * π * ζ| ^ Module.finrank ℝ E * |A.det|)) ≠ ∞)
    (hadm₂ : ∫⁻ ζ, ‖𝓕 g₂ ζ‖ₑ ^ 2 *
      ENNReal.ofReal (π ^ Module.finrank ℝ E / (|2 * π * ζ| ^ Module.finrank ℝ E * |A.det|)) ≠ ∞)
    {f h : E → ℂ} (hf : Integrable f volume) (hf2 : MemLp f 2 volume) (hh : Integrable h volume)
    (hh2 : MemLp h 2 volume) :
    ∫ p : E × ℝ, (∫ y, g₁ (⟪y - p.1, A (y - p.1)⟫_ℝ + p.2) * f y) *
        conj (∫ y, g₂ (⟪y - p.1, A (y - p.1)⟫_ℝ + p.2) * h y) =
      (∫ ζ, 𝓕 g₁ ζ * conj (𝓕 g₂ ζ) *
          ((π ^ Module.finrank ℝ E / (|2 * π * ζ| ^ Module.finrank ℝ E * |A.det|) : ℝ) : ℂ)) *
        ∫ y, f y * conj (h y) := by
  have hint := (memLp_two_quadraticLevelShift A hA hdet hg₁m hg₁1 hg₁M hadm₁ hf
    hf2).integrable_mul_conj (memLp_two_quadraticLevelShift A hA hdet hg₂m hg₂1 hg₂M hadm₂ hh hh2)
  rw [Measure.volume_eq_prod] at hint
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  exact integral_integral_quadraticLevelShift_mul_conj A hA hdet hg₁m hg₁1 hg₁M hg₂m hg₂1 hg₂M
    (lintegral_enorm_fourier_mul_enorm_fourier_mul_ne_top hg₁1
      (ENNReal.measurable_ofReal.comp (by fun_prop)) hadm₁ hadm₂) hf hf2 hh hh2

end Polarization

end MeasureTheory
