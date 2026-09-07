/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda, Claude
-/
module

public import LeanRidgelet.HA.QuadraticPositiveCone
public import LeanRidgelet.ToMathlib.QuadraticLevelShift
public import LeanRidgelet.ToMathlib.LpIntegrableDense

/-!
# The quadratic-form network at a fixed shape matrix

This file is the endpoint of Section 7 of arXiv:2405.13682 in the form the analysis supports: the
quadratic-form network with **one shape matrix fixed**.  Fix a self-adjoint invertible
`A : E →L[ℝ] E` on the data space `E` of dimension `m`.  The parameters are a center `x₀ ∈ E` and a
level `s ∈ ℝ`, with the Lebesgue measure `dx₀ ds`; the feature is
`y ↦ σ(⟪y - x₀, A (y - x₀)⟫ + s)`; the ridgelet transform and the synthesis are the Bochner
integrals of the rest of the development,

`R_ψ f(x₀, s) = ∫ conj(ψ(⟪y - x₀, A (y - x₀)⟫ + s)) f(y) dy`,
`S_σ γ(x) = ∫∫ σ(⟪x - x₀, A (x - x₀)⟫ + s) γ(x₀, s) dx₀ ds`

(`LeanRidgelet.bochnerRidgelet` and `LeanRidgelet.bochnerSynthesis` against
`LeanRidgelet.quadraticFixedShapeFeature`).  Completing the square identifies this network with the
slice of the Section 7 network at the symmetric coefficient `A`
(`LeanRidgelet.quadraticVectorFeature_quadraticFixedShapeEmbedding`).

## The reconstruction theorem

For bounded integrable profiles `σ`, `ψ` with finite admissibility integrals

`∫ ‖𝓕ψ(ζ)‖² π^m / (|2πζ|^m |det A|) dζ < ∞`

(`LeanRidgelet.quadraticFixedShapeEnergy`), the ridgelet transform is bounded from data `L²` to
parameter `L²` -- it is `√(energy)` times an isometry -- and the synthesis operator, the adjoint of
the ridgelet transform against the activation, reconstructs:

`S_σ R_ψ = c_A(σ, ψ) · id`,
`c_A(σ, ψ) = ∫ 𝓕σ(ζ) conj(𝓕ψ(ζ)) π^m / (|2πζ|^m |det A|) dζ`

(`LeanRidgelet.quadratic_fixedShape_reconstruction`; the constant is
`LeanRidgelet.quadraticFixedShapeConstant`, in Mathlib's Fourier normalization
`𝓕g(ζ) = ∫ g(t) e^{-2πitζ} dt`).  For a common nonzero profile the constant is the admissibility
integral itself, a positive real number, so the normalized ridgelet transform is a right inverse of
the synthesis operator (`LeanRidgelet.quadratic_fixedShape_reconstruction_self`).  The proof is the
**polarized energy identity** of `LeanRidgelet.ToMathlib.QuadraticLevelShift`: Parseval in the
level turns the composite into a Fourier multiplier, and the chirp identity of
`LeanRidgelet.ToMathlib.QuadraticChirp` shows the multiplier is constant in the frequency.  No
Schur lemma and no irreducibility are needed; translation equivariance and the chirp computation
do all the work.

## Main results

* `LeanRidgelet.quadraticFixedShapeFeature`, `LeanRidgelet.quadraticFixedShapeEmbedding`,
  `LeanRidgelet.quadraticVectorFeature_quadraticFixedShapeEmbedding`: the network and its
  identification with the slice of the Section 7 network at the coefficient `A`.
* `LeanRidgelet.quadraticFixedShapeEnergy`, `LeanRidgelet.quadraticFixedShapeConstant`: the
  admissibility integral and the reconstruction constant.
* `LeanRidgelet.lintegral_enorm_bochnerRidgelet_quadraticFixedShapeFeature_sq`: the energy
  identity `‖R_ψ f‖² = energy · ‖f‖²` on `L¹ ∩ L²`.
* `LeanRidgelet.integral_inner_bochnerRidgelet_quadraticFixedShapeFeature`: the orthogonality
  relation `⟪R_σ h, R_ψ f⟫ = c_A(σ, ψ) ⟪h, f⟫` on `L¹ ∩ L²`.
* `LeanRidgelet.quadraticFixedShapeRidgelet`: the bounded ridgelet transform on data `L²`,
  extended by density, with `LeanRidgelet.quadraticFixedShapeRidgelet_apply_ae` identifying it
  with the Bochner integral on `L¹ ∩ L²`.
* `LeanRidgelet.quadratic_fixedShape_reconstruction`,
  `LeanRidgelet.inner_quadraticFixedShapeRidgelet`,
  `LeanRidgelet.quadratic_fixedShape_rightInverse`,
  `LeanRidgelet.quadratic_fixedShape_reconstruction_self`: the endpoint.
* `LeanRidgelet.integral_inner_bochnerSynthesis_bochnerRidgelet_quadraticFixedShapeFeature` and
  `LeanRidgelet.bochnerSynthesis_bochnerRidgelet_quadraticFixedShapeFeature_ae_eq`: the same
  identity for the pointwise synthesis integral, wherever that integral converges absolutely.

## Deviations from the article

The article states Section 7 with the full affine parameter `(A, b, c)` and the relatively
invariant parameter measure.  That statement is not what is proved here, and the reason is a
computation rather than a gap: the energy identity at a fixed coefficient
(`MeasureTheory.lintegral_lintegral_enorm_quadraticLevelShift_sq`) gives the parameter-`L²` energy
of the analysis transform at each `A` as `energy(ψ) · |det A|⁻¹ · ‖f‖²`, and against the relatively
invariant measure the coefficient marginal is the invariant measure of the cone of shape matrices,
whose total mass is infinite.  So for a nonzero bounded integrable analysis profile the transform
is not in parameter `L²` at all, no bounded ridgelet transform exists there, and the admissibility
statement in the form of an existence over pairs of features -- the placeholder this development
carried until 2026-09-08 -- is expected to be false; what breaks is the dilation direction of the
parameter group, as for any representation that is not square-integrable.  The endpoint is
therefore restated with the shape matrix fixed, where it is true with an explicit constant.  The
shape matrix need not be positive definite: self-adjoint and invertible suffices, since the chirp
identity does not use the signature.

The synthesis integral `S_σ γ` of the analysis transform `γ = R_ψ f` need not converge absolutely
as written -- in dimension at least two it does not for a general datum -- which is why the
reconstruction is stated through the adjoint, as the article's own operator formulation does.  The
pointwise form is proved separately under the hypothesis that the pairing converges.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform Complex
open scoped ENNReal InnerProductSpace NNReal Real ComplexConjugate

namespace LeanRidgelet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The fixed-shape parameters and feature -/

/-- The parameter space of the fixed-shape quadratic network: a center `x₀ ∈ E` and a level
`s ∈ ℝ`, carrying the Lebesgue measure `dx₀ ds`. -/
abbrev QuadraticFixedShapeParameter (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] := E × ℝ

/-- The feature of the fixed-shape network: the activation at the quadratic form of the shape
matrix `A`, centered at `p.1` and shifted by the level `p.2`. -/
def quadraticFixedShapeFeature (A : E →L[ℝ] E) (σ : ℝ → ℂ) (x : E)
    (p : QuadraticFixedShapeParameter E) : ℂ :=
  σ (⟪x - p.1, A (x - p.1)⟫_ℝ + p.2)

theorem quadraticFixedShapeFeature_apply (A : E →L[ℝ] E) (σ : ℝ → ℂ) (x : E)
    (p : QuadraticFixedShapeParameter E) :
    quadraticFixedShapeFeature A σ x p = σ (⟪x - p.1, A (x - p.1)⟫_ℝ + p.2) := rfl

/-- The fixed-shape feature is the profile of the activation at the level, translated to the
center. -/
theorem quadraticFixedShapeFeature_eq_quadraticProfile (A : E →L[ℝ] E) (σ : ℝ → ℂ) (x : E)
    (p : QuadraticFixedShapeParameter E) :
    quadraticFixedShapeFeature A σ x p = quadraticProfile A σ p.2 (x - p.1) := rfl

/-- The embedding of the fixed-shape parameters into the Section 7 parameter space at the
symmetric coefficient `A`: the center `x₀` and level `s` go to `(A, -2 A x₀, s + ⟪x₀, A x₀⟫)`. -/
def quadraticFixedShapeEmbedding (A : QuadraticSymmetric E) (p : QuadraticFixedShapeParameter E) :
    QuadraticParameter E :=
  (A, -((2 : ℝ) • (A : E →L[ℝ] E) p.1), p.2 + ⟪p.1, (A : E →L[ℝ] E) p.1⟫_ℝ)

theorem isQuadraticCenter_quadraticFixedShapeEmbedding (A : QuadraticSymmetric E)
    (p : QuadraticFixedShapeParameter E) :
    IsQuadraticCenter (quadraticFixedShapeEmbedding A p) p.1 := by
  simp [IsQuadraticCenter, quadraticFixedShapeEmbedding]

theorem quadraticLevel_quadraticFixedShapeEmbedding (A : QuadraticSymmetric E)
    (p : QuadraticFixedShapeParameter E) :
    quadraticLevel (quadraticFixedShapeEmbedding A p) p.1 = p.2 := by
  simp [quadraticLevel, quadraticFixedShapeEmbedding]

/-- **The fixed-shape network is the slice of the Section 7 network at the coefficient `A`.** -/
theorem quadraticVectorFeature_quadraticFixedShapeEmbedding (A : QuadraticSymmetric E)
    (σ : ℝ → ℂ) (x : E) (p : QuadraticFixedShapeParameter E) :
    quadraticVectorFeature σ x (quadraticFixedShapeEmbedding A p) =
      quadraticFixedShapeFeature (A : E →L[ℝ] E) σ x p := by
  rw [quadraticVectorFeature_eq_quadraticProfile σ
    (isQuadraticCenter_quadraticFixedShapeEmbedding A p),
    quadraticLevel_quadraticFixedShapeEmbedding]
  rfl

/-! ### The admissibility integral and the reconstruction constant -/

/-- The weight of the fixed-shape admissibility integral, `π^m / (|2πζ|^m |det A|)`. -/
def quadraticFixedShapeWeight (A : E →L[ℝ] E) (ζ : ℝ) : ℝ :=
  π ^ Module.finrank ℝ E / (|2 * π * ζ| ^ Module.finrank ℝ E * |A.det|)

omit [FiniteDimensional ℝ E] in
theorem quadraticFixedShapeWeight_neg (A : E →L[ℝ] E) (ζ : ℝ) :
    quadraticFixedShapeWeight A (-ζ) = quadraticFixedShapeWeight A ζ := by
  simp only [quadraticFixedShapeWeight, mul_neg, abs_neg]

omit [FiniteDimensional ℝ E] in
theorem quadraticFixedShapeWeight_nonneg (A : E →L[ℝ] E) (ζ : ℝ) :
    0 ≤ quadraticFixedShapeWeight A ζ := by
  unfold quadraticFixedShapeWeight
  positivity

omit [FiniteDimensional ℝ E] in
theorem measurable_quadraticFixedShapeWeight (A : E →L[ℝ] E) :
    Measurable (quadraticFixedShapeWeight A) := by
  unfold quadraticFixedShapeWeight
  fun_prop

/-- **The admissibility integral of a profile at shape `A`**:
`∫ ‖𝓕ψ(ζ)‖² π^m / (|2πζ|^m |det A|) dζ`.  It is the squared norm of the analysis transform of
a datum of unit `L²` norm, and the network is admissible when it is finite. -/
def quadraticFixedShapeEnergy (A : E →L[ℝ] E) (ψ : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ ζ, ‖𝓕 ψ ζ‖ₑ ^ 2 * ENNReal.ofReal (quadraticFixedShapeWeight A ζ)

/-- **The reconstruction constant of the fixed-shape network**,
`c_A(σ, ψ) = ∫ 𝓕σ(ζ) conj(𝓕ψ(ζ)) π^m / (|2πζ|^m |det A|) dζ`, in Mathlib's Fourier normalization
`𝓕g(ζ) = ∫ g(t) e^{-2πitζ} dt`. -/
def quadraticFixedShapeConstant (A : E →L[ℝ] E) (σ ψ : ℝ → ℂ) : ℂ :=
  ∫ ζ, 𝓕 σ ζ * conj (𝓕 ψ ζ) * ((quadraticFixedShapeWeight A ζ : ℝ) : ℂ)

omit [FiniteDimensional ℝ E] in
/-- The admissibility integral is unchanged by conjugating the profile. -/
theorem quadraticFixedShapeEnergy_conj (A : E →L[ℝ] E) {ψ : ℝ → ℂ} (hψ1 : Integrable ψ volume) :
    quadraticFixedShapeEnergy A (fun t ↦ conj (ψ t)) = quadraticFixedShapeEnergy A ψ := by
  have hc : Continuous (𝓕 ψ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hψ1
  have hF : Measurable fun ζ : ℝ ↦ ‖𝓕 ψ ζ‖ₑ ^ 2 * ENNReal.ofReal (quadraticFixedShapeWeight A ζ) :=
    (hc.measurable.enorm.pow_const 2).mul
      (ENNReal.measurable_ofReal.comp (measurable_quadraticFixedShapeWeight A))
  unfold quadraticFixedShapeEnergy
  rw [← lintegral_comp_neg_eq_self hF]
  refine lintegral_congr fun ζ ↦ ?_
  rw [Real.fourierIntegral_conj, RCLike.enorm_conj, quadraticFixedShapeWeight_neg]

omit [FiniteDimensional ℝ E] in
/-- The reconstruction constant computed from the conjugated profiles, which is how the Bochner
ridgelet convention produces it. -/
theorem integral_fourier_conj_mul_conj_fourier_conj_mul_weight (A : E →L[ℝ] E) (σ ψ : ℝ → ℂ) :
    ∫ ζ, 𝓕 (fun t ↦ conj (ψ t)) ζ * conj (𝓕 (fun t ↦ conj (σ t)) ζ) *
        ((quadraticFixedShapeWeight A ζ : ℝ) : ℂ) =
      quadraticFixedShapeConstant A σ ψ := by
  unfold quadraticFixedShapeConstant
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  simp only [Real.fourierIntegral_conj, Complex.conj_conj, quadraticFixedShapeWeight_neg, neg_neg]
  ring

/-! ### The constant for a common profile -/

omit [FiniteDimensional ℝ E] in
/-- For a common profile the reconstruction constant is the admissibility integral: real and
nonnegative. -/
theorem quadraticFixedShapeConstant_self (A : E →L[ℝ] E) {ψ : ℝ → ℂ}
    (hψ1 : Integrable ψ volume) :
    quadraticFixedShapeConstant A ψ ψ = ((quadraticFixedShapeEnergy A ψ).toReal : ℂ) := by
  have hc : Continuous (𝓕 ψ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hψ1
  have hpt : ∀ ζ, 𝓕 ψ ζ * conj (𝓕 ψ ζ) * ((quadraticFixedShapeWeight A ζ : ℝ) : ℂ) =
      ((‖𝓕 ψ ζ‖ ^ 2 * quadraticFixedShapeWeight A ζ : ℝ) : ℂ) := fun ζ ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  unfold quadraticFixedShapeConstant quadraticFixedShapeEnergy
  simp_rw [hpt]
  rw [integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun ζ ↦ mul_nonneg (sq_nonneg _) (quadraticFixedShapeWeight_nonneg A ζ))
    ((hc.norm.pow 2).aestronglyMeasurable.mul
      (measurable_quadraticFixedShapeWeight A).aestronglyMeasurable)]
  congr 2
  refine lintegral_congr fun ζ ↦ ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [FiniteDimensional ℝ E] in
/-- **The admissibility integral is positive** for every nonzero profile in `L¹ ∩ L²`. -/
theorem quadraticFixedShapeEnergy_pos (A : E →L[ℝ] E) (hdet : A.det ≠ 0) {ψ : ℝ → ℂ}
    (hψ1 : Integrable ψ volume) (hψ2 : MemLp ψ 2 volume) (hψ0 : ¬ ψ =ᵐ[volume] 0) :
    0 < quadraticFixedShapeEnergy A ψ :=
  lintegral_enorm_fourier_sq_mul_quadraticWeight_pos (Module.finrank ℝ E) (abs_pos.2 hdet) hψ1
    hψ2 hψ0

omit [FiniteDimensional ℝ E] in
/-- **The reconstruction constant of an admissible nonzero profile against itself is a positive
real number.** -/
theorem quadraticFixedShapeConstant_self_pos (A : E →L[ℝ] E) (hdet : A.det ≠ 0) {ψ : ℝ → ℂ}
    (hψ1 : Integrable ψ volume) (hψ2 : MemLp ψ 2 volume) (hψ0 : ¬ ψ =ᵐ[volume] 0)
    (hadm : quadraticFixedShapeEnergy A ψ ≠ ∞) :
    0 < (quadraticFixedShapeConstant A ψ ψ).re ∧ (quadraticFixedShapeConstant A ψ ψ).im = 0 := by
  rw [quadraticFixedShapeConstant_self A hψ1]
  refine ⟨?_, Complex.ofReal_im _⟩
  rw [Complex.ofReal_re]
  exact ENNReal.toReal_pos (quadraticFixedShapeEnergy_pos A hdet hψ1 hψ2 hψ0).ne' hadm

omit [FiniteDimensional ℝ E] in
theorem quadraticFixedShapeConstant_self_ne_zero (A : E →L[ℝ] E) (hdet : A.det ≠ 0) {ψ : ℝ → ℂ}
    (hψ1 : Integrable ψ volume) (hψ2 : MemLp ψ 2 volume) (hψ0 : ¬ ψ =ᵐ[volume] 0)
    (hadm : quadraticFixedShapeEnergy A ψ ≠ ∞) :
    quadraticFixedShapeConstant A ψ ψ ≠ 0 := by
  intro h
  have := (quadraticFixedShapeConstant_self_pos A hdet hψ1 hψ2 hψ0 hadm).1
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this

/-! ### The energy identity and the orthogonality relation -/

section Measure

variable [MeasurableSpace E] [BorelSpace E]

/-- The ridgelet transform of the fixed-shape network at the center `p.1` and level `p.2`. -/
theorem bochnerRidgelet_quadraticFixedShapeFeature_apply (A : E →L[ℝ] E) (ψ : ℝ → ℂ)
    (f : E → ℂ) (p : QuadraticFixedShapeParameter E) :
    bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) f p =
      ∫ y, (fun t ↦ conj (ψ t)) (⟪y - p.1, A (y - p.1)⟫_ℝ + p.2) * f y := by
  simp only [bochnerRidgelet, quadraticFixedShapeFeature, RCLike.inner_apply']

theorem bochnerRidgelet_quadraticFixedShapeFeature_eq (A : E →L[ℝ] E) (ψ : ℝ → ℂ) (f : E → ℂ) :
    bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) f =
      fun p : E × ℝ ↦ ∫ y, (fun t ↦ conj (ψ t)) (⟪y - p.1, A (y - p.1)⟫_ℝ + p.2) * f y :=
  funext fun p ↦ bochnerRidgelet_quadraticFixedShapeFeature_apply A ψ f p

variable {ψ σ : ℝ → ℂ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem measurable_conj_comp (hψm : Measurable ψ) : Measurable fun t ↦ conj (ψ t) :=
  RCLike.continuous_conj.measurable.comp hψm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem integrable_conj_comp (hψ1 : Integrable ψ volume) : Integrable (fun t ↦ conj (ψ t)) volume :=
  hψ1.mono (RCLike.continuous_conj.comp_aestronglyMeasurable hψ1.aestronglyMeasurable)
    (.of_forall fun _ ↦ (RCLike.norm_conj _).le)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_conj_comp_le {M : ℝ} (hψM : ∀ u, ‖ψ u‖ ≤ M) (u : ℝ) : ‖conj (ψ u)‖ ≤ M := by
  rw [RCLike.norm_conj]
  exact hψM u

/-- **The energy identity of the fixed-shape ridgelet transform**: for bounded integrable `ψ` and
`f ∈ L¹ ∩ L²`, `∫∫ ‖R_ψ f(x₀, s)‖² dx₀ ds = (∫ ‖𝓕ψ‖² π^m/(|2πζ|^m |det A|) dζ) ‖f‖₂²`. -/
theorem lintegral_enorm_bochnerRidgelet_quadraticFixedShapeFeature_sq (A : E →L[ℝ] E)
    (hA : IsSelfAdjoint A) (hdet : A.det ≠ 0) (hψm : Measurable ψ) (hψ1 : Integrable ψ volume)
    {M : ℝ} (hψM : ∀ u, ‖ψ u‖ ≤ M) {f : E → ℂ} (hf : Integrable f volume)
    (hf2 : MemLp f 2 volume) :
    ∫⁻ p, ‖bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) f p‖ₑ ^ 2
        ∂(volume : Measure (E × ℝ)) =
      quadraticFixedShapeEnergy A ψ * ∫⁻ y, ‖f y‖ₑ ^ 2 := by
  rw [bochnerRidgelet_quadraticFixedShapeFeature_eq, ← quadraticFixedShapeEnergy_conj A hψ1]
  exact lintegral_enorm_quadraticLevelShift_sq A hA hdet (measurable_conj_comp hψm)
    (integrable_conj_comp hψ1) (norm_conj_comp_le hψM) hf hf2

/-- **The fixed-shape ridgelet transform of an `L¹ ∩ L²` datum is in parameter `L²`** when the
analysis profile is admissible. -/
theorem memLp_two_bochnerRidgelet_quadraticFixedShapeFeature (A : E →L[ℝ] E)
    (hA : IsSelfAdjoint A) (hdet : A.det ≠ 0) (hψm : Measurable ψ) (hψ1 : Integrable ψ volume)
    {M : ℝ} (hψM : ∀ u, ‖ψ u‖ ≤ M) (hadm : quadraticFixedShapeEnergy A ψ ≠ ∞) {f : E → ℂ}
    (hf : Integrable f volume) (hf2 : MemLp f 2 volume) :
    MemLp (bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) f) 2
      (volume : Measure (E × ℝ)) := by
  rw [bochnerRidgelet_quadraticFixedShapeFeature_eq]
  rw [← quadraticFixedShapeEnergy_conj A hψ1] at hadm
  exact memLp_two_quadraticLevelShift A hA hdet (measurable_conj_comp hψm)
    (integrable_conj_comp hψ1) (norm_conj_comp_le hψM) hadm hf hf2

/-- **The orthogonality relation of the fixed-shape network** (the polarized energy identity).
For bounded integrable admissible profiles `σ`, `ψ` and data `f, h ∈ L¹ ∩ L²`,
`⟪R_σ h, R_ψ f⟫_{L²(dx₀ ds)} = c_A(σ, ψ) ⟪h, f⟫_{L²(E)}`. -/
theorem integral_inner_bochnerRidgelet_quadraticFixedShapeFeature (A : E →L[ℝ] E)
    (hA : IsSelfAdjoint A) (hdet : A.det ≠ 0) (hσm : Measurable σ) (hσ1 : Integrable σ volume)
    {Mσ : ℝ} (hσM : ∀ u, ‖σ u‖ ≤ Mσ) (hσadm : quadraticFixedShapeEnergy A σ ≠ ∞)
    (hψm : Measurable ψ) (hψ1 : Integrable ψ volume) {Mψ : ℝ} (hψM : ∀ u, ‖ψ u‖ ≤ Mψ)
    (hψadm : quadraticFixedShapeEnergy A ψ ≠ ∞) {f h : E → ℂ} (hf : Integrable f volume)
    (hf2 : MemLp f 2 volume) (hh : Integrable h volume) (hh2 : MemLp h 2 volume) :
    ∫ p, ⟪bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A σ) h p,
        bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) f p⟫_ℂ
        ∂(volume : Measure (E × ℝ)) =
      quadraticFixedShapeConstant A σ ψ * ∫ y, ⟪h y, f y⟫_ℂ := by
  simp only [RCLike.inner_apply, bochnerRidgelet_quadraticFixedShapeFeature_apply]
  rw [← quadraticFixedShapeEnergy_conj A hσ1] at hσadm
  rw [← quadraticFixedShapeEnergy_conj A hψ1] at hψadm
  rw [← integral_fourier_conj_mul_conj_fourier_conj_mul_weight A σ ψ]
  exact integral_quadraticLevelShift_mul_conj A hA hdet (measurable_conj_comp hψm)
    (integrable_conj_comp hψ1) (norm_conj_comp_le hψM) (measurable_conj_comp hσm)
    (integrable_conj_comp hσ1) (norm_conj_comp_le hσM) hψadm hσadm hf hf2 hh hh2

end Measure

/-! ### The synthesis integral, where it converges -/

section Synthesis

variable [MeasurableSpace E] [BorelSpace E] {σ ψ : ℝ → ℂ}

/-- **The synthesis of the analysis transform pairs correctly against a test datum**, whenever the
double integral defining the pairing converges absolutely. -/
theorem integral_inner_bochnerSynthesis_bochnerRidgelet_quadraticFixedShapeFeature
    (A : E →L[ℝ] E) (hA : IsSelfAdjoint A) (hdet : A.det ≠ 0) (hσm : Measurable σ)
    (hσ1 : Integrable σ volume) {Mσ : ℝ} (hσM : ∀ u, ‖σ u‖ ≤ Mσ)
    (hσadm : quadraticFixedShapeEnergy A σ ≠ ∞) (hψm : Measurable ψ) (hψ1 : Integrable ψ volume)
    {Mψ : ℝ} (hψM : ∀ u, ‖ψ u‖ ≤ Mψ) (hψadm : quadraticFixedShapeEnergy A ψ ≠ ∞) {f h : E → ℂ}
    (hf : Integrable f volume) (hf2 : MemLp f 2 volume) (hh : Integrable h volume)
    (hh2 : MemLp h 2 volume)
    (hfub : Integrable (Function.uncurry fun (x : E) (p : E × ℝ) ↦ conj (h x) *
        (bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) f p •
          quadraticFixedShapeFeature A σ x p))
      ((volume : Measure E).prod (volume : Measure (E × ℝ)))) :
    ∫ x, ⟪h x, bochnerSynthesis (volume : Measure (E × ℝ)) (quadraticFixedShapeFeature A σ)
        (bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) f) x⟫_ℂ =
      quadraticFixedShapeConstant A σ ψ * ∫ y, ⟪h y, f y⟫_ℂ := by
  set R := bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) f with hR
  have hconjS : ∀ p : E × ℝ, ∫ x, conj (h x) * quadraticFixedShapeFeature A σ x p =
      conj (bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A σ) h p) := by
    intro p
    rw [bochnerRidgelet, ← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, map_mul, Complex.conj_conj]
  calc ∫ x, ⟪h x,
        bochnerSynthesis (volume : Measure (E × ℝ)) (quadraticFixedShapeFeature A σ) R x⟫_ℂ
      = ∫ x, ∫ p, conj (h x) * (R p • quadraticFixedShapeFeature A σ x p)
          ∂(volume : Measure (E × ℝ)) := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [RCLike.inner_apply', bochnerSynthesis]
        rw [integral_const_mul]
    _ = ∫ p, ∫ x, conj (h x) * (R p • quadraticFixedShapeFeature A σ x p)
          ∂(volume : Measure E) ∂(volume : Measure (E × ℝ)) := integral_integral_swap hfub
    _ = ∫ p, R p * conj (bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A σ) h p)
          ∂(volume : Measure (E × ℝ)) := by
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        simp only [smul_eq_mul]
        rw [← hconjS p, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        ring
    _ = ∫ p, ⟪bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A σ) h p, R p⟫_ℂ
          ∂(volume : Measure (E × ℝ)) := by
        simp only [RCLike.inner_apply]
    _ = quadraticFixedShapeConstant A σ ψ * ∫ y, ⟪h y, f y⟫_ℂ :=
        integral_inner_bochnerRidgelet_quadraticFixedShapeFeature A hA hdet hσm hσ1 hσM hσadm hψm
          hψ1 hψM hψadm hf hf2 hh hh2

/-- **Reconstruction by the synthesis integral, where it converges.**  If the synthesis integral of
the analysis transform converges absolutely against every smooth compactly supported test function
and is locally integrable, then it is `c_A(σ, ψ)` times the datum almost everywhere. -/
theorem bochnerSynthesis_bochnerRidgelet_quadraticFixedShapeFeature_ae_eq
    (A : E →L[ℝ] E) (hA : IsSelfAdjoint A) (hdet : A.det ≠ 0) (hσm : Measurable σ)
    (hσ1 : Integrable σ volume) {Mσ : ℝ} (hσM : ∀ u, ‖σ u‖ ≤ Mσ)
    (hσadm : quadraticFixedShapeEnergy A σ ≠ ∞) (hψm : Measurable ψ) (hψ1 : Integrable ψ volume)
    {Mψ : ℝ} (hψM : ∀ u, ‖ψ u‖ ≤ Mψ) (hψadm : quadraticFixedShapeEnergy A ψ ≠ ∞) {f : E → ℂ}
    (hf : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hfub : ∀ g : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      Integrable (Function.uncurry fun (x : E) (p : E × ℝ) ↦ ((g x : ℝ) : ℂ) *
        (bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) f p •
          quadraticFixedShapeFeature A σ x p))
      ((volume : Measure E).prod (volume : Measure (E × ℝ))))
    (hloc : LocallyIntegrable (bochnerSynthesis (volume : Measure (E × ℝ))
      (quadraticFixedShapeFeature A σ)
      (bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) f)) volume) :
    bochnerSynthesis (volume : Measure (E × ℝ)) (quadraticFixedShapeFeature A σ)
        (bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) f)
      =ᵐ[(volume : Measure E)] fun x ↦ quadraticFixedShapeConstant A σ ψ • f x := by
  refine ae_eq_of_integral_contDiff_smul_eq hloc
    ((hf.smul (quadraticFixedShapeConstant A σ ψ)).locallyIntegrable) fun g hg hgs ↦ ?_
  set gc : E → ℂ := fun x ↦ ((g x : ℝ) : ℂ) with hgc
  have hgcc : Continuous gc := Complex.continuous_ofReal.comp hg.continuous
  have hgcs : HasCompactSupport gc := hgs.comp_left Complex.ofReal_zero
  have hgc1 : Integrable gc volume := hgcc.integrable_of_hasCompactSupport hgcs
  have hgc2 : MemLp gc 2 volume := hgcc.memLp_of_hasCompactSupport hgcs
  have hconj : ∀ x, conj (gc x) = gc x := fun x ↦ Complex.conj_ofReal _
  have key := integral_inner_bochnerSynthesis_bochnerRidgelet_quadraticFixedShapeFeature A hA hdet
    hσm hσ1 hσM hσadm hψm hψ1 hψM hψadm hf hf2 hgc1 hgc2 (by simpa only [hconj] using hfub g hg hgs)
  simp only [RCLike.inner_apply', hconj] at key
  calc ∫ x, g x • bochnerSynthesis (volume : Measure (E × ℝ)) (quadraticFixedShapeFeature A σ)
        (bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) f) x
      = ∫ x, gc x * bochnerSynthesis (volume : Measure (E × ℝ)) (quadraticFixedShapeFeature A σ)
          (bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) f) x := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [Complex.real_smul]
    _ = quadraticFixedShapeConstant A σ ψ * ∫ y, gc y * f y := key
    _ = ∫ x, g x • (quadraticFixedShapeConstant A σ ψ • f x) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [Complex.real_smul, smul_eq_mul]
        ring

end Synthesis

/-! ### The bounded ridgelet transform, by density -/

section Operators

variable [MeasurableSpace E] [BorelSpace E] {ψ : ℝ → ℂ}


/-- The integrand of the fixed-shape ridgelet transform is integrable for a bounded profile and an
integrable datum. -/
theorem integrable_inner_quadraticFixedShapeFeature (A : E →L[ℝ] E) (hψm : Measurable ψ) {M : ℝ}
    (hψM : ∀ u, ‖ψ u‖ ≤ M) {f : E → ℂ} (hf : Integrable f volume)
    (p : QuadraticFixedShapeParameter E) :
    Integrable (fun x ↦ ⟪quadraticFixedShapeFeature A ψ x p, f x⟫_ℂ) volume := by
  simp only [RCLike.inner_apply', quadraticFixedShapeFeature]
  refine hf.bdd_mul (c := M) ?_ (.of_forall fun x ↦ norm_conj_comp_le hψM _)
  exact ((measurable_conj_comp hψm).comp (by fun_prop)).aestronglyMeasurable

theorem bochnerRidgelet_quadraticFixedShapeFeature_congr_ae (A : E →L[ℝ] E) (ψ : ℝ → ℂ)
    {f g : E → ℂ} (hfg : f =ᵐ[volume] g) :
    bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) f =
      bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) g := by
  funext p
  exact integral_congr_ae (hfg.mono fun x hx ↦ by simp only [hx])

theorem bochnerRidgelet_quadraticFixedShapeFeature_add (A : E →L[ℝ] E) (hψm : Measurable ψ)
    {M : ℝ} (hψM : ∀ u, ‖ψ u‖ ≤ M) {f g : E → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) (f + g) =
      bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) f +
        bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) g := by
  funext p
  simp only [bochnerRidgelet, Pi.add_apply, inner_add_right]
  exact integral_add (integrable_inner_quadraticFixedShapeFeature A hψm hψM hf p)
    (integrable_inner_quadraticFixedShapeFeature A hψm hψM hg p)

theorem bochnerRidgelet_quadraticFixedShapeFeature_smul (A : E →L[ℝ] E) (ψ : ℝ → ℂ) (c : ℂ)
    (f : E → ℂ) :
    bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) (c • f) =
      c • bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) f := by
  funext p
  simp only [bochnerRidgelet, Pi.smul_apply, inner_smul_right]
  rw [integral_const_mul, smul_eq_mul]

/-- The fixed-shape ridgelet transform on `L¹ ∩ L²`, as a linear map into parameter `L²`. -/
def quadraticFixedShapeRidgeletLinearMap (A : E →L[ℝ] E) (hA : IsSelfAdjoint A) (hdet : A.det ≠ 0)
    (hψm : Measurable ψ) (hψ1 : Integrable ψ volume) {M : ℝ} (hψM : ∀ u, ‖ψ u‖ ≤ M)
    (hadm : quadraticFixedShapeEnergy A ψ ≠ ∞) :
    Lp.integrableSubmodule ℂ ℂ 2 (volume : Measure E) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (E × ℝ)) where
  toFun f := (memLp_two_bochnerRidgelet_quadraticFixedShapeFeature A hA hdet hψm hψ1 hψM hadm
    f.2 (Lp.memLp f.1)).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq ?_)
    rw [Submodule.coe_add,
      bochnerRidgelet_quadraticFixedShapeFeature_congr_ae A ψ (Lp.coeFn_add f.1 g.1),
      bochnerRidgelet_quadraticFixedShapeFeature_add A hψm hψM f.2 g.2]
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq ?_)
    rw [Submodule.coe_smul,
      bochnerRidgelet_quadraticFixedShapeFeature_congr_ae A ψ (Lp.coeFn_smul c f.1),
      bochnerRidgelet_quadraticFixedShapeFeature_smul]

/-- **The fixed-shape ridgelet transform is a multiple of an isometry on `L¹ ∩ L²`**: its norm is
the square root of the admissibility integral times the norm of the datum. -/
theorem norm_quadraticFixedShapeRidgeletLinearMap (A : E →L[ℝ] E) (hA : IsSelfAdjoint A)
    (hdet : A.det ≠ 0) (hψm : Measurable ψ) (hψ1 : Integrable ψ volume) {M : ℝ}
    (hψM : ∀ u, ‖ψ u‖ ≤ M) (hadm : quadraticFixedShapeEnergy A ψ ≠ ∞)
    (f : Lp.integrableSubmodule ℂ ℂ 2 (volume : Measure E)) :
    ‖quadraticFixedShapeRidgeletLinearMap A hA hdet hψm hψ1 hψM hadm f‖ =
      ((quadraticFixedShapeEnergy A ψ) ^ (1 / 2 : ℝ)).toReal * ‖f‖ := by
  have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by simp
  rw [quadraticFixedShapeRidgeletLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp,
    ← Submodule.norm_coe, Lp.norm_def,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, h2]
  simp only [ENNReal.rpow_ofNat]
  rw [lintegral_enorm_bochnerRidgelet_quadraticFixedShapeFeature_sq A hA hdet hψm hψ1 hψM f.2
    (Lp.memLp f.1), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.toReal_mul]

/-- **The bounded fixed-shape ridgelet transform** on data `L²`: the extension by density of the
Bochner ridgelet transform from `L¹ ∩ L²`. -/
def quadraticFixedShapeRidgelet (A : E →L[ℝ] E) (hA : IsSelfAdjoint A) (hdet : A.det ≠ 0)
    (hψm : Measurable ψ) (hψ1 : Integrable ψ volume) {M : ℝ} (hψM : ∀ u, ‖ψ u‖ ≤ M)
    (hadm : quadraticFixedShapeEnergy A ψ ≠ ∞) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure (E × ℝ)) :=
  ((quadraticFixedShapeRidgeletLinearMap A hA hdet hψm hψ1 hψM hadm).mkContinuous
    ((quadraticFixedShapeEnergy A ψ) ^ (1 / 2 : ℝ)).toReal fun f ↦
      (norm_quadraticFixedShapeRidgeletLinearMap A hA hdet hψm hψ1 hψM hadm f).le).extend
    (Lp.integrableSubmodule ℂ ℂ 2 (volume : Measure E)).subtypeL

/-- **The bounded transform is the Bochner integral on `L¹ ∩ L²`.** -/
theorem quadraticFixedShapeRidgelet_apply_ae (A : E →L[ℝ] E) (hA : IsSelfAdjoint A)
    (hdet : A.det ≠ 0) (hψm : Measurable ψ) (hψ1 : Integrable ψ volume) {M : ℝ}
    (hψM : ∀ u, ‖ψ u‖ ≤ M) (hadm : quadraticFixedShapeEnergy A ψ ≠ ∞)
    (f : Lp ℂ 2 (volume : Measure E)) (hf : Integrable f volume) :
    (quadraticFixedShapeRidgelet A hA hdet hψm hψ1 hψM hadm f : E × ℝ → ℂ)
      =ᵐ[(volume : Measure (E × ℝ))]
        bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) (f : E → ℂ) := by
  have hf' : f ∈ Lp.integrableSubmodule ℂ ℂ 2 (volume : Measure E) := hf
  have h : quadraticFixedShapeRidgelet A hA hdet hψm hψ1 hψM hadm f =
      (memLp_two_bochnerRidgelet_quadraticFixedShapeFeature A hA hdet hψm hψ1 hψM hadm hf
        (Lp.memLp f)).toLp _ :=
    ContinuousLinearMap.extend_eq
      ((quadraticFixedShapeRidgeletLinearMap A hA hdet hψm hψ1 hψM hadm).mkContinuous
        ((quadraticFixedShapeEnergy A ψ) ^ (1 / 2 : ℝ)).toReal fun f ↦
          (norm_quadraticFixedShapeRidgeletLinearMap A hA hdet hψm hψ1 hψM hadm f).le)
      (Lp.denseRange_integrableSubmodule_subtypeL (𝕜 := ℂ) ENNReal.ofNat_ne_top)
      Lp.isUniformInducing_integrableSubmodule_subtypeL ⟨f, hf'⟩
  rw [h]
  exact MemLp.coeFn_toLp _

end Operators

/-! ### The endpoint -/

section Endpoint

variable [MeasurableSpace E] [BorelSpace E] {σ ψ : ℝ → ℂ}

/-- **The reconstruction identity for any bounded realizations of the two transforms.**  Let `R`
and `S` be bounded operators from data `L²` to parameter `L²` that agree with the Bochner ridgelet
transforms `R_ψ` and `R_σ` on `L¹ ∩ L²`.  The synthesis operator of the network with activation
`σ` is the adjoint `S†` of `R_σ`, and `S† ∘ R = c_A(σ, ψ) · id`: the orthogonality relation on the
dense subspace `L¹ ∩ L²` extends by continuity in each variable. -/
theorem quadratic_fixedShape_reconstruction_of_ae_eq (A : E →L[ℝ] E) (hA : IsSelfAdjoint A)
    (hdet : A.det ≠ 0) (hσm : Measurable σ) (hσ1 : Integrable σ volume) {Mσ : ℝ}
    (hσM : ∀ u, ‖σ u‖ ≤ Mσ) (hσadm : quadraticFixedShapeEnergy A σ ≠ ∞) (hψm : Measurable ψ)
    (hψ1 : Integrable ψ volume) {Mψ : ℝ} (hψM : ∀ u, ‖ψ u‖ ≤ Mψ)
    (hψadm : quadraticFixedShapeEnergy A ψ ≠ ∞)
    (R S : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure (E × ℝ)))
    (hR : ∀ f : Lp ℂ 2 (volume : Measure E), Integrable f volume →
      (R f : E × ℝ → ℂ) =ᵐ[(volume : Measure (E × ℝ))]
        bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) (f : E → ℂ))
    (hS : ∀ h : Lp ℂ 2 (volume : Measure E), Integrable h volume →
      (S h : E × ℝ → ℂ) =ᵐ[(volume : Measure (E × ℝ))]
        bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A σ) (h : E → ℂ)) :
    (ContinuousLinearMap.adjoint S).comp R =
      quadraticFixedShapeConstant A σ ψ •
        ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure E)) := by
  set c := quadraticFixedShapeConstant A σ ψ with hc
  have hdense : Dense {f : Lp ℂ 2 (volume : Measure E) | Integrable f volume} :=
    Lp.dense_setOf_integrable ENNReal.ofNat_ne_top
  -- the inner-product identity on the dense set
  have hinner : ∀ f h : Lp ℂ 2 (volume : Measure E), Integrable f volume → Integrable h volume →
      ⟪S h, R f⟫_ℂ = c * ⟪h, f⟫_ℂ := by
    intro f h hf hh
    rw [L2.inner_def, L2.inner_def]
    have h1 : ∫ p, ⟪(S h : E × ℝ → ℂ) p, (R f : E × ℝ → ℂ) p⟫_ℂ ∂(volume : Measure (E × ℝ)) =
        ∫ p, ⟪bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A σ) (h : E → ℂ) p,
          bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) (f : E → ℂ) p⟫_ℂ
          ∂(volume : Measure (E × ℝ)) := by
      refine integral_congr_ae ?_
      filter_upwards [hS h hh, hR f hf] with p hp hq
      rw [hp, hq]
    rw [h1]
    exact integral_inner_bochnerRidgelet_quadraticFixedShapeFeature A hA hdet hσm hσ1 hσM hσadm
      hψm hψ1 hψM hψadm hf (Lp.memLp f) hh (Lp.memLp h)
  -- hence the operator identity on the dense set, by density in the test datum
  have hpt : ∀ f : Lp ℂ 2 (volume : Measure E), Integrable f volume →
      (ContinuousLinearMap.adjoint S) (R f) = c • f := by
    intro f hf
    refine ext_inner_left ℂ fun h ↦ ?_
    have hfun : (fun h : Lp ℂ 2 (volume : Measure E) ↦ ⟪h, (ContinuousLinearMap.adjoint S) (R f)⟫_ℂ)
        = fun h ↦ ⟪h, c • f⟫_ℂ := by
      refine Continuous.ext_on hdense (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const) fun h hh ↦ ?_
      show ⟪h, (ContinuousLinearMap.adjoint S) (R f)⟫_ℂ = ⟪h, c • f⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right, hinner f h hf hh]
    exact congrFun hfun h
  -- and on the whole space, by density in the datum
  refine ContinuousLinearMap.ext_on (hdense.mono Submodule.subset_span) fun f hf ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply]
  exact hpt f hf

/-- The normalized ridgelet transform is a right inverse of the synthesis operator whenever the
reconstruction constant is nonzero, for any bounded realizations of the two transforms. -/
theorem quadratic_fixedShape_rightInverse_of_ae_eq (A : E →L[ℝ] E) (hA : IsSelfAdjoint A)
    (hdet : A.det ≠ 0) (hσm : Measurable σ) (hσ1 : Integrable σ volume) {Mσ : ℝ}
    (hσM : ∀ u, ‖σ u‖ ≤ Mσ) (hσadm : quadraticFixedShapeEnergy A σ ≠ ∞) (hψm : Measurable ψ)
    (hψ1 : Integrable ψ volume) {Mψ : ℝ} (hψM : ∀ u, ‖ψ u‖ ≤ Mψ)
    (hψadm : quadraticFixedShapeEnergy A ψ ≠ ∞)
    (R S : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure (E × ℝ)))
    (hR : ∀ f : Lp ℂ 2 (volume : Measure E), Integrable f volume →
      (R f : E × ℝ → ℂ) =ᵐ[(volume : Measure (E × ℝ))]
        bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A ψ) (f : E → ℂ))
    (hS : ∀ h : Lp ℂ 2 (volume : Measure E), Integrable h volume →
      (S h : E × ℝ → ℂ) =ᵐ[(volume : Measure (E × ℝ))]
        bochnerRidgelet (volume : Measure E) (quadraticFixedShapeFeature A σ) (h : E → ℂ))
    (hc : quadraticFixedShapeConstant A σ ψ ≠ 0) :
    Function.RightInverse (⇑((quadraticFixedShapeConstant A σ ψ)⁻¹ • R))
      (⇑(ContinuousLinearMap.adjoint S)) := by
  intro f
  have h := congr($(quadratic_fixedShape_reconstruction_of_ae_eq A hA hdet hσm hσ1 hσM hσadm hψm
    hψ1 hψM hψadm R S hR hS) f)
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply] at h
  rw [FunLike.coe_smul, Pi.smul_apply, map_smul, h, smul_smul, inv_mul_cancel₀ hc,
    one_smul]

/-- **Section 7 with a fixed shape matrix: the synthesis operator reconstructs.**  For a
self-adjoint invertible shape matrix `A`, bounded integrable admissible profiles `σ` (the
activation) and `ψ` (the analysis profile), the synthesis operator `S_σ = R_σ†` -- the adjoint of
the bounded ridgelet transform against `σ` -- composed with the bounded ridgelet transform `R_ψ` is
the constant `c_A(σ, ψ) = ∫ 𝓕σ(ζ) conj(𝓕ψ(ζ)) π^m / (|2πζ|^m |det A|) dζ` times the identity of
data `L²`.  Nothing is assumed: the two operators are constructed by density from the Bochner
integrals, and the constant is computed, not chosen. -/
theorem quadratic_fixedShape_reconstruction (A : E →L[ℝ] E) (hA : IsSelfAdjoint A)
    (hdet : A.det ≠ 0) (hσm : Measurable σ) (hσ1 : Integrable σ volume) {Mσ : ℝ}
    (hσM : ∀ u, ‖σ u‖ ≤ Mσ) (hσadm : quadraticFixedShapeEnergy A σ ≠ ∞) (hψm : Measurable ψ)
    (hψ1 : Integrable ψ volume) {Mψ : ℝ} (hψM : ∀ u, ‖ψ u‖ ≤ Mψ)
    (hψadm : quadraticFixedShapeEnergy A ψ ≠ ∞) :
    (ContinuousLinearMap.adjoint (quadraticFixedShapeRidgelet A hA hdet hσm hσ1 hσM hσadm)).comp
        (quadraticFixedShapeRidgelet A hA hdet hψm hψ1 hψM hψadm) =
      quadraticFixedShapeConstant A σ ψ •
        ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure E)) :=
  quadratic_fixedShape_reconstruction_of_ae_eq A hA hdet hσm hσ1 hσM hσadm hψm hψ1 hψM hψadm _ _
    (quadraticFixedShapeRidgelet_apply_ae A hA hdet hψm hψ1 hψM hψadm)
    (quadraticFixedShapeRidgelet_apply_ae A hA hdet hσm hσ1 hσM hσadm)

/-- **The orthogonality relation on all of data `L²`**:
`⟪R_σ h, R_ψ f⟫ = c_A(σ, ψ) ⟪h, f⟫` for every pair of square-integrable data. -/
theorem inner_quadraticFixedShapeRidgelet (A : E →L[ℝ] E) (hA : IsSelfAdjoint A)
    (hdet : A.det ≠ 0) (hσm : Measurable σ) (hσ1 : Integrable σ volume) {Mσ : ℝ}
    (hσM : ∀ u, ‖σ u‖ ≤ Mσ) (hσadm : quadraticFixedShapeEnergy A σ ≠ ∞) (hψm : Measurable ψ)
    (hψ1 : Integrable ψ volume) {Mψ : ℝ} (hψM : ∀ u, ‖ψ u‖ ≤ Mψ)
    (hψadm : quadraticFixedShapeEnergy A ψ ≠ ∞) (f h : Lp ℂ 2 (volume : Measure E)) :
    ⟪quadraticFixedShapeRidgelet A hA hdet hσm hσ1 hσM hσadm h,
        quadraticFixedShapeRidgelet A hA hdet hψm hψ1 hψM hψadm f⟫_ℂ =
      quadraticFixedShapeConstant A σ ψ * ⟪h, f⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← inner_smul_right]
  congr 1
  have h := congr($(quadratic_fixedShape_reconstruction A hA hdet hσm hσ1 hσM hσadm hψm hψ1 hψM
    hψadm) f)
  simpa only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply] using h

/-- **The normalized ridgelet transform is a right inverse of the synthesis operator** whenever the
reconstruction constant is nonzero. -/
theorem quadratic_fixedShape_rightInverse (A : E →L[ℝ] E) (hA : IsSelfAdjoint A)
    (hdet : A.det ≠ 0) (hσm : Measurable σ) (hσ1 : Integrable σ volume) {Mσ : ℝ}
    (hσM : ∀ u, ‖σ u‖ ≤ Mσ) (hσadm : quadraticFixedShapeEnergy A σ ≠ ∞) (hψm : Measurable ψ)
    (hψ1 : Integrable ψ volume) {Mψ : ℝ} (hψM : ∀ u, ‖ψ u‖ ≤ Mψ)
    (hψadm : quadraticFixedShapeEnergy A ψ ≠ ∞) (hc : quadraticFixedShapeConstant A σ ψ ≠ 0) :
    Function.RightInverse
      (⇑((quadraticFixedShapeConstant A σ ψ)⁻¹ • quadraticFixedShapeRidgelet A hA hdet hψm hψ1 hψM
        hψadm))
      (⇑(ContinuousLinearMap.adjoint (quadraticFixedShapeRidgelet A hA hdet hσm hσ1 hσM hσadm))) :=
  quadratic_fixedShape_rightInverse_of_ae_eq A hA hdet hσm hσ1 hσM hσadm hψm hψ1 hψM hψadm _ _
    (quadraticFixedShapeRidgelet_apply_ae A hA hdet hψm hψ1 hψM hψadm)
    (quadraticFixedShapeRidgelet_apply_ae A hA hdet hσm hσ1 hσM hσadm) hc

/-- **The fixed-shape network with a common admissible nonzero profile reconstructs with a positive
constant.**  Taking the activation to be the analysis profile `ψ`, the constant is the
admissibility integral `c_A(ψ, ψ) = ∫ ‖𝓕ψ‖² π^m / (|2πζ|^m |det A|) dζ`, a positive real number,
`R_ψ† ∘ R_ψ = c_A(ψ, ψ) · id`, and the normalized ridgelet transform `c_A(ψ, ψ)⁻¹ R_ψ` is a right
inverse of the synthesis operator `R_ψ†`.  This is the Section 7 endpoint of the article, at a
fixed shape matrix, with no hypothesis beyond the admissibility of the profile. -/
theorem quadratic_fixedShape_reconstruction_self (A : E →L[ℝ] E) (hA : IsSelfAdjoint A)
    (hdet : A.det ≠ 0) (hψm : Measurable ψ) (hψ1 : Integrable ψ volume) {Mψ : ℝ}
    (hψM : ∀ u, ‖ψ u‖ ≤ Mψ) (hψ0 : ¬ ψ =ᵐ[volume] 0)
    (hψadm : quadraticFixedShapeEnergy A ψ ≠ ∞) :
    quadraticFixedShapeConstant A ψ ψ ≠ 0 ∧ 0 < (quadraticFixedShapeConstant A ψ ψ).re ∧
      (ContinuousLinearMap.adjoint (quadraticFixedShapeRidgelet A hA hdet hψm hψ1 hψM hψadm)).comp
          (quadraticFixedShapeRidgelet A hA hdet hψm hψ1 hψM hψadm) =
        quadraticFixedShapeConstant A ψ ψ •
          ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure E)) ∧
      Function.RightInverse
        (⇑((quadraticFixedShapeConstant A ψ ψ)⁻¹ •
          quadraticFixedShapeRidgelet A hA hdet hψm hψ1 hψM hψadm))
        (⇑(ContinuousLinearMap.adjoint
          (quadraticFixedShapeRidgelet A hA hdet hψm hψ1 hψM hψadm))) := by
  have hψ2 : MemLp ψ 2 volume := by
    have hM : ∀ u, ‖ψ u‖ ≤ max Mψ 0 := fun u ↦ (hψM u).trans (le_max_left _ _)
    refine (memLp_two_iff_integrable_sq_norm hψ1.aestronglyMeasurable).2 ?_
    refine Integrable.mono' (hψ1.norm.const_mul (max Mψ 0)) (hψ1.aestronglyMeasurable.norm.pow 2)
      (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), sq]
    exact mul_le_mul_of_nonneg_right (hM u) (norm_nonneg _)
  have hc := quadraticFixedShapeConstant_self_ne_zero A hdet hψ1 hψ2 hψ0 hψadm
  exact ⟨hc, (quadraticFixedShapeConstant_self_pos A hdet hψ1 hψ2 hψ0 hψadm).1,
    quadratic_fixedShape_reconstruction A hA hdet hψm hψ1 hψM hψadm hψm hψ1 hψM hψadm,
    quadratic_fixedShape_rightInverse A hA hdet hψm hψ1 hψM hψadm hψm hψ1 hψM hψadm hc⟩

end Endpoint

end LeanRidgelet
