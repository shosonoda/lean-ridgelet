/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda, Claude
-/
module

public import LeanRidgelet.HA.QuadraticParameterFactor
public import LeanRidgelet.ToMathlib.PositiveDefiniteOperator

/-!
# The positive-definite cone of quadratic parameters

This file carries the first step of the admissibility computation for the quadratic-form network
of Section 7 of arXiv:2405.13682.  The admissibility statement of that computation asked for a
pair of features whose composite is nonvanishing on some datum, and the composite over the whole
nondegenerate locus is a sum over the signature classes of the symmetric coefficient, each of which
is invariant under the parameter action.  The definite classes are where the level sets of the
feature are ellipsoids and the composite is a genuine radial convolution; the indefinite ones
involve oscillatory phases and a different analysis.  The route recorded for the admissibility
constant therefore restricts the parameter measure to the **positive-definite cone** first, and
this file shows that the restriction costs nothing: the cone is measurable and invariant under the
parameter action, so the
restricted measure has the same balance, the same unitary representation, the same intertwining
identities, and the same factorization over the constant coefficient as the unrestricted one.

## Main results

* `LeanRidgelet.quadraticPositiveDefinite`: the cone, as the set of parameters whose symmetric
  coefficient is positive definite; it is open (`LeanRidgelet.isOpen_quadraticPositiveDefinite`),
  contained in the nondegenerate locus, and **invariant under the parameter action**
  (`LeanRidgelet.preimage_smul_quadraticPositiveDefinite`), because congruence preserves the sign
  of a quadratic form.
* `LeanRidgelet.quadraticRelativeParameter_group_map_restrict_eq_withDensity`: the balance of the
  relatively invariant measure survives restriction to *any* invariant measurable set, the
  Radon--Nikodym density being a constant.
* `LeanRidgelet.quadraticPositiveMeasure`: the relatively invariant measure restricted to the cone,
  with its balance `LeanRidgelet.quadraticPositiveParameter_group_map_eq_withDensity`, its unitary
  representation `LeanRidgelet.quadraticPositiveParameterLpUnitaryRepresentation`, its synthesis
  identity `LeanRidgelet.quadraticPositiveBochnerSynthesis_intertwines`, and its factorization
  `LeanRidgelet.exists_map_prodAssoc_symm_quadraticPositiveMeasure_eq_smul` over the constant
  coefficient, which is what supplies the translation invariance in that coefficient consumed by the
  second-difference reduction.
* `LeanRidgelet.quadraticArgument_eq_center`: **completing the square.**  At a nondegenerate
  parameter the scalar argument is `⟪x - x₀, A (x - x₀)⟫ + s` for the center `x₀ = -½ A⁻¹ b` and
  the level `s = c - ⟪x₀, A x₀⟫` (`LeanRidgelet.exists_quadraticCenter`), so at a fixed symmetric
  coefficient the feature family consists of the translates and level shifts of one profile
  (`LeanRidgelet.quadraticVectorFeature_eq_quadraticProfile`).  This is the form in which the
  composite at a fixed coefficient becomes a Fourier multiplier.

## Where this leads

The second step, the energy identity at a fixed coefficient
(`MeasureTheory.lintegral_lintegral_enorm_quadraticLevelShift_sq`), showed that the analysis
transform is not square-integrable against the relatively invariant measure, on the cone or on any
signature class, so the admissibility statement over the full parameter space was withdrawn and
the endpoint of Section 7 is stated at a fixed shape matrix in
`LeanRidgelet.HA.QuadraticFixedShape`; the completed square of this file is what identifies that
network with the slice of the Section 7 network at the coefficient.  The downstream pipeline of
`LeanRidgelet.HA.QuadraticNonzero` is not rewritten over the cone measure: every property of the
relatively invariant measure it consumes is proved here for the cone measure as well, so the
substitution would be mechanical.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace NNReal

namespace LeanRidgelet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The cone and its invariance -/

/-- The positive-definite cone of quadratic parameters: those whose symmetric coefficient has a
strictly positive quadratic form off the origin. -/
def quadraticPositiveDefinite (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Set (QuadraticParameter E) :=
  {ξ | (ξ.1 : E →L[ℝ] E).IsPosDef}

theorem mem_quadraticPositiveDefinite_iff (ξ : QuadraticParameter E) :
    ξ ∈ quadraticPositiveDefinite E ↔ ∀ x : E, x ≠ 0 → 0 < ⟪x, (ξ.1 : E →L[ℝ] E) x⟫_ℝ :=
  Iff.rfl

/-- **Congruence preserves positive definiteness.**  The quadratic form of `Mᵀ A M` at `x` is the
quadratic form of `A` at `M x`, and `M` is a bijection. -/
theorem isPosDef_quadraticCongr_iff (M : E ≃ₗ[ℝ] E) (A : QuadraticSymmetric E) :
    ((quadraticCongr M A : QuadraticSymmetric E) : E →L[ℝ] E).IsPosDef ↔
      (A : E →L[ℝ] E).IsPosDef := by
  constructor
  · intro h x hx
    have := h (M.symm x) (by simpa using hx)
    rwa [inner_quadraticCongr, M.apply_symm_apply] at this
  · intro h x hx
    rw [inner_quadraticCongr]
    exact h (M x) (by simpa using hx)

/-- Membership in the cone is unchanged by the parameter action, which acts on the symmetric
coefficient by congruence. -/
theorem mem_quadraticPositiveDefinite_smul_iff (g : E ≃ᵃ[ℝ] E) (ξ : QuadraticParameter E) :
    g • ξ ∈ quadraticPositiveDefinite E ↔ ξ ∈ quadraticPositiveDefinite E :=
  isPosDef_quadraticCongr_iff g.linear.symm ξ.1

/-- **Invariance of the cone.**  The positive-definite cone is exactly its own preimage under the
parameter action, so restricting a measure to it is compatible with the action. -/
theorem preimage_smul_quadraticPositiveDefinite (g : E ≃ᵃ[ℝ] E) :
    (fun ξ : QuadraticParameter E ↦ g • ξ) ⁻¹' quadraticPositiveDefinite E =
      quadraticPositiveDefinite E :=
  Set.ext fun ξ ↦ mem_quadraticPositiveDefinite_smul_iff g ξ

/-- The cone lies in the nondegenerate locus: a positive definite operator is injective. -/
theorem quadraticPositiveDefinite_subset_quadraticNondegenerate :
    quadraticPositiveDefinite E ⊆ quadraticNondegenerate E := fun _ hξ ↦
  ContinuousLinearMap.IsPosDef.det_ne_zero hξ

/-- The cone is open, being the preimage of the open cone of positive definite operators under the
continuous projection to the symmetric coefficient. -/
theorem isOpen_quadraticPositiveDefinite : IsOpen (quadraticPositiveDefinite E) :=
  ContinuousLinearMap.isOpen_setOf_isPosDef.preimage (continuous_subtype_val.comp continuous_fst)

/-- The cone of *base parameters* `(A, b)`, with the constant coefficient dropped.  Compare
`LeanRidgelet.quadraticBaseNondegenerate`. -/
def quadraticBasePositiveDefinite (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Set (QuadraticSymmetric E × E) :=
  {p | (p.1 : E →L[ℝ] E).IsPosDef}

/-- The cone is the cylinder over the cone of base parameters: it does not see the constant
coefficient.  This is what makes it compatible with the factorization over that coefficient. -/
theorem quadraticPositiveDefinite_eq_preimage :
    quadraticPositiveDefinite E =
      {ξ : QuadraticParameter E | (ξ.1, ξ.2.1) ∈ quadraticBasePositiveDefinite E} := rfl

/-- The base cone is open. -/
theorem isOpen_quadraticBasePositiveDefinite : IsOpen (quadraticBasePositiveDefinite E) :=
  ContinuousLinearMap.isOpen_setOf_isPosDef.preimage (continuous_subtype_val.comp continuous_fst)

/-! ### Completing the square -/

/-- A *center* of a quadratic parameter: a point `x₀` with `2 A x₀ = -b`, that is, `-½ A⁻¹ b`
when `A` is invertible. -/
def IsQuadraticCenter (ξ : QuadraticParameter E) (x₀ : E) : Prop :=
  (2 : ℝ) • (ξ.1 : E →L[ℝ] E) x₀ = -ξ.2.1

/-- Every nondegenerate parameter has a center, its symmetric coefficient being surjective. -/
theorem exists_quadraticCenter {ξ : QuadraticParameter E} (hξ : ξ ∈ quadraticNondegenerate E) :
    ∃ x₀ : E, IsQuadraticCenter ξ x₀ := by
  have hdet : LinearMap.det ((ξ.1 : E →L[ℝ] E) : E →ₗ[ℝ] E) ≠ 0 := hξ
  have hker : LinearMap.ker ((ξ.1 : E →L[ℝ] E) : E →ₗ[ℝ] E) = ⊥ := by
    by_contra h
    exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h)
  have hsurj : Function.Surjective ((ξ.1 : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
    LinearMap.injective_iff_surjective.1 (LinearMap.ker_eq_bot.1 hker)
  obtain ⟨x₀, hx₀⟩ := hsurj ((-(1 / 2 : ℝ)) • ξ.2.1)
  refine ⟨x₀, ?_⟩
  change (2 : ℝ) • (ξ.1 : E →L[ℝ] E) x₀ = -ξ.2.1
  rw [show (ξ.1 : E →L[ℝ] E) x₀ = (-(1 / 2 : ℝ)) • ξ.2.1 from hx₀, smul_smul]
  norm_num

/-- Every parameter in the positive-definite cone has a center. -/
theorem exists_quadraticCenter_of_mem_quadraticPositiveDefinite {ξ : QuadraticParameter E}
    (hξ : ξ ∈ quadraticPositiveDefinite E) : ∃ x₀ : E, IsQuadraticCenter ξ x₀ :=
  exists_quadraticCenter (quadraticPositiveDefinite_subset_quadraticNondegenerate hξ)

/-- The level of a quadratic parameter at a center: the value of its scalar argument there. -/
def quadraticLevel (ξ : QuadraticParameter E) (x₀ : E) : ℝ :=
  ξ.2.2 - ⟪x₀, (ξ.1 : E →L[ℝ] E) x₀⟫_ℝ

/-- **Completing the square.**  At a center `x₀`, the scalar argument is the quadratic form of the
symmetric coefficient at `x - x₀`, plus the level.  Self-adjointness of the coefficient is used to
identify the two cross terms. -/
theorem quadraticArgument_eq_center {ξ : QuadraticParameter E} {x₀ : E}
    (hx₀ : IsQuadraticCenter ξ x₀) (x : E) :
    quadraticArgument x ξ =
      ⟪x - x₀, (ξ.1 : E →L[ℝ] E) (x - x₀)⟫_ℝ + quadraticLevel ξ x₀ := by
  obtain ⟨A, b, c⟩ := ξ
  change (2 : ℝ) • (A : E →L[ℝ] E) x₀ = -b at hx₀
  have hsym : ⟪x₀, (A : E →L[ℝ] E) x⟫_ℝ = ⟪x, (A : E →L[ℝ] E) x₀⟫_ℝ := by
    have hA : ⟪(A : E →L[ℝ] E) x₀, x⟫_ℝ = ⟪x₀, (A : E →L[ℝ] E) x⟫_ℝ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 A.2 x₀ x
    rw [← hA, real_inner_comm]
  have hb : ⟪x, b⟫_ℝ = -(2 * ⟪x, (A : E →L[ℝ] E) x₀⟫_ℝ) := by
    rw [← neg_neg b, ← hx₀, inner_neg_right, real_inner_smul_right]
  simp only [quadraticArgument, quadraticLevel, map_sub, inner_sub_left, inner_sub_right, hsym, hb]
  ring

/-- The profile of an activation at a symmetric coefficient and a level: `y ↦ g (⟪y, A y⟫ + s)`.
At a fixed coefficient every quadratic feature is a translate of a profile. -/
def quadraticProfile {Y : Type*} (A : E →L[ℝ] E) (g : ℝ → Y) (s : ℝ) (y : E) : Y :=
  g (⟪y, A y⟫_ℝ + s)

/-- **The feature family at a fixed coefficient is one profile, translated and level-shifted.**  At
a center `x₀` the vector feature is the profile of the activation at the level, evaluated at
`x - x₀`. -/
theorem quadraticVectorFeature_eq_quadraticProfile {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] (σ : ℝ → Y) {ξ : QuadraticParameter E} {x₀ : E}
    (hx₀ : IsQuadraticCenter ξ x₀) (x : E) :
    quadraticVectorFeature σ x ξ =
      quadraticProfile (ξ.1 : E →L[ℝ] E) σ (quadraticLevel ξ x₀) (x - x₀) := by
  rw [quadraticVectorFeature, quadraticArgument_eq_center hx₀]
  rfl

/-! ### The restricted measure -/

section Measure

variable [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace (QuadraticSymmetric E)] [BorelSpace (QuadraticSymmetric E)]

omit [BorelSpace E] in
/-- The cone is measurable, being open. -/
theorem measurableSet_quadraticPositiveDefinite :
    MeasurableSet (quadraticPositiveDefinite E) :=
  measurable_fst
    (ContinuousLinearMap.isOpen_setOf_isPosDef.preimage continuous_subtype_val).measurableSet

omit [BorelSpace E] in
/-- The base cone is measurable, being open. -/
theorem measurableSet_quadraticBasePositiveDefinite :
    MeasurableSet (quadraticBasePositiveDefinite E) :=
  measurable_fst
    (ContinuousLinearMap.isOpen_setOf_isPosDef.preimage continuous_subtype_val).measurableSet

/-- **The balance survives restriction to an invariant set.**  The Radon--Nikodym density of the
relatively invariant measure is a constant, so its pushforward identity is a rescaling, and a
rescaling is inherited by the restriction to any measurable set invariant under the action. -/
theorem quadraticRelativeParameter_group_map_restrict_eq_withDensity
    (lam : Measure (QuadraticParameter E)) [lam.IsAddHaarMeasure]
    {S : Set (QuadraticParameter E)} (hS : MeasurableSet S)
    (hinv : ∀ g : E ≃ᵃ[ℝ] E, (fun ξ : QuadraticParameter E ↦ g • ξ) ⁻¹' S = S)
    (g : E ≃ᵃ[ℝ] E) :
    ((quadraticRelativeMeasure lam).restrict S).map (fun ξ ↦ g⁻¹ • ξ) =
      ((quadraticRelativeMeasure lam).restrict S).withDensity
        (fun ξ ↦ (quadraticRelativeParameterJacobian g ξ : ℝ≥0∞)) := by
  have h := quadraticRelativeParameter_group_map_eq_withDensity lam g
  have hjac : (fun ξ : QuadraticParameter E ↦
        ((quadraticRelativeParameterJacobian g ξ : ℝ≥0) : ℝ≥0∞)) =
      fun _ : QuadraticParameter E ↦
        ((‖LinearMap.det (g.linear : E →ₗ[ℝ] E)‖₊⁻¹ : ℝ≥0) : ℝ≥0∞) := rfl
  rw [hjac, withDensity_const] at h ⊢
  exact Measure.map_restrict_of_map_eq_smul (quadraticParameter_measurable g⁻¹) h hS (hinv g⁻¹)

/-- **The parameter measure of the positive-definite cone**: the relatively invariant measure
restricted to the cone. -/
def quadraticPositiveMeasure (lam : Measure (QuadraticParameter E)) :
    Measure (QuadraticParameter E) :=
  (quadraticRelativeMeasure lam).restrict (quadraticPositiveDefinite E)

/-- The cone measure is σ-finite. -/
instance quadraticPositiveMeasure_sigmaFinite (lam : Measure (QuadraticParameter E))
    [SigmaFinite lam] : SigmaFinite (quadraticPositiveMeasure lam) := by
  unfold quadraticPositiveMeasure
  infer_instance

omit [BorelSpace E] in
/-- The cone measure is the Haar measure restricted to the cone and weighted: the restriction to
the nondegenerate locus is absorbed, the cone lying inside it. -/
theorem quadraticPositiveMeasure_eq (lam : Measure (QuadraticParameter E)) :
    quadraticPositiveMeasure lam =
      (lam.restrict (quadraticPositiveDefinite E)).withDensity quadraticRelativeWeight := by
  rw [quadraticPositiveMeasure, quadraticRelativeMeasure,
    restrict_withDensity measurableSet_quadraticPositiveDefinite,
    Measure.restrict_restrict measurableSet_quadraticPositiveDefinite,
    Set.inter_eq_left.2 quadraticPositiveDefinite_subset_quadraticNondegenerate]

omit [BorelSpace E] [BorelSpace (QuadraticSymmetric E)] in
/-- The cone measure is absolutely continuous with respect to the unrestricted one; in particular
almost-everywhere statements for the latter hold for the former. -/
theorem quadraticPositiveMeasure_absolutelyContinuous (lam : Measure (QuadraticParameter E)) :
    quadraticPositiveMeasure lam ≪ quadraticRelativeMeasure lam :=
  Measure.restrict_le_self.absolutelyContinuous

/-- **The balance on the cone.**  The cone measure is strongly quasi-invariant with the same
constant density `‖det L‖₊⁻¹` as the unrestricted measure, so it balances the data measure
exactly. -/
theorem quadraticPositiveParameter_group_map_eq_withDensity
    (lam : Measure (QuadraticParameter E)) [lam.IsAddHaarMeasure] (g : E ≃ᵃ[ℝ] E) :
    (quadraticPositiveMeasure lam).map (fun ξ ↦ g⁻¹ • ξ) =
      (quadraticPositiveMeasure lam).withDensity
        (fun ξ ↦ (quadraticRelativeParameterJacobian g ξ : ℝ≥0∞)) :=
  quadraticRelativeParameter_group_map_restrict_eq_withDensity lam
    measurableSet_quadraticPositiveDefinite preimage_smul_quadraticPositiveDefinite g

/-- The Radon--Nikodym-corrected parameter representation on the scalar `L²` of the cone
measure.  Compare `LeanRidgelet.quadraticRelativeParameterLpUnitaryRepresentation`. -/
noncomputable def quadraticPositiveParameterLpUnitaryRepresentation
    (lam : Measure (QuadraticParameter E)) [lam.IsAddHaarMeasure] :
    UnitaryRepresentation (E ≃ᵃ[ℝ] E) (Lp ℂ 2 (quadraticPositiveMeasure lam)) :=
  quasiInvariantLpUnitaryRepresentation quadraticRelativeParameterJacobian
    quadraticParameter_measurable
    (quadraticPositiveParameter_group_map_eq_withDensity lam)
    quadraticRelativeParameterJacobian_measurable quadraticRelativeParameterJacobian_ne_zero
    quadraticRelativeParameterJacobian_one quadraticRelativeParameterJacobian_cocycle

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- **The synthesis identity on the cone.**  The untwisted quasi-invariant Bochner synthesis
identity for the quadratic feature against the cone measure.  The ridgelet half,
`LeanRidgelet.quadraticRelativeBochnerRidgelet_intertwines`, involves only the data measure and
needs no restatement. -/
theorem quadraticPositiveBochnerSynthesis_intertwines
    (lam : Measure (QuadraticParameter E)) [lam.IsAddHaarMeasure] (σ : ℝ → Y)
    (g : E ≃ᵃ[ℝ] E) (γ : QuadraticParameter E → ℂ) (x : E) :
    bochnerSynthesis (quadraticPositiveMeasure lam) (quadraticVectorFeature σ)
        (quasiRegularAction (radonNikodymWeight quadraticRelativeParameterJacobian) g γ) x =
      quasiUnitaryPullbackAction affineDataJacobian
        (1 : UnitaryRepresentation (E ≃ᵃ[ℝ] E) Y) g
        (bochnerSynthesis (quadraticPositiveMeasure lam) (quadraticVectorFeature σ) γ) x :=
  bochnerSynthesis_quasi_intertwines (quadraticPositiveMeasure lam)
    (1 : UnitaryRepresentation (E ≃ᵃ[ℝ] E) Y) (quadraticVectorFeature σ)
    affineDataJacobian quadraticRelativeParameterJacobian quadraticParameter_measurable
    (quadraticPositiveParameter_group_map_eq_withDensity lam)
    quadraticRelativeParameterJacobian_measurable quadraticRelativeParameterJacobian_ne_zero
    (quadraticVectorFeature_jointInvariant σ)
    quadraticRelative_synthesis_radonNikodym_balance g γ x

/-! ### The factorization over the constant coefficient -/

omit [BorelSpace E] [BorelSpace (QuadraticSymmetric E)] in
/-- The base parameter measure is σ-finite: a σ-finite measure weighted by an everywhere finite
density. -/
instance quadraticBaseRelativeMeasure_sigmaFinite (κ : Measure (QuadraticSymmetric E × E))
    [SigmaFinite κ] : SigmaFinite (quadraticBaseRelativeMeasure κ) := by
  unfold quadraticBaseRelativeMeasure quadraticBaseWeight
  infer_instance

/-- The base measure of the cone: the base parameter measure restricted to the base cone. -/
def quadraticBasePositiveMeasure (κ : Measure (QuadraticSymmetric E × E)) :
    Measure (QuadraticSymmetric E × E) :=
  (quadraticBaseRelativeMeasure κ).restrict (quadraticBasePositiveDefinite E)

/-- **The cone measure factors over the constant coefficient.**  Transported along the associativity
equivalence, it is a positive finite multiple of the product of the base cone measure with the
Lebesgue measure of the constant coefficient, because the cone does not see that coefficient.
Compare `LeanRidgelet.exists_map_prodAssoc_symm_quadraticRelativeMeasure_eq_smul`; this is the
input the second-difference reduction consumes. -/
theorem exists_map_prodAssoc_symm_quadraticPositiveMeasure_eq_smul
    (lam : Measure (QuadraticParameter E)) [lam.IsAddHaarMeasure]
    (κ : Measure (QuadraticSymmetric E × E)) [κ.IsAddHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
      (quadraticPositiveMeasure lam).map MeasurableEquiv.prodAssoc.symm =
        c • (quadraticBasePositiveMeasure κ).prod (volume : Measure ℝ) := by
  obtain ⟨c, hc0, hctop, hc⟩ :=
    exists_map_prodAssoc_symm_quadraticRelativeMeasure_eq_smul lam κ
  refine ⟨c, hc0, hctop, ?_⟩
  rw [quadraticPositiveMeasure, quadraticPositiveDefinite_eq_preimage,
    quadraticBasePositiveMeasure]
  exact Measure.map_prodAssoc_symm_restrict_of_map_eq_smul
    measurableSet_quadraticBasePositiveDefinite hc

omit [BorelSpace E] [BorelSpace (QuadraticSymmetric E)] in
/-- The factorization spent on an integral, for the cone measure.  Compare
`LeanRidgelet.lintegral_quadraticRelativeMeasure_of_map_eq_smul`. -/
theorem lintegral_quadraticPositiveMeasure_of_map_eq_smul
    {lam : Measure (QuadraticParameter E)} {κ : Measure (QuadraticSymmetric E × E)} {c : ℝ≥0∞}
    (hmap : (quadraticPositiveMeasure lam).map MeasurableEquiv.prodAssoc.symm =
      c • (quadraticBasePositiveMeasure κ).prod (volume : Measure ℝ))
    {g : QuadraticParameter E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ξ, g ξ ∂(quadraticPositiveMeasure lam) =
      c * ∫⁻ p : QuadraticSymmetric E × E, ∫⁻ t, g (p.1, p.2, t) ∂(volume : Measure ℝ)
        ∂(quadraticBasePositiveMeasure κ) := by
  have hcomp : Measurable fun q : (QuadraticSymmetric E × E) × ℝ ↦ g (q.1.1, q.1.2, q.2) :=
    hg.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hkey := lintegral_map_equiv (μ := quadraticPositiveMeasure lam)
    (fun q : (QuadraticSymmetric E × E) × ℝ ↦ g (q.1.1, q.1.2, q.2)) MeasurableEquiv.prodAssoc.symm
  rw [hmap, lintegral_smul_measure, lintegral_prod _ hcomp.aemeasurable] at hkey
  exact hkey.symm

end Measure

end LeanRidgelet
