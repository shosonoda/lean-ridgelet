/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda, Claude
-/
module

public import LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.BoundaryMeasure
public import LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.SphericalInversion

/-!
# The Helgason--Fourier inversion formula on `ℍ³`

This file is a Mathlib upstream candidate and has no dependencies on the rest of the
`LeanRidgelet` project.

The inversion formula at the origin
(`LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.SphericalInversion`) is transported to every point
`a` of the ball by the involution `σ_a = -φ_a`, which exchanges `a` and the origin. For a test
function `f` put `g = f ∘ σ_a` on the ball (and `0` outside); then `g(0) = f(a)`, `g` is again
smooth with compact support in the ball, and the Möbius invariance of the volume measure together
with the cocycle of the composite distance give

`ĝ(λ, v) = f̂(λ, σ_a v) e^{(-iλ+ϱ)(-⟨a, σ_a v⟩)}`.

Averaging over the boundary and changing variables `u = σ_a v` by the quasi-invariance of the
boundary measure (`LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.BoundaryMeasure`),

`∫ ĝ(λ,v) dv = ∫ f̂(λ,u) e^{(-iλ+ϱ)(-⟨a,u⟩)} P(a,u)^{m-1} du = ∫ f̂(λ,u) e^{(iλ+ϱ)⟨a,u⟩} du`,

since `P(a,u)^{m-1} = e^{2ϱ⟨a,u⟩}`. The right side is the inner integral of the inversion formula at
`a`, the left side that of the inversion formula for `g` at the origin, and the latter is `g(0)`.

The result is **the Helgason--Fourier inversion formula on `ℍ³`**, `HyperbolicSpace.HasInversion`
with `|W| = 4` and the `c`-function `c(λ) = π/(iλ)` of this development, for every smooth
compactly supported function on the ball. The constant is the one derived at the origin; the
transport adds none.

## Main definitions

* `HyperbolicSpace.mobiusTransport`: `g = f ∘ σ_a` on the ball, `0` outside.

## Main results

* `HyperbolicSpace.measurePreserving_mobiusInvol`: `σ_a` preserves the invariant measure.
* `HyperbolicSpace.contDiff_mobiusTransport`, `HyperbolicSpace.hasCompactSupport_mobiusTransport`,
  `HyperbolicSpace.tsupport_mobiusTransport_subset`: the transported test function is a test
  function.
* `HyperbolicSpace.helgasonFourier_mobiusTransport`: `ĝ(λ,v) = f̂(λ,σ_a v) e^{(-iλ+ϱ)(-⟨a,σ_a v⟩)}`.
* `HyperbolicSpace.integral_helgasonFourier_mobiusTransport`: **the boundary average of `ĝ` is
  the inner integral of the inversion formula for `f` at `a`.**
* `HyperbolicSpace.hasInversion_of_finrank_eq_three`: **the Helgason--Fourier inversion formula
  on `ℍ³`.**
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace HyperbolicSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Smoothness of the Möbius transformations -/

/-- The Möbius transformation is smooth wherever its denominator does not vanish. -/
theorem contDiffAt_mobius_of_ne {n : WithTop ℕ∞} {x a : E} (hB : mobiusBracketSq x a ≠ 0) :
    ContDiffAt ℝ n (mobius a) x := by
  have hBr : ContDiff ℝ n fun x : E => mobiusBracketSq x a := by
    unfold mobiusBracketSq
    exact (contDiff_const.sub (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const))).add
      ((contDiff_norm_sq ℝ).mul contDiff_const)
  have hN : ContDiff ℝ n (mobiusNum a) := by
    unfold mobiusNum
    exact (contDiff_const.smul (contDiff_id.sub contDiff_const)).sub
      (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).smul contDiff_const)
  unfold mobius
  exact (hBr.contDiffAt.inv hB).smul hN.contDiffAt

theorem contDiffAt_mobiusInvol_of_ne {n : WithTop ℕ∞} {x a : E} (hB : mobiusBracketSq x a ≠ 0) :
    ContDiffAt ℝ n (mobiusInvol a) x :=
  (contDiffAt_mobius_of_ne hB).neg

/-! ## The composite distance under the involution -/

omit [InnerProductSpace ℝ E] in
theorem compositeDistance_neg_neg (x u : E) :
    compositeDistance (-x) (-u) = compositeDistance x u := by
  simp only [compositeDistance, poissonKernel, norm_neg, neg_sub_neg, norm_sub_rev]

/-- The transformation law of the composite distance under `σ_a`, with the involution on the point
only: `⟨σ_a y, v⟩ = ⟨y, σ_a v⟩ - ⟨a, σ_a v⟩`. -/
theorem compositeDistance_mobiusInvol_left {y v a : E} (hy : ‖y‖ < 1) (hv : ‖v‖ = 1)
    (ha : ‖a‖ < 1) :
    compositeDistance (mobiusInvol a y) v
      = compositeDistance y (mobiusInvol a v) - compositeDistance a (mobiusInvol a v) := by
  have hσv : ‖mobiusInvol a v‖ = 1 := norm_mobiusInvol_of_norm_eq_one ha hv
  have h := compositeDistance_mobius hy hσv ha
  rw [show mobius a (mobiusInvol a v) = -v by
      rw [← neg_mobiusInvol, mobiusInvol_mobiusInvol hv.le ha],
    show mobius a y = -mobiusInvol a y from (neg_mobiusInvol a y).symm, compositeDistance_neg_neg]
    at h
  exact h

/-! ## The invariant measure under the involution -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem map_mobius_invariantMeasure [Nontrivial E] {a : E} (ha : ‖a‖ < 1) :
    Measure.map (mobius a) (invariantMeasure E) = invariantMeasure E := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg (measurable_mobius a), lintegral_invariantMeasure_comp_mobius ha hg]

/-- **The involution `σ_a` preserves the invariant measure**: `φ_a` does, and so does `-1`. -/
theorem measurePreserving_mobiusInvol [Nontrivial E] {a : E} (ha : ‖a‖ < 1) :
    MeasurePreserving (mobiusInvol a) (invariantMeasure E) (invariantMeasure E) := by
  have hneg : MeasurePreserving (fun x : E => -x) (invariantMeasure E) (invariantMeasure E) :=
    measurePreserving_invariantMeasure (LinearIsometryEquiv.neg ℝ)
  have hcomp := hneg.comp ⟨measurable_mobius a, map_mobius_invariantMeasure ha⟩
  exact hcomp

/-- The invariant measure is concentrated on the ball. -/
theorem ae_norm_lt_one_invariantMeasure : ∀ᵐ x ∂(invariantMeasure E), ‖x‖ < 1 := by
  have h : ∀ᵐ x ∂((volume : Measure E).restrict (poincareBall E)), ‖x‖ < 1 := by
    filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0 : E)) (ε := 1))] with x hx
    exact mem_ball_zero_iff.1 hx
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-! ## The transported test function -/

/-- The transported test function `g = f ∘ σ_a` on the ball, `0` outside, so that `g(0) = f(a)`. -/
def mobiusTransport (a : E) (f : E → ℂ) (x : E) : ℂ :=
  if ‖x‖ < 1 then f (mobiusInvol a x) else 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mobiusTransport_of_norm_lt {a : E} (f : E → ℂ) {x : E} (hx : ‖x‖ < 1) :
    mobiusTransport a f x = f (mobiusInvol a x) := if_pos hx

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mobiusTransport_zero (a : E) (f : E → ℂ) : mobiusTransport a f 0 = f a := by
  rw [mobiusTransport_of_norm_lt f (by simp), mobiusInvol_zero_right]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The support of the transported function is the image of the support under `σ_a`. -/
theorem support_mobiusTransport_subset {a : E} (ha : ‖a‖ < 1) (f : E → ℂ) :
    Function.support (mobiusTransport a f) ⊆ mobiusInvol a '' tsupport f := by
  intro x hx
  rw [Function.mem_support] at hx
  by_cases hx1 : ‖x‖ < 1
  · rw [mobiusTransport_of_norm_lt f hx1] at hx
    refine ⟨mobiusInvol a x, subset_tsupport f hx, mobiusInvol_mobiusInvol hx1.le ha⟩
  · exact absurd (if_neg hx1) hx

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem isCompact_image_mobiusInvol_tsupport {a : E} (ha : ‖a‖ < 1) {f : E → ℂ}
    (hsupp : HasCompactSupport f) (hball : tsupport f ⊆ poincareBall E) :
    IsCompact (mobiusInvol a '' tsupport f) := by
  refine hsupp.image_of_continuousOn fun x hx => ?_
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 (hball hx)
  exact (contDiffAt_mobiusInvol_of_ne (n := 1) (mobiusBracketSq_ne_zero hx1.le ha)).continuousAt
    |>.continuousWithinAt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem image_mobiusInvol_tsupport_subset {a : E} (ha : ‖a‖ < 1) {f : E → ℂ}
    (hball : tsupport f ⊆ poincareBall E) :
    mobiusInvol a '' tsupport f ⊆ poincareBall E := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_ball_zero_iff.2 (norm_mobiusInvol_lt_one (mem_ball_zero_iff.1 (hball hx)) ha)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tsupport_mobiusTransport_subset {a : E} (ha : ‖a‖ < 1) {f : E → ℂ}
    (hsupp : HasCompactSupport f) (hball : tsupport f ⊆ poincareBall E) :
    tsupport (mobiusTransport a f) ⊆ mobiusInvol a '' tsupport f :=
  closure_minimal (support_mobiusTransport_subset ha f)
    (isCompact_image_mobiusInvol_tsupport ha hsupp hball).isClosed

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_mobiusTransport {a : E} (ha : ‖a‖ < 1) {f : E → ℂ}
    (hsupp : HasCompactSupport f) (hball : tsupport f ⊆ poincareBall E) :
    HasCompactSupport (mobiusTransport a f) :=
  (isCompact_image_mobiusInvol_tsupport ha hsupp hball).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_mobiusTransport_subset ha hsupp hball)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tsupport_mobiusTransport_subset_ball {a : E} (ha : ‖a‖ < 1) {f : E → ℂ}
    (hsupp : HasCompactSupport f) (hball : tsupport f ⊆ poincareBall E) :
    tsupport (mobiusTransport a f) ⊆ poincareBall E :=
  (tsupport_mobiusTransport_subset ha hsupp hball).trans
    (image_mobiusInvol_tsupport_subset ha hball)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The transported test function is smooth**: on the open ball it is `f ∘ σ_a`, and off the
compact set `σ_a(tsupport f) ⊆ ball` it vanishes. -/
theorem contDiff_mobiusTransport {a : E} (ha : ‖a‖ < 1) {f : E → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hsupp : HasCompactSupport f)
    (hball : tsupport f ⊆ poincareBall E) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mobiusTransport a f) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : ‖x‖ < 1
  · have hev : mobiusTransport a f =ᶠ[𝓝 x] fun y => f (mobiusInvol a y) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
      exact mobiusTransport_of_norm_lt f (mem_ball_zero_iff.1 hy)
    exact (hf.contDiffAt.comp x
      (contDiffAt_mobiusInvol_of_ne (mobiusBracketSq_ne_zero hx.le ha))).congr_of_eventuallyEq hev
  · have hK : IsCompact (mobiusInvol a '' tsupport f) :=
      isCompact_image_mobiusInvol_tsupport ha hsupp hball
    have hxK : x ∉ mobiusInvol a '' tsupport f := fun h =>
      hx (mem_ball_zero_iff.1 (image_mobiusInvol_tsupport_subset ha hball h))
    have hev : mobiusTransport a f =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      by_contra h
      exact hy (support_mobiusTransport_subset ha f h)
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-! ## The transform of the transported function -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- `P(a,u)^{m-1} e^{(-iλ+ϱ)(-⟨a,u⟩)} = e^{(iλ+ϱ)⟨a,u⟩}` on the boundary: the Radon--Nikodym
derivative of the boundary measure absorbs the reflected character into the inversion kernel. -/
theorem poissonKernel_pow_smul_horosphericalCharacter_neg [Nontrivial E] {a u : E} (ha : ‖a‖ < 1)
    (hu : ‖u‖ = 1) (lam : ℝ) :
    (poissonKernel a u ^ (Module.finrank ℝ E - 1)) •
        SymmetricSpace.horosphericalCharacter (rho E) (-lam) (-compositeDistance a u)
      = SymmetricSpace.horosphericalCharacter (rho E) lam (compositeDistance a u) := by
  have hm : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hP : poissonKernel a u = Real.exp (compositeDistance a u) :=
    (exp_compositeDistance ha hu).symm
  have h2 : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) = 2 * rho E := by
    rw [Nat.cast_sub hm, rho]
    push_cast
    ring
  rw [hP, ← Real.exp_nat_mul, h2, Complex.real_smul, SymmetricSpace.horosphericalCharacter,
    SymmetricSpace.horosphericalCharacter, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-- **The transform of the transported function**: `ĝ(λ, v) = f̂(λ, σ_a v) e^{(-iλ+ϱ)(-⟨a,σ_a v⟩)}`,
by the invariance of the volume measure under `σ_a` and the cocycle of the composite distance. -/
theorem helgasonFourier_mobiusTransport [Nontrivial E] {a : E} (ha : ‖a‖ < 1) {f : E → ℂ}
    (hf : Continuous f) (lam : ℝ) (v : sphere (0 : E) 1) :
    helgasonFourier (mobiusTransport a f) lam v
      = helgasonFourier f lam (boundaryMobiusInvol a ha v) *
        SymmetricSpace.horosphericalCharacter (rho E) (-lam)
          (-boundaryDistance a (boundaryMobiusInvol a ha v)) := by
  have hv : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  set G : E → ℂ := fun x => mobiusTransport a f x *
    SymmetricSpace.horosphericalCharacter (rho E) (-lam) (boundaryDistance x v) with hG
  have hgm : Measurable (mobiusTransport a f) := by
    unfold mobiusTransport
    exact Measurable.ite (measurableSet_lt measurable_norm measurable_const)
      (hf.measurable.comp (measurable_mobiusInvol a)) measurable_const
  have hGm : AEStronglyMeasurable G (invariantMeasure E) :=
    (hgm.mul (measurable_horosphericalCharacter_compositeDistance_left (E := E) (rho E) (-lam)
      (v : E))).aestronglyMeasurable
  have hmp := measurePreserving_mobiusInvol (E := E) ha
  rw [helgasonFourier_eq, helgasonFourier_eq, ← integral_mul_const]
  change ∫ x, G x ∂(invariantMeasure E) = _
  have hchg : ∫ x, G x ∂(invariantMeasure E)
      = ∫ x, G (mobiusInvol a x) ∂(invariantMeasure E) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map (measurable_mobiusInvol a).aemeasurable (by rwa [hmp.map_eq])
  rw [hchg]
  refine integral_congr_ae ((ae_norm_lt_one_invariantMeasure (E := E)).mono fun y hy => ?_)
  simp only [hG, boundaryDistance, coe_boundaryMobiusInvol]
  rw [mobiusTransport_of_norm_lt f (norm_mobiusInvol_lt_one hy ha),
    mobiusInvol_mobiusInvol hy.le ha, compositeDistance_mobiusInvol_left hy hv ha, sub_eq_add_neg,
    SymmetricSpace.horosphericalCharacter_add, mul_assoc]

/-- **The boundary average of the transform of the transported function is the inner integral of
the inversion formula at `a`**:

`∫ ĝ(λ,v) dv = ∫ f̂(λ,u) e^{(iλ+ϱ)⟨a,u⟩} du`,

by the quasi-invariance of the boundary measure under `σ_a`. -/
theorem integral_helgasonFourier_mobiusTransport [Nontrivial E] {a : E} (ha : ‖a‖ < 1)
    {f : E → ℂ} (hf : Continuous f) (lam : ℝ) :
    ∫ v : sphere (0 : E) 1, helgasonFourier (mobiusTransport a f) lam v ∂(boundaryMeasure E)
      = ∫ u : sphere (0 : E) 1, helgasonFourier f lam u *
          SymmetricSpace.horosphericalCharacter (rho E) lam (boundaryDistance a u)
          ∂(boundaryMeasure E) := by
  set G : sphere (0 : E) 1 → ℂ := fun u => helgasonFourier f lam u *
    SymmetricSpace.horosphericalCharacter (rho E) (-lam) (-boundaryDistance a u) with hG
  have hGm : Measurable G :=
    (measurable_helgasonFourier f hf.measurable lam).mul
      ((continuous_horosphericalCharacter _ _).measurable.comp (measurable_boundaryDistance a).neg)
  calc ∫ v : sphere (0 : E) 1, helgasonFourier (mobiusTransport a f) lam v ∂(boundaryMeasure E)
      = ∫ v : sphere (0 : E) 1, G (boundaryMobiusInvol a ha v) ∂(boundaryMeasure E) := by
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        exact helgasonFourier_mobiusTransport ha hf lam v
    _ = ∫ u : sphere (0 : E) 1, (poissonKernel a u ^ (Module.finrank ℝ E - 1)) • G u
          ∂(boundaryMeasure E) := integral_comp_boundaryMobiusInvol ha hGm
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
        simp only [hG, boundaryDistance]
        rw [← mul_smul_comm, poissonKernel_pow_smul_horosphericalCharacter_neg ha hu]

/-! ## The inversion formula -/

/-- The inversion integral of `f` at `a` is the inversion integral of the transported function at
the origin. -/
theorem helgasonInversionIntegral_eq_mobiusTransport_zero [Nontrivial E] {a : E} (ha : ‖a‖ < 1)
    {f : E → ℂ} (hf : Continuous f) (kappa : ℝ → ℝ) :
    SymmetricSpace.helgasonInversionIntegral (volume : Measure ℝ) (boundaryMeasure E)
        boundaryDistance (rho E) (helgasonFourier f) kappa a
      = SymmetricSpace.helgasonInversionIntegral (volume : Measure ℝ) (boundaryMeasure E)
        boundaryDistance (rho E) (helgasonFourier (mobiusTransport a f)) kappa 0 := by
  simp only [SymmetricSpace.helgasonInversionIntegral]
  refine integral_congr_ae (Eventually.of_forall fun lam => ?_)
  simp only [boundaryDistance_origin, SymmetricSpace.horosphericalCharacter_zero_right, mul_one]
  rw [integral_mul_const, integral_helgasonFourier_mobiusTransport ha hf lam, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  ring

/-- **The Helgason--Fourier inversion formula on `ℍ³`**: for every smooth compactly supported
`f` on the ball and every `x` in the ball,

`f(x) = ∫_ℝ ∫_{𝕊²} f̂(λ,u) (4 |c(λ)|²)^{-1} e^{(iλ+ϱ)⟨x,u⟩} du dλ`,

with `c(λ) = π/(iλ)`, so the density is `λ²/(4π²)`. In the normalization of this development —
`dλ` Lebesgue on `ℝ`, `dn` Lebesgue on `e^⊥` in the Abel transform and the Harish-Chandra
integral, boundary measure of mass one — the constant `|W|` of the inversion formula is `4`. -/
theorem hasInversion_of_finrank_eq_three (h3 : Module.finrank ℝ E = 3) {f : E → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hsupp : HasCompactSupport f)
    (hball : tsupport f ⊆ poincareBall E) :
    HasInversion 4 (fun t : ℝ => cFunction E t) f := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [h3]; norm_num)
  intro a ha
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  have hg := helgasonInversionIntegral_zero_of_finrank_eq_three h3
    (contDiff_mobiusTransport ha' hf hsupp hball)
    (hasCompactSupport_mobiusTransport ha' hsupp hball)
    (tsupport_mobiusTransport_subset_ball ha' hsupp hball)
  rw [mobiusTransport_zero] at hg
  exact (helgasonInversionIntegral_eq_mobiusTransport_zero ha' hf.continuous _).trans hg

end HyperbolicSpace

end

end
