/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda, Claude
-/
module

public import LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.HalfSpace
public import LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.SphericalFunction
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Horospherical coordinates and the Abel transform on real hyperbolic space

This file is a Mathlib upstream candidate and has no dependencies on the rest of the
`LeanRidgelet` project.

Fix a boundary point `e`. In the half-space model of
`LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.HalfSpace` the horospheres with normal `e` are the
hyperplanes of constant height, so *horospherical coordinates* are just Cartesian coordinates
there: a point of the half-space is `n - h e` with `n ∈ e^⊥` and height `h > 0`, and pulling back
along the Cayley transform gives the parametrization

`Θ(t, n) = C_e(n - e^t e)`,   `t ∈ ℝ`, `n ∈ e^⊥`,

of the ball, in which the composite distance is the coordinate `t` itself, `⟨Θ(t,n), e⟩ = t`. In
the group picture `t` is the `A`-coordinate and `n` the `N`-coordinate of the Iwasawa
decomposition `G = KAN`; here `N ≅ e^⊥` is a Euclidean space carrying Lebesgue measure, which is
the normalization of `dn` this development uses.

The invariant measure in these coordinates is `e^{-2ϱt} dt dn`: the half-space density
`h^{-m} dz dh` at `h = e^t` gives `e^{-mt} e^t dt dn`, and `m - 1 = 2ϱ`. That is
`measurePreserving_horoParam`, and it is where the normalization of `dt` on `𝔞 ≅ ℝ` — and hence
the constant of the inversion formula — is fixed: `dt` is Lebesgue measure on the composite
distance.

The **Abel transform** is the integral over the horospheres with normal `e`, weighted by the
half-density,

`𝒜f(t) = e^{-ϱt} ∫_{e^⊥} f(Θ(t,n)) dn`

(Helgason, *Groups and Geometric Analysis*, Introduction (24), and *Geometric Analysis on
Symmetric Spaces*, Ch. II §3 (28), whose `𝒱F(t) = e^{ϱ t}∫_N F(a_t n · o) dn` differs by the sign
convention for `t`). Fubini in the coordinates above then gives the intertwining relation

`f̂(λ, e) = ∫_ℝ e^{-iλt} 𝒜f(t) dt`:

the Helgason--Fourier transform at the boundary point `e` is the one-dimensional Fourier transform
of the Abel transform. For a radial `f` the left side is the spherical transform `∫ f φ_{-λ} dμ`
(`LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.SphericalFunction`), which is the classical statement
that the Abel transform intertwines the spherical transform with the Euclidean Fourier transform.

## Main definitions

* `HyperbolicSpace.horoCoord`: the Cartesian coordinates `(s, n) ↦ s e + n` of `E ≅ ℝ × e^⊥`.
* `HyperbolicSpace.horoParam`: the horospherical parametrization `Θ(t,n) = C_e(n - e^t e)`.
* `HyperbolicSpace.horoMeasure`: `e^{-2ϱt} dt ⊗ dn`.
* `HyperbolicSpace.abelTransform`: `𝒜f(t) = e^{-ϱt} ∫_{e^⊥} f(Θ(t,n)) dn`.

## Main results

* `HyperbolicSpace.measurePreserving_horoCoord`: the Cartesian coordinates preserve Lebesgue
  measure.
* `HyperbolicSpace.compositeDistance_horoParam`: `⟨Θ(t,n), e⟩ = t`, and
  `HyperbolicSpace.one_sub_norm_sq_horoParam`: the radial profile of `Θ`.
* `HyperbolicSpace.measurePreserving_horoParam`: **the horospherical change of variables**,
  `Θ_*(e^{-2ϱt} dt dn) = μ`.
* `HyperbolicSpace.helgasonFourier_eq_integral_abelTransform`: **the intertwining relation**
  `f̂(λ,e) = ∫ e^{-iλt} 𝒜f(t) dt`, and `helgasonFourier_eq_fourierIntegral_abelTransform` for the
  same with Mathlib's Fourier transform, `f̂(λ,e) = 𝓕(𝒜f)(λ/2π)`.
* `HyperbolicSpace.integral_mul_sphericalFunction_eq_integral_abelTransform`: for radial `f`, the
  spherical transform is the Fourier transform of the Abel transform.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal FourierTransform

namespace HyperbolicSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## Cartesian coordinates adapted to a boundary point -/

/-- The Cartesian coordinates `(s, n) ↦ s e + n` of `E ≅ ℝ × e^⊥` adapted to the boundary point
`e`. -/
def horoCoord (e : E) (p : ℝ × (ℝ ∙ e)ᗮ) : E := p.1 • e + (p.2 : E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inner_horoCoord {e : E} (he : ‖e‖ = 1) (p : ℝ × (ℝ ∙ e)ᗮ) :
    (inner ℝ (horoCoord e p) e : ℝ) = p.1 := by
  rw [horoCoord, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
    Submodule.mem_orthogonal_singleton_iff_inner_left.1 p.2.2]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem halfSpaceHeight_horoCoord {e : E} (he : ‖e‖ = 1) (p : ℝ × (ℝ ∙ e)ᗮ) :
    halfSpaceHeight e (horoCoord e p) = -p.1 := by
  rw [halfSpaceHeight, inner_horoCoord he]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem horoCoord_mem_halfSpace_iff {e : E} (he : ‖e‖ = 1) (p : ℝ × (ℝ ∙ e)ᗮ) :
    horoCoord e p ∈ halfSpace e ↔ p.1 < 0 := by
  rw [mem_halfSpace_iff, halfSpaceHeight_horoCoord he, neg_pos]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_horoCoord (e : E) : Continuous (horoCoord e) := by
  unfold horoCoord
  fun_prop

theorem measurable_horoCoord (e : E) : Measurable (horoCoord e) :=
  (continuous_horoCoord e).measurable

/-- **Cartesian coordinates preserve Lebesgue measure.** The line `ℝ e` carries the pushforward of
Lebesgue measure, `e^⊥` its own Lebesgue measure, and the orthogonal decomposition
`E ≃ ℝe ×₂ e^⊥` is a linear isometry. -/
theorem measurePreserving_horoCoord {e : E} (he : ‖e‖ = 1) :
    MeasurePreserving (horoCoord e)
      ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ e)ᗮ)) (volume : Measure E) := by
  set K : Submodule ℝ E := ℝ ∙ e with hK
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at he
  set v : K := ⟨e, Submodule.mem_span_singleton_self e⟩ with hv
  have hv0 : v ≠ 0 := by
    intro h
    apply he0
    simpa [hv] using congrArg Subtype.val h
  have hvnorm : ‖v‖ₑ = 1 := by
    rw [← ofReal_norm, Submodule.coe_norm, hv, he]
    simp
  have h1 : MeasurePreserving (fun t : ℝ => t • v) volume (volume : Measure K) := by
    refine ⟨by fun_prop, ?_⟩
    rw [volume_eq_of_finrank_eq_one (finrank_span_singleton he0) hv0, hvnorm, one_smul]
  have h2 : MeasurePreserving (Prod.map (fun t : ℝ => t • v) (id : Kᗮ → Kᗮ))
      ((volume : Measure ℝ).prod (volume : Measure Kᗮ))
      ((volume : Measure K).prod (volume : Measure Kᗮ)) :=
    h1.prod (MeasurePreserving.id _)
  have h3 : MeasurePreserving (WithLp.toLp 2 : K × Kᗮ → WithLp 2 (K × Kᗮ))
      ((volume : Measure K).prod (volume : Measure Kᗮ)) volume :=
    WithLp.volume_preserving_toLp K Kᗮ
  have h4 : MeasurePreserving K.orthogonalDecomposition.symm
      (volume : Measure (WithLp 2 (K × Kᗮ))) volume :=
    LinearIsometryEquiv.measurePreserving _
  have h := h4.comp (h3.comp h2)
  have hfun : horoCoord e = K.orthogonalDecomposition.symm ∘ WithLp.toLp 2 ∘
      Prod.map (fun t : ℝ => t • v) (id : Kᗮ → Kᗮ) := by
    funext p
    simp [horoCoord, Submodule.orthogonalDecomposition_symm_apply, hv]
  rw [hfun]
  exact h

/-! ## Horospherical coordinates -/

/-- The horospherical parametrization of the ball, `Θ(t, n) = C_e(n - e^t e)`: the point of the
horosphere at composite distance `t` from the origin, with normal `e`, whose `N`-coordinate is
`n ∈ e^⊥`. -/
def horoParam (e : E) (p : ℝ × (ℝ ∙ e)ᗮ) : E := cayley e (horoCoord e (-Real.exp p.1, p.2))

/-- The measure `e^{-2ϱt} dt ⊗ dn` on `ℝ × e^⊥`, which `Θ` carries to the invariant measure. -/
def horoMeasure (e : E) : Measure (ℝ × (ℝ ∙ e)ᗮ) :=
  ((volume : Measure ℝ).withDensity fun t => ENNReal.ofReal (Real.exp (-(2 * rho E) * t))).prod
    volume

theorem measurable_horoParam (e : E) : Measurable (horoParam e) :=
  (measurable_cayley e).comp ((measurable_horoCoord e).comp (by fun_prop))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem horoCoord_neg_exp_mem_halfSpace {e : E} (he : ‖e‖ = 1) (p : ℝ × (ℝ ∙ e)ᗮ) :
    horoCoord e (-Real.exp p.1, p.2) ∈ halfSpace e := by
  rw [horoCoord_mem_halfSpace_iff he]
  simpa using Real.exp_pos p.1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The parametrization lands in the ball. -/
theorem norm_horoParam_lt_one {e : E} (he : ‖e‖ = 1) (p : ℝ × (ℝ ∙ e)ᗮ) :
    ‖horoParam e p‖ < 1 :=
  norm_cayley_lt_one_of_mem_halfSpace he (horoCoord_neg_exp_mem_halfSpace he p)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem poissonKernel_horoParam {e : E} (he : ‖e‖ = 1) (p : ℝ × (ℝ ∙ e)ᗮ) :
    poissonKernel (horoParam e p) e = Real.exp p.1 := by
  have hne : horoCoord e (-Real.exp p.1, p.2) ≠ e :=
    ne_of_mem_halfSpace he (horoCoord_neg_exp_mem_halfSpace he p)
  rw [horoParam, ← halfSpaceHeight_cayley he (cayley_ne hne), cayley_cayley hne,
    halfSpaceHeight_horoCoord he, neg_neg]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The composite distance is the horospherical coordinate**: `⟨Θ(t,n), e⟩ = t`. -/
theorem compositeDistance_horoParam {e : E} (he : ‖e‖ = 1) (p : ℝ × (ℝ ∙ e)ᗮ) :
    compositeDistance (horoParam e p) e = p.1 := by
  rw [compositeDistance, poissonKernel_horoParam he, Real.log_exp]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The radial profile of the horospherical parametrization,
`1 - ‖Θ(t,n)‖² = 4e^t/(‖n‖² + (e^t + 1)²)`: the Euclidean norm of `Θ(t,n)` — hence the hyperbolic
distance from the origin — depends on `n` only through `‖n‖`. This is what makes the Abel transform
of a radial function a one-dimensional integral. -/
theorem one_sub_norm_sq_horoParam {e : E} (he : ‖e‖ = 1) (p : ℝ × (ℝ ∙ e)ᗮ) :
    1 - ‖horoParam e p‖ ^ 2
      = 4 * Real.exp p.1 / (‖(p.2 : E)‖ ^ 2 + (Real.exp p.1 + 1) ^ 2) := by
  set y : E := horoCoord e (-Real.exp p.1, p.2) with hy
  have hne : y ≠ e := ne_of_mem_halfSpace he (horoCoord_neg_exp_mem_halfSpace he p)
  have hxe : horoParam e p ≠ e := cayley_ne hne
  have hP : poissonKernel (horoParam e p) e = Real.exp p.1 := poissonKernel_horoParam he p
  have hnorm : ‖horoParam e p - e‖ = 2 / ‖y - e‖ := norm_cayley_sub hne
  have hye : ‖y - e‖ ^ 2 = ‖(p.2 : E)‖ ^ 2 + (Real.exp p.1 + 1) ^ 2 := by
    have horth : (inner ℝ (p.2 : E) e : ℝ) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 p.2.2
    have hy' : y - e = (p.2 : E) - (Real.exp p.1 + 1) • e := by
      simp only [hy, horoCoord]
      rw [add_smul, one_smul, neg_smul]
      abel
    rw [hy', norm_sub_sq_real, real_inner_smul_right, horth, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, he]
    ring
  have hxne : ‖horoParam e p - e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_sub_ne_zero_of_ne hxe)
  have key : 1 - ‖horoParam e p‖ ^ 2
      = poissonKernel (horoParam e p) e * ‖horoParam e p - e‖ ^ 2 := by
    rw [poissonKernel, div_mul_cancel₀ _ hxne]
  rw [key, hP, hnorm, div_pow, hye]
  ring

theorem range_neg_exp : range (fun t : ℝ => -Real.exp t) = Iio 0 := by
  ext s
  simp only [mem_range, mem_Iio]
  constructor
  · rintro ⟨t, rfl⟩
    simpa using Real.exp_pos t
  · intro hs
    refine ⟨Real.log (-s), ?_⟩
    rw [Real.exp_log (by linarith), neg_neg]

theorem injective_neg_exp : Function.Injective (fun t : ℝ => -Real.exp t) := by
  intro s t h
  exact Real.exp_injective (neg_injective h)

/-- The horospherical change of variables, as an identity of lower Lebesgue integrals. Read from
right to left: the invariant measure goes to the half-space along the Cayley transform, the
half-space is `{s < 0} × e^⊥` in Cartesian coordinates, and the substitution `s = -e^t` on the line
turns the density `h^{-m} dh` into `e^{-(m-1)t} dt = e^{-2ϱt} dt`. -/
theorem lintegral_horoParam {e : E} (he : ‖e‖ = 1) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g (horoParam e p) ∂(horoMeasure e) = ∫⁻ x, g x ∂(invariantMeasure E) := by
  set m : ℕ := Module.finrank ℝ E with hm
  set H : E → ℝ≥0∞ := fun y => ENNReal.ofReal ((halfSpaceHeight e y)⁻¹ ^ m) * g (cayley e y)
    with hH
  have hHm : Measurable H :=
    (((measurable_halfSpaceHeight e).inv.pow_const _).ennreal_ofReal).mul
      (hg.comp (measurable_cayley e))
  have hmeasK : Measurable fun p : ℝ × (ℝ ∙ e)ᗮ => (halfSpace e).indicator H (horoCoord e p) :=
    (hHm.indicator (measurableSet_halfSpace e)).comp (measurable_horoCoord e)
  rw [lintegral_invariantMeasure_eq_lintegral_halfSpace he hg,
    ← lintegral_indicator (measurableSet_halfSpace e),
    ← (measurePreserving_horoCoord he).lintegral_comp (hHm.indicator (measurableSet_halfSpace e)),
    lintegral_prod_symm _ hmeasK.aemeasurable, horoMeasure,
    lintegral_prod_symm (fun p => g (horoParam e p))
      (hg.comp (measurable_horoParam e)).aemeasurable]
  refine lintegral_congr fun n => ?_
  have hdens : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-(2 * rho E) * t)) := by
    fun_prop
  have hgm : Measurable fun t : ℝ => g (horoParam e (t, n)) :=
    hg.comp ((measurable_horoParam e).comp (measurable_id.prodMk measurable_const))
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens hgm]
  have hset : (fun s : ℝ => (halfSpace e).indicator H (horoCoord e (s, n)))
      = (Iio 0).indicator fun s : ℝ => H (horoCoord e (s, n)) := by
    funext s
    by_cases hs : s < 0
    · rw [indicator_of_mem (mem_Iio.2 hs),
        indicator_of_mem ((horoCoord_mem_halfSpace_iff he _).2 hs)]
    · rw [indicator_of_notMem (by rwa [horoCoord_mem_halfSpace_iff he]),
        indicator_of_notMem (by simpa using hs)]
  rw [hset, lintegral_indicator measurableSet_Iio, ← range_neg_exp, ← image_univ,
    lintegral_image_eq_lintegral_abs_deriv_mul (f := fun t : ℝ => -Real.exp t)
      (f' := fun t : ℝ => -Real.exp t) MeasurableSet.univ
      (fun t _ => ((Real.hasDerivAt_exp t).neg).hasDerivWithinAt) injective_neg_exp.injOn,
    Measure.restrict_univ]
  refine lintegral_congr fun t => ?_
  simp only [Pi.mul_apply, hH, horoParam]
  rw [halfSpaceHeight_horoCoord he, neg_neg, abs_neg, abs_of_pos (Real.exp_pos t), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos t).le]
  congr 2
  have h2rho : 2 * rho E = (m : ℝ) - 1 := by
    rw [rho, hm]; ring
  rw [h2rho, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- **The horospherical change of variables.** The parametrization `Θ(t,n) = C_e(n - e^t e)`
carries `e^{-2ϱt} dt ⊗ dn` on `ℝ × e^⊥` to the invariant measure of the ball. This fixes the
normalization of `dt` on `𝔞 ≅ ℝ` — Lebesgue measure in the composite distance — and of `dn` on
`N ≅ e^⊥` — Lebesgue measure of the Euclidean space `e^⊥`. -/
theorem measurePreserving_horoParam {e : E} (he : ‖e‖ = 1) :
    MeasurePreserving (horoParam e) (horoMeasure e) (invariantMeasure E) := by
  refine ⟨measurable_horoParam e, ?_⟩
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg (measurable_horoParam e), lintegral_horoParam he hg]

/-! ## The Abel transform -/

/-- **The Abel transform** with respect to the boundary point `e`,
`𝒜f(t) = e^{-ϱt} ∫_{e^⊥} f(Θ(t,n)) dn`: the integral of `f` over the horosphere at composite
distance `t` with normal `e`, against Lebesgue measure in the `N`-coordinate, weighted by the
half-density `e^{-ϱt}`. -/
def abelTransform (e : E) (f : E → ℂ) (t : ℝ) : ℂ :=
  Real.exp (-(rho E) * t) * ∫ n : (ℝ ∙ e)ᗮ, f (horoParam e (t, n))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The density `e^{-2ϱt}` of the horospherical measure absorbs the weight `e^{ϱt}` of the
Helgason--Fourier kernel into the half-density `e^{-ϱt}` of the Abel transform, leaving the plane
wave `e^{-iλt}`. -/
theorem exp_mul_horosphericalCharacter_neg (lam t : ℝ) :
    (Real.exp (-(2 * rho E) * t) : ℂ) * SymmetricSpace.horosphericalCharacter (rho E) (-lam) t
      = Complex.exp (-(Complex.I * lam * t)) * (Real.exp (-(rho E) * t) : ℂ) := by
  rw [SymmetricSpace.horosphericalCharacter, Complex.ofReal_exp, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-- **The Abel transform intertwines the Helgason--Fourier transform with the one-dimensional
Fourier transform**: at the boundary point `e`,

`f̂(λ, e) = ∫_ℝ e^{-iλt} 𝒜f(t) dt`.

The proof is the horospherical change of variables followed by Fubini: on the horosphere at
composite distance `t` the kernel `e^{(-iλ+ϱ)⟨x,e⟩}` is the constant `e^{(-iλ+ϱ)t}`, and
`e^{-2ϱt} e^{(-iλ+ϱ)t} = e^{-iλt} e^{-ϱt}`. The hypothesis is the integrability of the
Helgason--Fourier integrand, which is what the transform needs to be defined by an integral at
all. -/
theorem helgasonFourier_eq_integral_abelTransform {e : E} (he : ‖e‖ = 1) (f : E → ℂ) (lam : ℝ)
    (hf : Integrable (fun x => f x *
      SymmetricSpace.horosphericalCharacter (rho E) (-lam) (compositeDistance x e))
      (invariantMeasure E)) :
    helgasonFourier f lam ⟨e, mem_sphere_zero_iff_norm.2 he⟩
      = ∫ t : ℝ, Complex.exp (-(Complex.I * lam * t)) * abelTransform e f t := by
  have hmp := measurePreserving_horoParam he
  set F : E → ℂ := fun x =>
    f x * SymmetricSpace.horosphericalCharacter (rho E) (-lam) (compositeDistance x e) with hF
  have hFm : AEStronglyMeasurable F (Measure.map (horoParam e) (horoMeasure e)) := by
    rw [hmp.map_eq]; exact hf.1
  have h1 : helgasonFourier f lam ⟨e, mem_sphere_zero_iff_norm.2 he⟩
      = ∫ x, F x ∂(invariantMeasure E) := rfl
  have hint : Integrable (F ∘ horoParam e) (horoMeasure e) := by
    rw [← integrable_map_measure hFm (measurable_horoParam e).aemeasurable, hmp.map_eq]
    exact hf
  have hFp : ∀ p : ℝ × (ℝ ∙ e)ᗮ, F (horoParam e p)
      = f (horoParam e p) * SymmetricSpace.horosphericalCharacter (rho E) (-lam) p.1 := by
    intro p
    simp only [hF, compositeDistance_horoParam he]
  rw [h1, ← hmp.map_eq, integral_map (measurable_horoParam e).aemeasurable hFm]
  change (∫ p, (F ∘ horoParam e) p ∂(horoMeasure e)) = _
  rw [horoMeasure] at hint ⊢
  rw [integral_prod _ hint,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun t => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, abelTransform, Function.comp_apply, hFp]
  rw [integral_mul_const, Complex.real_smul]
  calc (Real.exp (-(2 * rho E) * t) : ℂ) * ((∫ n : (ℝ ∙ e)ᗮ, f (horoParam e (t, n))) *
          SymmetricSpace.horosphericalCharacter (rho E) (-lam) t)
      = ((Real.exp (-(2 * rho E) * t) : ℂ) *
          SymmetricSpace.horosphericalCharacter (rho E) (-lam) t) *
          ∫ n : (ℝ ∙ e)ᗮ, f (horoParam e (t, n)) := by ring
    _ = _ := by
        rw [exp_mul_horosphericalCharacter_neg]
        ring

/-- The intertwining relation with Mathlib's Fourier transform `𝓕g(w) = ∫ e^{-2πitw} g(t) dt`:
`f̂(λ, e) = 𝓕(𝒜f)(λ/2π)`. The rescaling of the frequency is the usual one between the angular
and the Mathlib normalizations. -/
theorem helgasonFourier_eq_fourierIntegral_abelTransform {e : E} (he : ‖e‖ = 1) (f : E → ℂ)
    (lam : ℝ)
    (hf : Integrable (fun x => f x *
      SymmetricSpace.horosphericalCharacter (rho E) (-lam) (compositeDistance x e))
      (invariantMeasure E)) :
    helgasonFourier f lam ⟨e, mem_sphere_zero_iff_norm.2 he⟩
      = 𝓕 (abelTransform e f) (lam / (2 * Real.pi)) := by
  rw [helgasonFourier_eq_integral_abelTransform he f lam hf, Real.fourier_real_eq]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [Real.fourierChar_apply, Circle.smul_def, smul_eq_mul]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

/-- **The Abel transform intertwines the spherical transform with the Fourier transform.** For a
radial `f`, `∫ f(x) φ_{-λ}(x) dμ(x) = ∫_ℝ e^{-iλt} 𝒜f(t) dt`: the spherical transform of `f` is the
Fourier transform of its Abel transform (Helgason, *Groups and Geometric Analysis*,
Introduction (24); *Geometric Analysis on Symmetric Spaces*, Ch. II §3 (28)). -/
theorem integral_mul_sphericalFunction_eq_integral_abelTransform [Nontrivial E] {e : E}
    (he : ‖e‖ = 1) {f : E → ℂ} (hf : ∀ x y : E, ‖x‖ = ‖y‖ → f x = f y) (lam : ℝ)
    (hint : Integrable (fun p : E × sphere (0 : E) 1 =>
      f p.1 * SymmetricSpace.horosphericalCharacter (rho E) (-lam) (boundaryDistance p.1 p.2))
      ((invariantMeasure E).prod (boundaryMeasure E)))
    (hfe : Integrable (fun x => f x *
      SymmetricSpace.horosphericalCharacter (rho E) (-lam) (compositeDistance x e))
      (invariantMeasure E)) :
    ∫ x, f x * sphericalFunction (-lam) x ∂(invariantMeasure E)
      = ∫ t : ℝ, Complex.exp (-(Complex.I * lam * t)) * abelTransform e f t := by
  rw [integral_mul_sphericalFunction_of_radial hf lam ⟨e, mem_sphere_zero_iff_norm.2 he⟩ hint,
    helgasonFourier_eq_integral_abelTransform he f lam hfe]

end HyperbolicSpace

end

end
