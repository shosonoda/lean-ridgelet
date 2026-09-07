/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda, Claude
-/
module

public import LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.AbelTransform
public import LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.CFunction
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Abel transform of a radial function on `ℍ³`

This file is a Mathlib upstream candidate and has no dependencies on the rest of the
`LeanRidgelet` project.

On `ℍ³` the Abel transform of a radial function `x ↦ F₀(‖x‖)` is a one-dimensional integral whose
second derivative at the origin recovers `F₀(0)`. This is the geometric input of the inversion
formula for the spherical transform in dimension three, where the Plancherel density is a multiple
of `λ²` and inversion is "differentiate the Abel transform twice at the origin".

In the horospherical coordinates of `LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.AbelTransform`,
`1 - ‖Θ(t,n)‖² = 4e^t/(‖n‖² + (e^t+1)²)`, so `‖Θ(t,n)‖` depends on `n ∈ e^⊥ ≅ ℝ²` only through
`‖n‖`. Polar coordinates in `e^⊥` and the substitution `s = ‖Θ(t,n)‖²` give, for `ϱ = 1`,

`𝒜(F₀ ∘ ‖·‖)(t) = 4π ∫_{τ(t)²}^{1} F₀(√s) (1-s)^{-2} ds`,   `τ(t) = (e^t-1)/(e^t+1) = tanh(t/2)`,

and the fundamental theorem of calculus then gives, for even `F₀`,

`(𝒜(F₀ ∘ ‖·‖))'(t) = -2π sinh(t) F₀(τ(t))`,   hence   `(𝒜(F₀ ∘ ‖·‖))''(0) = -2π F₀(0)`.

The derivative formula also shows that the Abel transform of a smooth radial function is smooth,
and it vanishes for `|t|` large when `F₀` vanishes near the boundary, so it is a smooth compactly
supported function of `t`. In terms of the hyperbolic distance `d = 2 artanh ‖x‖` the formula reads
`𝒜f(t) = 2π ∫_{|t|}^∞ F(d) sinh d dd`, the classical form.

## Main definitions

* `HyperbolicSpace.horoRadius`: `τ(t) = (e^t-1)/(e^t+1)`, the Euclidean radius of the horosphere at
  composite distance `t` measured at its closest point to the origin.
* `HyperbolicSpace.radialKernel`: the integrand `s ↦ (1-s)^{-2} F₀(√s)`.

## Main results

* `HyperbolicSpace.integral_Ioi_smul_eq_integral_Ioo`: the substitution `s = 1 - 4q/(ρ² + a²)`.
* `HyperbolicSpace.integral_norm_eq_two_pi_smul`: polar coordinates in dimension two.
* `HyperbolicSpace.abelTransform_radial_of_finrank_eq_three`: **the Abel transform of a radial
  function on `ℍ³` as a one-dimensional integral.**
* `HyperbolicSpace.hasDerivAt_abelTransform_radial`: its derivative, `-2π sinh(t) F₀(τ(t))`.
* `HyperbolicSpace.deriv_deriv_abelTransform_radial_zero`: **`(𝒜(F₀ ∘ ‖·‖))''(0) = -2π F₀(0)`.**
* `HyperbolicSpace.contDiff_abelTransform_radial`,
  `HyperbolicSpace.hasCompactSupport_abelTransform_radial`: it is smooth with compact support.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ContDiff

namespace HyperbolicSpace

/-! ## One-dimensional lemmas -/

/-- **The substitution `s = 1 - 4q/(ρ² + a²)`** on `(0, ∞)`, whose image is `(1 - 4q/a², 1)` and
whose inverse Jacobian is `ρ dρ = 2q (1-s)^{-2} ds`. -/
theorem integral_Ioi_smul_eq_integral_Ioo {q a : ℝ} (hq : 0 < q) (ha : 0 < a) (F : ℝ → ℂ) :
    ∫ ρ in Ioi (0 : ℝ), ρ • F (1 - 4 * q / (ρ ^ 2 + a ^ 2))
      = ∫ s in Ioo (1 - 4 * q / a ^ 2) 1, (2 * q / (1 - s) ^ 2) • F s := by
  set ψ : ℝ → ℝ := fun ρ => 1 - 4 * q / (ρ ^ 2 + a ^ 2) with hψ
  set ψ' : ℝ → ℝ := fun ρ => 8 * q * ρ / (ρ ^ 2 + a ^ 2) ^ 2 with hψ'
  have hpos : ∀ ρ : ℝ, 0 < ρ ^ 2 + a ^ 2 := fun ρ => by positivity
  have hderiv : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' ρ) (Ioi 0) ρ := by
    intro ρ _
    have h1 : HasDerivAt (fun ρ : ℝ => ρ ^ 2 + a ^ 2) (2 * ρ) ρ := by
      simpa using (hasDerivAt_pow 2 ρ).add_const (a ^ 2)
    have h2 := ((hasDerivAt_const ρ (4 * q)).div h1 (hpos ρ).ne').const_sub 1
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    simp only [hψ']
    field_simp
    ring
  have himage : ψ '' Ioi 0 = Ioo (1 - 4 * q / a ^ 2) 1 := by
    ext s
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      have hρ : 0 < ρ := hρ
      simp only [hψ, mem_Ioo]
      constructor
      · have : 4 * q / (ρ ^ 2 + a ^ 2) < 4 * q / a ^ 2 :=
          div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
        linarith
      · have : 0 < 4 * q / (ρ ^ 2 + a ^ 2) := by positivity
        linarith
    · intro hs
      have hs1 : 0 < 1 - s := by linarith [hs.2]
      have hlt : a ^ 2 < 4 * q / (1 - s) := by
        rw [lt_div_iff₀ hs1]
        have h' : 1 - s < 4 * q / a ^ 2 := by linarith [hs.1]
        rw [lt_div_iff₀ (by positivity)] at h'
        linarith
      refine ⟨Real.sqrt (4 * q / (1 - s) - a ^ 2), Real.sqrt_pos.2 (by linarith), ?_⟩
      simp only [hψ]
      rw [Real.sq_sqrt (by linarith), sub_add_cancel]
      field_simp
      ring
  have hinj : InjOn ψ (Ioi 0) := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ h
    have hρ₁ : 0 < ρ₁ := hρ₁
    have hρ₂ : 0 < ρ₂ := hρ₂
    simp only [hψ] at h
    have h' : 4 * q / (ρ₁ ^ 2 + a ^ 2) = 4 * q / (ρ₂ ^ 2 + a ^ 2) := by linarith
    rw [div_eq_div_iff (hpos ρ₁).ne' (hpos ρ₂).ne'] at h'
    have hsq : ρ₁ ^ 2 = ρ₂ ^ 2 := by nlinarith
    exact (pow_left_inj₀ hρ₁.le hρ₂.le two_ne_zero).1 hsq
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  have hρ : 0 < ρ := hρ
  have hψ'pos : 0 < ψ' ρ := by
    simp only [hψ']
    positivity
  rw [abs_of_pos hψ'pos, smul_smul]
  congr 1
  simp only [hψ, hψ']
  have h1s : 1 - (1 - 4 * q / (ρ ^ 2 + a ^ 2)) = 4 * q / (ρ ^ 2 + a ^ 2) := by ring
  rw [h1s]
  field_simp
  ring

/-- **Polar coordinates in dimension two**: `∫_{ℝ²} G(‖n‖) dn = 2π ∫_0^∞ ρ G(ρ) dρ`. -/
theorem integral_norm_eq_two_pi_smul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (h2 : Module.finrank ℝ F = 2)
    (G : ℝ → ℂ) :
    ∫ n : F, G ‖n‖ = (2 * Real.pi : ℝ) • ∫ ρ in Ioi (0 : ℝ), ρ • G ρ := by
  haveI : Nontrivial F := Module.nontrivial_of_finrank_pos (by rw [h2]; norm_num)
  have hball : (volume : Measure F).real (ball 0 1) = Real.pi := by
    rw [measureReal_def, InnerProductSpace.volume_ball, h2]
    have h1 : ((2 : ℕ) : ℝ) / 2 + 1 = 2 := by norm_num
    rw [h1, Real.Gamma_two, div_one, Real.sq_sqrt Real.pi_pos.le]
    simp [Real.pi_pos.le]
  rw [integral_fun_norm_addHaar (volume : Measure F) G, h2, hball]
  simp only [Nat.add_one_sub_one, pow_one]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

/-! ## The radius of a horosphere and the radial kernel -/

/-- `τ(t) = (e^t - 1)/(e^t + 1) = tanh(t/2)`: the Euclidean distance from the origin to the
horosphere at composite distance `t`, at its closest point. -/
def horoRadius (t : ℝ) : ℝ := (Real.exp t - 1) / (Real.exp t + 1)

theorem horoRadius_zero : horoRadius 0 = 0 := by simp [horoRadius]

theorem exp_add_one_pos (t : ℝ) : 0 < Real.exp t + 1 := by positivity

theorem one_sub_horoRadius_sq (t : ℝ) :
    1 - horoRadius t ^ 2 = 4 * Real.exp t / (Real.exp t + 1) ^ 2 := by
  have h := (exp_add_one_pos t).ne'
  rw [horoRadius]
  field_simp
  ring

theorem horoRadius_sq_lt_one (t : ℝ) : horoRadius t ^ 2 < 1 := by
  have : 0 < 4 * Real.exp t / (Real.exp t + 1) ^ 2 := by positivity
  linarith [one_sub_horoRadius_sq t]

theorem horoRadius_neg (t : ℝ) : horoRadius (-t) = -horoRadius t := by
  have h := (exp_add_one_pos t).ne'
  have h' := (Real.exp_pos t).ne'
  simp only [horoRadius, Real.exp_neg]
  field_simp
  ring

theorem hasDerivAt_horoRadius (t : ℝ) :
    HasDerivAt horoRadius (2 * Real.exp t / (Real.exp t + 1) ^ 2) t := by
  have h := ((Real.hasDerivAt_exp t).sub_const 1).div ((Real.hasDerivAt_exp t).add_const 1)
    (exp_add_one_pos t).ne'
  refine h.congr_deriv ?_
  ring

theorem contDiff_horoRadius : ContDiff ℝ ∞ horoRadius :=
  (Real.contDiff_exp.sub contDiff_const).div (Real.contDiff_exp.add contDiff_const)
    fun t => (exp_add_one_pos t).ne'

/-- For `t ≥ log(2/(1-r))`, `τ(t) > r`. -/
theorem lt_horoRadius_of_le {r t : ℝ} (hr₁ : r < 1)
    (ht : Real.log (2 / (1 - r)) ≤ t) : r < horoRadius t := by
  have h1r : 0 < 1 - r := by linarith
  have hexp : 2 / (1 - r) ≤ Real.exp t := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 / (1 - r))]
    exact Real.exp_le_exp.2 ht
  rw [div_le_iff₀ h1r] at hexp
  rw [horoRadius, lt_div_iff₀ (exp_add_one_pos t)]
  nlinarith

/-- The integrand of the one-dimensional form of the Abel transform, `s ↦ (1-s)^{-2} F₀(√s)`. -/
def radialKernel (F₀ : ℝ → ℂ) (s : ℝ) : ℂ := ((1 - s) ^ 2)⁻¹ • F₀ (Real.sqrt s)

theorem radialKernel_eq_zero {F₀ : ℝ → ℂ} {r₁ : ℝ} (hr₀ : 0 ≤ r₁)
    (hsupp : ∀ r, r₁ < |r| → F₀ r = 0) {s : ℝ} (hs : r₁ ^ 2 < s) :
    radialKernel F₀ s = 0 := by
  have h : r₁ < Real.sqrt s := (Real.lt_sqrt hr₀).2 hs
  rw [radialKernel, hsupp _ (by rwa [abs_of_nonneg (Real.sqrt_nonneg s)]), smul_zero]

/-- The radial kernel is continuous when `F₀` vanishes near `1`: the singularity of `(1-s)^{-2}` is
never reached. -/
theorem continuous_radialKernel {F₀ : ℝ → ℂ} (hF : Continuous F₀) {r₁ : ℝ} (hr₀ : 0 ≤ r₁)
    (hr₁ : r₁ < 1) (hsupp : ∀ r, r₁ < |r| → F₀ r = 0) : Continuous (radialKernel F₀) := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  by_cases hs : s < 1
  · have hne : (1 - s) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    exact ((continuous_const.sub continuous_id).pow 2).continuousAt.inv₀ hne
      |>.smul (hF.continuousAt.comp Real.continuous_sqrt.continuousAt)
  · have hs' : r₁ ^ 2 < s := by
      have hs1 : 1 ≤ s := not_lt.1 hs
      nlinarith
    have hev : radialKernel F₀ =ᶠ[nhds s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hs'] with u hu
      exact radialKernel_eq_zero hr₀ hsupp hu
    exact continuousAt_const.congr hev.symm

/-! ## The Abel transform of a radial function on `ℍ³` -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Abel transform of a radial function on `ℍ³` as a one-dimensional integral**:

`𝒜(F₀ ∘ ‖·‖)(t) = 4π ∫_{τ(t)²}^{1} F₀(√s) (1-s)^{-2} ds`,   `τ(t) = (e^t-1)/(e^t+1)`,

for any `F₀ : ℝ → ℂ` (both sides being Bochner integrals, no integrability is needed for the
identity). The radial profile
`1 - ‖Θ(t,n)‖² = 4e^t/(‖n‖² + (e^t+1)²)` makes the integrand a function of `‖n‖`, polar
coordinates in `e^⊥ ≅ ℝ²` reduce the integral to `(0,∞)`, and the substitution `s = ‖Θ(t,n)‖²`
puts `t` into the lower limit alone. -/
theorem abelTransform_radial_of_finrank_eq_three (h3 : Module.finrank ℝ E = 3) {e : E}
    (he : ‖e‖ = 1) (F₀ : ℝ → ℂ) (t : ℝ) :
    abelTransform e (fun x => F₀ ‖x‖) t
      = (4 * Real.pi : ℝ) • ∫ s in horoRadius t ^ 2..1, radialKernel F₀ s := by
  have hρ : rho E = 1 := rho_of_finrank_eq_three E h3
  have h2 : Module.finrank ℝ (ℝ ∙ e)ᗮ = 2 := by
    rw [finrank_orthogonal_span_singleton_eq E he, h3]
  have hqpos : 0 < Real.exp t := Real.exp_pos t
  have hapos : 0 < Real.exp t + 1 := exp_add_one_pos t
  set G : ℝ → ℂ := fun ρ => F₀ (Real.sqrt (1 - 4 * Real.exp t / (ρ ^ 2 + (Real.exp t + 1) ^ 2)))
    with hG
  have hnorm : ∀ n : (ℝ ∙ e)ᗮ, F₀ ‖horoParam e (t, n)‖ = G ‖n‖ := by
    intro n
    have h := one_sub_norm_sq_horoParam he (t, n)
    simp only [hG, Submodule.coe_norm]
    congr 1
    rw [← Real.sqrt_sq (norm_nonneg (horoParam e (t, n)))]
    congr 1
    linarith
  have hτ : 1 - 4 * Real.exp t / (Real.exp t + 1) ^ 2 = horoRadius t ^ 2 := by
    rw [← sub_eq_zero, ← one_sub_horoRadius_sq]
    ring
  have hle : horoRadius t ^ 2 ≤ 1 := (horoRadius_sq_lt_one t).le
  have hker : ∀ s : ℝ, (2 * Real.exp t / (1 - s) ^ 2) • F₀ (Real.sqrt s)
      = (2 * Real.exp t) • radialKernel F₀ s := by
    intro s
    rw [radialKernel, smul_smul, div_eq_mul_inv]
  unfold abelTransform
  rw [hρ]
  simp_rw [hnorm]
  rw [integral_norm_eq_two_pi_smul h2 G]
  simp only [hG]
  rw [integral_Ioi_smul_eq_integral_Ioo hqpos hapos (fun s => F₀ (Real.sqrt s)), hτ,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  simp_rw [hker]
  rw [intervalIntegral.integral_smul, ← Complex.real_smul, smul_smul, smul_smul]
  congr 1
  rw [neg_one_mul, Real.exp_neg]
  field_simp
  norm_num

/-- **The derivative of the Abel transform of a radial function on `ℍ³`**:
`(𝒜(F₀ ∘ ‖·‖))'(t) = -2π sinh(t) F₀(τ(t))` for even `F₀`. -/
theorem hasDerivAt_abelTransform_radial (h3 : Module.finrank ℝ E = 3) {e : E} (he : ‖e‖ = 1)
    {F₀ : ℝ → ℂ} (hF : Continuous F₀) (heven : ∀ r, F₀ (-r) = F₀ r) {r₁ : ℝ} (hr₀ : 0 ≤ r₁)
    (hr₁ : r₁ < 1) (hsupp : ∀ r, r₁ < |r| → F₀ r = 0) (t : ℝ) :
    HasDerivAt (abelTransform e (fun x => F₀ ‖x‖))
      ((-(2 * Real.pi * Real.sinh t) : ℝ) • F₀ (horoRadius t)) t := by
  have hfun : abelTransform e (fun x => F₀ ‖x‖)
      = fun t => (4 * Real.pi : ℝ) • ∫ s in horoRadius t ^ 2..1, radialKernel F₀ s :=
    funext (abelTransform_radial_of_finrank_eq_three h3 he F₀)
  rw [hfun]
  have hK : Continuous (radialKernel F₀) := continuous_radialKernel hF hr₀ hr₁ hsupp
  have hint : HasDerivAt (fun σ : ℝ => ∫ s in σ..1, radialKernel F₀ s)
      (-radialKernel F₀ (horoRadius t ^ 2)) (horoRadius t ^ 2) :=
    intervalIntegral.integral_hasDerivAt_left (hK.intervalIntegrable _ _)
      (hK.stronglyMeasurableAtFilter _ _) hK.continuousAt
  have hτ2 : HasDerivAt (fun t => horoRadius t ^ 2)
      (2 * horoRadius t * (2 * Real.exp t / (Real.exp t + 1) ^ 2)) t :=
    ((hasDerivAt_horoRadius t).pow 2).congr_deriv (by norm_num)
  refine ((hint.scomp t hτ2).const_smul (4 * Real.pi : ℝ)).congr_deriv ?_
  -- the scalar identity
  have hFabs : F₀ (Real.sqrt (horoRadius t ^ 2)) = F₀ (horoRadius t) := by
    rw [Real.sqrt_sq_eq_abs]
    rcases abs_choice (horoRadius t) with h | h
    · rw [h]
    · rw [h, heven]
  rw [radialKernel, hFabs, smul_neg, smul_smul, smul_neg, smul_smul, ← neg_smul]
  congr 1
  have hq := (Real.exp_pos t).ne'
  have ha := (exp_add_one_pos t).ne'
  rw [one_sub_horoRadius_sq, Real.sinh_eq, Real.exp_neg, horoRadius]
  field_simp
  ring

theorem deriv_abelTransform_radial (h3 : Module.finrank ℝ E = 3) {e : E} (he : ‖e‖ = 1)
    {F₀ : ℝ → ℂ} (hF : Continuous F₀) (heven : ∀ r, F₀ (-r) = F₀ r) {r₁ : ℝ} (hr₀ : 0 ≤ r₁)
    (hr₁ : r₁ < 1) (hsupp : ∀ r, r₁ < |r| → F₀ r = 0) :
    deriv (abelTransform e (fun x => F₀ ‖x‖))
      = fun t => (-(2 * Real.pi * Real.sinh t) : ℝ) • F₀ (horoRadius t) :=
  funext fun t => (hasDerivAt_abelTransform_radial h3 he hF heven hr₀ hr₁ hsupp t).deriv

/-- **The second derivative at the origin**: `(𝒜(F₀ ∘ ‖·‖))''(0) = -2π F₀(0)` on `ℍ³`, for a
smooth even `F₀` vanishing near the boundary. -/
theorem deriv_deriv_abelTransform_radial_zero (h3 : Module.finrank ℝ E = 3) {e : E} (he : ‖e‖ = 1)
    {F₀ : ℝ → ℂ} (hF : ContDiff ℝ ∞ F₀) (heven : ∀ r, F₀ (-r) = F₀ r) {r₁ : ℝ} (hr₀ : 0 ≤ r₁)
    (hr₁ : r₁ < 1) (hsupp : ∀ r, r₁ < |r| → F₀ r = 0) :
    deriv (deriv (abelTransform e (fun x => F₀ ‖x‖))) 0 = -(2 * Real.pi) * F₀ 0 := by
  rw [deriv_abelTransform_radial h3 he hF.continuous heven hr₀ hr₁ hsupp]
  have hc : HasDerivAt (fun t : ℝ => (-(2 * Real.pi * Real.sinh t) : ℝ))
      (-(2 * Real.pi * Real.cosh 0)) 0 :=
    ((Real.hasDerivAt_sinh 0).const_mul (2 * Real.pi)).neg
  have hg : HasDerivAt (fun t : ℝ => F₀ (horoRadius t))
      ((2 * Real.exp 0 / (Real.exp 0 + 1) ^ 2) • deriv F₀ (horoRadius 0)) 0 :=
    (hF.differentiable (by simp) (horoRadius 0)).hasDerivAt.scomp 0 (hasDerivAt_horoRadius 0)
  have h := hc.smul hg
  rw [show (fun t : ℝ => (-(2 * Real.pi * Real.sinh t) : ℝ) • F₀ (horoRadius t))
      = (fun t : ℝ => (-(2 * Real.pi * Real.sinh t) : ℝ)) • (fun t => F₀ (horoRadius t)) from rfl,
    h.deriv]
  simp [horoRadius_zero, Real.sinh_zero, Real.cosh_zero]

/-- The Abel transform of a smooth even radial function on `ℍ³` is smooth. -/
theorem contDiff_abelTransform_radial (h3 : Module.finrank ℝ E = 3) {e : E} (he : ‖e‖ = 1)
    {F₀ : ℝ → ℂ} (hF : ContDiff ℝ ∞ F₀) (heven : ∀ r, F₀ (-r) = F₀ r) {r₁ : ℝ} (hr₀ : 0 ≤ r₁)
    (hr₁ : r₁ < 1) (hsupp : ∀ r, r₁ < |r| → F₀ r = 0) :
    ContDiff ℝ ∞ (abelTransform e (fun x => F₀ ‖x‖)) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun t =>
    (hasDerivAt_abelTransform_radial h3 he hF.continuous heven hr₀ hr₁ hsupp t).differentiableAt,
    ?_⟩
  rw [deriv_abelTransform_radial h3 he hF.continuous heven hr₀ hr₁ hsupp]
  exact ((contDiff_const.mul Real.contDiff_sinh).neg).smul (hF.comp contDiff_horoRadius)

/-- The Abel transform of a radial function vanishing near the boundary has compact support: for
`|t| ≥ log(2/(1-r₁))` the horosphere lies outside `closedBall 0 r₁`. -/
theorem hasCompactSupport_abelTransform_radial (h3 : Module.finrank ℝ E = 3) {e : E}
    (he : ‖e‖ = 1) {F₀ : ℝ → ℂ} {r₁ : ℝ} (hr₀ : 0 ≤ r₁) (hr₁ : r₁ < 1)
    (hsupp : ∀ r, r₁ < |r| → F₀ r = 0) :
    HasCompactSupport (abelTransform e (fun x => F₀ ‖x‖)) := by
  set T : ℝ := Real.log (2 / (1 - r₁)) with hT
  have hzero : ∀ t : ℝ, r₁ < |horoRadius t| → abelTransform e (fun x => F₀ ‖x‖) t = 0 := by
    intro t ht
    rw [abelTransform_radial_of_finrank_eq_three h3 he F₀ t]
    have hτ : r₁ ^ 2 < horoRadius t ^ 2 := by
      rw [← sq_abs (horoRadius t)]
      exact pow_lt_pow_left₀ ht hr₀ two_ne_zero
    have hK : ∀ s ∈ uIcc (horoRadius t ^ 2) 1, radialKernel F₀ s = 0 := by
      intro s hs
      have hlo : horoRadius t ^ 2 ≤ s := by
        rw [uIcc_of_le (horoRadius_sq_lt_one t).le] at hs
        exact hs.1
      exact radialKernel_eq_zero hr₀ hsupp (lt_of_lt_of_le hτ hlo)
    rw [intervalIntegral.integral_congr hK]
    simp
  refine HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T)) fun t ht => ?_
  apply hzero
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with ht | ht
  · have h := lt_horoRadius_of_le hr₁ (by linarith : T ≤ -t)
    rw [horoRadius_neg] at h
    rw [abs_of_neg (by linarith)]
    linarith
  · have h := lt_horoRadius_of_le hr₁ ht.le
    rw [abs_of_pos (by linarith)]
    exact h

end HyperbolicSpace

end

end
