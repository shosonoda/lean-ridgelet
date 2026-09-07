/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda, Claude
-/
module

public import LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.BallModel
public import LeanRidgelet.ToMathlib.LieGroup.Symmetric.CFunction
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Harish-Chandra `c`-function of real hyperbolic space

This file is a Mathlib upstream candidate and has no dependencies on the rest of the
`LeanRidgelet` project.

In the horospherical coordinates of `LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.AbelTransform`
the nilpotent group `N̄` opposite to a boundary point `e` is the Euclidean space `e^⊥` with
Lebesgue measure, and Harish-Chandra's integral for the `c`-function of `ℍ^m` is

`c(λ) = ∫_{e^⊥} (1 + ‖n‖²)^{-(iλ+ϱ)} dn`,   `ϱ = (m-1)/2`.

This is a Beta-type integral, but it is evaluated here without polar coordinates or the Beta
function: Euler's integral `a^{-s} = Γ(s)^{-1}∫_0^∞ t^{s-1}e^{-at}dt` turns `(1+‖n‖²)^{-s}` into a
superposition of Gaussians, Fubini and `∫_{ℝ^k} e^{-t‖n‖²}dn = (π/t)^{k/2}` do the rest, and what
comes out is

`∫_{ℝ^k} (1 + ‖n‖²)^{-s} dn = π^{k/2} Γ(s - k/2)/Γ(s)`   for `Re s > k/2`.

With `k = m - 1 = 2ϱ` and `s = iλ + ϱ`,

`c(λ) = π^ϱ Γ(iλ)/Γ(iλ + ϱ)`.

## The normalization, derived and not copied

The integral converges only for `Im λ < 0`; on the real frequencies that enter the inversion
formula the `c`-function is the meromorphic continuation, which is what the Gamma formula gives.
So `cFunction` below is *defined* by the Gamma formula for all complex `λ`, and
`harishChandraIntegral_eq_cFunction` proves that on the half-plane of convergence it *is* the
integral, against Lebesgue measure `dn` on `e^⊥` — the same `dn` the Abel transform is defined
with. No constant is taken from the literature.

The resulting values, in the normalization of this development (`⟨x,u⟩ = log P(x,u)`,
`ϱ = (m-1)/2`, `dλ` Lebesgue on `ℝ`, `dn` Lebesgue on `e^⊥`, boundary measure of mass one):

| `m` | `ϱ` | `c(λ)` | `|c(λ)|^{-2}` |
|---|---|---|---|
| `2` | `1/2` | `√π Γ(iλ)/Γ(iλ + 1/2)` | `(λ/π) tanh(πλ)` |
| `3` | `1` | `π/(iλ)` | `λ²/π²` |

For comparison, S. Helgason (*Groups and Geometric Analysis*, Introduction, Thm 4.5) writes the
Poincaré disc with the composite distance `½ log P` and normalizes `c(-iϱ) = 1`, giving
`c(λ') = Γ(iλ'/2)/(√π Γ((iλ'+1)/2))` with `λ' = 2λ`; the article whose Case III this
development formalizes quotes the same `|c(λ')|^{-2} = (π/2)λ' tanh(πλ'/2)`. In the frequency `λ`
of this file that is `πλ tanh(πλ)`, which differs from the table by the factor `π²` coming from the
normalization of `dn̄` — precisely the kind of discrepancy that makes it necessary to derive rather
than copy. Which of these enters the inversion formula, and with what power of the Weyl group
order, is settled only by the inversion theorem itself.

## Main definitions

* `HyperbolicSpace.cFunction`: `c(λ) = π^ϱ Γ(iλ)/Γ(iλ + ϱ)`.
* `HyperbolicSpace.harishChandraIntegral`: `∫_{e^⊥} (1 + ‖n‖²)^{-(iλ+ϱ)} dn`.

## Main results

* `integral_one_add_norm_sq_cpow_neg`: `∫_{ℝ^k} (1 + ‖n‖²)^{-s} dn = π^{k/2}Γ(s - k/2)/Γ(s)`.
* `HyperbolicSpace.harishChandraIntegral_eq_cFunction`: **the Gamma formula for the `c`-function**
  on the half-plane `Im λ < 0` where the Harish-Chandra integral converges.
* `HyperbolicSpace.cFunction_neg`: `c(-λ) = conj c(λ)` for real `λ`.
* `HyperbolicSpace.cFunction_of_finrank_eq_three`,
  `HyperbolicSpace.normSq_cFunction_of_finrank_eq_three`: `c(λ) = π/(iλ)` and `|c(λ)|² = π²/λ²`
  on `ℍ³`.
* `HyperbolicSpace.normSq_cFunction_of_finrank_eq_two`,
  `HyperbolicSpace.plancherelDensity_cFunction_of_finrank_eq_two`:
  `|c(λ)|^{-2} = (λ/π) tanh(πλ)` on `ℍ²`, from `|Γ(iλ)|² = π/(λ sinh πλ)` and
  `|Γ(1/2 + iλ)|² = π/cosh πλ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate

/-! ## The Beta-type integral, by Gaussians -/

section GaussianRoute

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Euler's integral for a negative power of a positive real,
`a^{-s} = Γ(s)^{-1} ∫_0^∞ t^{s-1} e^{-at} dt` for `Re s > 0`. -/
theorem ofReal_cpow_neg_eq_integral {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    ((a : ℂ)) ^ (-s)
      = (Complex.Gamma s)⁻¹ *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(a * t)) := by
  rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hs ha]
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have harg : ((a : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg ha.le]
    exact Real.pi_ne_zero.symm
  rw [one_div, Complex.inv_cpow _ _ harg, ← Complex.cpow_neg, mul_comm ((a : ℂ) ^ (-s)),
    ← mul_assoc, inv_mul_cancel₀ hG, one_mul]

/-- The `k`-dimensional Gaussian integral in the complex form used below. -/
theorem integral_cexp_neg_ofReal_mul_norm_sq {t : ℝ} (ht : 0 < t) :
    ∫ n : F, Complex.exp (-(t : ℂ) * ‖n‖ ^ 2)
      = ((Real.pi : ℂ) / t) ^ ((Module.finrank ℝ F : ℂ) / 2) :=
  GaussianFourier.integral_cexp_neg_mul_sq_norm (V := F) (b := (t : ℂ)) (by simpa using ht)

theorem integrable_cexp_neg_ofReal_mul_norm_sq {t : ℝ} (ht : 0 < t) :
    Integrable fun n : F => Complex.exp (-(t : ℂ) * ‖n‖ ^ 2) := by
  simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := F) (b := (t : ℂ))
    (by simpa using ht) 0 0

/-- **The Beta-type integral of a Euclidean space**: for `Re s > k/2`, `k = dim F`,
`∫_F (1 + ‖n‖²)^{-s} dn = π^{k/2} Γ(s - k/2)/Γ(s)`.

The proof writes `(1 + ‖n‖²)^{-s}` as `Γ(s)^{-1}∫_0^∞ t^{s-1} e^{-t} e^{-t‖n‖²} dt`, exchanges the
integrals, and evaluates the Gaussian; the `t`-integral that remains is `Γ(s - k/2)`. -/
theorem integral_one_add_norm_sq_cpow_neg {s : ℂ} (hs : (Module.finrank ℝ F : ℝ) / 2 < s.re) :
    ∫ n : F, ((1 + ‖n‖ ^ 2 : ℝ) : ℂ) ^ (-s)
      = (Real.pi : ℂ) ^ ((Module.finrank ℝ F : ℂ) / 2) *
          Complex.Gamma (s - (Module.finrank ℝ F : ℂ) / 2) / Complex.Gamma s := by
  set k : ℕ := Module.finrank ℝ F with hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
  have hs0 : 0 < s.re := lt_of_le_of_lt hk0 hs
  have hsk : 0 < (s - (k : ℂ) / 2).re := by
    have : ((k : ℂ) / 2).re = (k : ℝ) / 2 := by
      rw [show ((k : ℂ) / 2) = (((k : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    rw [Complex.sub_re, this]
    linarith
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  -- the Gaussian kernel
  set G : F → ℝ → ℂ := fun n t =>
    ((t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ))) * Complex.exp (-(t : ℂ) * ‖n‖ ^ 2) with hGdef
  have hGeq : ∀ (n : F) (t : ℝ),
      (t : ℂ) ^ (s - 1) * Complex.exp (-(((1 + ‖n‖ ^ 2 : ℝ) : ℂ) * t)) = G n t := by
    intro n t
    simp only [hGdef]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hpt : ∀ n : F, ((1 + ‖n‖ ^ 2 : ℝ) : ℂ) ^ (-s)
      = (Complex.Gamma s)⁻¹ * ∫ t in Ioi (0 : ℝ), G n t := by
    intro n
    rw [ofReal_cpow_neg_eq_integral (by positivity) hs0]
    simp_rw [hGeq]
  -- the norm of the kernel
  have hnorm : ∀ (n : F) {t : ℝ}, 0 < t →
      ‖G n t‖ = (t ^ (s.re - 1) * Real.exp (-t)) * Real.exp (-t * ‖n‖ ^ 2) := by
    intro n t ht
    simp only [hGdef]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp,
      Complex.norm_exp, Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.ofReal_re]
    congr 3
    rw [show -(t : ℂ) * ‖n‖ ^ 2 = ((-t * ‖n‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  -- measurability of the kernel
  have hGm : Measurable (Function.uncurry G) := by
    simp only [hGdef]
    refine Measurable.mul (Measurable.mul ?_ ?_) ?_
    · exact (Complex.measurable_ofReal.comp measurable_snd).pow_const _
    · exact Complex.measurable_exp.comp (Complex.measurable_ofReal.comp measurable_snd).neg
    · refine Complex.measurable_exp.comp (Measurable.mul ?_ ?_)
      · exact (Complex.measurable_ofReal.comp measurable_snd).neg
      · exact ((Complex.measurable_ofReal.comp
          (continuous_norm.comp continuous_fst).measurable).pow_const 2)
  -- the inner Gaussian integral in norm, for the integrability of the kernel
  have hnormint : ∀ {t : ℝ}, 0 < t →
      (∫ n : F, ‖G n t‖) = (t ^ (s.re - 1) * Real.exp (-t)) * (Real.pi / t) ^ ((k : ℝ) / 2) := by
    intro t ht
    simp_rw [hnorm _ ht]
    rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm ht]
  -- Fubini
  have hint : Integrable (Function.uncurry G) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine (integrable_prod_iff' hGm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun t ht => ?_
      simp only [hGdef, Function.uncurry_apply_pair]
      exact (integrable_cexp_neg_ofReal_mul_norm_sq ht).const_mul _
    · have hgam : IntegrableOn (fun t : ℝ => Real.pi ^ ((k : ℝ) / 2) *
          (Real.exp (-t) * t ^ (s.re - (k : ℝ) / 2 - 1))) (Ioi 0) :=
        (Real.GammaIntegral_convergent (by linarith)).const_mul _
      refine (hgam.congr_fun (fun t ht => ?_) measurableSet_Ioi)
      have ht : 0 < t := ht
      simp only [Function.uncurry_apply_pair]
      rw [hnormint ht, Real.div_rpow Real.pi_pos.le ht.le,
        show s.re - (k : ℝ) / 2 - 1 = (s.re - 1) - (k : ℝ) / 2 by ring, Real.rpow_sub ht]
      ring
  -- the inner integral after the exchange
  have hinner : ∀ t ∈ Ioi (0 : ℝ), (∫ n : F, G n t)
      = (Real.pi : ℂ) ^ ((k : ℂ) / 2) *
          ((t : ℂ) ^ (s - (k : ℂ) / 2 - 1) * Complex.exp (-(((1 : ℝ) : ℂ) * t))) := by
    intro t ht
    have ht : 0 < t := ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    have harg : ((t : ℂ)).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg ht.le]
      exact Real.pi_ne_zero.symm
    simp only [hGdef, Complex.ofReal_one, one_mul]
    rw [integral_const_mul, integral_cexp_neg_ofReal_mul_norm_sq ht, ← hk]
    have hdiv : ((Real.pi : ℂ) / t) ^ ((k : ℂ) / 2)
        = (Real.pi : ℂ) ^ ((k : ℂ) / 2) * (t : ℂ) ^ (-((k : ℂ) / 2)) := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le
        (inv_nonneg.2 ht.le), Complex.ofReal_inv, Complex.inv_cpow _ _ harg, Complex.cpow_neg]
    rw [hdiv, show s - (k : ℂ) / 2 - 1 = (s - 1) + -((k : ℂ) / 2) by ring,
      Complex.cpow_add _ _ ht0]
    ring
  calc (∫ n : F, ((1 + ‖n‖ ^ 2 : ℝ) : ℂ) ^ (-s))
      = ∫ n : F, (Complex.Gamma s)⁻¹ * ∫ t in Ioi (0 : ℝ), G n t := by simp_rw [hpt]
    _ = (Complex.Gamma s)⁻¹ * ∫ n : F, ∫ t in Ioi (0 : ℝ), G n t := integral_const_mul _ _
    _ = (Complex.Gamma s)⁻¹ * ∫ t in Ioi (0 : ℝ), ∫ n : F, G n t := by
        rw [integral_integral_swap hint]
    _ = (Complex.Gamma s)⁻¹ * ((Real.pi : ℂ) ^ ((k : ℂ) / 2) *
          ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - (k : ℂ) / 2 - 1) *
            Complex.exp (-(((1 : ℝ) : ℂ) * t))) := by
        rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
    _ = (Real.pi : ℂ) ^ ((k : ℂ) / 2) * Complex.Gamma (s - (k : ℂ) / 2) / Complex.Gamma s := by
        rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hsk one_pos]
        simp only [Complex.ofReal_one, div_one, Complex.one_cpow, one_mul]
        rw [div_eq_mul_inv]
        ring

end GaussianRoute

/-! ## The `c`-function of real hyperbolic space -/

namespace HyperbolicSpace

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Harish-Chandra's `c`-function of `ℍ^m`**, `c(λ) = π^ϱ Γ(iλ)/Γ(iλ + ϱ)` with `ϱ = (m-1)/2`,
for complex `λ`. On `Im λ < 0` it is the integral `∫_{e^⊥}(1 + ‖n‖²)^{-(iλ+ϱ)} dn`
(`harishChandraIntegral_eq_cFunction`); elsewhere it is the meromorphic continuation of that
integral. -/
def cFunction (lam : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (rho E : ℂ) * Complex.Gamma (Complex.I * lam) /
    Complex.Gamma (Complex.I * lam + rho E)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Harish-Chandra integral over `N̄ ≅ e^⊥`, `∫_{e^⊥} (1 + ‖n‖²)^{-(iλ+ϱ)} dn`, against the
Lebesgue measure of the Euclidean space `e^⊥` — the same `dn` as in the Abel transform. -/
def harishChandraIntegral (e : E) (lam : ℂ) : ℂ :=
  ∫ n : (ℝ ∙ e)ᗮ, ((1 + ‖n‖ ^ 2 : ℝ) : ℂ) ^ (-(Complex.I * lam + rho E))

omit [MeasurableSpace E] [BorelSpace E] in
theorem finrank_orthogonal_span_singleton_eq {e : E} (he : ‖e‖ = 1) :
    Module.finrank ℝ (ℝ ∙ e)ᗮ = Module.finrank ℝ E - 1 := by
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at he
  have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos_iff_exists_ne_zero.2 ⟨e, he0⟩
  refine Submodule.finrank_add_finrank_orthogonal' ?_
  rw [finrank_span_singleton he0]
  omega

omit [MeasurableSpace E] [BorelSpace E] in
theorem two_mul_rho_eq {e : E} (he : ‖e‖ = 1) :
    (Module.finrank ℝ (ℝ ∙ e)ᗮ : ℝ) = 2 * rho E := by
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at he
  have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos_iff_exists_ne_zero.2 ⟨e, he0⟩
  rw [finrank_orthogonal_span_singleton_eq E he, Nat.cast_sub hpos, rho]
  push_cast
  ring

/-- **The Gamma formula for the `c`-function.** On the half-plane `Im λ < 0`, where the
Harish-Chandra integral converges, `∫_{e^⊥} (1 + ‖n‖²)^{-(iλ+ϱ)} dn = π^ϱ Γ(iλ)/Γ(iλ + ϱ)`. -/
theorem harishChandraIntegral_eq_cFunction {e : E} (he : ‖e‖ = 1) {lam : ℂ} (hlam : lam.im < 0) :
    harishChandraIntegral E e lam = cFunction E lam := by
  have hk : (Module.finrank ℝ (ℝ ∙ e)ᗮ : ℝ) = 2 * rho E := two_mul_rho_eq E he
  have hkC : (Module.finrank ℝ (ℝ ∙ e)ᗮ : ℂ) / 2 = (rho E : ℂ) := by
    rw [← Complex.ofReal_natCast, hk]
    push_cast
    ring
  have hre : (Module.finrank ℝ (ℝ ∙ e)ᗮ : ℝ) / 2 < (Complex.I * lam + rho E).re := by
    rw [hk, Complex.add_re, Complex.I_mul_re, Complex.ofReal_re]
    linarith
  rw [harishChandraIntegral, integral_one_add_norm_sq_cpow_neg hre, hkC, cFunction,
    add_sub_cancel_right]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The reflection `c(-λ) = conj c(λ)` for real frequencies: the Gamma function commutes with
conjugation and `π^ϱ` is real. -/
theorem cFunction_neg (lam : ℝ) : cFunction E (-(lam : ℂ)) = conj (cFunction E lam) := by
  have hpi : (Real.pi : ℂ) ^ (rho E : ℂ) = ((Real.pi ^ rho E : ℝ) : ℂ) :=
    (Complex.ofReal_cpow Real.pi_pos.le _).symm
  rw [cFunction, cFunction, map_div₀, map_mul, ← Complex.Gamma_conj, ← Complex.Gamma_conj, hpi,
    Complex.conj_ofReal]
  congr 2
  · simp
  · simp

/-! ### Dimension three -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rho_of_finrank_eq_three (h : Module.finrank ℝ E = 3) : rho E = 1 := by
  rw [rho, h]
  norm_num

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem I_mul_ofReal_ne_neg_nat {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    Complex.I * (lam : ℂ) ≠ -(n : ℂ) := by
  intro h
  exact hlam (by simpa using congrArg Complex.im h)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On `ℍ³`, `c(λ) = π/(iλ)` for real `λ ≠ 0`: `Γ(iλ + 1) = iλ Γ(iλ)`. -/
theorem cFunction_of_finrank_eq_three (h : Module.finrank ℝ E = 3) {lam : ℝ} (hlam : lam ≠ 0) :
    cFunction E lam = (Real.pi : ℂ) / (Complex.I * lam) := by
  have hne : Complex.I * (lam : ℂ) ≠ 0 := by
    simpa using I_mul_ofReal_ne_neg_nat hlam 0
  have hG : Complex.Gamma (Complex.I * lam) ≠ 0 :=
    Complex.Gamma_ne_zero (I_mul_ofReal_ne_neg_nat hlam)
  rw [cFunction, rho_of_finrank_eq_three E h, Complex.ofReal_one, Complex.cpow_one,
    Complex.Gamma_add_one _ hne]
  field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On `ℍ³`, `|c(λ)|² = π²/λ²`, so `|c(λ)|^{-2} = λ²/π²` in this normalization. -/
theorem normSq_cFunction_of_finrank_eq_three (h : Module.finrank ℝ E = 3) {lam : ℝ}
    (hlam : lam ≠ 0) :
    ‖cFunction E lam‖ ^ 2 = Real.pi ^ 2 / lam ^ 2 := by
  rw [cFunction_of_finrank_eq_three E h hlam, norm_div, Complex.norm_real, norm_mul, Complex.norm_I,
    Complex.norm_real, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    div_pow, sq_abs]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Plancherel density of `ℍ³` built from `c`, `(|W| |c(λ)|²)^{-1} = λ²/(|W| π²)`. -/
theorem plancherelDensity_cFunction_of_finrank_eq_three (h : Module.finrank ℝ E = 3) (W : ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) :
    SymmetricSpace.plancherelDensity W (fun t : ℝ => cFunction E t) lam
      = lam ^ 2 / (W * Real.pi ^ 2) := by
  rw [SymmetricSpace.plancherelDensity, normSq_cFunction_of_finrank_eq_three E h hlam]
  have hl : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp

/-! ### Dimension two -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rho_of_finrank_eq_two (h : Module.finrank ℝ E = 2) : rho E = 1 / 2 := by
  rw [rho, h]
  norm_num

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `|Γ(iλ)|² = π/(λ sinh(πλ))` for real `λ ≠ 0`, from the reflection formula. -/
theorem normSq_Gamma_I_mul_ofReal {lam : ℝ} (hlam : lam ≠ 0) :
    ‖Complex.Gamma (Complex.I * lam)‖ ^ 2 = Real.pi / (lam * Real.sinh (Real.pi * lam)) := by
  have hne : Complex.I * (lam : ℂ) ≠ 0 := by
    simpa using I_mul_ofReal_ne_neg_nat hlam 0
  have hconj : conj (Complex.I * (lam : ℂ)) = -(Complex.I * lam) := by
    simp
  have h1 := Complex.Gamma_mul_Gamma_one_sub (Complex.I * lam)
  rw [show (1 : ℂ) - Complex.I * lam = -(Complex.I * lam) + 1 by ring,
    Complex.Gamma_add_one _ (neg_ne_zero.2 hne), ← hconj, Complex.Gamma_conj, hconj,
    show Real.pi * (Complex.I * lam) = ((Real.pi * lam : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.sin_mul_I, ← Complex.ofReal_sinh] at h1
  have hsinh : Real.sinh (Real.pi * lam) ≠ 0 := by
    intro h0
    exact mul_ne_zero Real.pi_ne_zero hlam (Real.sinh_injective (h0.trans Real.sinh_zero.symm))
  set G : ℝ := ‖Complex.Gamma (Complex.I * lam)‖ ^ 2 with hG
  have hmc : Complex.Gamma (Complex.I * lam) * conj (Complex.Gamma (Complex.I * lam))
      = (G : ℂ) := by
    rw [Complex.mul_conj', hG]
    norm_cast
  have h2 : (G : ℂ) * (-(Complex.I * lam)) * ((Real.sinh (Real.pi * lam) : ℂ) * Complex.I)
      = Real.pi := by
    have hI : (Real.sinh (Real.pi * lam) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hsinh) Complex.I_ne_zero
    rw [eq_div_iff hI] at h1
    rw [← hmc]
    linear_combination h1
  have hden : (lam : ℂ) * (Real.sinh (Real.pi * lam) : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hlam) (Complex.ofReal_ne_zero.2 hsinh)
  have key : (G : ℂ) = Real.pi / (lam * Real.sinh (Real.pi * lam)) := by
    rw [eq_div_iff hden]
    linear_combination h2 + ((G : ℂ) * lam * (Real.sinh (Real.pi * lam) : ℂ)) * Complex.I_sq
  exact_mod_cast key

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `|Γ(1/2 + iλ)|² = π/cosh(πλ)` for real `λ`, from the reflection formula. -/
theorem normSq_Gamma_one_half_add_I_mul_ofReal (lam : ℝ) :
    ‖Complex.Gamma (1 / 2 + Complex.I * lam)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * lam) := by
  have hconj : conj ((1 / 2 : ℂ) + Complex.I * lam) = 1 - (1 / 2 + Complex.I * lam) := by
    apply Complex.ext <;> norm_num
  have h1 := Complex.Gamma_mul_Gamma_one_sub ((1 / 2 : ℂ) + Complex.I * lam)
  rw [← hconj, Complex.Gamma_conj, Complex.mul_conj',
    show Real.pi * ((1 / 2 : ℂ) + Complex.I * lam)
      = ((Real.pi * lam : ℝ) : ℂ) * Complex.I + Real.pi / 2 by push_cast; ring,
    Complex.sin_add_pi_div_two, Complex.cos_mul_I, ← Complex.ofReal_cosh] at h1
  exact_mod_cast h1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On `ℍ²`, `|c(λ)|² = π cosh(πλ)/(λ sinh(πλ))`, so `|c(λ)|^{-2} = (λ/π) tanh(πλ)` in this
normalization. -/
theorem normSq_cFunction_of_finrank_eq_two (h : Module.finrank ℝ E = 2) {lam : ℝ}
    (hlam : lam ≠ 0) :
    ‖cFunction E lam‖ ^ 2
      = Real.pi * Real.cosh (Real.pi * lam) / (lam * Real.sinh (Real.pi * lam)) := by
  have hcosh : Real.cosh (Real.pi * lam) ≠ 0 := (Real.cosh_pos _).ne'
  have hsinh : Real.sinh (Real.pi * lam) ≠ 0 := by
    intro h0
    exact mul_ne_zero Real.pi_ne_zero hlam (Real.sinh_injective (h0.trans Real.sinh_zero.symm))
  have hpi : ‖(Real.pi : ℂ) ^ ((rho E : ℝ) : ℂ)‖ ^ 2 = Real.pi := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, Complex.ofReal_re,
      rho_of_finrank_eq_two E h, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  rw [cFunction, norm_div, norm_mul, div_pow, mul_pow, hpi, normSq_Gamma_I_mul_ofReal hlam,
    show Complex.I * lam + ((rho E : ℝ) : ℂ) = 1 / 2 + Complex.I * lam by
      rw [rho_of_finrank_eq_two E h]; push_cast; ring,
    normSq_Gamma_one_half_add_I_mul_ofReal]
  field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Plancherel density of `ℍ²` built from `c`, `(|W| |c(λ)|²)^{-1} = λ tanh(πλ)/(|W| π)`. -/
theorem plancherelDensity_cFunction_of_finrank_eq_two (h : Module.finrank ℝ E = 2) (W : ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) :
    SymmetricSpace.plancherelDensity W (fun t : ℝ => cFunction E t) lam
      = lam * Real.tanh (Real.pi * lam) / (W * Real.pi) := by
  have hcosh : Real.cosh (Real.pi * lam) ≠ 0 := (Real.cosh_pos _).ne'
  have hsinh : Real.sinh (Real.pi * lam) ≠ 0 := by
    intro h0
    exact mul_ne_zero Real.pi_ne_zero hlam (Real.sinh_injective (h0.trans Real.sinh_zero.symm))
  rw [SymmetricSpace.plancherelDensity, normSq_cFunction_of_finrank_eq_two E h hlam,
    Real.tanh_eq_sinh_div_cosh]
  field_simp

end HyperbolicSpace

end

end
