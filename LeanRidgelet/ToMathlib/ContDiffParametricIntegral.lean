/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda, Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Smoothness of a parametric integral over a compact space

This file is a Mathlib upstream candidate and has no dependencies on the rest of the
`LeanRidgelet` project.

Mathlib differentiates under the integral sign once
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`) and asks for a dominating function that is
integrable and bounds the derivative uniformly on a neighbourhood of the point. When the integration
variable ranges over a *compact* space carrying a finite measure and the integrand is jointly
continuous in the parameter and the variable, that dominating function is a constant, produced by
compactness; and when the integrand is jointly `C^n`, the same argument applies to each derivative
in turn. This file records the resulting statement:

* `MeasureTheory.contDiff_integral_of_compactSpace`: for `g : ℝ × E → F` of class `C^n` and
  `φ : X → E` continuous on a compact space `X` with a finite measure `ν`, the parametric integral
  `r ↦ ∫ g(r, φ x) dν(x)` is `C^n`, for every `n : ℕ` and hence
  (`contDiff_infty_integral_of_compactSpace`) for `n = ∞`.

The variable of integration is fed to `g` through a continuous map `φ` into a normed space so that
joint smoothness can be stated as `ContDiff` on the product `ℝ × E`; the typical use is
`X = 𝕊^{m-1}`, `φ` the inclusion into `E`, and `g(r, y) = f(r • y)`, whose integral is the spherical
average of `f` at radius `r`.

The proof is an induction on `n`. The derivative of the integral is the integral of the partial
derivative `∂_r g(r, φ x) = Dg(r, φ x)(1, 0)`, which is jointly `C^{n-1}`; the bound needed for the
one-step theorem is the maximum of `‖∂_r g‖` on `closedBall r₀ 1 × φ(X)`, which is compact.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

namespace MeasureTheory

variable {X E F : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [SecondCountableTopology X] [NormedSpace ℝ F] in
/-- On a compact space with a finite measure a continuous function is integrable. -/
theorem Continuous.integrable_of_compactSpace' (ν : Measure X) [IsFiniteMeasure ν] {h : X → F}
    (hh : Continuous h) : Integrable h ν :=
  hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)

omit [NormedSpace ℝ E] in
/-- Continuity of a parametric integral over a compact space with a finite measure, for a jointly
continuous integrand: the dominating function is the maximum of the integrand on
`closedBall r₀ 1 × φ(X)`. -/
theorem continuous_integral_of_compactSpace (ν : Measure X) [IsFiniteMeasure ν] {φ : X → E}
    (hφ : Continuous φ) {g : ℝ × E → F} (hg : Continuous g) :
    Continuous fun r : ℝ => ∫ x, g (r, φ x) ∂ν := by
  refine continuous_iff_continuousAt.2 fun r₀ => ?_
  have hK : IsCompact (closedBall r₀ 1 ×ˢ range φ) :=
    (isCompact_closedBall _ _).prod (isCompact_range hφ)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · exact Eventually.of_forall fun r =>
      (hg.comp (continuous_const.prodMk hφ)).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds r₀ one_pos] with r hr
    exact Eventually.of_forall fun x =>
      hC (r, φ x) ⟨ball_subset_closedBall hr, mem_range_self x⟩
  · exact Eventually.of_forall fun x =>
      (hg.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- **Differentiation under the integral sign over a compact space.** For a jointly `C^1`
integrand the parametric integral is differentiable, with derivative the integral of the partial
derivative in the parameter. -/
theorem hasDerivAt_integral_of_compactSpace (ν : Measure X) [IsFiniteMeasure ν] {φ : X → E}
    (hφ : Continuous φ) {g : ℝ × E → F} (hg : ContDiff ℝ 1 g) (r₀ : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ x, g (r, φ x) ∂ν)
      (∫ x, fderiv ℝ g (r₀, φ x) ((1 : ℝ), (0 : E)) ∂ν) r₀ := by
  have hK : IsCompact (closedBall r₀ 1 ×ˢ range φ) :=
    (isCompact_closedBall _ _).prod (isCompact_range hφ)
  have hcont : Continuous fun p : ℝ × E => fderiv ℝ g p ((1 : ℝ), (0 : E)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  have hdiff : ∀ x : X, ∀ r ∈ ball r₀ 1,
      HasDerivAt (fun r : ℝ => g (r, φ x)) (fderiv ℝ g (r, φ x) ((1 : ℝ), (0 : E))) r := by
    intro x r _
    have h1 : HasDerivAt (fun r : ℝ => (r, φ x)) ((1 : ℝ), (0 : E)) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r (φ x))
    exact ((hg.differentiable one_ne_zero) (r, φ x)).hasFDerivAt.comp_hasDerivAt r h1
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (s := ball r₀ 1)
    (F := fun r x => g (r, φ x)) (F' := fun r x => fderiv ℝ g (r, φ x) ((1 : ℝ), (0 : E)))
    (bound := fun _ => C) (ball_mem_nhds r₀ one_pos)
    (Eventually.of_forall fun r =>
      (hg.continuous.comp (continuous_const.prodMk hφ)).aestronglyMeasurable)
    ((hg.continuous.comp (continuous_const.prodMk hφ)).integrable_of_compactSpace' ν)
    (hcont.comp (continuous_const.prodMk hφ)).aestronglyMeasurable
    (Eventually.of_forall fun x r hr => hC (r, φ x) ⟨ball_subset_closedBall hr, mem_range_self x⟩)
    (integrable_const C) (Eventually.of_forall hdiff)
  exact h.2

/-- **Smoothness of a parametric integral over a compact space.** For a jointly `C^n` integrand
`g : ℝ × E → F`, a continuous `φ : X → E` on a compact space and a finite measure `ν` on `X`, the
parametric integral `r ↦ ∫ g(r, φ x) dν(x)` is `C^n`. -/
theorem contDiff_integral_of_compactSpace (ν : Measure X) [IsFiniteMeasure ν] {φ : X → E}
    (hφ : Continuous φ) {n : ℕ} {g : ℝ × E → F} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun r : ℝ => ∫ x, g (r, φ x) ∂ν := by
  induction n generalizing g with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero] at hg ⊢
    exact continuous_integral_of_compactSpace ν hφ hg
  | succ n ih =>
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.succ_pos n)
    have hg' : ContDiff ℝ n fun p : ℝ × E => fderiv ℝ g p ((1 : ℝ), (0 : E)) :=
      (hg.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const
    have hderiv : deriv (fun r : ℝ => ∫ x, g (r, φ x) ∂ν)
        = fun r₀ => ∫ x, fderiv ℝ g (r₀, φ x) ((1 : ℝ), (0 : E)) ∂ν :=
      funext fun r₀ => (hasDerivAt_integral_of_compactSpace ν hφ hg1 r₀).deriv
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun r₀ => (hasDerivAt_integral_of_compactSpace ν hφ hg1 r₀).differentiableAt, ?_, ?_⟩
    · intro h
      exact absurd h (by simp)
    · rw [hderiv]
      exact ih hg'

/-- The `C^∞` case of `MeasureTheory.contDiff_integral_of_compactSpace`. -/
theorem contDiff_infty_integral_of_compactSpace (ν : Measure X) [IsFiniteMeasure ν] {φ : X → E}
    (hφ : Continuous φ) {g : ℝ × E → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun r : ℝ => ∫ x, g (r, φ x) ∂ν :=
  contDiff_infty.2 fun n =>
    contDiff_integral_of_compactSpace ν hφ (hg.of_le (by exact_mod_cast le_top))

end MeasureTheory

end

end
