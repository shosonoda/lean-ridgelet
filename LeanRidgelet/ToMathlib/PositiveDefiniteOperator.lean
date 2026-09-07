/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Determinant

/-!
# Positive definite operators on a real inner product space

This file is a Mathlib upstream candidate and has no dependencies on the rest of the
`LeanRidgelet` project.

A continuous endomorphism `A` of a real inner product space is *positive definite* when its
quadratic form `x ↦ ⟪x, A x⟫` is strictly positive off the origin.  Mathlib has this notion for
matrices (`Matrix.PosDef`) and the non-strict notion for operators
(`ContinuousLinearMap.IsPositive`), but not the strict operator notion, and the two facts about it
that a finite-dimensional argument keeps needing are not available for either:

* positive definiteness is the same as *coercivity*, a lower bound `ε ‖x‖² ≤ ⟪x, A x⟫` with a
  uniform `ε > 0`, in finite dimension -- the unit sphere is compact, so the quadratic form attains
  a positive minimum on it; and
* the positive definite operators form an *open* set in finite dimension, because coercivity
  survives a perturbation of operator norm less than `ε`.

Neither statement asks `A` to be self-adjoint, so self-adjointness is not part of the definition
here; the results hold for the quadratic form of any operator.

## Main results

* `ContinuousLinearMap.IsPosDef`: the definition.
* `ContinuousLinearMap.IsPosDef.exists_pos_mul_sq_le` and
  `ContinuousLinearMap.isPosDef_iff_exists_pos_mul_sq_le`: positive definite is coercive in finite
  dimension.
* `ContinuousLinearMap.IsPosDef.injective` and `ContinuousLinearMap.IsPosDef.det_ne_zero`: a
  positive definite operator is injective, hence has nonzero determinant in finite dimension.
* `ContinuousLinearMap.isOpen_setOf_isPosDef`: the positive definite cone is open in finite
  dimension.
-/

@[expose] public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A continuous endomorphism of a real inner product space is positive definite when its quadratic
form is strictly positive off the origin.  Self-adjointness is not required. -/
def IsPosDef (A : E →L[ℝ] E) : Prop :=
  ∀ x : E, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ

/-- A coercive operator is positive definite. -/
theorem isPosDef_of_forall_mul_sq_le {A : E →L[ℝ] E} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x : E, ε * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ) : A.IsPosDef := fun x hx ↦
  lt_of_lt_of_le (by have := norm_pos_iff.2 hx; positivity) (h x)

/-- A positive definite operator is injective: `A x = 0` forces the quadratic form to vanish at
`x`. -/
theorem IsPosDef.injective {A : E →L[ℝ] E} (hA : A.IsPosDef) : Function.Injective A := by
  refine (injective_iff_map_eq_zero A).2 fun x hx ↦ ?_
  by_contra h
  have := hA x h
  rw [hx, inner_zero_right] at this
  exact lt_irrefl _ this

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- **Positive definite is coercive in finite dimension.**  The quadratic form attains a positive
minimum `ε` on the compact unit sphere, and scaling gives `ε ‖x‖² ≤ ⟪x, A x⟫` everywhere. -/
theorem IsPosDef.exists_pos_mul_sq_le {A : E →L[ℝ] E} (hA : A.IsPosDef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : E, ε * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨1, one_pos, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  have hS : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have hcont : Continuous fun x : E ↦ ⟪x, A x⟫_ℝ := continuous_id.inner A.continuous
  obtain ⟨u, hu, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
  have hu1 : ‖u‖ = 1 := by simpa using hu
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu1
    exact zero_ne_one hu1
  refine ⟨⟪u, A u⟫_ℝ, hA u hu0, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  set v : E := ‖x‖⁻¹ • x with hv
  have hvS : v ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, hv, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hxpos.ne']
  have h1 : ⟪u, A u⟫_ℝ ≤ ⟪v, A v⟫_ℝ := isMinOn_iff.1 hmin v hvS
  have h2 : ⟪v, A v⟫_ℝ = ‖x‖⁻¹ ^ 2 * ⟪x, A x⟫_ℝ := by
    rw [hv, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [h2] at h1
  calc ⟪u, A u⟫_ℝ * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ ^ 2 * ⟪x, A x⟫_ℝ * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ⟪x, A x⟫_ℝ := by field_simp

/-- In finite dimension, positive definiteness and coercivity are the same condition. -/
theorem isPosDef_iff_exists_pos_mul_sq_le (A : E →L[ℝ] E) :
    A.IsPosDef ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ x : E, ε * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ :=
  ⟨fun h ↦ h.exists_pos_mul_sq_le, fun ⟨_, hε, h⟩ ↦ isPosDef_of_forall_mul_sq_le hε h⟩

/-- A positive definite operator on a finite-dimensional space has nonzero determinant. -/
theorem IsPosDef.det_ne_zero {A : E →L[ℝ] E} (hA : A.IsPosDef) : A.det ≠ 0 := by
  intro h
  have hker : LinearMap.ker (A : E →ₗ[ℝ] E) ≠ ⊥ := LinearMap.det_eq_zero_iff_ker_ne_bot.1 h
  exact hker (LinearMap.ker_eq_bot.2 hA.injective)

/-- **The positive definite cone is open in finite dimension.**  Around a positive definite `A₀`
with coercivity constant `ε`, every operator within distance `ε` is still positive definite, the
perturbation costing at most `‖A - A₀‖ ‖x‖²` in the quadratic form. -/
theorem isOpen_setOf_isPosDef : IsOpen {A : E →L[ℝ] E | A.IsPosDef} := by
  refine Metric.isOpen_iff.2 fun A₀ hA₀ ↦ ?_
  obtain ⟨ε, hε, hcoer⟩ := (hA₀ : A₀.IsPosDef).exists_pos_mul_sq_le
  refine ⟨ε, hε, fun A hA x hx ↦ ?_⟩
  have hdist : ‖A - A₀‖ < ε := by simpa [dist_eq_norm] using hA
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hpert : ⟪x, (A - A₀) x⟫_ℝ ≤ ‖A - A₀‖ * ‖x‖ ^ 2 := by
    calc ⟪x, (A - A₀) x⟫_ℝ ≤ ‖x‖ * ‖(A - A₀) x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖A - A₀‖ * ‖x‖) := by gcongr; exact (A - A₀).le_opNorm x
      _ = ‖A - A₀‖ * ‖x‖ ^ 2 := by ring
  have hsplit : ⟪x, A x⟫_ℝ = ⟪x, A₀ x⟫_ℝ + ⟪x, (A - A₀) x⟫_ℝ := by
    rw [sub_apply, inner_sub_right]
    ring
  have hneg : -(‖A - A₀‖ * ‖x‖ ^ 2) ≤ ⟪x, (A - A₀) x⟫_ℝ := by
    have h' : ⟪x, (A₀ - A) x⟫_ℝ ≤ ‖A - A₀‖ * ‖x‖ ^ 2 := by
      calc ⟪x, (A₀ - A) x⟫_ℝ ≤ ‖x‖ * ‖(A₀ - A) x‖ := real_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖A₀ - A‖ * ‖x‖) := by gcongr; exact (A₀ - A).le_opNorm x
        _ = ‖A - A₀‖ * ‖x‖ ^ 2 := by rw [norm_sub_rev]; ring
    have : ⟪x, (A₀ - A) x⟫_ℝ = -⟪x, (A - A₀) x⟫_ℝ := by
      rw [← inner_neg_right, ← neg_apply, neg_sub]
    linarith
  have hgap : 0 < (ε - ‖A - A₀‖) * ‖x‖ ^ 2 := by
    have : 0 < ε - ‖A - A₀‖ := sub_pos.2 hdist
    positivity
  have := hcoer x
  rw [hsplit]
  nlinarith [hpert, hneg, hgap, this]

end FiniteDimensional

end ContinuousLinearMap
