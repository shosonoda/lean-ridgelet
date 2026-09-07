/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda, Claude
-/
module

public import LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.HelgasonFourier
public import LeanRidgelet.ToMathlib.LieGroup.Hyperbolic.MobiusMeasure
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The spherical functions of real hyperbolic space and the spherical transform

This file is a Mathlib upstream candidate and has no dependencies on the rest of the
`LeanRidgelet` project.

The spherical function of `ℍ^m` at frequency `λ` is the boundary average of the Helgason--Fourier
kernel, `φ_λ(x) = ∫_{𝕊^{m-1}} e^{(iλ+ϱ)⟨x,u⟩} du`. Two elementary facts about it are proved here,
both from the rotation invariance of the two measures of the ball model.

* The invariant measure `(2/(1-‖x‖²))^m dx` and the boundary measure are invariant under the
  orthogonal group, since both are built from Lebesgue measure by radial constructions. Hence
  `φ_λ` is *radial*, `φ_λ(x)` depends on `‖x‖` alone, and `φ_λ(0) = 1`.
* For a *radial* function `f` the Helgason--Fourier transform `f̂(λ,u)` does not depend on the
  boundary point `u`, so the boundary average of `f̂` — which the abstract layer identifies with
  the pairing `∫ f φ_{-λ} dμ`, the *spherical transform* of `f` — is `f̂(λ,u)` itself at any `u`.
  This is the statement that on radial functions the Helgason--Fourier transform *is* the spherical
  transform, and it is what lets the Abel transform, computed at a single boundary point, speak
  about the spherical transform.

## Main definitions

* `HyperbolicSpace.sphericalFunction`: `φ_λ` on the ball.

## Main results

* `HyperbolicSpace.measurePreserving_invariantMeasure`: the invariant measure is invariant under
  linear isometries.
* `HyperbolicSpace.map_sphereAct_boundaryMeasure`: the boundary measure is rotation invariant.
* `HyperbolicSpace.sphericalFunction_zero`, `HyperbolicSpace.sphericalFunction_eq_of_norm_eq`:
  `φ_λ(0) = 1`, and `φ_λ` is radial.
* `HyperbolicSpace.helgasonFourier_eq_of_radial`: the transform of a radial function is constant in
  the boundary point.
* `HyperbolicSpace.integral_mul_sphericalFunction_of_radial`: **the spherical transform of a
  radial function is its Helgason--Fourier transform at any boundary point.**
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace HyperbolicSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Rotations of the ball -/

theorem poissonKernel_isometryEquiv (R : E ≃ₗᵢ[ℝ] E) (x u : E) :
    poissonKernel (R x) (R u) = poissonKernel x u := by
  simp [poissonKernel, ← map_sub]

theorem compositeDistance_isometryEquiv (R : E ≃ₗᵢ[ℝ] E) (x u : E) :
    compositeDistance (R x) (R u) = compositeDistance x u := by
  rw [compositeDistance, compositeDistance, poissonKernel_isometryEquiv]

theorem volumeDensity_isometryEquiv (R : E ≃ₗᵢ[ℝ] E) (x : E) :
    volumeDensity (R x) = volumeDensity x := by
  simp [volumeDensity]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem boundaryDistance_sphereAct (Q : unitary (E →L[ℝ] E)) (x : E) (u : sphere (0 : E) 1) :
    boundaryDistance ((Q : E →L[ℝ] E) x) (sphereAct Q u) = boundaryDistance x u :=
  compositeDistance_isometryEquiv (Unitary.linearIsometryEquiv Q) x u

instance instSFiniteInvariantMeasure : SFinite (invariantMeasure E) := by
  unfold invariantMeasure
  infer_instance

/-- **The invariant measure of the ball is invariant under linear isometries.** Both the ball and
the density `(2/(1-‖x‖²))^m` are radial, and Lebesgue measure is invariant. -/
theorem measurePreserving_invariantMeasure (R : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving R (invariantMeasure E) (invariantMeasure E) := by
  refine ⟨R.continuous.measurable, ?_⟩
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg R.continuous.measurable]
  have hdens : ∀ h : E → ℝ≥0∞, Measurable h → ∫⁻ x, h x ∂(invariantMeasure E)
      = ∫⁻ x, (ball (0 : E) 1).indicator (fun y => ENNReal.ofReal (volumeDensity y) * h y) x := by
    intro h hh
    rw [invariantMeasure, poincareBall,
      lintegral_withDensity_eq_lintegral_mul _ measurable_ofReal_volumeDensity hh,
      lintegral_indicator measurableSet_ball]
    rfl
  rw [hdens (fun x => g (R x)) (hg.comp R.continuous.measurable), hdens g hg]
  have hind : Measurable ((ball (0 : E) 1).indicator
      fun y => ENNReal.ofReal (volumeDensity y) * g y) :=
    (measurable_ofReal_volumeDensity.mul hg).indicator measurableSet_ball
  rw [← R.measurePreserving.lintegral_comp hind]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ ball (0 : E) 1
  · have hRx : R x ∈ ball (0 : E) 1 := by simpa [mem_ball_zero_iff] using hx
    simp [indicator_of_mem hx, indicator_of_mem hRx, volumeDensity_isometryEquiv]
  · have hRx : R x ∉ ball (0 : E) 1 := by simpa [mem_ball_zero_iff] using hx
    simp [indicator_of_notMem hx, indicator_of_notMem hRx]

theorem integral_invariantMeasure_comp_isometryEquiv (R : E ≃ₗᵢ[ℝ] E) (g : E → ℂ) :
    ∫ x, g (R x) ∂(invariantMeasure E) = ∫ x, g x ∂(invariantMeasure E) :=
  (measurePreserving_invariantMeasure R).integral_comp' (f := R.toMeasurableEquiv) g

/-- The boundary measure is rotation invariant, being a multiple of the surface measure. -/
theorem map_sphereAct_boundaryMeasure (Q : unitary (E →L[ℝ] E)) :
    Measure.map (sphereAct Q) (boundaryMeasure E) = boundaryMeasure E := by
  rw [boundaryMeasure, Measure.map_smul, map_sphereAct_toSphere]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_horosphericalCharacter (t lam : ℝ) :
    Continuous fun v : ℝ => SymmetricSpace.horosphericalCharacter t lam v := by
  unfold SymmetricSpace.horosphericalCharacter
  fun_prop

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_boundaryDistance (x : E) : Measurable (boundaryDistance x) := by
  have h : Measurable fun u : sphere (0 : E) 1 => poissonKernel x u := by
    unfold poissonKernel
    exact measurable_const.div
      (((continuous_const.sub continuous_subtype_val).norm.pow 2).measurable)
  exact h.log

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_horosphericalCharacter_boundaryDistance (t lam : ℝ) (x : E) :
    Measurable fun u : sphere (0 : E) 1 =>
      SymmetricSpace.horosphericalCharacter t lam (boundaryDistance x u) :=
  (continuous_horosphericalCharacter t lam).measurable.comp (measurable_boundaryDistance x)

/-! ## The spherical function -/

/-- **The spherical function of `ℍ^m`**, `φ_λ(x) = ∫_{𝕊^{m-1}} e^{(iλ+ϱ)⟨x,u⟩} du`, the boundary
average of the Helgason--Fourier kernel against the uniform probability measure. -/
def sphericalFunction (lam : ℝ) (x : E) : ℂ :=
  SymmetricSpace.sphericalFunction (boundaryMeasure E) boundaryDistance (rho E) lam x

theorem sphericalFunction_eq (lam : ℝ) (x : E) :
    sphericalFunction lam x
      = ∫ u : sphere (0 : E) 1,
          SymmetricSpace.horosphericalCharacter (rho E) lam (boundaryDistance x u)
        ∂(boundaryMeasure E) := rfl

/-- `φ_λ(0) = 1`: the origin lies on every horosphere through it. -/
theorem sphericalFunction_zero [Nontrivial E] (lam : ℝ) : sphericalFunction lam (0 : E) = 1 :=
  SymmetricSpace.sphericalFunction_eq_one _ _ _ _ fun u => boundaryDistance_origin u

/-- The spherical function is invariant under the orthogonal group. -/
theorem sphericalFunction_apply_unitary (Q : unitary (E →L[ℝ] E)) (lam : ℝ) (x : E) :
    sphericalFunction lam ((Q : E →L[ℝ] E) x) = sphericalFunction lam x := by
  simp only [sphericalFunction_eq]
  calc (∫ u : sphere (0 : E) 1, SymmetricSpace.horosphericalCharacter (rho E) lam
          (boundaryDistance ((Q : E →L[ℝ] E) x) u) ∂(boundaryMeasure E))
      = ∫ u : sphere (0 : E) 1, SymmetricSpace.horosphericalCharacter (rho E) lam
          (boundaryDistance ((Q : E →L[ℝ] E) x) u)
          ∂(Measure.map (sphereAct Q) (boundaryMeasure E)) := by
        rw [map_sphereAct_boundaryMeasure]
    _ = ∫ u : sphere (0 : E) 1, SymmetricSpace.horosphericalCharacter (rho E) lam
          (boundaryDistance ((Q : E →L[ℝ] E) x) (sphereAct Q u)) ∂(boundaryMeasure E) := by
        refine integral_map (continuous_sphereAct_right Q).measurable.aemeasurable ?_
        rw [map_sphereAct_boundaryMeasure]
        exact (measurable_horosphericalCharacter_boundaryDistance _ _ _).aestronglyMeasurable
    _ = ∫ u : sphere (0 : E) 1, SymmetricSpace.horosphericalCharacter (rho E) lam
          (boundaryDistance x u) ∂(boundaryMeasure E) := by
        simp_rw [boundaryDistance_sphereAct]

theorem sphericalFunction_apply_isometryEquiv (R : E ≃ₗᵢ[ℝ] E) (lam : ℝ) (x : E) :
    sphericalFunction lam (R x) = sphericalFunction lam x := by
  have h := sphericalFunction_apply_unitary (Unitary.linearIsometryEquiv.symm R) lam x
  rwa [show ((Unitary.linearIsometryEquiv.symm R : unitary (E →L[ℝ] E)) : E →L[ℝ] E) x = R x by
    change (Unitary.linearIsometryEquiv (Unitary.linearIsometryEquiv.symm R)) x = R x
    rw [MulEquiv.apply_symm_apply]] at h

/-- **The spherical function is radial.** Two points of the same norm are exchanged by a
reflection, which fixes both measures. -/
theorem sphericalFunction_eq_of_norm_eq (lam : ℝ) {x y : E} (h : ‖x‖ = ‖y‖) :
    sphericalFunction lam x = sphericalFunction lam y := by
  rw [← sphericalFunction_apply_isometryEquiv (Submodule.reflection (ℝ ∙ (x - y))ᗮ) lam x,
    Submodule.reflection_sub h]

/-! ## Radial functions and the spherical transform -/

/-- The Helgason--Fourier transform of a radial function is invariant under rotating the boundary
point: the invariant measure is rotation invariant and the composite distance is a function of
the pair `(x,u)` up to a common rotation. -/
theorem helgasonFourier_sphereAct_of_radial {f : E → ℂ} (hf : ∀ x y : E, ‖x‖ = ‖y‖ → f x = f y)
    (lam : ℝ) (Q : unitary (E →L[ℝ] E)) (u : sphere (0 : E) 1) :
    helgasonFourier f lam (sphereAct Q u) = helgasonFourier f lam u := by
  set R : E ≃ₗᵢ[ℝ] E := Unitary.linearIsometryEquiv Q with hR
  rw [helgasonFourier_eq, helgasonFourier_eq, ← integral_invariantMeasure_comp_isometryEquiv R]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h1 : f (R x) = f x := hf (R x) x (R.norm_map x)
  have h2 : boundaryDistance (R x) (sphereAct Q u) = boundaryDistance x u :=
    boundaryDistance_sphereAct Q x u
  simp only [h1, h2]

/-- **The transform of a radial function does not depend on the boundary point**, by transitivity
of the orthogonal group on the sphere. -/
theorem helgasonFourier_eq_of_radial {f : E → ℂ} (hf : ∀ x y : E, ‖x‖ = ‖y‖ → f x = f y)
    (lam : ℝ) (u v : sphere (0 : E) 1) :
    helgasonFourier f lam u = helgasonFourier f lam v := by
  obtain ⟨Q, hQ⟩ := exists_sphereAct_eq u v
  rw [← hQ, helgasonFourier_sphereAct_of_radial hf]

/-- **On radial functions the Helgason--Fourier transform is the spherical transform.** For radial
`f` the pairing `∫ f(x) φ_{-λ}(x) dμ(x)` against the spherical function — the spherical transform of
`f` — is the Helgason--Fourier transform `f̂(λ,u)` at any boundary point `u`.

The abstract layer gives the boundary average of `f̂(λ,·)` as that pairing (Fubini, which is what
the joint integrability hypothesis is for); radiality makes the average trivial. -/
theorem integral_mul_sphericalFunction_of_radial [Nontrivial E] {f : E → ℂ}
    (hf : ∀ x y : E, ‖x‖ = ‖y‖ → f x = f y) (lam : ℝ) (u : sphere (0 : E) 1)
    (hint : Integrable (fun p : E × sphere (0 : E) 1 =>
      f p.1 * SymmetricSpace.horosphericalCharacter (rho E) (-lam) (boundaryDistance p.1 p.2))
      ((invariantMeasure E).prod (boundaryMeasure E))) :
    ∫ x, f x * sphericalFunction (-lam) x ∂(invariantMeasure E) = helgasonFourier f lam u := by
  have h := SymmetricSpace.integral_helgasonFourier_eq (invariantMeasure E) (boundaryMeasure E)
    boundaryDistance (rho E) f lam hint
  change (∫ x, f x * SymmetricSpace.sphericalFunction (boundaryMeasure E) boundaryDistance (rho E)
    (-lam) x ∂(invariantMeasure E)) = helgasonFourier f lam u
  rw [← h]
  have hconst : ∀ v : sphere (0 : E) 1,
      SymmetricSpace.helgasonFourier (invariantMeasure E) boundaryDistance (rho E) f lam v
        = helgasonFourier f lam u := fun v => helgasonFourier_eq_of_radial hf lam v u
  rw [integral_congr_ae (Eventually.of_forall hconst), integral_const, probReal_univ,
    one_smul]

end HyperbolicSpace

end

end
