import LeanRidgeletBlueprint.Chapters.ToMathlibMeasureLp
import LeanRidgelet.ToMathlib.RadonTransform
import LeanRidgelet.ToMathlib.FourierPlancherel
import LeanRidgelet.ToMathlib.QuadraticChirp
import LeanRidgelet.ToMathlib.QuadraticLevelShift
import LeanRidgelet.ToMathlib.FourierAffine
import LeanRidgelet.ToMathlib.FourierInversion
import LeanRidgelet.ToMathlib.FourierSecondMoment
import LeanRidgelet.ToMathlib.ContDiffParametricIntegral
import Verso
import VersoManual
import VersoBlueprint

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option linter.hashCommand false
-- Verso directive headers and display mathematics must stay on one physical line.
set_option linter.style.longLine false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Mathlib candidates: Radon and Fourier transforms" =>
%%%
file := "radon-fourier"
%%%

The Radon transform, its `L¹` theory and slice theorem, together with the Fourier-analysis bridges that Mathlib's integral and `L²` APIs currently lack.

*Radon transform*

:::definition "mathlib_radon_transform" (lean := "MeasureTheory.radonTransform, MeasureTheory.dualRadonTransform, MeasureTheory.lineOrthogonalSplit")
*Radon transform, dual Radon transform, and the line–hyperplane splitting.* On a finite-dimensional real inner product space $`E` with values in a normed space,
$$`\mathscr Rf(u,p)=\int_{(\mathbb Ru)^\perp}f(pu+y)\,dy,\qquad \mathscr R^\dagger\Phi(x)=\int_{\mathbb S}\Phi(u,\langle u,x\rangle)\,du,`
where the hyperplane carries its canonical Lebesgue measure and the unit sphere the surface measure `volume.toSphere`. For a unit vector `u`, the parametrization $`(p,y)\mapsto pu+y` of $`E` by the line $`\mathbb Ru` and its orthogonal complement is packaged as a measurable equivalence, assembled from the `WithLp 2` product coordinates and the orthogonal decomposition $`E\simeq\mathbb Ru\times_2(\mathbb Ru)^\perp`.
:::

:::theorem "mathlib_radon_l1_theory" (lean := "MeasureTheory.measurePreserving_lineOrthogonalSplit, MeasureTheory.integrable_comp_lineOrthogonalSplit, MeasureTheory.ae_integrable_radonTransform_section, MeasureTheory.integrable_radonTransform, MeasureTheory.integral_radonTransform, MeasureTheory.integral_norm_radonTransform_le") (uses := "mathlib_radon_transform")
*`L¹` theory of the Radon transform.* The line–hyperplane splitting preserves Lebesgue measure. Consequently, for integrable `f` and every unit direction `u` — a fixed-direction strengthening of the almost-every-direction statement quoted in the tomography literature — almost every hyperplane section of `f` is integrable, the Radon transform $`\mathscr Rf(u,\cdot)` is integrable on $`\mathbb R`, and
$$`\int_{\mathbb R}\mathscr Rf(u,p)\,dp=\int_Ef(x)\,dx,\qquad \|\mathscr Rf(u,\cdot)\|_{L^1(\mathbb R)}\le\|f\|_{L^1(E)}.`
:::

:::theorem "mathlib_fourier_slice" (lean := "MeasureTheory.fourier_slice_radonTransform") (uses := "mathlib_radon_transform, mathlib_radon_l1_theory")
*Fourier slice theorem.* For integrable `f` on `E` with values in a complex normed space, a unit vector `u`, and every frequency $`\omega`,
$$`\mathcal F f(\omega u)=\mathcal F(\mathscr Rf(u,\cdot))(\omega),`
where the left-hand side is the Fourier transform on `E` and the right-hand side the one-dimensional Fourier transform, both in the Mathlib `2π` convention (`𝓕`). Also known as the projection-slice or central-slice theorem.
:::

*Fourier analysis*

:::theorem "mathlib_fourier_plancherel" (lean := "MeasureTheory.Integrable.fourier_toLp_ae_eq, MeasureTheory.Integrable.memLp_fourier, MeasureTheory.Integrable.integral_norm_fourier_sq, MeasureTheory.Integrable.lintegral_enorm_fourier_sq, MeasureTheory.MemLp.integrable_mul_conj, MeasureTheory.Integrable.integral_inner_fourier, MeasureTheory.Integrable.integral_fourier_mul_conj_fourier")
*Plancherel's theorem on `L¹ ∩ L²`.* Mathlib's `MeasureTheory.Lp.fourierTransformₗᵢ` provides the Fourier transform on `L²` of a finite-dimensional real inner product space as a linear isometry, with Schwartz and tempered-distribution compatibility, but no statement that on `L¹ ∩ L²` the isometry is computed by the Fourier integral. That bridge is proved here: for integrable, square-integrable `f`, the Fourier integral `𝓕 f` is an almost-everywhere representative of the `L²` Fourier transform of the class of `f`; it is square-integrable; and
$$`\int\|\mathcal Ff(\xi)\|^2\,d\xi=\int\|f(x)\|^2\,dx`
in both Bochner and `lintegral` form. The proof pairs the `L²` transform against Schwartz functions through the tempered-distribution compatibility, rewrites with the self-adjointness of the Fourier integral, and identifies the representatives with `ae_eq_of_integral_contDiff_smul_eq`. The polarized companions (last three declarations) provide the integrability of pointwise products of `L²` functions and *Parseval's relation on `L¹ ∩ L²`*, $`\int\langle\mathcal Ff,\mathcal Fg\rangle=\int\langle f,g\rangle` (with the scalar mul-conjugate form), by transporting the unitarity of `MeasureTheory.Lp.fourierTransformₗᵢ` through the `L¹ ∩ L²` representation.
:::

:::theorem "mathlib_quadratic_chirp" (lean := "MeasureTheory.inner_sub_selfAdjoint_sub, MeasureTheory.integral_mul_cexp_quadratic_eq, MeasureTheory.lintegral_enorm_integral_mul_cexp_quadratic_sq, MeasureTheory.integral_integral_mul_cexp_quadratic_mul_conj") (uses := "mathlib_fourier_plancherel, mathlib_affine_haar")
*Convolution with a quadratic chirp is unitary up to a constant.* For a self-adjoint invertible `A` on a space of dimension `m` and a real $`\alpha\ne0`, convolution with $`y\mapsto e^{i\alpha\langle y,Ay\rangle}` multiplies the squared $`L^2` norm of every $`f\in L^1\cap L^2` by exactly $`\pi^m/(|\alpha|^m|\det A|)`. No Fresnel integral is evaluated: expanding the square shows the convolution at `x` is a unit phase times the Fourier transform of the chirped function $`f(y)e^{i\alpha\langle y,Ay\rangle}` at the frequency $`(\alpha/\pi)Ax`, and Plancherel with the linear change of variables $`x\mapsto(\alpha/\pi)Ax` finishes. The polarized form, the $`L^2` inner product of the chirp convolutions of two functions in $`L^1\cap L^2`, is $`\pi^m/(|\alpha|^m|\det A|)` times their inner product, by the same two steps.
:::

This is the unitarity of the Fresnel transform, and the reason it matters for a reconstruction constant is the word *exactly*: the modulus of the Fourier transform of a chirp does not depend on the frequency, so a multiplier built by pairing against all level shifts of a quadratic profile comes out constant in the frequency.

:::theorem "mathlib_quadratic_level_shift" (lean := "MeasureTheory.levelShiftPairing, MeasureTheory.integrable_levelShift_prod, MeasureTheory.integrable_levelShiftPairing, MeasureTheory.norm_levelShiftPairing_le, MeasureTheory.memLp_two_levelShiftPairing, MeasureTheory.fourier_levelShiftPairing, MeasureTheory.lintegral_enorm_levelShiftPairing_sq, MeasureTheory.lintegral_lintegral_enorm_quadraticLevelShift_sq, MeasureTheory.lintegral_enorm_fourier_sq_mul_quadraticWeight_pos, ENNReal.mul_le_sq_add_sq, MeasureTheory.lintegral_comp_neg_eq_self, Real.fourierIntegral_conj, MeasureTheory.integral_integral_quadraticLevelShift_mul_conj, MeasureTheory.lintegral_enorm_fourier_mul_enorm_fourier_mul_ne_top, MeasureTheory.aestronglyMeasurable_quadraticLevelShift, MeasureTheory.lintegral_enorm_quadraticLevelShift_sq, MeasureTheory.memLp_two_quadraticLevelShift, MeasureTheory.integral_quadraticLevelShift_mul_conj") (uses := "mathlib_quadratic_chirp, mathlib_fourier_plancherel")
*The energy identity of the level-shifted radial family.* Pairing a datum `f` against all level shifts of a composite $`g\circ q` gives a function of the level whose Fourier transform is $`\mathcal Fg` times the frequency profile $`\int f(y)e^{2\pi i\zeta q(y)}dy` of `f` along `q`, so by Plancherel its energy is $`\int|\mathcal Fg(\zeta)|^2\,|\int f(y)e^{2\pi i\zeta q(y)}dy|^2\,d\zeta`. When `q` is the quadratic form of a self-adjoint invertible `A` centered at $`x_0` and the center is integrated out too, the chirp identity evaluates the inner weight, and $$`\int\!\!\int\Big\|\int g(\langle y-x_0,A(y-x_0)\rangle+s)f(y)\,dy\Big\|^2ds\,dx_0=\Big(\int|\mathcal Fg(\zeta)|^2\frac{\pi^m}{|2\pi\zeta|^m|\det A|}\,d\zeta\Big)\|f\|_2^2` for bounded integrable `g` and $`f\in L^1\cap L^2`; the constant is positive for every nonzero `g`. *Polarized:* for two profiles $`g_1,g_2` and two data $`f,h`, $$`\int\!\!\int F_1(x_0,s)\overline{F_2(x_0,s)}\,ds\,dx_0=\Big(\int\mathcal Fg_1(\zeta)\overline{\mathcal Fg_2(\zeta)}\frac{\pi^m}{|2\pi\zeta|^m|\det A|}\,d\zeta\Big)\int f\bar h`, in iterated form under a finite weighted cross energy $`\int|\mathcal Fg_1||\mathcal Fg_2|\,\pi^m/(|2\pi\zeta|^m|\det A|)<\infty` and in the $`L^2(E\times\mathbb R)` inner-product form when both profiles have finite constants, in which case each pairing is square-integrable in the center and the level jointly.
:::

Read for the quadratic-form network at a fixed symmetric coefficient, the identity says that the analysis transform over the translation and level parameters is, up to the constant, an isometry into $`L^2` — the weight $`|\zeta|^{-m}` being the hyperplane one — and that the constant scales like $`|\det A|^{-1}`. Against a parameter measure whose coefficient marginal is the invariant measure of the cone of positive definite operators, the total analysis energy is therefore that measure's total mass times the constant, which is infinite for every nonzero profile; the consequence for the admissibility statement of the track is recorded in its quadratic chapter. The polarized identity is proved directly — Parseval in the level at each center, Fubini between the center and the frequency with the frequency integrand dominated by the arithmetic mean of the two energies, and the polarized chirp identity at each nonzero frequency — rather than by polarizing the energy identity, and it is what the fixed-shape endpoint of the quadratic chapter consumes: read there, it says the composite of analysis against $`g_1` and synthesis against $`g_2` is the constant in parentheses times the identity, a Fourier multiplier constant in the frequency because the modulus of the Fourier transform of a chirp is.

:::theorem "mathlib_fourier_affine" (lean := "MeasureTheory.integral_comp_linearEquiv_symm, MeasureTheory.fourier_comp_linearEquiv_symm, MeasureTheory.fourier_comp_sub, MeasureTheory.affineEquiv_symm_apply, MeasureTheory.fourier_comp_affineEquiv_symm, MeasureTheory.fourier_weighted_comp_affineEquiv_symm") (uses := "mathlib_affine_haar")
*Fourier covariance under affine changes of variables.* For an invertible real linear map `L`,
pullback by `L⁻¹` contributes the determinant and applies `Lᵀ` to frequency. Translation
contributes the corresponding Fourier character. Combining the two gives
$$`\mathcal F[f\circ g^{-1}](\xi)=|\det L|\,\mathbf e(-\langle g(0),\xi\rangle)\,\mathcal Ff(L^T\xi).`
For the unitary affine pullback with coefficient $`|\det L|^{-1/2}`, the remaining frequency-side
coefficient is $`|\det L|^{1/2}`. The proof uses the additive-Haar determinant formula and the
Bochner `integral_map_equiv` API; it is valid for arbitrary finite-dimensional real inner-product
spaces and does not depend on ridgelets.
:::

:::theorem "mathlib_fourier_second_moment" (lean := "Real.integral_exp_neg_I_mul_mul_eq_fourier, Real.integral_fourier_eq_apply_zero, Real.integrable_fourier_of_hasCompactSupport, Real.integral_two_pi_mul_sq_mul_fourier, Real.integral_sq_mul_integral_exp_neg_I_mul_mul")
*The second moment of the Fourier transform is the second derivative at the origin.* For a smooth compactly supported $`g:\mathbb R\to\mathbb C`, $`\int_{\mathbb R}(2\pi w)^2\mathcal Fg(w)\,\mathrm dw=-g''(0)`, that is $`\int_{\mathbb R}\lambda^2\hat g(\lambda)\,\mathrm d\lambda=-2\pi g''(0)` for the angular transform $`\hat g(\lambda)=\int e^{-i\lambda t}g(t)\,\mathrm dt=\mathcal Fg(\lambda/2\pi)`. Two applications of Mathlib's $`\mathcal F(g')=2\pi iw\,\mathcal Fg` turn the integrand into $`-\mathcal F(g'')`, whose integral is $`g''(0)` by Fourier inversion at the origin; the integrability of $`\mathcal F(g'')` that inversion needs comes from $`g''` being a Schwartz function.
:::

This is the one-dimensional Fourier input of the inversion formula for the spherical transform on odd-dimensional hyperbolic space, where the Plancherel density is a polynomial in the frequency — on $`\mathbb H^3` a multiple of $`\lambda^2` — and inversion reduces to this identity applied to the Abel transform. The factor $`2\pi` between the two forms is the Jacobian of the frequency rescaling, as everywhere in this project.

:::theorem "mathlib_contdiff_parametric_integral" (lean := "MeasureTheory.Continuous.integrable_of_compactSpace', MeasureTheory.continuous_integral_of_compactSpace, MeasureTheory.hasDerivAt_integral_of_compactSpace, MeasureTheory.contDiff_integral_of_compactSpace, MeasureTheory.contDiff_infty_integral_of_compactSpace")
*Smoothness of a parametric integral over a compact space.* Mathlib differentiates under the integral sign once (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`), against a dominating function to be supplied. When the variable of integration ranges over a compact space with a finite measure and the integrand is jointly $`C^n` — as `g : ℝ × E → F` composed with a continuous `φ : X → E` — the dominating function is a constant produced by compactness, and induction on `n` gives that $`r\mapsto\int g(r,\varphi(x))\,\mathrm d\nu(x)` is $`C^n`, for every finite `n` and for $`n=\infty`.
:::

The typical instance is the spherical average $`r\mapsto\int_{\mathbb S^{m-1}}f(ru)\,\mathrm du` of a smooth function, which is where the smoothness of a test function enters the inversion formula on hyperbolic space: it makes the Abel transform of the radialization a smooth compactly supported function.

:::theorem "mathlib_fourier_inversion_ae" (lean := "MeasureTheory.Integrable.fourierInv_fourier_ae_eq")
*Almost-everywhere Fourier inversion.* Mathlib's inversion theorem (`MeasureTheory.Integrable.fourierInv_fourier_eq`) recovers an integrable function with integrable Fourier transform at its continuity points; the almost-everywhere counterpart with no continuity hypothesis is absent. It is proved here: for `f` integrable on a finite-dimensional real inner product space with `𝓕 f` integrable, $`\mathcal F^{-1}[\mathcal F f]=f` almost everywhere. The proof pairs both sides against Schwartz functions — a Fubini swap computes the pairing of $`\mathcal F^{-1}\mathcal F f` against $`\varphi` as the pairing of $`\mathcal F f` against $`\mathcal F^{-1}\varphi`, the multiplication formula (`VectorFourier.integral_fourierIntegral_smul_eq_flip`) moves the transform back to `f`, and the Schwartz inversion closes the circle — and concludes with `ae_eq_of_integral_contDiff_smul_eq`.
:::

