import StochTimeScale.ObserverControl
import StochTimeScale.Curvature
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Section 3.1 Worked Examples (`19_MSS.pdf`, p. 48)

This module formalizes both worked examples from Section 3.1 of Poulsen, Davis
& Gravagne (2019), *Mean square stability for systems on stochastically
generated discrete time scales* (NAHS 31: 41–55, p. 48):

1. **Example 3.1.1 (Bounded support — Beta(1, 1/3))**:
   - Density `f_μ(m) = 1 / (3 (1 - m)^(2/3))` on `(0, 1)` defines a probability
     measure `beta1ThirdMeasure` with `𝔼[μ] = 3/4`, `𝔼[μ²] = 9/14`,
     `𝔼[μ²]/𝔼[μ] = 6/7`, and `μ_max = 1`.
   - `example311Matrix` has spectrum `{-11/5, -19/10} ⊆ ℋ_{6/7}` while
     `spec(A) ⊈ ℋ₁ = ℋ_{μ_max}`, yet Corollary 2 establishes mean-square
     exponential stability on the associated i.i.d. stochastic time scale.

2. **Example 3.1.2 (Infinite support — Exp(1/2))**:
   - Density `f_μ(m) = exp(-m/2) / 2` on `(0, ∞)` defines a probability
     measure `expHalfMeasure` with unbounded support (`∀ M, P(μ > M) > 0`),
     `𝔼[μ] = 2`, `𝔼[μ²] = 8`, and `𝔼[μ²]/𝔼[μ] = 4`.
   - `example312Matrix` has spectrum `{-2/5, -1/5, -1/10} ⊆ ℋ₄` while
     `⋂_{M > 0} ℋ_M = ∅`, and Corollary 2 establishes mean-square exponential
     stability on the associated i.i.d. stochastic time scale.
-/

namespace StochTimeScale

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix ENNReal

section InfinitePiIID

/-- An i.i.d. sequence of coordinate projections on `(ℕ → ℝ, Measure.infinitePi (fun _ ↦ ν))`
satisfies `IsIIDGraininess`. -/
theorem isIIDGraininess_infinitePi (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsIIDGraininess (Measure.infinitePi (fun _ : ℕ ↦ ν)) (fun ω n ↦ ω n) := by
  refine ⟨fun n ↦ measurable_pi_apply n, ?_, ?_⟩
  · intro i j s hs
    have hi : {ω : ℕ → ℝ | ω i ∈ s} = Set.pi ({i} : Finset ℕ) (fun _ ↦ s) := by
      ext ω; simp
    have hj : {ω : ℕ → ℝ | ω j ∈ s} = Set.pi ({j} : Finset ℕ) (fun _ ↦ s) := by
      ext ω; simp
    rw [hi, hj, Measure.infinitePi_pi (fun _ : ℕ ↦ ν) (fun _ _ ↦ hs),
      Measure.infinitePi_pi (fun _ : ℕ ↦ ν) (fun _ _ ↦ hs)]
    simp
  · intro I events hevents
    have hset : {ω : ℕ → ℝ | ∀ i ∈ I, ω i ∈ events i} = Set.pi (I : Set ℕ) events := rfl
    rw [hset, Measure.infinitePi_pi (fun _ : ℕ ↦ ν) hevents]
    apply Finset.prod_congr rfl
    intro i hi
    have h1 : {ω : ℕ → ℝ | ω i ∈ events i} = Set.pi ({i} : Finset ℕ) (fun _ ↦ events i) := by
      ext ω; simp
    rw [h1, Measure.infinitePi_pi (fun _ : ℕ ↦ ν) (fun _ _ ↦ hevents i hi)]
    simp

/-- The 0-th coordinate marginal of `Measure.infinitePi (fun _ ↦ ν)` is `ν`. -/
lemma map_eval_zero_infinitePi (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (Measure.infinitePi (fun _ : ℕ ↦ ν)).map (fun ω : ℕ → ℝ ↦ ω 0) = ν := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply 0) hs]
  have hpre : (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' s = Set.pi ({0} : Finset ℕ) (fun _ ↦ s) := by
    ext ω; simp
  rw [hpre, Measure.infinitePi_pi (fun _ : ℕ ↦ ν) (fun _ _ ↦ hs)]
  simp

/-- Integral of a function of coordinate `0` under `Measure.infinitePi (fun _ ↦ ν)`
equals the 1D integral under `ν`. -/
lemma integral_eval_zero_infinitePi (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g ν) :
    (∫ ω, g (ω 0) ∂(Measure.infinitePi (fun _ : ℕ ↦ ν))) = ∫ m, g m ∂ν := by
  have hmap := map_eval_zero_infinitePi ν
  have h1 := integral_map (measurable_pi_apply 0).aemeasurable (by rwa [hmap])
  simpa [hmap] using h1.symm

/-- Integrability of a function of coordinate `0` under `Measure.infinitePi (fun _ ↦ ν)`
follows from 1D integrability under `ν`. -/
lemma integrable_eval_zero_infinitePi (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {g : ℝ → ℝ} (hg : Integrable g ν) :
    Integrable (fun ω : ℕ → ℝ ↦ g (ω 0)) (Measure.infinitePi (fun _ : ℕ ↦ ν)) := by
  have hmap := map_eval_zero_infinitePi ν
  exact (integrable_map_measure (by rw [hmap]; exact hg.aestronglyMeasurable)
    (measurable_pi_apply 0).aemeasurable).mp (by rwa [hmap])

end InfinitePiIID

section Example311

/-- System matrix `A` from Example 3.1.1 (Poulsen, Davis & Gravagne 2019, p. 48). -/
noncomputable def example311Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-6 / 5, 1, 0;
     -1, -16 / 5, 0;
     3 / 10, 3 / 10, -19 / 10]

/-- Beta(1, 1/3) probability density `f_μ(m) = 1 / (3 (1 - m)^(2/3))` on `(0, 1)`. -/
noncomputable def beta1ThirdPdf (m : ℝ) : ℝ :=
  Set.indicator (Set.Ioo (0 : ℝ) 1) (fun x ↦ (1 / 3 : ℝ) * (1 - x) ^ (-(2 / 3 : ℝ))) m

lemma beta1ThirdPdf_nonneg (m : ℝ) : 0 ≤ beta1ThirdPdf m := by
  unfold beta1ThirdPdf
  by_cases hm : m ∈ Set.Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hm]
    have h1m : 0 < 1 - m := by linarith [hm.2]
    positivity
  · rw [Set.indicator_of_notMem hm]

lemma measurable_beta1ThirdPdf : Measurable beta1ThirdPdf := by
  unfold beta1ThirdPdf
  refine Measurable.indicator ?_ measurableSet_Ioo
  exact measurable_const.mul ((measurable_const.sub measurable_id).pow_const (-(2 / 3 : ℝ)))

/-- Helper: `x ↦ (1 - x) ^ r` is integrable on `Ioc 0 1` with integral `1 / (r + 1)`
whenever `-1 < r`. -/
private lemma integrableOn_one_sub_rpow_Ioc {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun x : ℝ ↦ (1 - x) ^ r) (Set.Ioc (0 : ℝ) 1) volume ∧
      (∫ x in Set.Ioc (0 : ℝ) 1, (1 - x) ^ r) = 1 / (r + 1) := by
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ u ^ r) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have hint_sub : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ r) volume 0 1 := by
    simpa [sub_zero, sub_self] using (hint_u.comp_sub_left 1).symm
  have hint_ioc : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ r) (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp hint_sub
  have hval : (∫ x in Set.Ioc (0 : ℝ) 1, (1 - x) ^ r) = 1 / (r + 1) := by
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ r) (1 : ℝ)]
    simp only [sub_self, sub_zero]
    rw [integral_rpow (Or.inl hr)]
    have hr1 : r + 1 ≠ 0 := by linarith
    have h0 : (0 : ℝ) ^ (r + 1) = 0 := Real.zero_rpow hr1
    rw [Real.one_rpow, h0, sub_zero]
  exact ⟨hint_ioc, hval⟩

/-- Helper: integrability and integral of `x ↦ (1 - x) ^ r` on `Ioo 0 1`. -/
private lemma integrableOn_one_sub_rpow_Ioo {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun x : ℝ ↦ (1 - x) ^ r) (Set.Ioo (0 : ℝ) 1) volume ∧
      (∫ x in Set.Ioo (0 : ℝ) 1, (1 - x) ^ r) = 1 / (r + 1) := by
  obtain ⟨hint, hval⟩ := integrableOn_one_sub_rpow_Ioc hr
  have hmeas : volume.restrict (Set.Ioo (0 : ℝ) 1) = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  exact ⟨by rwa [IntegrableOn, hmeas], by rw [hmeas, hval]⟩

lemma integrable_beta1ThirdPdf : Integrable beta1ThirdPdf volume := by
  change Integrable (Set.indicator (Set.Ioo (0 : ℝ) 1)
    (fun x ↦ (1 / 3 : ℝ) * (1 - x) ^ (-(2 / 3 : ℝ)))) volume
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact (integrableOn_one_sub_rpow_Ioo (by norm_num : (-1 : ℝ) < -(2 / 3 : ℝ))).1.const_mul _

lemma integral_beta1ThirdPdf : ∫ m, beta1ThirdPdf m ∂volume = 1 := by
  change ∫ m, Set.indicator (Set.Ioo (0 : ℝ) 1)
    (fun x ↦ (1 / 3 : ℝ) * (1 - x) ^ (-(2 / 3 : ℝ))) m ∂volume = 1
  rw [integral_indicator measurableSet_Ioo, integral_const_mul,
    (integrableOn_one_sub_rpow_Ioo (by norm_num : (-1 : ℝ) < -(2 / 3 : ℝ))).2]
  norm_num

/-- The Beta(1, 1/3) probability measure on `ℝ` from Example 3.1.1. -/
noncomputable def beta1ThirdMeasure : Measure ℝ :=
  volume.withDensity (fun m ↦ ENNReal.ofReal (beta1ThirdPdf m))

instance isProbabilityMeasure_beta1ThirdMeasure : IsProbabilityMeasure beta1ThirdMeasure := by
  constructor
  rw [beta1ThirdMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_beta1ThirdPdf
    (Eventually.of_forall beta1ThirdPdf_nonneg), integral_beta1ThirdPdf, ENNReal.ofReal_one]

/-- Beta(1, 1/3) is supported on `(0, 1)` (so `μ_max = 1`). -/
lemma beta1ThirdMeasure_ae_mem_Ioo :
    ∀ᵐ m ∂beta1ThirdMeasure, m ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  change beta1ThirdMeasure (Set.Ioo (0 : ℝ) 1)ᶜ = 0
  rw [beta1ThirdMeasure, withDensity_apply _ measurableSet_Ioo.compl]
  have hzero : ∀ m ∈ (Set.Ioo (0 : ℝ) 1)ᶜ, ENNReal.ofReal (beta1ThirdPdf m) = 0 := by
    intro m hm
    simp [beta1ThirdPdf, Set.indicator_of_notMem hm]
  rw [setLIntegral_congr_fun measurableSet_Ioo.compl hzero]
  simp

/-- First moment of Beta(1, 1/3): `𝔼[μ] = 3/4`. -/
theorem beta1Third_mean : ∫ m, m ∂beta1ThirdMeasure = 3 / 4 := by
  have hr0 := integrableOn_one_sub_rpow_Ioo (by norm_num : (-1 : ℝ) < -(2 / 3 : ℝ))
  have hr1 := integrableOn_one_sub_rpow_Ioo (by norm_num : (-1 : ℝ) < (1 / 3 : ℝ))
  have hrew : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      beta1ThirdPdf x * x =
        (1 / 3 : ℝ) * ((1 - x) ^ (-(2 / 3 : ℝ)) - (1 - x) ^ (1 / 3 : ℝ)) := by
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hpow : (1 - x) * (1 - x) ^ (-(2 / 3 : ℝ)) = (1 - x) ^ (1 / 3 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (1 - x)]
      rw [← Real.rpow_add h1x]
      norm_num
    simp only [beta1ThirdPdf, Set.indicator_of_mem hx]
    calc
      (1 / 3 : ℝ) * (1 - x) ^ (-(2 / 3 : ℝ)) * x
          = (1 / 3 : ℝ) * ((1 - x) ^ (-(2 / 3 : ℝ)) - (1 - x) * (1 - x) ^ (-(2 / 3 : ℝ))) := by
            ring
      _ = (1 / 3 : ℝ) * ((1 - x) ^ (-(2 / 3 : ℝ)) - (1 - x) ^ (1 / 3 : ℝ)) := by
            rw [hpow]
  rw [beta1ThirdMeasure, integral_withDensity_eq_integral_toReal_smul
    measurable_beta1ThirdPdf.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpt : (fun x : ℝ ↦ (ENNReal.ofReal (beta1ThirdPdf x)).toReal • x) =
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun x ↦ beta1ThirdPdf x * x) := by
    ext x
    rw [ENNReal.toReal_ofReal (beta1ThirdPdf_nonneg x), smul_eq_mul]
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, beta1ThirdPdf]
  rw [hpt, integral_indicator measurableSet_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hrew,
    integral_const_mul, integral_sub hr0.1 hr1.1, hr0.2, hr1.2]
  norm_num

/-- Square integrability and second moment of Beta(1, 1/3): `𝔼[μ²] = 9/14`. -/
theorem beta1Third_second_moment :
    Integrable (fun m : ℝ ↦ m ^ 2) beta1ThirdMeasure ∧
      ∫ m, m ^ 2 ∂beta1ThirdMeasure = 9 / 14 := by
  have hr0 := integrableOn_one_sub_rpow_Ioo (by norm_num : (-1 : ℝ) < -(2 / 3 : ℝ))
  have hr1 := integrableOn_one_sub_rpow_Ioo (by norm_num : (-1 : ℝ) < (1 / 3 : ℝ))
  have hr2 := integrableOn_one_sub_rpow_Ioo (by norm_num : (-1 : ℝ) < (4 / 3 : ℝ))
  have hrew : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      beta1ThirdPdf x * x ^ 2 =
        (1 / 3 : ℝ) * (((1 - x) ^ (-(2 / 3 : ℝ)) - 2 * (1 - x) ^ (1 / 3 : ℝ)) +
          (1 - x) ^ (4 / 3 : ℝ)) := by
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hpow1 : (1 - x) * (1 - x) ^ (-(2 / 3 : ℝ)) = (1 - x) ^ (1 / 3 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (1 - x)]
      rw [← Real.rpow_add h1x]
      norm_num
    have hpow2 : (1 - x) ^ 2 * (1 - x) ^ (-(2 / 3 : ℝ)) = (1 - x) ^ (4 / 3 : ℝ) := by
      have hsq : (1 - x) ^ 2 = (1 - x) ^ (2 : ℝ) := (Real.rpow_two (1 - x)).symm
      rw [hsq, ← Real.rpow_add h1x]
      norm_num
    simp only [beta1ThirdPdf, Set.indicator_of_mem hx]
    calc
      (1 / 3 : ℝ) * (1 - x) ^ (-(2 / 3 : ℝ)) * x ^ 2
          = (1 / 3 : ℝ) * (((1 - x) ^ (-(2 / 3 : ℝ)) -
              2 * ((1 - x) * (1 - x) ^ (-(2 / 3 : ℝ)))) +
              (1 - x) ^ 2 * (1 - x) ^ (-(2 / 3 : ℝ))) := by ring
      _ = (1 / 3 : ℝ) * (((1 - x) ^ (-(2 / 3 : ℝ)) - 2 * (1 - x) ^ (1 / 3 : ℝ)) +
            (1 - x) ^ (4 / 3 : ℝ)) := by rw [hpow1, hpow2]
  have hint_prod : Integrable (fun x : ℝ ↦ beta1ThirdPdf x * x ^ 2) volume := by
    have heq : (fun x : ℝ ↦ beta1ThirdPdf x * x ^ 2) =
        Set.indicator (Set.Ioo (0 : ℝ) 1) (fun x ↦ beta1ThirdPdf x * x ^ 2) := by
      ext x
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, beta1ThirdPdf]
    rw [heq, integrable_indicator_iff measurableSet_Ioo]
    have hint_rhs : IntegrableOn
        (fun x : ℝ ↦ (1 / 3 : ℝ) *
          (((1 - x) ^ (-(2 / 3 : ℝ)) - 2 * (1 - x) ^ (1 / 3 : ℝ)) + (1 - x) ^ (4 / 3 : ℝ)))
        (Set.Ioo (0 : ℝ) 1) volume :=
      ((hr0.1.sub (hr1.1.const_mul 2)).add hr2.1).const_mul (1 / 3 : ℝ)
    exact hint_rhs.congr_fun (fun x hx ↦ (hrew x hx).symm) measurableSet_Ioo
  have hint_m2 : Integrable (fun m : ℝ ↦ m ^ 2) beta1ThirdMeasure := by
    rw [beta1ThirdMeasure, integrable_withDensity_iff_integrable_smul₀'
      measurable_beta1ThirdPdf.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint_prod.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (beta1ThirdPdf_nonneg x), smul_eq_mul]
  have hval : ∫ m, m ^ 2 ∂beta1ThirdMeasure = 9 / 14 := by
    rw [beta1ThirdMeasure, integral_withDensity_eq_integral_toReal_smul
      measurable_beta1ThirdPdf.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hpt : (fun x : ℝ ↦ (ENNReal.ofReal (beta1ThirdPdf x)).toReal • x ^ 2) =
        Set.indicator (Set.Ioo (0 : ℝ) 1) (fun x ↦ beta1ThirdPdf x * x ^ 2) := by
      ext x
      rw [ENNReal.toReal_ofReal (beta1ThirdPdf_nonneg x), smul_eq_mul]
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, beta1ThirdPdf]
    have hsub_int : IntegrableOn
        (fun x : ℝ ↦ (1 - x) ^ (-(2 / 3 : ℝ)) - 2 * (1 - x) ^ (1 / 3 : ℝ))
        (Set.Ioo (0 : ℝ) 1) volume :=
      hr0.1.sub (hr1.1.const_mul 2)
    rw [hpt, integral_indicator measurableSet_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hrew,
      integral_const_mul, integral_add hsub_int hr2.1,
      integral_sub hr0.1 (hr1.1.const_mul 2), integral_const_mul,
      hr0.2, hr1.2, hr2.2]
    norm_num
  exact ⟨hint_m2, hval⟩

/-- Moment ratio for Beta(1, 1/3): `𝔼[μ²] / 𝔼[μ] = 6/7`. -/
theorem beta1Third_moment_ratio :
    (∫ m, m ^ 2 ∂beta1ThirdMeasure) / (∫ m, m ∂beta1ThirdMeasure) = 6 / 7 := by
  rw [beta1Third_mean, beta1Third_second_moment.2]
  norm_num

/-- Characteristic polynomial factorization of `example311Matrix`. -/
lemma example311_det_charpoly (z : ℂ) :
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - example311Matrix.map Complex.ofReal).det =
      (z + 11 / 5) ^ 2 * (z + 19 / 10) := by
  rw [Matrix.det_fin_three]
  simp only [example311Matrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, zero_sub]
  push_cast
  ring

/-- Exact spectrum of `example311Matrix`: `spec(A) = {-11/5, -19/10}`. -/
theorem example311_spectrum :
    spectrum ℂ (example311Matrix.map Complex.ofReal) = {(-11 / 5 : ℂ), (-19 / 10 : ℂ)} := by
  ext z
  rw [mem_spectrum_matrix_iff_det_eq_zero, example311_det_charpoly, mul_eq_zero,
    sq_eq_zero_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h
  · rintro (rfl | rfl)
    · left; norm_num
    · right; norm_num

/-- `spec(A) ⊆ ℋ_{6/7}` for Example 3.1.1. -/
theorem example311_spectrum_subset_hilgerDisc :
    spectrum ℂ (example311Matrix.map Complex.ofReal) ⊆ hilgerDisc (6 / 7) := by
  intro z hz
  rw [example311_spectrum, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rw [mem_hilgerDisc_iff (by norm_num : (0 : ℝ) < 6 / 7)]
  rcases hz with rfl | rfl
  · have hre : ((-11 / 5 : ℂ)).re = -11 / 5 := by norm_num
    have hnorm : ‖(-11 / 5 : ℂ)‖ = 11 / 5 := by
      have : (-11 / 5 : ℂ) = ((-11 / 5 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
    rw [hre, hnorm]; norm_num
  · have hre : ((-19 / 10 : ℂ)).re = -19 / 10 := by norm_num
    have hnorm : ‖(-19 / 10 : ℂ)‖ = 19 / 10 := by
      have : (-19 / 10 : ℂ) = ((-19 / 10 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
    rw [hre, hnorm]; norm_num

/-- `spec(A) ⊈ ℋ₁ = ℋ_{μ_max}` for Example 3.1.1 (showing mean-square stability succeeds
even though the conservative `ℋ_{μ_max}` criterion fails). -/
theorem example311_spectrum_not_subset_hilgerDisc_one :
    ¬ (spectrum ℂ (example311Matrix.map Complex.ofReal) ⊆ hilgerDisc 1) := by
  intro hsub
  have hmem : (-11 / 5 : ℂ) ∈ hilgerDisc 1 := by
    apply hsub
    rw [example311_spectrum]
    exact Set.mem_insert _ _
  rw [mem_hilgerDisc_iff zero_lt_one] at hmem
  have hre : ((-11 / 5 : ℂ)).re = -11 / 5 := by norm_num
  have hnorm : ‖(-11 / 5 : ℂ)‖ = 11 / 5 := by
    have : (-11 / 5 : ℂ) = ((-11 / 5 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
  rw [hre, hnorm] at hmem
  norm_num at hmem

/-- **Example 3.1.1 (Poulsen, Davis & Gravagne 2019, p. 48)**:
On the i.i.d. Beta(1, 1/3) stochastic time scale, the zero solution of
`x^Δ = example311Matrix * x` is mean-square exponentially stable by Corollary 2. -/
theorem example311_meanSquareExponentiallyStable :
    IsMeanSquareExponentiallyStable
      (Measure.infinitePi (fun _ : ℕ ↦ beta1ThirdMeasure))
      (matrixEvolution (fun ω n ↦ ω n) (fun _ ↦ example311Matrix)) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ beta1ThirdMeasure)
  have hiid : IsIIDGraininess P (fun ω n ↦ ω n) :=
    isIIDGraininess_infinitePi beta1ThirdMeasure
  have hm1 : ∫ ω, ω 0 ∂P = 3 / 4 := by
    simpa [P] using (integral_eval_zero_infinitePi beta1ThirdMeasure
      (g := id) aemeasurable_id.aestronglyMeasurable).trans beta1Third_mean
  have hm2 : ∫ ω, (ω 0) ^ 2 ∂P = 9 / 14 := by
    simpa [P] using (integral_eval_zero_infinitePi beta1ThirdMeasure
      (g := fun m : ℝ ↦ m ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable).trans
      beta1Third_second_moment.2
  have hμ2_int : Integrable (fun ω : ℕ → ℝ ↦ (ω 0) ^ 2) P :=
    integrable_eval_zero_infinitePi beta1ThirdMeasure beta1Third_second_moment.1
  have hcor := paper_corollary_2 P example311Matrix hiid hμ2_int
    (by rw [hm1]; norm_num) (by rw [hm2]; norm_num)
  refine (hcor.out 6 2).mp ?_
  rw [hm1, hm2]
  have hratio : (9 / 14 : ℝ) / (3 / 4 : ℝ) = 6 / 7 := by norm_num
  rw [hratio]
  exact example311_spectrum_subset_hilgerDisc

end Example311

section Example312

/-- System matrix `A` from Example 3.1.2 (Poulsen, Davis & Gravagne 2019, p. 48). -/
noncomputable def example312Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1 / 2, -1 / 10, -3 / 10;
     3 / 10, -1 / 10, 3 / 10;
     1 / 10, 1 / 10, -1 / 10]

/-- Exponential density with rate `1/2`: `f_μ(m) = exp(-m/2) / 2` on `(0, ∞)`. -/
noncomputable def expHalfPdf (m : ℝ) : ℝ :=
  Set.indicator (Set.Ioi (0 : ℝ)) (fun x ↦ Real.exp (-x / 2) / 2) m

lemma expHalfPdf_nonneg (m : ℝ) : 0 ≤ expHalfPdf m := by
  unfold expHalfPdf
  by_cases hm : m ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem hm]; positivity
  · rw [Set.indicator_of_notMem hm]

lemma measurable_expHalfPdf : Measurable expHalfPdf := by
  unfold expHalfPdf
  refine Measurable.indicator ?_ measurableSet_Ioi
  exact (Real.measurable_exp.comp (measurable_id.neg.div_const 2)).div_const 2

private lemma tendsto_pow_mul_exp_neg_div_two (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ n * Real.exp (-x / 2)) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun x : ℝ ↦ x / 2) atTop atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_id
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hhalf
  have h2 := h1.const_mul ((2 : ℝ) ^ n)
  rw [mul_zero] at h2
  refine h2.congr fun x ↦ ?_
  simp only [Function.comp_def]
  have hpow : (2 : ℝ) ^ n * (x / 2) ^ n = x ^ n := by
    rw [← mul_pow]; congr 1; ring
  have hneg : -(x / 2) = -x / 2 := by ring
  rw [← mul_assoc, hpow, hneg]

private lemma hasDerivAt_exp_neg_div_two (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2)) (-(1 / 2) * Real.exp (-x / 2)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -t / 2) (-(1 / 2 : ℝ)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2) x :=
      ((hasDerivAt_id x).fun_neg).div_const (2 : ℝ)
    convert h1 using 1
    ring
  have hexp := hlin.exp
  simpa [mul_comm] using hexp

lemma integrableOn_expHalf_Ioi :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x / 2) / 2) (Set.Ioi (0 : ℝ)) volume ∧
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x / 2) / 2) = 1 := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t / 2)) (Real.exp (-x / 2) / 2) x := by
    intro x _
    have h := (hasDerivAt_exp_neg_div_two x).neg
    have hval : -(-(1 / 2) * Real.exp (-x / 2)) = Real.exp (-x / 2) / 2 := by ring
    rwa [hval] at h
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.exp (-x / 2) / 2 := fun _ _ ↦ by positivity
  have hlim : Tendsto (fun t : ℝ ↦ -Real.exp (-t / 2)) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_mul_exp_neg_div_two 0).neg
    simpa using h0
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  simp

lemma integrable_expHalfPdf : Integrable expHalfPdf volume := by
  change Integrable (Set.indicator (Set.Ioi (0 : ℝ)) (fun x ↦ Real.exp (-x / 2) / 2)) volume
  rw [integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_expHalf_Ioi.1

lemma integral_expHalfPdf : ∫ m, expHalfPdf m ∂volume = 1 := by
  change ∫ m, Set.indicator (Set.Ioi (0 : ℝ)) (fun x ↦ Real.exp (-x / 2) / 2) m ∂volume = 1
  rw [integral_indicator measurableSet_Ioi]
  exact integrableOn_expHalf_Ioi.2

/-- The Exp(1/2) probability measure on `ℝ` from Example 3.1.2. -/
noncomputable def expHalfMeasure : Measure ℝ :=
  volume.withDensity (fun m ↦ ENNReal.ofReal (expHalfPdf m))

instance isProbabilityMeasure_expHalfMeasure : IsProbabilityMeasure expHalfMeasure := by
  constructor
  rw [expHalfMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_expHalfPdf
    (Eventually.of_forall expHalfPdf_nonneg), integral_expHalfPdf, ENNReal.ofReal_one]

/-- First moment of Exp(1/2): `𝔼[μ] = 2`. -/
theorem expHalf_mean : ∫ m, m ∂expHalfMeasure = 2 := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(t + 2) * Real.exp (-t / 2))
        (Real.exp (-x / 2) / 2 * x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t + 2)) (-1) x := by
      simpa using ((hasDerivAt_id x).add_const (2 : ℝ)).fun_neg
    have hprod := h1.mul (hasDerivAt_exp_neg_div_two x)
    have hval : -1 * Real.exp (-x / 2) + -(x + 2) * (-(1 / 2) * Real.exp (-x / 2)) =
        Real.exp (-x / 2) / 2 * x := by ring
    rwa [hval] at hprod
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.exp (-x / 2) / 2 * x := fun x hx ↦
    mul_nonneg (by positivity) hx.out.le
  have hlim : Tendsto (fun t : ℝ ↦ -(t + 2) * Real.exp (-t / 2)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_mul_exp_neg_div_two 1
    have h0 := (tendsto_pow_mul_exp_neg_div_two 0).const_mul (2 : ℝ)
    have hadd := (h1.add h0).neg
    simp only [mul_zero, add_zero, neg_zero] at hadd
    refine hadd.congr fun t ↦ ?_
    ring
  rw [expHalfMeasure, integral_withDensity_eq_integral_toReal_smul
    measurable_expHalfPdf.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpt : (fun x : ℝ ↦ (ENNReal.ofReal (expHalfPdf x)).toReal • x) =
      Set.indicator (Set.Ioi (0 : ℝ)) (fun x ↦ Real.exp (-x / 2) / 2 * x) := by
    ext x
    rw [ENNReal.toReal_ofReal (expHalfPdf_nonneg x), smul_eq_mul]
    by_cases hx : x ∈ Set.Ioi (0 : ℝ)
    · simp [Set.indicator_of_mem hx, expHalfPdf]
    · simp [Set.indicator_of_notMem hx, expHalfPdf]
  rw [hpt, integral_indicator measurableSet_Ioi,
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  norm_num

/-- Square integrability and second moment of Exp(1/2): `𝔼[μ²] = 8`. -/
theorem expHalf_second_moment :
    Integrable (fun m : ℝ ↦ m ^ 2) expHalfMeasure ∧
      ∫ m, m ^ 2 ∂expHalfMeasure = 8 := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(t ^ 2 + 4 * t + 8) * Real.exp (-t / 2))
        (Real.exp (-x / 2) / 2 * x ^ 2) x := by
    intro x _
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h4 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x := by
      simpa using (hasDerivAt_id x).const_mul (4 : ℝ)
    have hpoly : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 + 4 * t + 8)) (-(2 * x + 4)) x :=
      ((hsq.add h4).add_const (8 : ℝ)).neg
    have hprod := hpoly.mul (hasDerivAt_exp_neg_div_two x)
    have hval :
        -(2 * x + 4) * Real.exp (-x / 2) +
          -(x ^ 2 + 4 * x + 8) * (-(1 / 2) * Real.exp (-x / 2)) =
          Real.exp (-x / 2) / 2 * x ^ 2 := by ring
    rwa [hval] at hprod
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.exp (-x / 2) / 2 * x ^ 2 := fun _ _ ↦ by positivity
  have hlim : Tendsto (fun t : ℝ ↦ -(t ^ 2 + 4 * t + 8) * Real.exp (-t / 2)) atTop (𝓝 0) := by
    have h2 := tendsto_pow_mul_exp_neg_div_two 2
    have h1 := (tendsto_pow_mul_exp_neg_div_two 1).const_mul (4 : ℝ)
    have h0 := (tendsto_pow_mul_exp_neg_div_two 0).const_mul (8 : ℝ)
    have hadd := ((h2.add h1).add h0).neg
    simp only [mul_zero, add_zero, neg_zero] at hadd
    refine hadd.congr fun t ↦ ?_
    ring
  have hint_ioi : IntegrableOn (fun x : ℝ ↦ Real.exp (-x / 2) / 2 * x ^ 2)
      (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim
  have hint_m2 : Integrable (fun m : ℝ ↦ m ^ 2) expHalfMeasure := by
    rw [expHalfMeasure, integrable_withDensity_iff_integrable_smul₀'
      measurable_expHalfPdf.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hpt : (fun x : ℝ ↦ (ENNReal.ofReal (expHalfPdf x)).toReal • x ^ 2) =
        Set.indicator (Set.Ioi (0 : ℝ)) (fun x ↦ Real.exp (-x / 2) / 2 * x ^ 2) := by
      ext x
      rw [ENNReal.toReal_ofReal (expHalfPdf_nonneg x), smul_eq_mul]
      by_cases hx : x ∈ Set.Ioi (0 : ℝ)
      · simp [Set.indicator_of_mem hx, expHalfPdf]
      · simp [Set.indicator_of_notMem hx, expHalfPdf]
    rw [hpt, integrable_indicator_iff measurableSet_Ioi]
    exact hint_ioi
  have hval : ∫ m, m ^ 2 ∂expHalfMeasure = 8 := by
    rw [expHalfMeasure, integral_withDensity_eq_integral_toReal_smul
      measurable_expHalfPdf.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hpt : (fun x : ℝ ↦ (ENNReal.ofReal (expHalfPdf x)).toReal • x ^ 2) =
        Set.indicator (Set.Ioi (0 : ℝ)) (fun x ↦ Real.exp (-x / 2) / 2 * x ^ 2) := by
      ext x
      rw [ENNReal.toReal_ofReal (expHalfPdf_nonneg x), smul_eq_mul]
      by_cases hx : x ∈ Set.Ioi (0 : ℝ)
      · simp [Set.indicator_of_mem hx, expHalfPdf]
      · simp [Set.indicator_of_notMem hx, expHalfPdf]
    rw [hpt, integral_indicator measurableSet_Ioi,
      integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
    norm_num
  exact ⟨hint_m2, hval⟩

/-- Moment ratio for Exp(1/2): `𝔼[μ²] / 𝔼[μ] = 4`. -/
theorem expHalf_moment_ratio :
    (∫ m, m ^ 2 ∂expHalfMeasure) / (∫ m, m ∂expHalfMeasure) = 4 := by
  rw [expHalf_mean, expHalf_second_moment.2]
  norm_num

/-- Unbounded support of Exp(1/2): for every threshold `M`, `P(μ > M) > 0`. -/
theorem expHalf_unbounded_support (M : ℝ) :
    0 < expHalfMeasure (Set.Ioi M) := by
  let a : ℝ := max M 0
  have ha0 : 0 ≤ a := le_max_right M 0
  have hsub : Set.Ioi a ⊆ Set.Ioi M := Set.Ioi_subset_Ioi (le_max_left M 0)
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [expHalfMeasure, withDensity_apply _ measurableSet_Ioi]
  have hderiv : ∀ x ∈ Set.Ici a,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t / 2)) (Real.exp (-x / 2) / 2) x := by
    intro x _
    have h := (hasDerivAt_exp_neg_div_two x).neg
    have hval : -(-(1 / 2) * Real.exp (-x / 2)) = Real.exp (-x / 2) / 2 := by ring
    rwa [hval] at h
  have hpos : ∀ x ∈ Set.Ioi a, 0 ≤ Real.exp (-x / 2) / 2 := fun _ _ ↦ by positivity
  have hlim : Tendsto (fun t : ℝ ↦ -Real.exp (-t / 2)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_div_two 0).neg
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim
  have hcongr : ∀ x ∈ Set.Ioi a,
      ENNReal.ofReal (expHalfPdf x) = ENNReal.ofReal (Real.exp (-x / 2) / 2) := by
    intro x hx
    have hx0 : x ∈ Set.Ioi (0 : ℝ) := lt_of_le_of_lt ha0 hx
    simp [expHalfPdf, Set.indicator_of_mem hx0]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity),
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  have hexp_pos : 0 < 0 - -Real.exp (-a / 2) := by
    simp only [sub_neg_eq_add, zero_add]
    exact Real.exp_pos _
  exact ENNReal.ofReal_pos.mpr hexp_pos

/-- For an unbounded graininess, the intersection of all `ℋ_M` (`M > 0`) is empty
(`ℋ_{μ_max} = ∅`, p. 48). -/
theorem iInter_hilgerDisc_eq_empty :
    (⋂ (M : ℝ) (_ : 0 < M), hilgerDisc M) = ∅ := by
  ext z
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
  by_cases hz : z = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [hz, mem_hilgerDisc_iff zero_lt_one]
    simp
  · have hnorm_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    let M : ℝ := (|2 * z.re| + 1) / ‖z‖ ^ 2
    have hM_pos : 0 < M := div_pos (by positivity) hnorm_pos
    refine ⟨M, hM_pos, ?_⟩
    rw [mem_hilgerDisc_iff hM_pos]
    have hmul : ‖z‖ ^ 2 * M = |2 * z.re| + 1 := by
      dsimp [M]; field_simp [hnorm_pos.ne']
    rw [hmul]
    linarith [neg_abs_le (2 * z.re)]

/-- Characteristic polynomial factorization of `example312Matrix`. -/
lemma example312_det_charpoly (z : ℂ) :
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - example312Matrix.map Complex.ofReal).det =
      (z + 2 / 5) * (z + 1 / 5) * (z + 1 / 10) := by
  rw [Matrix.det_fin_three]
  simp only [example312Matrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, zero_sub]
  push_cast
  ring

/-- Exact spectrum of `example312Matrix`: `spec(A) = {-0.4, -0.2, -0.1}`. -/
theorem example312_spectrum :
    spectrum ℂ (example312Matrix.map Complex.ofReal) =
      {(-2 / 5 : ℂ), (-1 / 5 : ℂ), (-1 / 10 : ℂ)} := by
  ext z
  rw [mem_spectrum_matrix_iff_det_eq_zero, example312_det_charpoly, mul_eq_zero, mul_eq_zero,
    Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ((h | h) | h)
    · left; linear_combination h
    · right; left; linear_combination h
    · right; right; linear_combination h
  · rintro (rfl | rfl | rfl)
    · left; left; norm_num
    · left; right; norm_num
    · right; norm_num

/-- `spec(A) ⊆ ℋ₄` for Example 3.1.2. -/
theorem example312_spectrum_subset_hilgerDisc :
    spectrum ℂ (example312Matrix.map Complex.ofReal) ⊆ hilgerDisc 4 := by
  intro z hz
  rw [example312_spectrum, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rw [mem_hilgerDisc_iff (by norm_num : (0 : ℝ) < 4)]
  rcases hz with rfl | rfl | rfl
  · have hre : ((-2 / 5 : ℂ)).re = -2 / 5 := by norm_num
    have hnorm : ‖(-2 / 5 : ℂ)‖ = 2 / 5 := by
      have : (-2 / 5 : ℂ) = ((-2 / 5 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
    rw [hre, hnorm]; norm_num
  · have hre : ((-1 / 5 : ℂ)).re = -1 / 5 := by norm_num
    have hnorm : ‖(-1 / 5 : ℂ)‖ = 1 / 5 := by
      have : (-1 / 5 : ℂ) = ((-1 / 5 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
    rw [hre, hnorm]; norm_num
  · have hre : ((-1 / 10 : ℂ)).re = -1 / 10 := by norm_num
    have hnorm : ‖(-1 / 10 : ℂ)‖ = 1 / 10 := by
      have : (-1 / 10 : ℂ) = ((-1 / 10 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
    rw [hre, hnorm]; norm_num

/-- `spec(A) ⊈ ℋ_{μ_max} = ∅` for Example 3.1.2. -/
theorem example312_spectrum_not_subset_empty :
    ¬ (spectrum ℂ (example312Matrix.map Complex.ofReal) ⊆ ∅) := by
  intro hsub
  have hmem : (-2 / 5 : ℂ) ∈ spectrum ℂ (example312Matrix.map Complex.ofReal) := by
    rw [example312_spectrum]
    exact Set.mem_insert _ _
  exact hsub hmem

/-- **Example 3.1.2 (Poulsen, Davis & Gravagne 2019, p. 48)**:
On the i.i.d. Exp(1/2) stochastic time scale, the zero solution of
`x^Δ = example312Matrix * x` is mean-square exponentially stable by Corollary 2,
even though `μ` has infinite support (`ℋ_{μ_max} = ∅`). -/
theorem example312_meanSquareExponentiallyStable :
    IsMeanSquareExponentiallyStable
      (Measure.infinitePi (fun _ : ℕ ↦ expHalfMeasure))
      (matrixEvolution (fun ω n ↦ ω n) (fun _ ↦ example312Matrix)) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ expHalfMeasure)
  have hiid : IsIIDGraininess P (fun ω n ↦ ω n) :=
    isIIDGraininess_infinitePi expHalfMeasure
  have hm1 : ∫ ω, ω 0 ∂P = 2 := by
    simpa [P] using (integral_eval_zero_infinitePi expHalfMeasure
      (g := id) aemeasurable_id.aestronglyMeasurable).trans expHalf_mean
  have hm2 : ∫ ω, (ω 0) ^ 2 ∂P = 8 := by
    simpa [P] using (integral_eval_zero_infinitePi expHalfMeasure
      (g := fun m : ℝ ↦ m ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable).trans
      expHalf_second_moment.2
  have hμ2_int : Integrable (fun ω : ℕ → ℝ ↦ (ω 0) ^ 2) P :=
    integrable_eval_zero_infinitePi expHalfMeasure expHalf_second_moment.1
  have hcor := paper_corollary_2 P example312Matrix hiid hμ2_int
    (by rw [hm1]; norm_num) (by rw [hm2]; norm_num)
  refine (hcor.out 6 2).mp ?_
  rw [hm1, hm2]
  have hratio : (8 : ℝ) / (2 : ℝ) = 4 := by norm_num
  rw [hratio]
  exact example312_spectrum_subset_hilgerDisc

/-- Even though `Exp(1/2)` has unbounded support (`expHalf_unbounded_support`),
the refined Lemma 3.4 (`lemma_3_4_right`) applies directly and yields curvature
`κ = 𝔼[μ²] / 𝔼[μ] = 4` at the origin. -/
theorem expHalf_curvature_right :
    implicitCurvature
      (derivWithin (fun u ↦ implicitStabilityFn expHalfMeasure id u 0) (Set.Ici 0) 0)
      (deriv (fun v ↦ implicitStabilityFn expHalfMeasure id 0 v) 0)
      (deriv (fun x ↦ deriv (fun u ↦ implicitStabilityFn expHalfMeasure id u 0) x) 0)
      (deriv (fun y ↦ deriv (fun u ↦ implicitStabilityFn expHalfMeasure id u y) 0) 0)
      (deriv (fun y ↦ deriv (fun v ↦ implicitStabilityFn expHalfMeasure id 0 v) y) 0) = 4 := by
  have hnonneg : ∀ᵐ m ∂expHalfMeasure, 0 ≤ (id m : ℝ) := by
    have hm : MeasurableSet {m : ℝ | ¬(0 ≤ (id m : ℝ))} :=
      (measurableSet_le measurable_const measurable_id).compl
    rw [ae_iff, expHalfMeasure, withDensity_apply _ hm]
    have hzero : ∀ x ∈ {m : ℝ | ¬(0 ≤ (id m : ℝ))}, ENNReal.ofReal (expHalfPdf x) = 0 := by
      intro x hx
      have hx' : x ∉ Set.Ioi (0 : ℝ) := fun h ↦ hx h.le
      simp [expHalfPdf, Set.indicator_of_notMem hx']
    rw [setLIntegral_congr_fun hm hzero]
    simp
  have hmean_pos : 0 < ∫ m, (id m : ℝ) ∂expHalfMeasure := by
    simpa [id] using (show (0 : ℝ) < 2 by norm_num).trans_eq expHalf_mean.symm
  have h := lemma_3_4_right expHalfMeasure aemeasurable_id hnonneg
    expHalf_second_moment.1 hmean_pos
  simpa [id, expHalf_moment_ratio] using h

end Example312

end StochTimeScale
