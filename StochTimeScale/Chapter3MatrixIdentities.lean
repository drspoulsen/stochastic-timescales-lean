import StochTimeScale.Chapter3Matrix
import Mathlib.Probability.Independence.Integration

/-!
# Matrix Expectation & Centered Quadratic Identities (Chapter 3)

This module formalizes the remaining matrix expectation identities from Chapter 3
of Poulsen (2015):
- **Lemma 3.2 (corrected)** (`expected_quadForm_eq_trace_cov_transpose`,
  `lemma_3_2`, and symmetric case `expected_quadForm_self_eq_trace_cov`):
  `𝔼[uᵀ X v] = tr(𝔼[X] Cov(u, v)ᵀ) + 𝔼[u]ᵀ 𝔼[X] 𝔼[v]`.
- **Lemma 3.5** (`expected_quadForm_eq_mean_add_centered`, `lemma_3_5`) and its
  matrix version (`expected_transpose_mul_mul_eq_mean_add_centered`,
  `expected_oneStepLyapunovIncrement_eq_mean_add_centered`) for eq. (3.8).
- **Independence bridge for Corollary 3.4**
  (`hasCorollary34ProductFactorization_of_entrywise_indepFun`,
  `hasCorollary34ProductFactorization_of_indepFun`) via
  `IndepFun.integral_mul_eq_mul_integral`.
-/

namespace StochTimeScale

open MeasureTheory ProbabilityTheory
open scoped Matrix

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_finsetSum_aux {α : Type*}
    (P : Measure Ω) (s : Finset α) (f : α → Ω → ℝ)
    (hf : ∀ a ∈ s, Integrable (f a) P) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω ↦ ∑ b ∈ s, f b ω) P :=
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hsum :
        (fun ω ↦ ∑ b ∈ insert a s, f b ω) = f a + fun ω ↦ ∑ b ∈ s, f b ω := by
      ext ω
      simp [Finset.sum_insert ha]
    rw [hsum]
    exact h1.add h2

section CrossCovariance

variable {ι : Type*}

/-- Entrywise expansion of `crossCovarianceMatrix` on a probability space:
`Cov(u, v)_{ij} = 𝔼[u_i v_j] - 𝔼[u_i] 𝔼[v_j]`. -/
theorem crossCovarianceMatrix_apply_eq_sub
    (P : Measure Ω) [IsProbabilityMeasure P]
    (u v : Ω → ι → ℝ) (i j : ι)
    (hu : Integrable (fun ω ↦ u ω i) P)
    (hv : Integrable (fun ω ↦ v ω j) P)
    (huv : Integrable (fun ω ↦ u ω i * v ω j) P) :
    crossCovarianceMatrix P u v i j =
      (∫ ω, u ω i * v ω j ∂P) - expectedVec P u i * expectedVec P v j := by
  let eu : ℝ := expectedVec P u i
  let ev : ℝ := expectedVec P v j
  have hpoint : ∀ ω,
      (u ω i - eu) * (v ω j - ev) =
        ((u ω i * v ω j - ev * u ω i) - eu * v ω j) + eu * ev := by
    intro ω
    ring
  have h1 : Integrable (fun ω ↦ ev * u ω i) P := hu.const_mul ev
  have h2 : Integrable (fun ω ↦ eu * v ω j) P := hv.const_mul eu
  have h3 : Integrable (fun ω ↦ u ω i * v ω j - ev * u ω i) P := huv.sub h1
  have h4 : Integrable (fun ω ↦ (u ω i * v ω j - ev * u ω i) - eu * v ω j) P :=
    h3.sub h2
  simp only [crossCovarianceMatrix, Matrix.of_apply]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint),
    integral_add h4 (integrable_const _),
    integral_sub h3 h2,
    integral_sub huv h1,
    integral_const_mul, integral_const_mul]
  have hconst : (∫ _ω : Ω, eu * ev ∂P) = eu * ev := by
    simp [integral_const]
  rw [hconst]
  change ((∫ ω, u ω i * v ω j ∂P) - ev * eu - eu * ev) + eu * ev =
    (∫ ω, u ω i * v ω j ∂P) - eu * ev
  ring

/-- The auto-covariance matrix `Cov(u, u)` is symmetric. -/
theorem crossCovarianceMatrix_self_transpose
    (P : Measure Ω) (u : Ω → ι → ℝ) :
    (crossCovarianceMatrix P u u).transpose = crossCovarianceMatrix P u u := by
  ext i j
  simp only [Matrix.transpose_apply, crossCovarianceMatrix, Matrix.of_apply]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω ↦ mul_comm _ _

private lemma integrable_centered_mul
    (P : Measure Ω) [IsProbabilityMeasure P]
    (u v : Ω → ι → ℝ) (i j : ι)
    (hu : Integrable (fun ω ↦ u ω i) P)
    (hv : Integrable (fun ω ↦ v ω j) P)
    (huv : Integrable (fun ω ↦ u ω i * v ω j) P) :
    Integrable
      (fun ω ↦ (u ω i - expectedVec P u i) * (v ω j - expectedVec P v j)) P := by
  let eu : ℝ := expectedVec P u i
  let ev : ℝ := expectedVec P v j
  have hpoint : ∀ ω,
      (u ω i - eu) * (v ω j - ev) =
        ((u ω i * v ω j - ev * u ω i) - eu * v ω j) + eu * ev := by
    intro ω
    ring
  have hInt :
      Integrable
        (fun ω ↦ ((u ω i * v ω j - ev * u ω i) - eu * v ω j) + eu * ev) P :=
    ((huv.sub (hu.const_mul ev)).sub (hv.const_mul eu)).add (integrable_const _)
  exact hInt.congr (Filter.Eventually.of_forall fun ω ↦ (hpoint ω).symm)

end CrossCovariance

section Lemma32And35

variable {ι : Type*} [Fintype ι]

/-- **Lemma 3.2 (corrected)** (Poulsen 2015, pp. 44–45): under entrywise
product factorization `𝔼[X_{ij} u_i v_j] = 𝔼[X_{ij}] 𝔼[u_i v_j]` and
integrability,
`𝔼[uᵀ X v] = tr(𝔼[X] Cov(u, v)ᵀ) + 𝔼[u]ᵀ 𝔼[X] 𝔼[v]`.
The transpose on `Cov(u, v)` fixes the symmetry slip in the printed proof. -/
theorem expected_quadForm_eq_trace_cov_transpose
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Matrix ι ι ℝ) (u v : Ω → ι → ℝ)
    (hu : ∀ i, Integrable (fun ω ↦ u ω i) P)
    (hv : ∀ j, Integrable (fun ω ↦ v ω j) P)
    (huv : ∀ i j, Integrable (fun ω ↦ u ω i * v ω j) P)
    (hXuv : ∀ i j, Integrable (fun ω ↦ X ω i j * (u ω i * v ω j)) P)
    (hfactor : ∀ i j,
      (∫ ω, X ω i j * (u ω i * v ω j) ∂P) =
        (∫ ω, X ω i j ∂P) * (∫ ω, u ω i * v ω j ∂P)) :
    (∫ ω, dotProduct (u ω) (X ω *ᵥ v ω) ∂P) =
      Matrix.trace (expectedMatrix P X * (crossCovarianceMatrix P u v).transpose) +
        dotProduct (expectedVec P u) (expectedMatrix P X *ᵥ expectedVec P v) := by
  have hpoint : ∀ ω,
      dotProduct (u ω) (X ω *ᵥ v ω) =
        ∑ i, ∑ j, X ω i j * (u ω i * v ω j) := by
    intro ω
    simp only [dotProduct, Matrix.mulVec]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  rw [integral_finsetSum Finset.univ (fun i _ ↦
    integrable_finsetSum_aux P Finset.univ
      (fun j ω ↦ X ω i j * (u ω i * v ω j))
      (fun j _ ↦ hXuv i j))]
  have hsum :
      ∑ i, (∫ ω, ∑ j, X ω i j * (u ω i * v ω j) ∂P) =
        ∑ i, ∑ j, (∫ ω, X ω i j ∂P) * (∫ ω, u ω i * v ω j ∂P) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum Finset.univ (fun j _ ↦ hXuv i j)]
    apply Finset.sum_congr rfl
    intro j _
    exact hfactor i j
  rw [hsum]
  have htrace :
      Matrix.trace (expectedMatrix P X * (crossCovarianceMatrix P u v).transpose) =
        ∑ i, ∑ j, expectedMatrix P X i j * crossCovarianceMatrix P u v i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  have hmean :
      dotProduct (expectedVec P u) (expectedMatrix P X *ᵥ expectedVec P v) =
        ∑ i, ∑ j,
          expectedMatrix P X i j * (expectedVec P u i * expectedVec P v j) := by
    simp only [dotProduct, Matrix.mulVec]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [htrace, hmean, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hcov := crossCovarianceMatrix_apply_eq_sub P u v i j (hu i) (hv j) (huv i j)
  rw [hcov]
  simp only [expectedMatrix, Matrix.of_apply]
  ring

/-- Alias for `expected_quadForm_eq_trace_cov_transpose` (**Lemma 3.2**). -/
theorem lemma_3_2
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Matrix ι ι ℝ) (u v : Ω → ι → ℝ)
    (hu : ∀ i, Integrable (fun ω ↦ u ω i) P)
    (hv : ∀ j, Integrable (fun ω ↦ v ω j) P)
    (huv : ∀ i j, Integrable (fun ω ↦ u ω i * v ω j) P)
    (hXuv : ∀ i j, Integrable (fun ω ↦ X ω i j * (u ω i * v ω j)) P)
    (hfactor : ∀ i j,
      (∫ ω, X ω i j * (u ω i * v ω j) ∂P) =
        (∫ ω, X ω i j ∂P) * (∫ ω, u ω i * v ω j ∂P)) :
    (∫ ω, dotProduct (u ω) (X ω *ᵥ v ω) ∂P) =
      Matrix.trace (expectedMatrix P X * (crossCovarianceMatrix P u v).transpose) +
        dotProduct (expectedVec P u) (expectedMatrix P X *ᵥ expectedVec P v) :=
  expected_quadForm_eq_trace_cov_transpose P X u v hu hv huv hXuv hfactor

/-- Symmetric (`u = v`) special case of **Lemma 3.2**: since `Cov(u, u)` is
symmetric, `𝔼[uᵀ X u] = tr(𝔼[X] Cov(u, u)) + 𝔼[u]ᵀ 𝔼[X] 𝔼[u]`. -/
theorem expected_quadForm_self_eq_trace_cov
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Matrix ι ι ℝ) (u : Ω → ι → ℝ)
    (hu : ∀ i, Integrable (fun ω ↦ u ω i) P)
    (huu : ∀ i j, Integrable (fun ω ↦ u ω i * u ω j) P)
    (hXuu : ∀ i j, Integrable (fun ω ↦ X ω i j * (u ω i * u ω j)) P)
    (hfactor : ∀ i j,
      (∫ ω, X ω i j * (u ω i * u ω j) ∂P) =
        (∫ ω, X ω i j ∂P) * (∫ ω, u ω i * u ω j ∂P)) :
    (∫ ω, dotProduct (u ω) (X ω *ᵥ u ω) ∂P) =
      Matrix.trace (expectedMatrix P X * crossCovarianceMatrix P u u) +
        dotProduct (expectedVec P u) (expectedMatrix P X *ᵥ expectedVec P u) := by
  simpa [crossCovarianceMatrix_self_transpose] using
    expected_quadForm_eq_trace_cov_transpose P X u u hu hu huu hXuu hfactor

/-- Independence-based specialization of **Lemma 3.2**. -/
theorem expected_quadForm_eq_trace_cov_transpose_of_indepFun
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Matrix ι ι ℝ) (u v : Ω → ι → ℝ)
    (hX : ∀ i j, Integrable (fun ω ↦ X ω i j) P)
    (hu : ∀ i, Integrable (fun ω ↦ u ω i) P)
    (hv : ∀ j, Integrable (fun ω ↦ v ω j) P)
    (huv : ∀ i j, Integrable (fun ω ↦ u ω i * v ω j) P)
    (hXuv : ∀ i j, Integrable (fun ω ↦ X ω i j * (u ω i * v ω j)) P)
    (hindep : ∀ i j, IndepFun (fun ω ↦ X ω i j) (fun ω ↦ u ω i * v ω j) P) :
    (∫ ω, dotProduct (u ω) (X ω *ᵥ v ω) ∂P) =
      Matrix.trace (expectedMatrix P X * (crossCovarianceMatrix P u v).transpose) +
        dotProduct (expectedVec P u) (expectedMatrix P X *ᵥ expectedVec P v) := by
  refine expected_quadForm_eq_trace_cov_transpose P X u v hu hv huv hXuv ?_
  intro i j
  simpa [Pi.mul_apply] using
    (hindep i j).integral_mul_eq_mul_integral
      (hX i j).aestronglyMeasurable (huv i j).aestronglyMeasurable

/-- **Lemma 3.5** (Poulsen 2015, p. 59): centered quadratic decomposition for a
deterministic matrix `Q`:
`𝔼[uᵀ Q v] = 𝔼[u]ᵀ Q 𝔼[v] + 𝔼[(u - 𝔼[u])ᵀ Q (v - 𝔼[v])]`. -/
theorem expected_quadForm_eq_mean_add_centered
    (P : Measure Ω) [IsProbabilityMeasure P]
    (u v : Ω → ι → ℝ) (Q : Matrix ι ι ℝ)
    (hu : ∀ i, Integrable (fun ω ↦ u ω i) P)
    (hv : ∀ j, Integrable (fun ω ↦ v ω j) P)
    (huv : ∀ i j, Integrable (fun ω ↦ u ω i * v ω j) P) :
    (∫ ω, dotProduct (u ω) (Q *ᵥ v ω) ∂P) =
      dotProduct (expectedVec P u) (Q *ᵥ expectedVec P v) +
        ∫ ω, dotProduct (fun i ↦ u ω i - expectedVec P u i)
          (Q *ᵥ fun j ↦ v ω j - expectedVec P v j) ∂P := by
  have hlhs_point : ∀ ω,
      dotProduct (u ω) (Q *ᵥ v ω) =
        ∑ i, ∑ j, Q i j * (u ω i * v ω j) := by
    intro ω
    simp only [dotProduct, Matrix.mulVec]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hrhs_point : ∀ ω,
      dotProduct (fun i ↦ u ω i - expectedVec P u i)
          (Q *ᵥ fun j ↦ v ω j - expectedVec P v j) =
        ∑ i, ∑ j,
          Q i j * ((u ω i - expectedVec P u i) * (v ω j - expectedVec P v j)) := by
    intro ω
    simp only [dotProduct, Matrix.mulVec]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hlhs :
      (∫ ω, dotProduct (u ω) (Q *ᵥ v ω) ∂P) =
        ∑ i, ∑ j, Q i j * (∫ ω, u ω i * v ω j ∂P) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hlhs_point)]
    rw [integral_finsetSum Finset.univ (fun i _ ↦
      integrable_finsetSum_aux P Finset.univ
        (fun j ω ↦ Q i j * (u ω i * v ω j))
        (fun j _ ↦ (huv i j).const_mul (Q i j)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum Finset.univ (fun j _ ↦ (huv i j).const_mul (Q i j))]
    apply Finset.sum_congr rfl
    intro j _
    exact integral_const_mul (Q i j) (fun ω ↦ u ω i * v ω j)
  have hrhs_centered :
      (∫ ω, dotProduct (fun i ↦ u ω i - expectedVec P u i)
          (Q *ᵥ fun j ↦ v ω j - expectedVec P v j) ∂P) =
        ∑ i, ∑ j, Q i j * crossCovarianceMatrix P u v i j := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hrhs_point)]
    rw [integral_finsetSum Finset.univ (fun i _ ↦
      integrable_finsetSum_aux P Finset.univ
        (fun j ω ↦
          Q i j * ((u ω i - expectedVec P u i) * (v ω j - expectedVec P v j)))
        (fun j _ ↦
          (integrable_centered_mul P u v i j (hu i) (hv j) (huv i j)).const_mul
            (Q i j)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum Finset.univ (fun j _ ↦
      (integrable_centered_mul P u v i j (hu i) (hv j) (huv i j)).const_mul
        (Q i j))]
    apply Finset.sum_congr rfl
    intro j _
    simpa [crossCovarianceMatrix, Matrix.of_apply] using
      integral_const_mul (Q i j)
        (fun ω ↦ (u ω i - expectedVec P u i) * (v ω j - expectedVec P v j))
  have hrhs_mean :
      dotProduct (expectedVec P u) (Q *ᵥ expectedVec P v) =
        ∑ i, ∑ j, Q i j * (expectedVec P u i * expectedVec P v j) := by
    simp only [dotProduct, Matrix.mulVec]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hlhs, hrhs_mean, hrhs_centered, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hcov := crossCovarianceMatrix_apply_eq_sub P u v i j (hu i) (hv j) (huv i j)
  rw [hcov]
  ring

/-- Alias for `expected_quadForm_eq_mean_add_centered` (**Lemma 3.5**). -/
theorem lemma_3_5
    (P : Measure Ω) [IsProbabilityMeasure P]
    (u v : Ω → ι → ℝ) (Q : Matrix ι ι ℝ)
    (hu : ∀ i, Integrable (fun ω ↦ u ω i) P)
    (hv : ∀ j, Integrable (fun ω ↦ v ω j) P)
    (huv : ∀ i j, Integrable (fun ω ↦ u ω i * v ω j) P) :
    (∫ ω, dotProduct (u ω) (Q *ᵥ v ω) ∂P) =
      dotProduct (expectedVec P u) (Q *ᵥ expectedVec P v) +
        ∫ ω, dotProduct (fun i ↦ u ω i - expectedVec P u i)
          (Q *ᵥ fun j ↦ v ω j - expectedVec P v j) ∂P :=
  expected_quadForm_eq_mean_add_centered P u v Q hu hv huv

private lemma transpose_mul_mul_apply (M Q : Matrix ι ι ℝ) (i j : ι) :
    (M.transpose * Q * M) i j =
      dotProduct (fun k ↦ M k i) (Q *ᵥ fun l ↦ M l j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Centered quadratic matrix noise operator `Π₁(Q) := 𝔼[(B - 𝔼[B])ᵀ Q (B - 𝔼[B])]`
used in eq. (3.8) and Theorem 3.5 (Poulsen 2015, pp. 59–64). -/
noncomputable def centeredLyapunovNoise (P : Measure Ω)
    (B : Ω → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  expectedMatrix P (fun ω ↦
    (B ω - expectedMatrix P B).transpose * Q * (B ω - expectedMatrix P B))

/-- Matrix version of **Lemma 3.5** (used for eq. 3.8):
`𝔼[Bᵀ Q B] = 𝔼[B]ᵀ Q 𝔼[B] + 𝔼[(B - 𝔼[B])ᵀ Q (B - 𝔼[B])]`. -/
theorem expected_transpose_mul_mul_eq_mean_add_centered
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ)
    (hB : ∀ i j, Integrable (fun ω ↦ B ω i j) P)
    (hBB : ∀ i j k l, Integrable (fun ω ↦ B ω k i * B ω l j) P) :
    expectedMatrix P (fun ω ↦ (B ω).transpose * Q * B ω) =
      (expectedMatrix P B).transpose * Q * expectedMatrix P B +
        centeredLyapunovNoise P B Q := by
  ext i j
  change
    (∫ ω, ((B ω).transpose * Q * B ω) i j ∂P) =
      ((expectedMatrix P B).transpose * Q * expectedMatrix P B) i j +
        ∫ ω, ((B ω - expectedMatrix P B).transpose * Q *
          (B ω - expectedMatrix P B)) i j ∂P
  have h1 : ∀ ω,
      ((B ω).transpose * Q * B ω) i j =
        dotProduct (fun k ↦ B ω k i) (Q *ᵥ fun l ↦ B ω l j) :=
    fun ω ↦ transpose_mul_mul_apply (B ω) Q i j
  have h2 :
      ((expectedMatrix P B).transpose * Q * expectedMatrix P B) i j =
        dotProduct (expectedVec P (fun ω k ↦ B ω k i))
          (Q *ᵥ expectedVec P (fun ω l ↦ B ω l j)) :=
    transpose_mul_mul_apply (expectedMatrix P B) Q i j
  have h3 : ∀ ω,
      ((B ω - expectedMatrix P B).transpose * Q *
          (B ω - expectedMatrix P B)) i j =
        dotProduct
          (fun k ↦ B ω k i - expectedVec P (fun ω' k' ↦ B ω' k' i) k)
          (Q *ᵥ fun l ↦ B ω l j - expectedVec P (fun ω' l' ↦ B ω' l' j) l) := by
    intro ω
    simpa [Matrix.sub_apply, expectedMatrix, expectedVec, Matrix.of_apply] using
      transpose_mul_mul_apply (B ω - expectedMatrix P B) Q i j
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), h2,
    integral_congr_ae (Filter.Eventually.of_forall h3)]
  exact expected_quadForm_eq_mean_add_centered P
    (fun ω k ↦ B ω k i) (fun ω l ↦ B ω l j) Q
    (fun k ↦ hB k i) (fun l ↦ hB l j) (fun k l ↦ hBB i j k l)

/-- Centered decomposition of the expected one-step Lyapunov increment (eq. 3.8):
`𝔼[Bᵀ Q + Q B + Bᵀ Q B] = (𝔼[B]ᵀ Q + Q 𝔼[B] + 𝔼[B]ᵀ Q 𝔼[B]) + Π₁(Q)`. -/
theorem expected_oneStepLyapunovIncrement_eq_mean_add_centered
    [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ)
    (hB : ∀ i j, Integrable (fun ω ↦ B ω i j) P)
    (hBB : ∀ i j k l, Integrable (fun ω ↦ B ω k i * B ω l j) P) :
    expectedMatrix P (fun ω ↦ oneStepLyapunovIncrement (B ω) Q) =
      oneStepLyapunovIncrement (expectedMatrix P B) Q +
        centeredLyapunovNoise P B Q := by
  have hquad := expected_transpose_mul_mul_eq_mean_add_centered P B Q hB hBB
  have hBtQ_int : ∀ i j, Integrable (fun ω ↦ ((B ω).transpose * Q) i j) P := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact integrable_finsetSum_aux P Finset.univ
      (fun k ω ↦ B ω k i * Q k j) (fun k _ ↦ (hB k i).mul_const (Q k j))
  have hQB_int : ∀ i j, Integrable (fun ω ↦ (Q * B ω) i j) P := by
    intro i j
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum_aux P Finset.univ
      (fun k ω ↦ Q i k * B ω k j) (fun k _ ↦ (hB k j).const_mul (Q i k))
  have hBtQB_int : ∀ i j, Integrable (fun ω ↦ ((B ω).transpose * Q * B ω) i j) P := by
    intro i j
    have hpt : ∀ ω,
        ((B ω).transpose * Q * B ω) i j =
          ∑ k, ∑ l, Q k l * (B ω k i * B ω l j) := by
      intro ω
      rw [transpose_mul_mul_apply]
      simp only [dotProduct, Matrix.mulVec]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    have hInt :
        Integrable (fun ω ↦ ∑ k, ∑ l, Q k l * (B ω k i * B ω l j)) P :=
      integrable_finsetSum_aux P Finset.univ
        (fun k ω ↦ ∑ l, Q k l * (B ω k i * B ω l j))
        (fun k _ ↦ integrable_finsetSum_aux P Finset.univ
          (fun l ω ↦ Q k l * (B ω k i * B ω l j))
          (fun l _ ↦ (hBB i j k l).const_mul (Q k l)))
    exact hInt.congr (Filter.Eventually.of_forall fun ω ↦ (hpt ω).symm)
  have hBtQ_eq :
      expectedMatrix P (fun ω ↦ (B ω).transpose * Q) =
        (expectedMatrix P B).transpose * Q := by
    ext i j
    simp only [expectedMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [integral_finsetSum Finset.univ (fun k _ ↦ (hB k i).mul_const (Q k j))]
    apply Finset.sum_congr rfl
    intro k _
    exact integral_mul_const (Q k j) (fun ω ↦ B ω k i)
  have hQB_eq :
      expectedMatrix P (fun ω ↦ Q * B ω) = Q * expectedMatrix P B := by
    ext i j
    simp only [expectedMatrix, Matrix.of_apply, Matrix.mul_apply]
    rw [integral_finsetSum Finset.univ (fun k _ ↦ (hB k j).const_mul (Q i k))]
    apply Finset.sum_congr rfl
    intro k _
    exact integral_const_mul (Q i k) (fun ω ↦ B ω k j)
  ext i j
  have hpoint : ∀ ω,
      oneStepLyapunovIncrement (B ω) Q i j =
        (((B ω).transpose * Q) i j + (Q * B ω) i j) +
          ((B ω).transpose * Q * B ω) i j := by
    intro ω
    rfl
  have hsum12_int :
      Integrable (fun ω ↦ ((B ω).transpose * Q) i j + (Q * B ω) i j) P :=
    (hBtQ_int i j).add (hQB_int i j)
  simp only [expectedMatrix, Matrix.of_apply]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint),
    integral_add hsum12_int (hBtQB_int i j),
    integral_add (hBtQ_int i j) (hQB_int i j)]
  have h1 := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hBtQ_eq
  have h2 := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hQB_eq
  have h3 := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hquad
  simp only [expectedMatrix, Matrix.of_apply, Matrix.add_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3]
  change
    (((expectedMatrix P B).transpose * Q) i j + (Q * expectedMatrix P B) i j) +
        (((expectedMatrix P B).transpose * Q * expectedMatrix P B) i j +
          centeredLyapunovNoise P B Q i j) =
      (((expectedMatrix P B).transpose * Q) i j + (Q * expectedMatrix P B) i j +
          ((expectedMatrix P B).transpose * Q * expectedMatrix P B) i j) +
        centeredLyapunovNoise P B Q i j
  ring

end Lemma32And35

section IndependenceBridge

variable {ι : Type*}

/-- Derive `HasCorollary34ProductFactorization` from entrywise independence
between pairs of `X` entries and entries of `Y`. -/
theorem hasCorollary34ProductFactorization_of_entrywise_indepFun
    (P : Measure Ω) (X Y : Ω → Matrix ι ι ℝ)
    (hXInt : ∀ i j k l, Integrable (fun ω ↦ X ω k i * X ω l j) P)
    (hYInt : ∀ k l, Integrable (fun ω ↦ Y ω k l) P)
    (hindep : ∀ i j k l,
      IndepFun (fun ω ↦ X ω k i * X ω l j) (fun ω ↦ Y ω k l) P) :
    HasCorollary34ProductFactorization P X Y := by
  intro i j k l
  refine ⟨hXInt i j k l, ?_⟩
  have hindep_sub :
      IndepFun (fun ω ↦ X ω k i * X ω l j)
        (fun ω ↦ Y ω k l - expectedMatrix P Y k l) P :=
    (hindep i j k l).comp measurable_id (measurable_id.sub measurable_const)
  have h1 : AEStronglyMeasurable (fun ω ↦ X ω k i * X ω l j) P :=
    (hXInt i j k l).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun ω ↦ Y ω k l - expectedMatrix P Y k l) P :=
    (hYInt k l).aestronglyMeasurable.sub aestronglyMeasurable_const
  simpa [Pi.mul_apply] using
    hindep_sub.integral_mul_eq_mul_integral h1 h2

/-- Derive `HasCorollary34ProductFactorization` from full random-matrix
independence `IndepFun X Y P` (for any measurable structure on `Matrix ι ι ℝ`
making coordinate projections measurable). -/
theorem hasCorollary34ProductFactorization_of_indepFun
    [MeasurableSpace (Matrix ι ι ℝ)]
    (P : Measure Ω) (X Y : Ω → Matrix ι ι ℝ)
    (hmeas : ∀ i j, Measurable (fun M : Matrix ι ι ℝ ↦ M i j))
    (hXInt : ∀ i j k l, Integrable (fun ω ↦ X ω k i * X ω l j) P)
    (hYInt : ∀ k l, Integrable (fun ω ↦ Y ω k l) P)
    (hindep : IndepFun X Y P) :
    HasCorollary34ProductFactorization P X Y := by
  apply hasCorollary34ProductFactorization_of_entrywise_indepFun P X Y hXInt hYInt
  intro i j k l
  exact hindep.comp ((hmeas k i).mul (hmeas l j)) (hmeas k l)

end IndependenceBridge

end StochTimeScale
