import StochTimeScale.Chapter3Matrix
import StochTimeScale.Chapter3MatrixIdentities
import StochTimeScale.RanReurings
import Mathlib.Probability.Independence.Integration

/-!
# Theorem 3.2 & Corollary 3.5: Matrix Mean-Square Lyapunov Stability

This module formalizes the core matrix stability machinery from Section 3.3
of Poulsen (2015, pp. 46–50):
1. **Trace duality** (`trace_oneStepLyapunovIncrement_transpose_mul`,
   `trace_stochasticLyapunovOperator_transpose_mul`):
   `tr(S_{A(μ)}(Q)ᵀ X) = tr(Qᵀ S_{A(μ)}*(X))`.
2. **Second-moment recursion** (`matrixEvolutionSecondMoment_succ_sub_eq_adjoint`):
   Under i.i.d. graininess and step independence, `X(n+1) - X(n) = S_{A(μ)}*(X(n))`.
3. **Lyapunov sufficiency `(iv) → (ii)`**
   (`meanSquareExponentiallyStable_of_lyapunovEquation`,
   `meanSquareAsymptoticallyStable_of_lyapunovEquation`):
   A symmetric positive-definite matrix `Q` satisfying `c₁ I ≤_L Q ≤_L c₂ I` and
   `S_{A(μ)}(Q) ≤_L -c₃ I` implies global mean-square exponential (and
   asymptotic) stability, bridging Euclidean quadratic forms and the sup-norm
   `meanSquareSize`.
4. **Corollary 3.5 (LTI case `A(μ) ≡ A`)**
   (`stochasticLyapunovOperator_const_eq`,
   `stochasticLyapunovOperator_const_rescaled_eq_stein`,
   `steinSeries_equation`, `corollary_3_5_lti_sufficiency`):
   Rescaling `S_A(Q)` by `𝔼[μ²] / (𝔼[μ])²` yields the discrete Stein equation
   for `1 + (𝔼[μ²]/𝔼[μ]) A`, connecting `spec(A) ⊂ ℋ_{𝔼[μ²]/𝔼[μ]}` to
   mean-square exponential stability.
-/

namespace StochTimeScale

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_finsetSum_thm32 {α : Type*}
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

private lemma continuous_finsetSum_thm32 {α X M : Type*} [TopologicalSpace X]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset α) {f : α → X → M} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [continuous_const]
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous fun x ↦ ∑ b ∈ s, f b x :=
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have heq :
        (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [heq]
    exact h1.add h2

section TraceDuality

variable {ι : Type*} [Fintype ι]

/-- Pointwise Frobenius trace duality between the one-step Lyapunov increment
and its adjoint: `tr((Bᵀ Q + Q B + Bᵀ Q B)ᵀ X) = tr(Qᵀ (B X + X Bᵀ + B X Bᵀ))`. -/
theorem trace_oneStepLyapunovIncrement_transpose_mul
    (B Q X : Matrix ι ι ℝ) :
    Matrix.trace ((oneStepLyapunovIncrement B Q).transpose * X) =
      Matrix.trace (Q.transpose * oneStepAdjointLyapunovIncrement B X) := by
  unfold oneStepLyapunovIncrement oneStepAdjointLyapunovIncrement
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  have h1 : (Q.transpose * B * X).trace = (Q.transpose * (B * X)).trace := by
    rw [Matrix.mul_assoc]
  have h2 : (B.transpose * Q.transpose * X).trace =
      (Q.transpose * (X * B.transpose)).trace := by
    rw [Matrix.mul_assoc B.transpose Q.transpose X, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h3 : (B.transpose * (Q.transpose * B) * X).trace =
      (Q.transpose * (B * X * B.transpose)).trace := by
    rw [Matrix.mul_assoc B.transpose (Q.transpose * B) X, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, h3]

/-- Expectation-level Frobenius trace duality for random matrix coefficients `B`. -/
theorem trace_expected_oneStepLyapunovIncrement_transpose_mul
    (P : Measure Ω) (B : Ω → Matrix ι ι ℝ) (Q X : Matrix ι ι ℝ)
    (hInt1 : ∀ i j, Integrable (fun ω ↦ oneStepLyapunovIncrement (B ω) Q i j) P)
    (hInt2 : ∀ i j, Integrable (fun ω ↦ oneStepAdjointLyapunovIncrement (B ω) X i j) P) :
    Matrix.trace
        ((expectedMatrix P (fun ω ↦ oneStepLyapunovIncrement (B ω) Q)).transpose * X) =
      Matrix.trace
        (Q.transpose *
          expectedMatrix P (fun ω ↦ oneStepAdjointLyapunovIncrement (B ω) X)) := by
  have hlhs :
      Matrix.trace
          ((expectedMatrix P (fun ω ↦ oneStepLyapunovIncrement (B ω) Q)).transpose * X) =
        ∫ ω, Matrix.trace ((oneStepLyapunovIncrement (B ω) Q).transpose * X) ∂P := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      expectedMatrix, Matrix.of_apply]
    have hinner : ∀ i : ι,
        (∑ k : ι, (∫ ω, oneStepLyapunovIncrement (B ω) Q k i ∂P) * X k i) =
          ∫ ω, ∑ k : ι, oneStepLyapunovIncrement (B ω) Q k i * X k i ∂P := by
      intro i
      rw [integral_finsetSum Finset.univ (fun k _ ↦ (hInt1 k i).mul_const (X k i))]
      apply Finset.sum_congr rfl
      intro k _
      exact (integral_mul_const (X k i) (fun ω ↦ oneStepLyapunovIncrement (B ω) Q k i)).symm
    simp_rw [hinner]
    rw [integral_finsetSum Finset.univ (fun i _ ↦
      integrable_finsetSum_thm32 P Finset.univ
        (fun k ω ↦ oneStepLyapunovIncrement (B ω) Q k i * X k i)
        (fun k _ ↦ (hInt1 k i).mul_const (X k i)))]
  have hrhs :
      Matrix.trace
          (Q.transpose *
            expectedMatrix P (fun ω ↦ oneStepAdjointLyapunovIncrement (B ω) X)) =
        ∫ ω, Matrix.trace (Q.transpose * oneStepAdjointLyapunovIncrement (B ω) X) ∂P := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      expectedMatrix, Matrix.of_apply]
    have hinner : ∀ i : ι,
        (∑ k : ι, Q k i * ∫ ω, oneStepAdjointLyapunovIncrement (B ω) X k i ∂P) =
          ∫ ω, ∑ k : ι, Q k i * oneStepAdjointLyapunovIncrement (B ω) X k i ∂P := by
      intro i
      rw [integral_finsetSum Finset.univ (fun k _ ↦ (hInt2 k i).const_mul (Q k i))]
      apply Finset.sum_congr rfl
      intro k _
      exact (integral_const_mul (Q k i) (fun ω ↦ oneStepAdjointLyapunovIncrement (B ω) X k i)).symm
    simp_rw [hinner]
    rw [integral_finsetSum Finset.univ (fun i _ ↦
      integrable_finsetSum_thm32 P Finset.univ
        (fun k ω ↦ Q k i * oneStepAdjointLyapunovIncrement (B ω) X k i)
        (fun k _ ↦ (hInt2 k i).const_mul (Q k i)))]
  rw [hlhs, hrhs]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω ↦ trace_oneStepLyapunovIncrement_transpose_mul (B ω) Q X

/-- **Theorem 3.2 (Trace Duality)** (Poulsen 2015, p. 46):
`tr(S_{A(μ)}(Q)ᵀ X) = tr(Qᵀ S_{A(μ)}*(X))`. -/
theorem trace_stochasticLyapunovOperator_transpose_mul
    [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℝ) (A : ℝ → Matrix ι ι ℝ) (Q X : Matrix ι ι ℝ)
    (hL2 : HasSquareIntegrableGraininessCoefficient P graininess A)
    (hInt1 : ∀ i j, Integrable
      (fun ω ↦ oneStepLyapunovIncrement ((graininess ω) • A (graininess ω)) Q i j) P)
    (hInt2 : ∀ i j, Integrable
      (fun ω ↦ oneStepAdjointLyapunovIncrement ((graininess ω) • A (graininess ω)) X i j) P) :
    Matrix.trace
        ((stochasticLyapunovOperator P graininess A Q hL2 hInt1).transpose * X) =
      Matrix.trace
        (Q.transpose *
          stochasticAdjointLyapunovOperator P graininess A X hL2 hInt2) :=
  trace_expected_oneStepLyapunovIncrement_transpose_mul P
    (fun ω ↦ (graininess ω) • A (graininess ω)) Q X hInt1 hInt2

end TraceDuality

section IIDAndSecondMoment

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Identically distributed steps in `IsIIDGraininess` induce identical pushforward
measures on `ℝ`. -/
lemma map_eq_of_isIIDGraininess
    (P : Measure Ω) [IsProbabilityMeasure P] {graininess : Ω → ℕ → ℝ}
    (hiid : IsIIDGraininess P graininess) (n : ℕ) :
    Measure.map (fun ω ↦ graininess ω n) P =
      Measure.map (fun ω ↦ graininess ω 0) P := by
  ext s hs
  rw [Measure.map_apply (hiid.1 n) hs, Measure.map_apply (hiid.1 0) hs]
  exact hiid.2.1 n 0 s hs

/-- Expectations of measurable functions of `graininess ω n` agree with step `0`
under `IsIIDGraininess`. -/
lemma integral_comp_eq_of_isIIDGraininess
    (P : Measure Ω) [IsProbabilityMeasure P] {graininess : Ω → ℕ → ℝ}
    (hiid : IsIIDGraininess P graininess) (n : ℕ)
    {φ : ℝ → ℝ} (hφ : StronglyMeasurable φ) :
    (∫ ω, φ (graininess ω n) ∂P) = ∫ ω, φ (graininess ω 0) ∂P := by
  have hmap := map_eq_of_isIIDGraininess P hiid n
  rw [← integral_map (hiid.1 n).aemeasurable hφ.aestronglyMeasurable,
    ← integral_map (hiid.1 0).aemeasurable hφ.aestronglyMeasurable,
    hmap]

omit [DecidableEq ι] in
private lemma measurable_oneStepLyapunovIncrement_entry
    (A : ℝ → Matrix ι ι ℝ) (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (Q : Matrix ι ι ℝ) (i j : ι) :
    Measurable fun r : ℝ ↦ oneStepLyapunovIncrement (r • A r) Q i j := by
  have hB : ∀ a b, Measurable fun r : ℝ ↦ (r • A r) a b := fun a b ↦
    measurable_id.mul (hA a b)
  simp only [oneStepLyapunovIncrement, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  refine ((Finset.measurable_sum Finset.univ fun k _ ↦ (hB k i).mul measurable_const).add
    (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (hB k j))).add ?_
  refine Finset.measurable_sum Finset.univ fun k _ ↦
    (Finset.measurable_sum Finset.univ fun l _ ↦ (hB l i).mul measurable_const).mul
      (hB k j)

omit [DecidableEq ι] in
private lemma measurable_oneStepAdjointLyapunovIncrement_entry
    (A : ℝ → Matrix ι ι ℝ) (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (Q : Matrix ι ι ℝ) (i j : ι) :
    Measurable fun r : ℝ ↦ oneStepAdjointLyapunovIncrement (r • A r) Q i j := by
  have hB : ∀ a b, Measurable fun r : ℝ ↦ (r • A r) a b := fun a b ↦
    measurable_id.mul (hA a b)
  simp only [oneStepAdjointLyapunovIncrement, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  refine ((Finset.measurable_sum Finset.univ fun k _ ↦ (hB i k).mul measurable_const).add
    (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (hB j k))).add ?_
  refine Finset.measurable_sum Finset.univ fun k _ ↦
    (Finset.measurable_sum Finset.univ fun l _ ↦ (hB i l).mul measurable_const).mul
      (hB j k)

/-- Step independence `IndepFun (graininess · n) (matrixEvolution ... n x)` implies
`HasCorollary34ProductFactorization` for the one-step transition transpose and
the state outer product at step `n`. -/
theorem hasCorollary34ProductFactorization_of_step_indep
    (P : Measure Ω)
    (graininess : Ω → ℕ → ℝ) (A : ℝ → Matrix ι ι ℝ) (n : ℕ) (x : ι → ℝ)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hindep : IndepFun (fun ω ↦ graininess ω n)
      (matrixEvolution graininess A n x) P)
    (hZInt : ∀ i j k l, Integrable
      (fun ω ↦ ((1 + (graininess ω n) • A (graininess ω n)).transpose) k i *
        ((1 + (graininess ω n) • A (graininess ω n)).transpose) l j) P)
    (hYInt : ∀ k l, Integrable
      (fun ω ↦ matrixEvolution graininess A n x ω k *
        matrixEvolution graininess A n x ω l) P) :
    HasCorollary34ProductFactorization P
      (fun ω ↦ (1 + (graininess ω n) • A (graininess ω n)).transpose)
      (fun ω ↦ Matrix.of fun k l ↦
        matrixEvolution graininess A n x ω k * matrixEvolution graininess A n x ω l) := by
  apply hasCorollary34ProductFactorization_of_entrywise_indepFun P _ _ hZInt
    (fun k l ↦ by simpa [Matrix.of_apply] using hYInt k l)
  intro i j k l
  have hB : ∀ a b, Measurable fun r : ℝ ↦ ((1 : Matrix ι ι ℝ) + r • A r) a b :=
    fun a b ↦ measurable_const.add (measurable_id.mul (hA a b))
  have hφ : Measurable fun r : ℝ ↦
      ((1 : Matrix ι ι ℝ) + r • A r) i k * ((1 : Matrix ι ι ℝ) + r • A r) j l :=
    (hB i k).mul (hB j l)
  have hψ : Measurable fun v : ι → ℝ ↦ v k * v l :=
    (measurable_pi_apply k).mul (measurable_pi_apply l)
  simpa [Function.comp_def, Matrix.transpose_apply, Matrix.of_apply] using hindep.comp hφ hψ

omit [DecidableEq ι] in
private lemma outerProduct_mulVec (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    (Matrix.of fun i j ↦ (M *ᵥ v) i * (M *ᵥ v) j) =
      M * (Matrix.of fun i j ↦ v i * v j) * M.transpose := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- **Theorem 3.2 (Second-Moment Recursion)** (Poulsen 2015, p. 47):
Under i.i.d. graininess and independence of `graininess · n` from the current
state `x(t_n)`, the second-moment matrix `X(n) = 𝔼[x(t_n) x(t_n)ᵀ]` evolves
deterministically via `X(n + 1) - X(n) = S_{A(μ)}*(X(n))`. -/
theorem matrixEvolutionSecondMoment_succ_sub_eq_adjoint
    (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℕ → ℝ) (A : ℝ → Matrix ι ι ℝ) (n : ℕ) (x : ι → ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hindep : IndepFun (fun ω ↦ graininess ω n)
      (matrixEvolution graininess A n x) P)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A)
    (hZInt : ∀ i j k l, Integrable
      (fun ω ↦ ((1 + (graininess ω n) • A (graininess ω n)).transpose) k i *
        ((1 + (graininess ω n) • A (graininess ω n)).transpose) l j) P)
    (hYInt : ∀ k l, Integrable
      (fun ω ↦ matrixEvolution graininess A n x ω k *
        matrixEvolution graininess A n x ω l) P)
    (hTripleInt : ∀ i j k l, Integrable
      (fun ω ↦
        ((1 + (graininess ω n) • A (graininess ω n)).transpose) k i *
          ((1 + (graininess ω n) • A (graininess ω n)).transpose) l j *
          (matrixEvolution graininess A n x ω k * matrixEvolution graininess A n x ω l -
            matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x k l)) P)
    (hOuterInt : ∀ i j k, Integrable
      (fun ω ↦ ∑ l,
        ((1 + (graininess ω n) • A (graininess ω n)).transpose) k i *
          ((1 + (graininess ω n) • A (graininess ω n)).transpose) l j *
          (matrixEvolution graininess A n x ω k * matrixEvolution graininess A n x ω l -
            matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x k l)) P)
    (hMatrixIntLeft : ∀ i j, Integrable
      (fun ω ↦
        ((1 + (graininess ω n) • A (graininess ω n)) *
          (Matrix.of fun k l ↦
            matrixEvolution graininess A n x ω k * matrixEvolution graininess A n x ω l) *
          (1 + (graininess ω n) • A (graininess ω n)).transpose) i j) P)
    (hMatrixIntRight : ∀ i j, Integrable
      (fun ω ↦
        ((1 + (graininess ω n) • A (graininess ω n)) *
          matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x *
          (1 + (graininess ω n) • A (graininess ω n)).transpose) i j) P)
    (hAdjInt : ∀ i j, Integrable
      (fun ω ↦ oneStepAdjointLyapunovIncrement
        ((graininess ω 0) • A (graininess ω 0))
        (matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x) i j) P) :
    matrixEvolutionSecondMoment P (matrixEvolution graininess A) (n + 1) x -
        matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x =
      stochasticAdjointLyapunovOperator P (fun ω ↦ graininess ω 0) A
        (matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x)
        hL2 hAdjInt := by
  let Z : Ω → Matrix ι ι ℝ := fun ω ↦
    (1 + (graininess ω n) • A (graininess ω n)).transpose
  let Y : Ω → Matrix ι ι ℝ := fun ω ↦
    Matrix.of fun k l ↦
      matrixEvolution graininess A n x ω k * matrixEvolution graininess A n x ω l
  let Xn : Matrix ι ι ℝ :=
    matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x
  have hEY : expectedMatrix P Y = Xn := rfl
  have hfactor : HasCorollary34ProductFactorization P Z Y :=
    hasCorollary34ProductFactorization_of_step_indep P graininess A n x hA hindep
      hZInt hYInt
  have hcor := corollary_3_4 P Z Y hfactor
    (fun k l ↦ by simpa [Y, Matrix.of_apply] using hYInt k l)
    (fun i j k l ↦ by dsimp only [Z, Y, Matrix.of_apply]; rw [hEY]; exact hTripleInt i j k l)
    (fun i j k ↦ by dsimp only [Z, Y, Matrix.of_apply]; rw [hEY]; exact hOuterInt i j k)
    (fun i j ↦ by simpa [Z, Y, Matrix.transpose_transpose] using hMatrixIntLeft i j)
    (fun i j ↦ by simpa [Z, hEY, Matrix.transpose_transpose] using hMatrixIntRight i j)
  have hsucc_eq :
      matrixEvolutionSecondMoment P (matrixEvolution graininess A) (n + 1) x =
        expectedMatrix P (fun ω ↦ (Z ω).transpose * Y ω * Z ω) := by
    ext i j
    simp only [matrixEvolutionSecondMoment, expectedMatrix, Matrix.of_apply,
      matrixEvolution_succ, Z, Y, Matrix.transpose_transpose]
    apply integral_congr_ae
    refine Eventually.of_forall fun ω ↦ ?_
    exact congrArg (fun M : Matrix ι ι ℝ ↦ M i j)
      (outerProduct_mulVec (1 + (graininess ω n) • A (graininess ω n))
        (matrixEvolution graininess A n x ω))
  ext i j
  have h1 := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hsucc_eq
  have h2 := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hcor
  simp only [Matrix.sub_apply, stochasticAdjointLyapunovOperator, Matrix.of_apply]
  rw [h1, h2, hEY]
  have hlhs_eq :
      expectedMatrix P (fun ω ↦ (Z ω).transpose * Xn * Z ω) i j =
        ∫ ω, ((1 + (graininess ω n) • A (graininess ω n)) * Xn *
          (1 + (graininess ω n) • A (graininess ω n)).transpose) i j ∂P := by
    simp [expectedMatrix, Matrix.of_apply, Z, Matrix.transpose_transpose]
  rw [hlhs_eq]
  change (∫ ω, ((1 + (graininess ω n) • A (graininess ω n)) * Xn *
        (1 + (graininess ω n) • A (graininess ω n)).transpose) i j ∂P) - Xn i j =
      ∫ ω, oneStepAdjointLyapunovIncrement
        ((graininess ω 0) • A (graininess ω 0)) Xn i j ∂P
  have hsub_int :
      (∫ ω, ((1 + (graininess ω n) • A (graininess ω n)) * Xn *
          (1 + (graininess ω n) • A (graininess ω n)).transpose) i j ∂P) - Xn i j =
        ∫ ω, oneStepAdjointLyapunovIncrement
          ((graininess ω n) • A (graininess ω n)) Xn i j ∂P := by
    have hconst : (∫ _ω : Ω, Xn i j ∂P) = Xn i j := by
      simp [integral_const]
    rw [← hconst, ← integral_sub (hMatrixIntRight i j) (integrable_const _)]
    apply integral_congr_ae
    refine Eventually.of_forall fun ω ↦ ?_
    exact congrArg (fun M : Matrix ι ι ℝ ↦ M i j)
      (oneStepAdjointLyapunovIncrement_eq_update
        ((graininess ω n) • A (graininess ω n)) Xn)
  rw [hsub_int]
  have hmeas_φ : StronglyMeasurable fun r : ℝ ↦
      oneStepAdjointLyapunovIncrement (r • A r) Xn i j :=
    (measurable_oneStepAdjointLyapunovIncrement_entry A hA Xn i j).stronglyMeasurable
  exact integral_comp_eq_of_isIIDGraininess P hiid n hmeas_φ

end IIDAndSecondMoment

section LyapunovSufficiency

variable {ι : Type*} [Fintype ι]

/-- On `ι → ℝ` with the inherited sup norm, `‖v‖² ≤ ∑ i, v i ^ 2`. -/
lemma pi_norm_sq_le_sum_sq (v : ι → ℝ) :
    ‖v‖ ^ 2 ≤ ∑ i : ι, v i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : ι, v i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)
  have hnorm : ‖v‖ ≤ Real.sqrt (∑ i : ι, v i ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i))
  calc
    ‖v‖ ^ 2 ≤ (Real.sqrt (∑ i : ι, v i ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg v) hnorm 2
    _ = ∑ i : ι, v i ^ 2 := Real.sq_sqrt hnonneg

/-- On `ι → ℝ` with the inherited sup norm, `∑ i, v i ^ 2 ≤ card(ι) * ‖v‖²`. -/
lemma sum_sq_le_card_mul_pi_norm_sq (v : ι → ℝ) :
    (∑ i : ι, v i ^ 2) ≤ (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι), v i ^ 2 ≤ ‖v‖ ^ 2 := by
    intro i _
    have hi : |v i| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
    calc
      v i ^ 2 = |v i| ^ 2 := (sq_abs (v i)).symm
      _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
  calc
    (∑ i : ι, v i ^ 2) ≤ ∑ _i ∈ (Finset.univ : Finset ι), ‖v‖ ^ 2 :=
      Finset.sum_le_sum hterm
    _ = (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
      simp

/-- **Theorem 3.2 `(iv) → (ii)` Bridge** (Poulsen 2015, p. 48):
If `Q` is a symmetric positive-definite matrix (`c₁ I ≤_L Q ≤_L c₂ I`, `0 < c₁`,
`0 < c₂`) solving the strict stochastic Lyapunov inequality `S_{A(μ)}(Q) ≤_L -c₃ I`
(`0 < c₃`), then under i.i.d. graininess and step independence, the matrix
evolution `x^Δ = A(μ) x` is globally mean-square exponentially stable. -/
theorem meanSquareExponentiallyStable_of_lyapunovEquation
    [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℕ → ℝ) (A : ℝ → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ)
    {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hindep : ∀ n x, IndepFun (fun ω ↦ graininess ω n)
      (matrixEvolution graininess A n x) P)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A)
    (hLyapInt : ∀ i j, Integrable
      (fun ω ↦ oneStepLyapunovIncrement
        ((graininess ω 0) • A (graininess ω 0)) Q i j) P)
    (hStepIncInt : ∀ n i j, Integrable
      (fun ω ↦ oneStepLyapunovIncrement
        ((graininess ω n) • A (graininess ω n)) Q i j) P)
    (hMoments : HasIntegrableLyapunovMoments P
      (matrixEvolution graininess A) Q)
    (hStatePairInt : ∀ n x i j, Integrable
      (fun ω ↦ matrixEvolution graininess A n x ω i *
        matrixEvolution graininess A n x ω j) P)
    (hQ_lower : ∀ v : ι → ℝ, c₁ * (∑ i : ι, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    (hQ_upper : ∀ v : ι → ℝ, dotProduct v (Q *ᵥ v) ≤ c₂ * (∑ i : ι, v i ^ 2))
    (hQ_drift : ∀ v : ι → ℝ,
      dotProduct v
        ((stochasticLyapunovOperator P (fun ω ↦ graininess ω 0) A Q hL2 hLyapInt) *ᵥ v) ≤
        -c₃ * (∑ i : ι, v i ^ 2)) :
    IsMeanSquareExponentiallyStable P (matrixEvolution graininess A) := by
  let cardR : ℝ := (Fintype.card ι : ℝ)
  have hcard_nonneg : 0 ≤ cardR := Nat.cast_nonneg _
  let c₂' : ℝ := c₂ * cardR
  have hc₂' : 0 ≤ c₂' := mul_nonneg hc₂.le hcard_nonneg
  let α : ℝ := min (c₃ / c₂) (1 / 2 : ℝ)
  have hα₀ : 0 < α := lt_min (div_pos hc₃ hc₂) (by norm_num)
  have hα₁ : α < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hα_le : α ≤ c₃ / c₂ := min_le_left _ _
  let S : Matrix ι ι ℝ :=
    stochasticLyapunovOperator P (fun ω ↦ graininess ω 0) A Q hL2 hLyapInt
  have hquad_eq : ∀ (v : ι → ℝ),
      (∑ i, ∑ j, v i * Q i j * v j) = dotProduct v (Q *ᵥ v) := by
    intro v
    simp only [dotProduct, Matrix.mulVec]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine matrixEvolution_meanSquareExponentiallyStable P graininess A Q
    hc₁ hc₂' hα₀ hα₁ ?_ ?_ hMoments ?_
  · intro n x
    have hpt : ∀ ω,
        c₁ * ‖matrixEvolution graininess A n x ω‖ ^ 2 ≤
          quadraticEnergyIntegrand (matrixEvolution graininess A) Q n x ω := by
      intro ω
      have h1 := mul_le_mul_of_nonneg_left
        (pi_norm_sq_le_sum_sq (matrixEvolution graininess A n x ω)) hc₁.le
      have h2 := hQ_lower (matrixEvolution graininess A n x ω)
      have hquad := hquad_eq (matrixEvolution graininess A n x ω)
      change c₁ * ‖matrixEvolution graininess A n x ω‖ ^ 2 ≤
        ∑ i, ∑ j, matrixEvolution graininess A n x ω i * Q i j *
          matrixEvolution graininess A n x ω j
      rw [hquad]
      linarith
    have hint_lhs :
        Integrable (fun ω ↦ c₁ * ‖matrixEvolution graininess A n x ω‖ ^ 2) P :=
      (hMoments.1 n x).const_mul c₁
    rw [meanSquareSize, ← integral_const_mul]
    exact integral_mono hint_lhs (hMoments.2 n x) hpt
  · intro x
    have hpt : ∀ ω,
        quadraticEnergyIntegrand (matrixEvolution graininess A) Q 0 x ω ≤
          c₂' * ‖matrixEvolution graininess A 0 x ω‖ ^ 2 := by
      intro ω
      have hquad := hquad_eq (matrixEvolution graininess A 0 x ω)
      have h1 := hQ_upper (matrixEvolution graininess A 0 x ω)
      have h2 := mul_le_mul_of_nonneg_left
        (sum_sq_le_card_mul_pi_norm_sq (matrixEvolution graininess A 0 x ω)) hc₂.le
      change (∑ i, ∑ j, matrixEvolution graininess A 0 x ω i * Q i j *
          matrixEvolution graininess A 0 x ω j) ≤
        c₂' * ‖matrixEvolution graininess A 0 x ω‖ ^ 2
      rw [hquad]
      dsimp [c₂', cardR]
      linarith
    have hint_rhs :
        Integrable (fun ω ↦ c₂' * ‖matrixEvolution graininess A 0 x ω‖ ^ 2) P :=
      (hMoments.1 0 x).const_mul c₂'
    rw [meanSquareSize, ← integral_const_mul]
    exact integral_mono (hMoments.2 0 x) hint_rhs hpt
  · intro n x
    let xn : Ω → ι → ℝ := matrixEvolution graininess A n x
    let Bn : Ω → Matrix ι ι ℝ := fun ω ↦
      (graininess ω n) • A (graininess ω n)
    have hdiff_pt : ∀ ω,
        quadraticEnergyIntegrand (matrixEvolution graininess A) Q (n + 1) x ω -
            quadraticEnergyIntegrand (matrixEvolution graininess A) Q n x ω =
          ∑ i : ι, ∑ j : ι,
            oneStepLyapunovIncrement (Bn ω) Q i j * (xn ω i * xn ω j) := by
      intro ω
      have hquad_next :
          quadraticEnergyIntegrand (matrixEvolution graininess A) Q (n + 1) x ω =
            dotProduct (xn ω) (((1 + Bn ω).transpose * Q * (1 + Bn ω)) *ᵥ xn ω) := by
        unfold quadraticEnergyIntegrand
        rw [hquad_eq]
        change dotProduct ((1 + Bn ω) *ᵥ xn ω) (Q *ᵥ ((1 + Bn ω) *ᵥ xn ω)) = _
        symm
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have hquad_curr :
          quadraticEnergyIntegrand (matrixEvolution graininess A) Q n x ω =
            dotProduct (xn ω) (Q *ᵥ xn ω) :=
        hquad_eq (xn ω)
      rw [hquad_next, hquad_curr]
      have hsub_quad :
          dotProduct (xn ω) (((1 + Bn ω).transpose * Q * (1 + Bn ω)) *ᵥ xn ω) -
              dotProduct (xn ω) (Q *ᵥ xn ω) =
            dotProduct (xn ω) (oneStepLyapunovIncrement (Bn ω) Q *ᵥ xn ω) := by
        have hupd := oneStepLyapunovIncrement_eq_update (Bn ω) Q
        simp only [dotProduct, Matrix.mulVec]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        have hij := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hupd
        simp only [Matrix.sub_apply] at hij
        rw [← sub_mul, hij]
      rw [hsub_quad]
      simp only [dotProduct, Matrix.mulVec]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hprod_int : ∀ i j, Integrable
        (fun ω ↦ oneStepLyapunovIncrement (Bn ω) Q i j * (xn ω i * xn ω j)) P := by
      intro i j
      have hind : IndepFun
          (fun ω ↦ oneStepLyapunovIncrement (Bn ω) Q i j)
          (fun ω ↦ xn ω i * xn ω j) P :=
        (hindep n x).comp
          (measurable_oneStepLyapunovIncrement_entry A hA Q i j)
          ((measurable_pi_apply i).mul (measurable_pi_apply j))
      exact (hind.integrable_mul (hStepIncInt n i j) (hStatePairInt n x i j)).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hfactor_int : ∀ i j,
        (∫ ω, oneStepLyapunovIncrement (Bn ω) Q i j * (xn ω i * xn ω j) ∂P) =
          S i j * (∫ ω, xn ω i * xn ω j ∂P) := by
      intro i j
      have hind : IndepFun
          (fun ω ↦ oneStepLyapunovIncrement (Bn ω) Q i j)
          (fun ω ↦ xn ω i * xn ω j) P :=
        (hindep n x).comp
          (measurable_oneStepLyapunovIncrement_entry A hA Q i j)
          ((measurable_pi_apply i).mul (measurable_pi_apply j))
      have hmul := hind.integral_mul_eq_mul_integral
        (hStepIncInt n i j).aestronglyMeasurable
        (hStatePairInt n x i j).aestronglyMeasurable
      have hmeas_φ : StronglyMeasurable fun r : ℝ ↦
          oneStepLyapunovIncrement (r • A r) Q i j :=
        (measurable_oneStepLyapunovIncrement_entry A hA Q i j).stronglyMeasurable
      have hiid_eq :
          (∫ ω, oneStepLyapunovIncrement (Bn ω) Q i j ∂P) = S i j := by
        simpa [Bn, S, stochasticLyapunovOperator, Matrix.of_apply] using
          integral_comp_eq_of_isIIDGraininess P hiid n hmeas_φ
      simpa [Pi.mul_apply, hiid_eq] using hmul
    have hE_diff :
        expectedQuadraticEnergy P (matrixEvolution graininess A) Q (n + 1) x -
            expectedQuadraticEnergy P (matrixEvolution graininess A) Q n x =
          ∫ ω, dotProduct (xn ω) (S *ᵥ xn ω) ∂P := by
      unfold expectedQuadraticEnergy
      rw [← integral_sub (hMoments.2 (n + 1) x) (hMoments.2 n x),
        integral_congr_ae (Eventually.of_forall hdiff_pt)]
      rw [integral_finsetSum Finset.univ (fun i _ ↦
        integrable_finsetSum_thm32 P Finset.univ
          (fun j ω ↦ oneStepLyapunovIncrement (Bn ω) Q i j * (xn ω i * xn ω j))
          (fun j _ ↦ hprod_int i j))]
      have hlhs_sum :
          (∑ i : ι, ∫ ω, ∑ j : ι,
              oneStepLyapunovIncrement (Bn ω) Q i j * (xn ω i * xn ω j) ∂P) =
            ∑ i : ι, ∑ j : ι, S i j * (∫ ω, xn ω i * xn ω j ∂P) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum Finset.univ (fun j _ ↦ hprod_int i j)]
        apply Finset.sum_congr rfl
        intro j _
        exact hfactor_int i j
      have hrhs_sum :
          (∫ ω, dotProduct (xn ω) (S *ᵥ xn ω) ∂P) =
            ∑ i : ι, ∑ j : ι, S i j * (∫ ω, xn ω i * xn ω j ∂P) := by
        have hpt_S : ∀ ω,
            dotProduct (xn ω) (S *ᵥ xn ω) =
              ∑ i : ι, ∑ j : ι, S i j * (xn ω i * xn ω j) := by
          intro ω
          simp only [dotProduct, Matrix.mulVec]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [integral_congr_ae (Eventually.of_forall hpt_S)]
        rw [integral_finsetSum Finset.univ (fun i _ ↦
          integrable_finsetSum_thm32 P Finset.univ
            (fun j ω ↦ S i j * (xn ω i * xn ω j))
            (fun j _ ↦ (hStatePairInt n x i j).const_mul (S i j)))]
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum Finset.univ (fun j _ ↦
          (hStatePairInt n x i j).const_mul (S i j))]
        apply Finset.sum_congr rfl
        intro j _
        exact integral_const_mul (S i j) (fun ω ↦ xn ω i * xn ω j)
      rw [hlhs_sum, hrhs_sum]
    have hpt_drift : ∀ ω,
        dotProduct (xn ω) (S *ᵥ xn ω) ≤
          -α * quadraticEnergyIntegrand (matrixEvolution graininess A) Q n x ω := by
      intro ω
      have hquad_xn :
          quadraticEnergyIntegrand (matrixEvolution graininess A) Q n x ω =
            dotProduct (xn ω) (Q *ᵥ xn ω) :=
        hquad_eq (xn ω)
      have hQ_nonneg : 0 ≤ dotProduct (xn ω) (Q *ᵥ xn ω) :=
        le_trans
          (mul_nonneg hc₁.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg (xn ω i)))
          (hQ_lower (xn ω))
      have hd1 : dotProduct (xn ω) (S *ᵥ xn ω) ≤ -c₃ * (∑ i : ι, xn ω i ^ 2) :=
        hQ_drift (xn ω)
      have hd2 : -c₃ * (∑ i : ι, xn ω i ^ 2) ≤ -(c₃ / c₂) * dotProduct (xn ω) (Q *ᵥ xn ω) := by
        have hmul := mul_le_mul_of_nonneg_left (hQ_upper (xn ω)) (div_nonneg hc₃.le hc₂.le)
        have hcancel : (c₃ / c₂) * (c₂ * ∑ i : ι, xn ω i ^ 2) = c₃ * ∑ i : ι, xn ω i ^ 2 := by
          field_simp [hc₂.ne']
        linarith
      have hd3 : -(c₃ / c₂) * dotProduct (xn ω) (Q *ᵥ xn ω) ≤
          -α * dotProduct (xn ω) (Q *ᵥ xn ω) := by
        nlinarith [hα_le, hQ_nonneg]
      rw [hquad_xn]
      linarith
    have hint_S : Integrable (fun ω ↦ dotProduct (xn ω) (S *ᵥ xn ω)) P := by
      have hpt_S : ∀ ω,
          dotProduct (xn ω) (S *ᵥ xn ω) =
            ∑ i : ι, ∑ j : ι, S i j * (xn ω i * xn ω j) := by
        intro ω
        simp only [dotProduct, Matrix.mulVec]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hInt :
          Integrable (fun ω ↦ ∑ i : ι, ∑ j : ι, S i j * (xn ω i * xn ω j)) P :=
        integrable_finsetSum_thm32 P Finset.univ
          (fun i ω ↦ ∑ j : ι, S i j * (xn ω i * xn ω j))
          (fun i _ ↦ integrable_finsetSum_thm32 P Finset.univ
            (fun j ω ↦ S i j * (xn ω i * xn ω j))
            (fun j _ ↦ (hStatePairInt n x i j).const_mul (S i j)))
      exact hInt.congr (Eventually.of_forall fun ω ↦ (hpt_S ω).symm)
    rw [hE_diff]
    calc
      (∫ ω, dotProduct (xn ω) (S *ᵥ xn ω) ∂P) ≤
          ∫ ω, (-α * quadraticEnergyIntegrand (matrixEvolution graininess A) Q n x ω) ∂P :=
        integral_mono hint_S ((hMoments.2 n x).const_mul (-α)) hpt_drift
      _ = -α * expectedQuadraticEnergy P (matrixEvolution graininess A) Q n x :=
        integral_const_mul (-α) _

/-- Asymptotic mean-square stability corollary of `meanSquareExponentiallyStable_of_lyapunovEquation`. -/
theorem meanSquareAsymptoticallyStable_of_lyapunovEquation
    [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℕ → ℝ) (A : ℝ → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ)
    {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hindep : ∀ n x, IndepFun (fun ω ↦ graininess ω n)
      (matrixEvolution graininess A n x) P)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A)
    (hLyapInt : ∀ i j, Integrable
      (fun ω ↦ oneStepLyapunovIncrement
        ((graininess ω 0) • A (graininess ω 0)) Q i j) P)
    (hStepIncInt : ∀ n i j, Integrable
      (fun ω ↦ oneStepLyapunovIncrement
        ((graininess ω n) • A (graininess ω n)) Q i j) P)
    (hMoments : HasIntegrableLyapunovMoments P
      (matrixEvolution graininess A) Q)
    (hStatePairInt : ∀ n x i j, Integrable
      (fun ω ↦ matrixEvolution graininess A n x ω i *
        matrixEvolution graininess A n x ω j) P)
    (hQ_lower : ∀ v : ι → ℝ, c₁ * (∑ i : ι, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    (hQ_upper : ∀ v : ι → ℝ, dotProduct v (Q *ᵥ v) ≤ c₂ * (∑ i : ι, v i ^ 2))
    (hQ_drift : ∀ v : ι → ℝ,
      dotProduct v
        ((stochasticLyapunovOperator P (fun ω ↦ graininess ω 0) A Q hL2 hLyapInt) *ᵥ v) ≤
        -c₃ * (∑ i : ι, v i ^ 2)) :
    IsMeanSquareAsymptoticallyStable P (matrixEvolution graininess A) :=
  meanSquareExponentiallyStable_implies_asymptotically_stable
    P (matrixEvolution graininess A)
    (meanSquareExponentiallyStable_of_lyapunovEquation P graininess A Q
      hc₁ hc₂ hc₃ hiid hA hindep hL2 hLyapInt hStepIncInt hMoments hStatePairInt
      hQ_lower hQ_upper hQ_drift)

end LyapunovSufficiency

section Corollary35LTI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- In the LTI case `A(μ) ≡ A`, the stochastic Lyapunov operator expands into
first- and second-moment terms: `S_A(Q) = 𝔼[μ](Aᵀ Q + Q A) + 𝔼[μ²](Aᵀ Q A)`. -/
theorem stochasticLyapunovOperator_const_eq
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Ω → ℝ) (A Q : Matrix ι ι ℝ)
    (hμ1 : Integrable μ P)
    (hμ2 : Integrable (fun ω ↦ μ ω ^ 2) P)
    (hL2 : HasSquareIntegrableGraininessCoefficient P μ (fun _ ↦ A))
    (hLyapInt : ∀ i j, Integrable
      (fun ω ↦ oneStepLyapunovIncrement ((μ ω) • A) Q i j) P) :
    stochasticLyapunovOperator P μ (fun _ ↦ A) Q hL2 hLyapInt =
      (∫ ω, μ ω ∂P) • (A.transpose * Q + Q * A) +
        (∫ ω, μ ω ^ 2 ∂P) • (A.transpose * Q * A) := by
  ext i j
  have hpt : ∀ ω,
      oneStepLyapunovIncrement ((μ ω) • A) Q i j =
        (A.transpose * Q + Q * A) i j * μ ω +
          (A.transpose * Q * A) i j * (μ ω ^ 2) := by
    intro ω
    have hmat :
        oneStepLyapunovIncrement ((μ ω) • A) Q =
          (μ ω) • (A.transpose * Q + Q * A) +
            (μ ω ^ 2) • (A.transpose * Q * A) := by
      unfold oneStepLyapunovIncrement
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_add, smul_smul, pow_two]
    have hij := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hmat
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linarith
  simp only [stochasticLyapunovOperator, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_add (hμ1.const_mul _) (hμ2.const_mul _),
    integral_const_mul, integral_const_mul]
  simp only [Matrix.add_apply]
  ring

/-- **Corollary 3.5 (Stein Factorization, Poulsen 2015, p. 50):**
Multiplying the LTI stochastic Lyapunov operator `S_A(Q)` by `𝔼[μ²] / (𝔼[μ])²`
recovers the deterministic discrete-time Stein increment for the osculating
Hilger transition matrix `1 + (𝔼[μ²] / 𝔼[μ]) • A`. -/
theorem stochasticLyapunovOperator_const_rescaled_eq_stein
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Ω → ℝ) (A Q : Matrix ι ι ℝ)
    (hμ1_ne : (∫ ω, μ ω ∂P) ≠ 0)
    (hμ1 : Integrable μ P)
    (hμ2 : Integrable (fun ω ↦ μ ω ^ 2) P)
    (hL2 : HasSquareIntegrableGraininessCoefficient P μ (fun _ ↦ A))
    (hLyapInt : ∀ i j, Integrable
      (fun ω ↦ oneStepLyapunovIncrement ((μ ω) • A) Q i j) P) :
    let γ : ℝ := (∫ ω, μ ω ^ 2 ∂P) / (∫ ω, μ ω ∂P)
    ((∫ ω, μ ω ^ 2 ∂P) / (∫ ω, μ ω ∂P) ^ 2) •
        stochasticLyapunovOperator P μ (fun _ ↦ A) Q hL2 hLyapInt =
      ((1 : Matrix ι ι ℝ) + γ • A).transpose * Q * ((1 : Matrix ι ι ℝ) + γ • A) - Q := by
  intro γ
  rw [stochasticLyapunovOperator_const_eq P μ A Q hμ1 hμ2 hL2 hLyapInt,
    oneStepLyapunovIncrement_eq_update (γ • A) Q]
  unfold oneStepLyapunovIncrement
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, smul_smul]
  set m1 : ℝ := ∫ ω, μ ω ∂P
  set m2 : ℝ := ∫ ω, μ ω ^ 2 ∂P
  have hc1 : (m2 / m1 ^ 2) * m1 = γ := by
    change (m2 / m1 ^ 2) * m1 = m2 / m1
    rw [sq, div_mul_eq_mul_div, mul_div_mul_right _ _ hμ1_ne]
  have hc2 : (m2 / m1 ^ 2) * m2 = γ * γ := by
    change (m2 / m1 ^ 2) * m2 = (m2 / m1) * (m2 / m1)
    rw [div_mul_div_comm, div_mul_eq_mul_div, sq]
  rw [hc1, hc2]

omit [DecidableEq ι] in
private lemma continuous_matrix_conj (A B : Matrix ι ι ℝ) :
    Continuous fun M : Matrix ι ι ℝ ↦ A * M * B := by
  have hEntry : ∀ r s : ι, Continuous fun M : Matrix ι ι ℝ ↦ M r s := fun r s ↦
    (continuous_apply s).comp (continuous_apply r)
  change Continuous fun M : Matrix ι ι ℝ ↦ fun i j ↦ (A * M * B) i j
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hpt : (fun M : Matrix ι ι ℝ ↦ (A * M * B) i j) =
      fun M : Matrix ι ι ℝ ↦ ∑ k : ι, ∑ l : ι, A i l * (M l k * B k j) := by
    ext M
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hpt]
  exact continuous_finsetSum_thm32 Finset.univ fun k _ ↦
    continuous_finsetSum_thm32 Finset.univ fun l _ ↦
      continuous_const.mul ((hEntry l k).mul continuous_const)

/-- Discrete Stein series fixed-point equation: when `S(L) = ∑' j, (Fᵀ)^j L F^j`
converges, `Fᵀ S(L) F - S(L) = -L`. -/
theorem steinSeries_equation (F L : Matrix ι ι ℝ)
    (hsum : Summable fun j : ℕ ↦ F.transpose ^ j * L * F ^ j) :
    F.transpose * steinSeries F L * F - steinSeries F L = -L := by
  have hshift :
      HasSum (fun j : ℕ ↦ F.transpose ^ (j + 1) * L * F ^ (j + 1))
        (steinSeries F L - L) := by
    have h := (hasSum_nat_add_iff' 1).mpr hsum.hasSum
    simpa [steinSeries, Finset.sum_range_one] using h
  have hconj :
      HasSum (fun j : ℕ ↦ F.transpose * (F.transpose ^ j * L * F ^ j) * F)
        (F.transpose * steinSeries F L * F) := by
    rw [HasSum, SummationFilter.unconditional_filter]
    have hhas : HasSum (fun j : ℕ ↦ F.transpose ^ j * L * F ^ j) (steinSeries F L) :=
      hsum.hasSum
    have htend :
        Tendsto (fun s : Finset ℕ ↦
            F.transpose * (∑ j ∈ s, F.transpose ^ j * L * F ^ j) * F)
          atTop (𝓝 (F.transpose * steinSeries F L * F)) :=
      ((continuous_matrix_conj F.transpose F).tendsto (steinSeries F L)).comp
        (by simpa only [HasSum, SummationFilter.unconditional_filter] using hhas)
    have hlin : ∀ s : Finset ℕ,
        F.transpose * (∑ j ∈ s, F.transpose ^ j * L * F ^ j) * F =
          ∑ j ∈ s, F.transpose * (F.transpose ^ j * L * F ^ j) * F := by
      intro s
      rw [Matrix.mul_sum, Matrix.sum_mul]
    simpa only [hlin] using htend
  have heq :
      (fun j : ℕ ↦ F.transpose * (F.transpose ^ j * L * F ^ j) * F) =
        fun j : ℕ ↦ F.transpose ^ (j + 1) * L * F ^ (j + 1) := by
    ext j
    rw [pow_succ', pow_succ]
    simp only [Matrix.mul_assoc]
  rw [heq] at hconj
  have huniq := tendsto_nhds_unique
    (by simpa only [HasSum, SummationFilter.unconditional_filter] using hconj)
    (by simpa only [HasSum, SummationFilter.unconditional_filter] using hshift)
  calc
    F.transpose * steinSeries F L * F - steinSeries F L =
        (steinSeries F L - L) - steinSeries F L := by rw [huniq]
    _ = -L := by abel

/-- **Corollary 3.5 (LTI Mean-Square Exponential Stability, Poulsen 2015, p. 49):**
For an LTI system `x^Δ = A x` on a stochastic time scale with `𝔼[μ] > 0`,
`𝔼[μ²] > 0`, and convergent Stein series `Q := steinSeries (1 + (𝔼[μ²]/𝔼[μ]) • A) 1`
(corresponding to `spec(A) ⊂ ℋ_{𝔼[μ²]/𝔼[μ]}`), the zero solution is globally
mean-square exponentially stable. -/
theorem corollary_3_5_lti_sufficiency
    (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℕ → ℝ) (A : Matrix ι ι ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hiid : IsIIDGraininess P graininess)
    (hindep : ∀ n x, IndepFun (fun ω ↦ graininess ω n)
      (matrixEvolution graininess (fun _ ↦ A) n x) P)
    (hμ1_pos : 0 < ∫ ω, graininess ω 0 ∂P)
    (hμ2_pos : 0 < ∫ ω, graininess ω 0 ^ 2 ∂P)
    (hμ1 : Integrable (fun ω ↦ graininess ω 0) P)
    (hμ2 : Integrable (fun ω ↦ graininess ω 0 ^ 2) P)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) (fun _ ↦ A))
    (hLyapInt : ∀ i j, Integrable
      (fun ω ↦ oneStepLyapunovIncrement
        ((graininess ω 0) • A)
        (steinSeries ((1 : Matrix ι ι ℝ) +
          ((∫ ω', graininess ω' 0 ^ 2 ∂P) / (∫ ω', graininess ω' 0 ∂P)) • A) 1) i j) P)
    (hStepIncInt : ∀ n i j, Integrable
      (fun ω ↦ oneStepLyapunovIncrement
        ((graininess ω n) • A)
        (steinSeries ((1 : Matrix ι ι ℝ) +
          ((∫ ω', graininess ω' 0 ^ 2 ∂P) / (∫ ω', graininess ω' 0 ∂P)) • A) 1) i j) P)
    (hMoments : HasIntegrableLyapunovMoments P
      (matrixEvolution graininess (fun _ ↦ A))
      (steinSeries ((1 : Matrix ι ι ℝ) +
        ((∫ ω', graininess ω' 0 ^ 2 ∂P) / (∫ ω', graininess ω' 0 ∂P)) • A) 1))
    (hStatePairInt : ∀ n x i j, Integrable
      (fun ω ↦ matrixEvolution graininess (fun _ ↦ A) n x ω i *
        matrixEvolution graininess (fun _ ↦ A) n x ω j) P)
    (hstein : Summable fun j : ℕ ↦
      ((1 : Matrix ι ι ℝ) +
        ((∫ ω, graininess ω 0 ^ 2 ∂P) / (∫ ω, graininess ω 0 ∂P)) • A).transpose ^ j *
        (1 : Matrix ι ι ℝ) *
        ((1 : Matrix ι ι ℝ) +
          ((∫ ω, graininess ω 0 ^ 2 ∂P) / (∫ ω, graininess ω 0 ∂P)) • A) ^ j)
    (hQ_lower : ∀ v : ι → ℝ, c₁ * (∑ i : ι, v i ^ 2) ≤
      dotProduct v
        ((steinSeries ((1 : Matrix ι ι ℝ) +
          ((∫ ω, graininess ω 0 ^ 2 ∂P) / (∫ ω, graininess ω 0 ∂P)) • A) 1) *ᵥ v))
    (hQ_upper : ∀ v : ι → ℝ,
      dotProduct v
        ((steinSeries ((1 : Matrix ι ι ℝ) +
          ((∫ ω, graininess ω 0 ^ 2 ∂P) / (∫ ω, graininess ω 0 ∂P)) • A) 1) *ᵥ v) ≤
        c₂ * (∑ i : ι, v i ^ 2)) :
    IsMeanSquareExponentiallyStable P (matrixEvolution graininess (fun _ ↦ A)) := by
  let μ0 : Ω → ℝ := fun ω ↦ graininess ω 0
  let m1 : ℝ := ∫ ω, μ0 ω ∂P
  let m2 : ℝ := ∫ ω, μ0 ω ^ 2 ∂P
  let γ : ℝ := m2 / m1
  let F : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ) + γ • A
  let Q : Matrix ι ι ℝ := steinSeries F 1
  have hm1_pos : 0 < m1 := hμ1_pos
  have hm2_pos : 0 < m2 := hμ2_pos
  let c₃ : ℝ := m1 ^ 2 / m2
  have hc₃ : 0 < c₃ := div_pos (sq_pos_of_pos hm1_pos) hm2_pos
  have hstein_eq : F.transpose * Q * F - Q = -(1 : Matrix ι ι ℝ) :=
    steinSeries_equation F 1 hstein
  have hresc := stochasticLyapunovOperator_const_rescaled_eq_stein
    P μ0 A Q hm1_pos.ne' hμ1 hμ2 hL2 hLyapInt
  have hS_eq :
      stochasticLyapunovOperator P μ0 (fun _ ↦ A) Q hL2 hLyapInt =
        -(c₃ • (1 : Matrix ι ι ℝ)) := by
    have hmul : (m2 / m1 ^ 2) •
        stochasticLyapunovOperator P μ0 (fun _ ↦ A) Q hL2 hLyapInt =
        -(1 : Matrix ι ι ℝ) := by
      change (m2 / m1 ^ 2) •
          stochasticLyapunovOperator P μ0 (fun _ ↦ A) Q hL2 hLyapInt =
        F.transpose * Q * F - Q at hresc
      rw [hresc, hstein_eq]
    calc
      stochasticLyapunovOperator P μ0 (fun _ ↦ A) Q hL2 hLyapInt =
          (c₃ * (m2 / m1 ^ 2)) •
            stochasticLyapunovOperator P μ0 (fun _ ↦ A) Q hL2 hLyapInt := by
            have h1 : c₃ * (m2 / m1 ^ 2) = 1 := by
              dsimp [c₃]
              field_simp [hm1_pos.ne', hm2_pos.ne']
            rw [h1, one_smul]
      _ = c₃ • ((m2 / m1 ^ 2) •
            stochasticLyapunovOperator P μ0 (fun _ ↦ A) Q hL2 hLyapInt) := by
            rw [smul_smul]
      _ = -(c₃ • (1 : Matrix ι ι ℝ)) := by
            rw [hmul, smul_neg]
  refine meanSquareExponentiallyStable_of_lyapunovEquation P graininess (fun _ ↦ A) Q
    hc₁ hc₂ hc₃ hiid (fun _ _ ↦ measurable_const) hindep hL2 hLyapInt hStepIncInt
    hMoments hStatePairInt hQ_lower hQ_upper ?_
  intro v
  rw [hS_eq]
  apply le_of_eq
  simp only [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Corollary35LTI

end StochTimeScale
