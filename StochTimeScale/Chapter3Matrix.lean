import StochTimeScale.Chapter2
import StochTimeScale.Chapter3
import Mathlib.Data.Matrix.Basic

/-!
# Matrix Lyapunov identities for Chapter 3

This file formalizes the algebraic expectation identities and the scalar
Lyapunov-recursion step behind the matrix stability criterion in Section 3.3
of Poulsen (2015).  The stochastic-independence and spectral equivalences in
Theorem 3.2 are deliberately isolated from these deterministic reductions.
-/

namespace StochTimeScale

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise expectation of a random finite-dimensional matrix. -/
noncomputable def expectedMatrix (P : Measure Ω)
    (M : Ω → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ ω, M ω i j ∂P

/-- Coordinatewise expectation of a random finite-dimensional vector. -/
noncomputable def expectedVec (P : Measure Ω) (v : Ω → ι → ℝ) : ι → ℝ :=
  fun i ↦ ∫ ω, v ω i ∂P

/-- Cross-covariance matrix, with entry `(i,j)` equal to
`E[(uᵢ-E[uᵢ])(vⱼ-E[vⱼ])]`. -/
noncomputable def crossCovarianceMatrix (P : Measure Ω)
    (u v : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    ∫ ω, (u ω i - expectedVec P u i) * (v ω j - expectedVec P v j) ∂P

/-- The entries of `expectedMatrix` are the corresponding scalar expectations. -/
theorem expectedMatrix_apply (P : Measure Ω) (M : Ω → Matrix ι ι ℝ)
    (i j : ι) :
    expectedMatrix P M i j = ∫ ω, M ω i j ∂P := rfl

/-- Expected vector entries are the coordinate expectations. -/
theorem expectedVec_apply (P : Measure Ω) (v : Ω → ι → ℝ) (i : ι) :
    expectedVec P v i = ∫ ω, v ω i ∂P := rfl

/-- Cross-covariance entries are the corresponding centered product integrals. -/
theorem crossCovarianceMatrix_apply (P : Measure Ω)
    (u v : Ω → ι → ℝ) (i j : ι) :
    crossCovarianceMatrix P u v i j =
      ∫ ω, (u ω i - expectedVec P u i) *
        (v ω j - expectedVec P v j) ∂P := rfl

/-- Random state evolution for `x^Δ = A(μ)x`: the state starts at `x` and each
successor step applies the current stochastic time-scale transition matrix. -/
noncomputable def matrixEvolution (graininess : Ω → ℕ → ℝ)
    (A : ℝ → Matrix ι ι ℝ) :
    ℕ → (ι → ℝ) → Ω → ι → ℝ
  | 0 => fun x _ ↦ x
  | n + 1 => fun x ω ↦
      (1 + (graininess ω n) • A (graininess ω n)) *ᵥ
        matrixEvolution graininess A n x ω

/-- The matrix evolution starts at its prescribed initial state. -/
theorem matrixEvolution_zero (graininess : Ω → ℕ → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (x : ι → ℝ) (ω : Ω) :
    matrixEvolution graininess A 0 x ω = x := rfl

/-- One-step recurrence for the random vector matrix evolution. -/
theorem matrixEvolution_succ (graininess : Ω → ℕ → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (n : ℕ) (x : ι → ℝ) (ω : Ω) :
    matrixEvolution graininess A (n + 1) x ω =
      (1 + (graininess ω n) • A (graininess ω n)) *ᵥ
        matrixEvolution graininess A n x ω := rfl

/-- Second-moment matrix of a supplied random state evolution at step `n`. -/
noncomputable def matrixEvolutionSecondMoment (P : Measure Ω)
    (evolution : ℕ → (ι → ℝ) → Ω → ι → ℝ) (n : ℕ) (x : ι → ℝ) :
    Matrix ι ι ℝ :=
  expectedMatrix P (fun ω ↦ Matrix.of fun i j ↦
    evolution n x ω i * evolution n x ω j)

/-- The entries of `matrixEvolutionSecondMoment` are state cross second
moments. -/
theorem matrixEvolutionSecondMoment_apply (P : Measure Ω)
    (evolution : ℕ → (ι → ℝ) → Ω → ι → ℝ) (n : ℕ) (x : ι → ℝ)
    (i j : ι) :
    matrixEvolutionSecondMoment P evolution n x i j =
      ∫ ω, evolution n x ω i * evolution n x ω j ∂P := rfl

/-- Pointwise quadratic Lyapunov energy integrand. -/
def quadraticEnergyIntegrand
    (evolution : ℕ → (ι → ℝ) → Ω → ι → ℝ) (Q : Matrix ι ι ℝ)
    (n : ℕ) (x : ι → ℝ) (ω : Ω) : ℝ :=
  ∑ i, ∑ j,
    evolution n x ω i * Q i j * evolution n x ω j

/-- Expected quadratic Lyapunov energy of the state at step `n`. -/
noncomputable def expectedQuadraticEnergy (P : Measure Ω)
    (evolution : ℕ → (ι → ℝ) → Ω → ι → ℝ) (Q : Matrix ι ι ℝ)
    (n : ℕ) (x : ι → ℝ) : ℝ :=
  ∫ ω, quadraticEnergyIntegrand evolution Q n x ω ∂P

/-- Integrability conditions excluding the zero-valued Bochner-integral
convention for nonintegrable squared states or Lyapunov-energy integrands. -/
def HasIntegrableLyapunovMoments (P : Measure Ω)
    (evolution : ℕ → (ι → ℝ) → Ω → ι → ℝ) (Q : Matrix ι ι ℝ) : Prop :=
  (∀ n x, Integrable (fun ω ↦ ‖evolution n x ω‖ ^ 2) P) ∧
    (∀ n x, Integrable (quadraticEnergyIntegrand evolution Q n x) P)

/-- Integrating the Lyapunov increment is the same as integrating the actual
one-step change in the quadratic-form matrix.  This identity is valid without
integrability assumptions because both sides use the same pointwise function. -/
theorem integral_oneStepLyapunovIncrement_eq_update
    (P : Measure Ω) (B : Ω → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ)
    (i j : ι) :
    (∫ ω, oneStepLyapunovIncrement (B ω) Q i j ∂P) =
      ∫ ω, (((1 + B ω).transpose * Q * (1 + B ω) - Q) i j) ∂P := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω ↦
    congrArg (fun M : Matrix ι ι ℝ ↦ M i j)
      (oneStepLyapunovIncrement_eq_update (B ω) Q).symm

/-- Integrating the adjoint increment is the same as integrating the
one-step covariance-matrix change. -/
theorem integral_oneStepAdjointLyapunovIncrement_eq_update
    (P : Measure Ω) (B : Ω → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ)
    (i j : ι) :
    (∫ ω, oneStepAdjointLyapunovIncrement (B ω) Q i j ∂P) =
      ∫ ω, (((1 + B ω) * Q * (1 + B ω).transpose - Q) i j) ∂P := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω ↦
    congrArg (fun M : Matrix ι ι ℝ ↦ M i j)
      (oneStepAdjointLyapunovIncrement_eq_update (B ω) Q).symm

/-- Explicit entrywise product-factorization condition for Corollary 3.4.
It factors the centered `Y` term from the pair of `X` entries in every
summand of `Xᵀ (Y - E[Y]) X`.  In particular this is stronger and more
appropriate than merely assuming pairwise independence of entries. -/
def HasCorollary34ProductFactorization (P : Measure Ω)
    (X Y : Ω → Matrix ι ι ℝ) : Prop :=
  ∀ i j k l,
    Integrable (fun ω ↦ X ω k i * X ω l j) P ∧
      (∫ ω, X ω k i * X ω l j *
          (Y ω k l - expectedMatrix P Y k l) ∂P) =
        (∫ ω, X ω k i * X ω l j ∂P) *
          (∫ ω, Y ω k l - expectedMatrix P Y k l ∂P)

/-- Corollary 3.4 (Poulsen 2015, p. 45): under entrywise factorization of
each `Xᵀ (Y-E[Y]) X` triple product and zero centered means, the expected
matrix identity `E[Xᵀ Y X] = E[Xᵀ E[Y] X]` follows.  The factorization
premise is stated explicitly; pairwise independence of entries alone is not
silently treated as sufficient. -/
theorem corollary_3_4
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → Matrix ι ι ℝ)
    (hfactor : HasCorollary34ProductFactorization P X Y)
    (hYInt : ∀ k l, Integrable (fun ω ↦ Y ω k l) P)
    (hTripleInt : ∀ i j k l, Integrable
      (fun ω ↦ X ω k i * X ω l j *
        (Y ω k l - expectedMatrix P Y k l)) P)
    (hOuterInt : ∀ i j k, Integrable
      (fun ω ↦ ∑ l, X ω k i * X ω l j *
        (Y ω k l - expectedMatrix P Y k l)) P)
    (hMatrixIntLeft : ∀ i j, Integrable
      (fun ω ↦ ((X ω).transpose * Y ω * X ω) i j) P)
    (hMatrixIntRight : ∀ i j, Integrable
      (fun ω ↦ ((X ω).transpose * expectedMatrix P Y * X ω) i j) P) :
    expectedMatrix P (fun ω ↦ (X ω).transpose * Y ω * X ω) =
      expectedMatrix P (fun ω ↦
        (X ω).transpose * expectedMatrix P Y * X ω) := by
  have hcenter : ∀ k l,
      (∫ ω, Y ω k l - expectedMatrix P Y k l ∂P) = 0 := by
    intro k l
    rw [integral_sub (hYInt k l) (integrable_const _)]
    simp [expectedMatrix, integral_const]
  ext i j
  change
    (∫ ω, ((X ω).transpose * Y ω * X ω) i j ∂P) =
      ∫ ω, ((X ω).transpose * expectedMatrix P Y * X ω) i j ∂P
  have hsum :
      (∫ ω, ∑ k, ∑ l,
        X ω k i * X ω l j *
          (Y ω k l - expectedMatrix P Y k l) ∂P) =
        ∑ k, ∑ l,
          (∫ ω, X ω k i * X ω l j *
            (Y ω k l - expectedMatrix P Y k l) ∂P) := by
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [integral_finset_sum]
      · rfl
      · intro l hl
        exact hTripleInt i j k l
    · intro k hk
      exact hOuterInt i j k
  have hprod :
      (∫ ω, ∑ k, ∑ l,
        X ω k i * X ω l j *
          (Y ω k l - expectedMatrix P Y k l) ∂P) = 0 := by
    rw [hsum]
    have hterm : ∀ k l,
        (∫ ω, X ω k i * X ω l j *
          (Y ω k l - expectedMatrix P Y k l) ∂P) = 0 := by
      intro k l
      rw [(hfactor i j k l).2, hcenter k l]
      simp
    simp [hterm]
  have hpoint : ∀ ω,
      ((X ω).transpose * Y ω * X ω) i j -
          ((X ω).transpose * expectedMatrix P Y * X ω) i j =
        ∑ k, ∑ l, X ω k i * X ω l j *
          (Y ω k l - expectedMatrix P Y k l) := by
    intro ω
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    rw [← Finset.sum_sub_distrib]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l hl
    ring
  apply sub_eq_zero.mp
  rw [← integral_sub (hMatrixIntLeft i j) (hMatrixIntRight i j)]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  rw [hprod]
  simp

/-- The expected quadratic-form increment along a fixed vector is the
quadratic-form pairing with the integrated Lyapunov operator.  The hypothesis
records the finite-dimensional scalarization of the entrywise integral; it is
the precise reduction needed when applying the matrix equation to a state. -/
theorem expected_quadratic_increment_eq_operator_pairing
    (P : Measure Ω) (B : Ω → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ)
    (x : ι → ℝ)
    (hscalar :
      (∫ ω, ∑ i, ∑ j,
          x i * oneStepLyapunovIncrement (B ω) Q i j * x j ∂P) =
        ∑ i, ∑ j, x i *
          (∫ ω, oneStepLyapunovIncrement (B ω) Q i j ∂P) * x j) :
    (∫ ω, ∑ i, ∑ j,
        x i * oneStepLyapunovIncrement (B ω) Q i j * x j ∂P) =
      ∑ i, ∑ j, x i * (expectedMatrix P
        (fun ω ↦ oneStepLyapunovIncrement (B ω) Q)) i j * x j := by
  rw [hscalar]
  rfl

/-- A strict one-step Lyapunov drift inequality gives a geometric estimate
for the expected Lyapunov values. -/
theorem lyapunov_values_geometric_of_strict_drift
    {V : ℕ → ℝ} {α : ℝ}
    (hα₁ : α < 1)
    (hstep : ∀ n, V (n + 1) - V n ≤ -α * V n) :
    ∀ n, V n ≤ (1 - α) ^ n * V 0 := by
  have hρ : 0 ≤ 1 - α := by linarith
  apply geometric_decay_of_step_bound hρ
  intro n
  linarith [hstep n]

/-- Quantitative sufficiency reduction for the mean-square part of
Theorem 3.2.  Here `moment` is the state second moment and `lyapunov` is its
expected positive-definite quadratic form.  The comparison and drift premises
are exactly the estimates a matrix Lyapunov argument must establish; this
lemma supplies the exponential conclusion with explicit constants. -/
theorem meanSquare_exponential_bound_of_lyapunov_recurrence
    {moment lyapunov : ℕ → ℝ} {c₁ c₂ α : ℝ}
    (hc₁ : 0 < c₁)
    (hα₁ : α < 1)
    (hcompare : ∀ n, c₁ * moment n ≤ lyapunov n)
    (hinitial : lyapunov 0 ≤ c₂ * moment 0)
    (hdrift : ∀ n, lyapunov (n + 1) - lyapunov n ≤ -α * lyapunov n) :
    ∀ n, moment n ≤
      (c₂ * (1 - α) ^ n * moment 0) / c₁ := by
  have hρ : 0 ≤ 1 - α := by linarith
  have hgeo := lyapunov_values_geometric_of_strict_drift hα₁ hdrift
  intro n
  have hmul := mul_le_mul_of_nonneg_left (hinitial) (pow_nonneg hρ n)
  have hbound :
      c₁ * moment n ≤ (1 - α) ^ n * (c₂ * moment 0) := by
    calc
      c₁ * moment n ≤ lyapunov n := hcompare n
      _ ≤ (1 - α) ^ n * lyapunov 0 := hgeo n
      _ ≤ (1 - α) ^ n * (c₂ * moment 0) := hmul
  apply (le_div_iff₀ hc₁).2
  calc
    moment n * c₁ = c₁ * moment n := mul_comm _ _
    _ ≤ (1 - α) ^ n * (c₂ * moment 0) := hbound
    _ = c₂ * (1 - α) ^ n * moment 0 := by ring

/-- Given the usual quadratic-form comparison bounds, the preceding scalar
reduction yields an exponential second-moment estimate.  This theorem keeps
the stochastic evolution estimates explicit rather than assuming any
unproved independence or spectral assertion.  Its hypotheses require
`0 < α < 1`, so the contraction factor `1 - α` is strictly between zero and
one; if an initial Lyapunov comparison only gives the endpoint ratio one, the
comparison constant must first be weakened as in the dissertation.  The
abstract `moment` here is not identified with a norm on `ι → ℝ`: that type has
the sup norm, and a Euclidean/sum-of-squares translation requires its
dimension-dependent comparison constants. -/
theorem meanSquare_stability_reduction
    {moment lyapunov : ℕ → ℝ} {c₁ c₂ α : ℝ}
    (hc₁ : 0 < c₁)
    (hα₁ : α < 1)
    (hcompare : ∀ n, c₁ * moment n ≤ lyapunov n)
    (hinitial : lyapunov 0 ≤ c₂ * moment 0)
    (hdrift : ∀ n, lyapunov (n + 1) - lyapunov n ≤ -α * lyapunov n) :
    ∀ n, moment n ≤ (c₂ / c₁) * (1 - α) ^ n * moment 0 := by
  intro n
  have h := meanSquare_exponential_bound_of_lyapunov_recurrence
    hc₁ hα₁ hcompare hinitial hdrift n
  calc
    moment n ≤ (c₂ * (1 - α) ^ n * moment 0) / c₁ := h
    _ = (c₂ / c₁) * (1 - α) ^ n * moment 0 := by ring

/-- Uniform Lyapunov energy comparison and strict drift imply global
mean-square exponential stability for the vector-valued evolution. The
comparison is stated against the `meanSquareSize` norm used in Chapter 2,
which is the inherited sup norm on `ι → ℝ`; this avoids silently identifying
it with the Euclidean norm. -/
theorem meanSquareExponentiallyStable_of_lyapunov
    (P : Measure Ω) [IsProbabilityMeasure P]
    (evolution : ℕ → (ι → ℝ) → Ω → ι → ℝ) (Q : Matrix ι ι ℝ)
    {c₁ c₂ α : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (hcompare : ∀ n x,
      c₁ * meanSquareSize P (fun ω ↦ evolution n x ω) ≤
        expectedQuadraticEnergy P evolution Q n x)
    (hinitial : ∀ x,
      expectedQuadraticEnergy P evolution Q 0 x ≤
        c₂ * meanSquareSize P (fun ω ↦ evolution 0 x ω))
    (hnorm0 : ∀ x,
      meanSquareSize P (fun ω ↦ evolution 0 x ω) ≤ ‖x‖ ^ 2)
    (hMoments : HasIntegrableLyapunovMoments P evolution Q)
    (hdrift : ∀ n x,
      expectedQuadraticEnergy P evolution Q (n + 1) x -
        expectedQuadraticEnergy P evolution Q n x ≤
          -α * expectedQuadraticEnergy P evolution Q n x) :
    IsMeanSquareExponentiallyStable P evolution := by
  let C : ℝ := c₂ / c₁
  let ρ : ℝ := 1 - α
  have hC : 0 ≤ C := div_nonneg hc₂ hc₁.le
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  refine ⟨C, ρ, hC, hρ, hρ1, ?_⟩
  intro x n
  have _hStateSquareIntegrable := hMoments.1 n x
  have _hEnergyIntegrable := hMoments.2 n x
  have hscalar := meanSquare_stability_reduction
    (moment := fun k ↦ meanSquareSize P (fun ω ↦ evolution k x ω))
    (lyapunov := fun k ↦ expectedQuadraticEnergy P evolution Q k x)
    hc₁ hα₁
    (fun k ↦ hcompare k x)
    (hinitial x)
    (fun k ↦ hdrift k x)
    n
  have hcoeff : 0 ≤ c₂ / c₁ * (1 - α) ^ n :=
    mul_nonneg (div_nonneg hc₂ hc₁.le) (pow_nonneg (by linarith) n)
  calc
    meanSquareSize P (fun ω ↦ evolution n x ω) ≤
        (c₂ / c₁) * (1 - α) ^ n *
          meanSquareSize P (fun ω ↦ evolution 0 x ω) := hscalar
    _ ≤ (c₂ / c₁) * (1 - α) ^ n * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hnorm0 x) hcoeff

/-- Specialization of the Lyapunov sufficiency result to the recursive
stochastic time-scale evolution defined above. -/
theorem matrixEvolution_meanSquareExponentiallyStable
    (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℕ → ℝ) (A : ℝ → Matrix ι ι ℝ)
    (Q : Matrix ι ι ℝ) {c₁ c₂ α : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (hcompare : ∀ n x,
      c₁ * meanSquareSize P
        (fun ω ↦ matrixEvolution graininess A n x ω) ≤
        expectedQuadraticEnergy P (matrixEvolution graininess A) Q n x)
    (hinitial : ∀ x,
      expectedQuadraticEnergy P (matrixEvolution graininess A) Q 0 x ≤
        c₂ * meanSquareSize P
          (fun ω ↦ matrixEvolution graininess A 0 x ω))
    (hMoments : HasIntegrableLyapunovMoments P
      (matrixEvolution graininess A) Q)
    (hdrift : ∀ n x,
      expectedQuadraticEnergy P (matrixEvolution graininess A) Q (n + 1) x -
        expectedQuadraticEnergy P (matrixEvolution graininess A) Q n x ≤
          -α * expectedQuadraticEnergy P
            (matrixEvolution graininess A) Q n x) :
    IsMeanSquareExponentiallyStable P (matrixEvolution graininess A) :=
  meanSquareExponentiallyStable_of_lyapunov P (matrixEvolution graininess A) Q
    hc₁ hc₂ hα₀ hα₁ hcompare hinitial
    (fun x ↦ by
      simp [meanSquareSize, matrixEvolution_zero, integral_const])
    hMoments hdrift

/-- Chapter 2 asymptotic-stability consequence specialized to the recursive
stochastic time-scale evolution, retaining explicit second-moment and
quadratic-energy integrability hypotheses. -/
theorem matrixEvolution_meanSquareAsymptoticallyStable
    (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℕ → ℝ) (A : ℝ → Matrix ι ι ℝ)
    (Q : Matrix ι ι ℝ) {c₁ c₂ α : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (hcompare : ∀ n x,
      c₁ * meanSquareSize P
        (fun ω ↦ matrixEvolution graininess A n x ω) ≤
        expectedQuadraticEnergy P (matrixEvolution graininess A) Q n x)
    (hinitial : ∀ x,
      expectedQuadraticEnergy P (matrixEvolution graininess A) Q 0 x ≤
        c₂ * meanSquareSize P
          (fun ω ↦ matrixEvolution graininess A 0 x ω))
    (hMoments : HasIntegrableLyapunovMoments P
      (matrixEvolution graininess A) Q)
    (hdrift : ∀ n x,
      expectedQuadraticEnergy P (matrixEvolution graininess A) Q (n + 1) x -
        expectedQuadraticEnergy P (matrixEvolution graininess A) Q n x ≤
          -α * expectedQuadraticEnergy P
            (matrixEvolution graininess A) Q n x) :
    IsMeanSquareAsymptoticallyStable P (matrixEvolution graininess A) :=
  meanSquareExponentiallyStable_implies_asymptotically_stable
    P (matrixEvolution graininess A)
    (matrixEvolution_meanSquareExponentiallyStable P graininess A Q
      hc₁ hc₂ hα₀ hα₁ hcompare hinitial hMoments hdrift)

/-- Chapter 2 consequences of the Lyapunov sufficiency theorem: exponential
mean-square stability also gives mean-square asymptotic stability. -/
theorem meanSquareAsymptoticallyStable_of_lyapunov
    (P : Measure Ω) [IsProbabilityMeasure P]
    (evolution : ℕ → (ι → ℝ) → Ω → ι → ℝ) (Q : Matrix ι ι ℝ)
    {c₁ c₂ α : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (hcompare : ∀ n x,
      c₁ * meanSquareSize P (fun ω ↦ evolution n x ω) ≤
        expectedQuadraticEnergy P evolution Q n x)
    (hinitial : ∀ x,
      expectedQuadraticEnergy P evolution Q 0 x ≤
        c₂ * meanSquareSize P (fun ω ↦ evolution 0 x ω))
    (hnorm0 : ∀ x,
      meanSquareSize P (fun ω ↦ evolution 0 x ω) ≤ ‖x‖ ^ 2)
    (hMoments : HasIntegrableLyapunovMoments P evolution Q)
    (hdrift : ∀ n x,
      expectedQuadraticEnergy P evolution Q (n + 1) x -
        expectedQuadraticEnergy P evolution Q n x ≤
          -α * expectedQuadraticEnergy P evolution Q n x) :
    IsMeanSquareAsymptoticallyStable P evolution :=
  meanSquareExponentiallyStable_implies_asymptotically_stable P evolution
    (meanSquareExponentiallyStable_of_lyapunov P evolution Q
      hc₁ hc₂ hα₀ hα₁ hcompare hinitial hnorm0 hMoments hdrift)

end StochTimeScale
