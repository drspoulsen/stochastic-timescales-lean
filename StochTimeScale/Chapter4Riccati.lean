import StochTimeScale.MatrixSpectral
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Chapter 4: Stochastic Time-Scale Riccati Operator and Finite-Horizon Optimal Control

This module formalizes Section 3 and the core Riccati algebra of
Poulsen, Davis & Gravagne (2017), *Optimal Control on Stochastic Time Scales*
(20th IFAC World Congress, Toulouse, pp. 15426–15431) and Chapter 4 of
Poulsen (2015).

## Main Definitions
- `expectedRectMatrix`: entrywise expectation of a random rectangular matrix.
- `riccatiRMat`: the control Hessian `S(V) = 𝔼[μ] R + 𝔼[(μ B(μ))ᵀ V (μ B(μ))]`.
- `riccatiCrossMat`: the cross term `𝔼[(I + μ A(μ))ᵀ V (μ B(μ))]`.
- `riccatiGain`: the optimal state-feedback gain `K(V) = -S(V)⁻¹ C(V)ᵀ`
  (incorporating the minus sign from eq. (5) and Section 5, which was omitted
  in the printed statement of Theorem 3(3)).
- `riccatiOp`: the `μ`-varying stochastic time-scale Riccati operator `ℛ(V)`.
- `stsdreSeq`: backward-in-time `μ`-STSDRE iteration `V₀(N) = ℛ^[N](Qf)`.

## Main Theorems
- `riccatiRMat_posDef`: `S(V) > 0` whenever `𝔼[μ] > 0`, `R > 0`, and `V ≥ 0`.
- `riccati_bellman_completion_of_squares`: exact one-step Bellman identity
  `cost(x, u; V) = xᵀ ℛ(V) x + (u - K(V) x)ᵀ S(V) (u - K(V) x)`.
- `riccatiOp_eq_closedLoop`: closed-loop Lyapunov identity (eq. (6), p. 15430).
- `riccatiOp_mono`: Loewner monotonicity `V₁ ≤ V₂ → ℛ(V₁) ≤ ℛ(V₂)`.
- `stsdreSeq_zero_mono`: monotonicity `V₀(N) ≤ V₀(N + 1)` for `Qf = 0`.
-/

namespace StochTimeScale

open MeasureTheory
open scoped Matrix

section ExpectedRectMatrix

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Entrywise expectation of a random rectangular matrix. -/
noncomputable def expectedRectMatrix (P : Measure Ω)
    (M : Ω → Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ ∫ ω, M ω i j ∂P

@[simp]
lemma expectedRectMatrix_apply (P : Measure Ω) (M : Ω → Matrix ι κ ℝ) (i : ι) (j : κ) :
    expectedRectMatrix P M i j = ∫ ω, M ω i j ∂P := rfl

lemma expectedRectMatrix_transpose (P : Measure Ω) (M : Ω → Matrix ι κ ℝ) :
    (expectedRectMatrix P M)ᵀ = expectedRectMatrix P (fun ω ↦ (M ω)ᵀ) := by
  ext i j
  rfl

lemma expectedRectMatrix_add (P : Measure Ω) (M N : Ω → Matrix ι κ ℝ)
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) P)
    (hN : ∀ i j, Integrable (fun ω ↦ N ω i j) P) :
    expectedRectMatrix P (fun ω ↦ M ω + N ω) =
      expectedRectMatrix P M + expectedRectMatrix P N := by
  ext i j
  simp only [expectedRectMatrix_apply, Matrix.add_apply]
  exact integral_add (hM i j) (hN i j)

lemma expectedRectMatrix_smul (P : Measure Ω) (c : ℝ) (M : Ω → Matrix ι κ ℝ) :
    expectedRectMatrix P (fun ω ↦ c • M ω) = c • expectedRectMatrix P M := by
  ext i j
  simp only [expectedRectMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  exact integral_const_mul c _

lemma expectedRectMatrix_isHermitian (P : Measure Ω) (M : Ω → Matrix ι ι ℝ)
    (hM : ∀ ω, (M ω).IsHermitian) :
    (expectedRectMatrix P M).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, expectedRectMatrix_apply]
  congr 1
  ext ω
  have h := congr_fun (congr_fun (hM ω) i) j
  simpa [Matrix.conjTranspose_apply, star_trivial] using h

private lemma integrable_finsetSum {α : Type*} [DecidableEq α]
    (P : Measure Ω) (s : Finset α) (f : α → Ω → ℝ)
    (hf : ∀ a ∈ s, Integrable (f a) P) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp only [Finset.sum_insert ha]
    exact hfa.add hfs

private lemma integral_finsetSum_eq {α : Type*} [DecidableEq α]
    (P : Measure Ω) (s : Finset α) (f : α → Ω → ℝ)
    (hf : ∀ a ∈ s, Integrable (f a) P) :
    (∫ ω, ∑ a ∈ s, f a ω ∂P) = ∑ a ∈ s, ∫ ω, f a ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := integrable_finsetSum P s f (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    rw [Finset.sum_insert ha]
    simpa [Finset.sum_insert ha] using (integral_add hfa hfs).trans (by rw [ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))])

lemma dotProduct_expectedRectMatrix_mulVec (P : Measure Ω) (M : Ω → Matrix ι κ ℝ)
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) P)
    (x : ι → ℝ) (y : κ → ℝ) :
    dotProduct x (expectedRectMatrix P M *ᵥ y) =
      ∫ ω, dotProduct x (M ω *ᵥ y) ∂P := by
  classical
  simp only [dotProduct, Matrix.mulVec, expectedRectMatrix_apply]
  have hterm : ∀ i : ι,
      x i * ∑ j : κ, (∫ ω, M ω i j ∂P) * y j =
        ∫ ω, x i * ∑ j : κ, M ω i j * y j ∂P := by
    intro i
    rw [integral_const_mul, integral_finsetSum_eq P Finset.univ (fun j ω ↦ M ω i j * y j)
      (fun j _ ↦ (hM i j).mul_const (y j))]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (integral_mul_const (y j) (fun ω ↦ M ω i j)).symm
  calc
    ∑ i : ι, x i * ∑ j : κ, (∫ ω, M ω i j ∂P) * y j
        = ∑ i : ι, ∫ ω, x i * ∑ j : κ, M ω i j * y j ∂P :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ∫ ω, ∑ i : ι, x i * ∑ j : κ, M ω i j * y j ∂P := by
          rw [← integral_finsetSum_eq P Finset.univ]
          intro i _
          exact (integrable_finsetSum P Finset.univ (fun j ω ↦ M ω i j * y j) fun j _ ↦
            (hM i j).mul_const (y j)).const_mul (x i)

lemma expectedRectMatrix_posSemidef (P : Measure Ω) (M : Ω → Matrix ι ι ℝ)
    (hM_int : ∀ i j, Integrable (fun ω ↦ M ω i j) P)
    (hM_psd : ∀ ω, (M ω).PosSemidef) :
    (expectedRectMatrix P M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨expectedRectMatrix_isHermitian P M (fun ω ↦ (hM_psd ω).isHermitian), fun x ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_expectedRectMatrix_mulVec P M hM_int x x]
  refine integral_nonneg fun ω ↦ ?_
  dsimp only [Pi.zero_apply]
  simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hM_psd ω)).2 x

lemma integrable_matrix_mul_right {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] (P : Measure Ω) (M : Ω → Matrix α β ℝ) (N : Matrix β γ ℝ)
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) P) :
    ∀ i j, Integrable (fun ω ↦ (M ω * N) i j) P := by
  intro i j
  simp only [Matrix.mul_apply]
  exact integrable_finsetSum P Finset.univ _ fun k _ ↦ (hM i k).mul_const (N k j)

lemma integrable_matrix_mul_left {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] (P : Measure Ω) (N : Matrix α β ℝ) (M : Ω → Matrix β γ ℝ)
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) P) :
    ∀ i j, Integrable (fun ω ↦ (N * M ω) i j) P := by
  intro i j
  simp only [Matrix.mul_apply]
  exact integrable_finsetSum P Finset.univ _ fun k _ ↦ (hM k j).const_mul (N i k)

lemma expectedRectMatrix_mul_right {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] (P : Measure Ω) (M : Ω → Matrix α β ℝ) (N : Matrix β γ ℝ)
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) P) :
    expectedRectMatrix P (fun ω ↦ M ω * N) = expectedRectMatrix P M * N := by
  ext i j
  simp only [expectedRectMatrix_apply, Matrix.mul_apply]
  rw [integral_finsetSum_eq P Finset.univ _ (fun k _ ↦ (hM i k).mul_const (N k j))]
  refine Finset.sum_congr rfl fun k _ ↦ integral_mul_const _ _

lemma expectedRectMatrix_mul_left {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] (P : Measure Ω) (N : Matrix α β ℝ) (M : Ω → Matrix β γ ℝ)
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) P) :
    expectedRectMatrix P (fun ω ↦ N * M ω) = N * expectedRectMatrix P M := by
  ext i j
  simp only [expectedRectMatrix_apply, Matrix.mul_apply]
  rw [integral_finsetSum_eq P Finset.univ _ (fun k _ ↦ (hM k j).const_mul (N i k))]
  refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

end ExpectedRectMatrix

section RiccatiOperator

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Closed-loop one-step state matrix `I + μ A(μ)`. -/
def stsdreStateMat (μ : Ω → ℝ) (A : ℝ → Matrix ι ι ℝ) (ω : Ω) : Matrix ι ι ℝ :=
  1 + μ ω • A (μ ω)

/-- One-step input matrix `μ B(μ)`. -/
def stsdreInputMat (μ : Ω → ℝ) (B : ℝ → Matrix ι κ ℝ) (ω : Ω) : Matrix ι κ ℝ :=
  μ ω • B (μ ω)

/-- Integrability bundle for the quadratic matrix moments of `(μ, A(μ), B(μ))`
against a symmetric matrix `V`. -/
structure RiccatiIntegrable (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (V : Matrix ι ι ℝ) : Prop where
  state_quad : ∀ i j,
    Integrable (fun ω ↦ ((stsdreStateMat μ A ω)ᵀ * V * stsdreStateMat μ A ω) i j) P
  cross_quad : ∀ i j,
    Integrable (fun ω ↦ ((stsdreStateMat μ A ω)ᵀ * V * stsdreInputMat μ B ω) i j) P
  input_quad : ∀ i j,
    Integrable (fun ω ↦ ((stsdreInputMat μ B ω)ᵀ * V * stsdreInputMat μ B ω) i j) P

/-- Control Hessian matrix `S(V) = 𝔼[μ] R + 𝔼[(μ B(μ))ᵀ V (μ B(μ))]`. -/
noncomputable def riccatiRMat (P : Measure Ω) (μ : Ω → ℝ)
    (B : ℝ → Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (V : Matrix ι ι ℝ) : Matrix κ κ ℝ :=
  (∫ ω, μ ω ∂P) • R +
    expectedRectMatrix P (fun ω ↦ (stsdreInputMat μ B ω)ᵀ * V * stsdreInputMat μ B ω)

/-- Cross matrix `C(V) = 𝔼[(I + μ A(μ))ᵀ V (μ B(μ))]`. -/
noncomputable def riccatiCrossMat (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (V : Matrix ι ι ℝ) : Matrix ι κ ℝ :=
  expectedRectMatrix P (fun ω ↦ (stsdreStateMat μ A ω)ᵀ * V * stsdreInputMat μ B ω)

/-- Optimal state-feedback gain `K(V) = -S(V)⁻¹ C(V)ᵀ` (eq. (5), p. 15428). -/
noncomputable def riccatiGain (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (R : Matrix κ κ ℝ)
    (V : Matrix ι ι ℝ) : Matrix κ ι ℝ :=
  -(riccatiRMat P μ B R V)⁻¹ * (riccatiCrossMat P μ A B V)ᵀ

/-- The `μ`-varying stochastic time-scale Riccati operator `ℛ(V)` (`μ`-STSDRE). -/
noncomputable def riccatiOp (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (V : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (∫ ω, μ ω ∂P) • Q +
    expectedRectMatrix P (fun ω ↦ (stsdreStateMat μ A ω)ᵀ * V * stsdreStateMat μ A ω) -
    riccatiCrossMat P μ A B V * (riccatiRMat P μ B R V)⁻¹ * (riccatiCrossMat P μ A B V)ᵀ

/-- Backward-in-time `μ`-STSDRE iteration: `stsdreSeq ... Qf N = ℛ^[N](Qf)`.
For `Qf = 0`, `stsdreSeq P μ A B Q R 0 N` is `V₀(N)` in Theorem 3. -/
noncomputable def stsdreSeq (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (Qf : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => Qf
  | n + 1 => riccatiOp P μ A B Q R (stsdreSeq P μ A B Q R Qf n)

lemma stsdreSeq_zero (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (Qf : Matrix ι ι ℝ) :
    stsdreSeq P μ A B Q R Qf 0 = Qf := rfl

lemma stsdreSeq_succ (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (Qf : Matrix ι ι ℝ) (n : ℕ) :
    stsdreSeq P μ A B Q R Qf (n + 1) =
      riccatiOp P μ A B Q R (stsdreSeq P μ A B Q R Qf n) := rfl

/-- One-step expected Bellman cost-to-go for state `x`, control `u`, and
next-step quadratic value matrix `V`. -/
noncomputable def oneStepBellmanCost (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (V : Matrix ι ι ℝ)
    (x : ι → ℝ) (u : κ → ℝ) : ℝ :=
  (∫ ω, μ ω ∂P) * dotProduct x (Q *ᵥ x) +
    (∫ ω, μ ω ∂P) * dotProduct u (R *ᵥ u) +
    ∫ ω, dotProduct (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ u)
      (V *ᵥ (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ u)) ∂P

private lemma dotProduct_mulVec_transpose_mul
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (M : Matrix β α ℝ) (V : Matrix β β ℝ) (N : Matrix β γ ℝ)
    (x : α → ℝ) (y : γ → ℝ) :
    dotProduct (M *ᵥ x) (V *ᵥ (N *ᵥ y)) = dotProduct x ((Mᵀ * V * N) *ᵥ y) := by
  rw [← Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.dotProduct_mulVec]

/-- `S(V)` is positive definite whenever `𝔼[μ] > 0`, `R > 0`, and `V ≥ 0`. -/
theorem riccatiRMat_posDef (P : Measure Ω) (μ : Ω → ℝ)
    (B : ℝ → Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (V : Matrix ι ι ℝ)
    (hmean_pos : 0 < ∫ ω, μ ω ∂P)
    (hR : R.PosDef) (hV : V.PosSemidef)
    (hint : ∀ i j, Integrable (fun ω ↦ ((stsdreInputMat μ B ω)ᵀ * V * stsdreInputMat μ B ω) i j) P) :
    (riccatiRMat P μ B R V).PosDef := by
  have h1 : ((∫ ω, μ ω ∂P) • R).PosDef := hR.smul hmean_pos
  have h2 : (expectedRectMatrix P (fun ω ↦ (stsdreInputMat μ B ω)ᵀ * V * stsdreInputMat μ B ω)).PosSemidef := by
    refine expectedRectMatrix_posSemidef P _ hint fun ω ↦ ?_
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hV.conjTranspose_mul_mul_same (stsdreInputMat μ B ω)
  exact h1.add_posSemidef h2

lemma riccatiRMat_isUnit {P : Measure Ω} {μ : Ω → ℝ}
    {B : ℝ → Matrix ι κ ℝ} {R : Matrix κ κ ℝ} {V : Matrix ι ι ℝ}
    (hS : (riccatiRMat P μ B R V).PosDef) :
    IsUnit (riccatiRMat P μ B R V).det :=
  isUnit_iff_ne_zero.mpr hS.det_pos.ne'

lemma riccatiRMat_mul_inv {P : Measure Ω} {μ : Ω → ℝ}
    {B : ℝ → Matrix ι κ ℝ} {R : Matrix κ κ ℝ} {V : Matrix ι ι ℝ}
    (hS : (riccatiRMat P μ B R V).PosDef) :
    riccatiRMat P μ B R V * (riccatiRMat P μ B R V)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (riccatiRMat_isUnit hS)

lemma riccatiRMat_inv_mul {P : Measure Ω} {μ : Ω → ℝ}
    {B : ℝ → Matrix ι κ ℝ} {R : Matrix κ κ ℝ} {V : Matrix ι ι ℝ}
    (hS : (riccatiRMat P μ B R V).PosDef) :
    (riccatiRMat P μ B R V)⁻¹ * riccatiRMat P μ B R V = 1 :=
  Matrix.nonsing_inv_mul _ (riccatiRMat_isUnit hS)

/-- **One-step Bellman completion-of-squares identity** (Section 3, eq. (4)–(5)):
for any `x ∈ ℝⁿ` and `u ∈ ℝᵐ`,
`oneStepBellmanCost(x, u; V) = xᵀ ℛ(V) x + (u - K(V) x)ᵀ S(V) (u - K(V) x)`. -/
theorem riccati_bellman_completion_of_squares
    (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (V : Matrix ι ι ℝ)
    (hV_herm : V.IsHermitian)
    (hS : (riccatiRMat P μ B R V).PosDef)
    (hint : RiccatiIntegrable P μ A B V)
    (x : ι → ℝ) (u : κ → ℝ) :
    oneStepBellmanCost P μ A B Q R V x u =
      dotProduct x (riccatiOp P μ A B Q R V *ᵥ x) +
        dotProduct (u - riccatiGain P μ A B R V *ᵥ x)
          (riccatiRMat P μ B R V *ᵥ (u - riccatiGain P μ A B R V *ᵥ x)) := by
  have hV_symm : Vᵀ = V := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hV_herm.eq
  have hS_symm : (riccatiRMat P μ B R V)ᵀ = riccatiRMat P μ B R V := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have hSinv_symm : ((riccatiRMat P μ B R V)⁻¹)ᵀ = (riccatiRMat P μ B R V)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS_symm]
  have hexpand : ∀ ω,
      dotProduct (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ u)
        (V *ᵥ (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ u)) =
      dotProduct x (((stsdreStateMat μ A ω)ᵀ * V * stsdreStateMat μ A ω) *ᵥ x) +
      2 * dotProduct x (((stsdreStateMat μ A ω)ᵀ * V * stsdreInputMat μ B ω) *ᵥ u) +
      dotProduct u (((stsdreInputMat μ B ω)ᵀ * V * stsdreInputMat μ B ω) *ᵥ u) := by
    intro ω
    set Φ := stsdreStateMat μ A ω
    set Γ := stsdreInputMat μ B ω
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    have h1 := dotProduct_mulVec_transpose_mul Φ V Φ x x
    have h2 := dotProduct_mulVec_transpose_mul Φ V Γ x u
    have h3 : dotProduct (Γ *ᵥ u) (V *ᵥ (Φ *ᵥ x)) = dotProduct x ((Φᵀ * V * Γ) *ᵥ u) := by
      have hsym : (Γᵀ * V * Φ)ᵀ = Φᵀ * V * Γ := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc, hV_symm]
      rw [dotProduct_mulVec_transpose_mul Γ V Φ u x, dotProduct_comm,
        ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, hsym]
    have h4 := dotProduct_mulVec_transpose_mul Γ V Γ u u
    rw [h1, h2, h3, h4]
    ring
  have hint1 : Integrable (fun ω ↦
      dotProduct x (((stsdreStateMat μ A ω)ᵀ * V * stsdreStateMat μ A ω) *ᵥ x)) P := by
    simp only [dotProduct, Matrix.mulVec]
    exact integrable_finsetSum P Finset.univ _ fun i _ ↦
      (integrable_finsetSum P Finset.univ _ fun j _ ↦ (hint.state_quad i j).mul_const (x j)).const_mul (x i)
  have hint2 : Integrable (fun ω ↦
      2 * dotProduct x (((stsdreStateMat μ A ω)ᵀ * V * stsdreInputMat μ B ω) *ᵥ u)) P := by
    refine Integrable.const_mul ?_ 2
    simp only [dotProduct, Matrix.mulVec]
    exact integrable_finsetSum P Finset.univ _ fun i _ ↦
      (integrable_finsetSum P Finset.univ _ fun j _ ↦ (hint.cross_quad i j).mul_const (u j)).const_mul (x i)
  have hint3 : Integrable (fun ω ↦
      dotProduct u (((stsdreInputMat μ B ω)ᵀ * V * stsdreInputMat μ B ω) *ᵥ u)) P := by
    simp only [dotProduct, Matrix.mulVec]
    exact integrable_finsetSum P Finset.univ _ fun i _ ↦
      (integrable_finsetSum P Finset.univ _ fun j _ ↦ (hint.input_quad i j).mul_const (u j)).const_mul (u i)
  have hint12 : Integrable (fun ω ↦
      dotProduct x (((stsdreStateMat μ A ω)ᵀ * V * stsdreStateMat μ A ω) *ᵥ x) +
        2 * dotProduct x (((stsdreStateMat μ A ω)ᵀ * V * stsdreInputMat μ B ω) *ᵥ u)) P :=
    hint1.add hint2
  have hLHS : oneStepBellmanCost P μ A B Q R V x u =
      (∫ ω, μ ω ∂P) * dotProduct x (Q *ᵥ x) +
        dotProduct x (expectedRectMatrix P (fun ω ↦ (stsdreStateMat μ A ω)ᵀ * V * stsdreStateMat μ A ω) *ᵥ x) +
        2 * dotProduct x (riccatiCrossMat P μ A B V *ᵥ u) +
        dotProduct u (riccatiRMat P μ B R V *ᵥ u) := by
    unfold oneStepBellmanCost
    simp_rw [hexpand]
    rw [integral_add hint12 hint3, integral_add hint1 hint2, integral_const_mul,
      ← dotProduct_expectedRectMatrix_mulVec P _ hint.state_quad x x,
      ← dotProduct_expectedRectMatrix_mulVec P _ hint.cross_quad x u,
      ← dotProduct_expectedRectMatrix_mulVec P _ hint.input_quad u u]
    unfold riccatiCrossMat riccatiRMat
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  rw [hLHS]
  set S := riccatiRMat P μ B R V
  set C := riccatiCrossMat P μ A B V
  set K := riccatiGain P μ A B R V
  have hSK : S * K = -Cᵀ := by
    dsimp [K, riccatiGain]
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, riccatiRMat_mul_inv hS, Matrix.one_mul]
  have hKSK : Kᵀ * S * K = C * S⁻¹ * Cᵀ := by
    rw [Matrix.mul_assoc, hSK]
    dsimp [K, riccatiGain]
    rw [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose, hSinv_symm,
      Matrix.mul_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have hquad :
      dotProduct (u - K *ᵥ x) (S *ᵥ (u - K *ᵥ x)) =
        dotProduct u (S *ᵥ u) + 2 * dotProduct x (C *ᵥ u) +
          dotProduct x ((C * S⁻¹ * Cᵀ) *ᵥ x) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have ht1 : dotProduct u (S *ᵥ (K *ᵥ x)) = -dotProduct x (C *ᵥ u) := by
      rw [Matrix.mulVec_mulVec, hSK, Matrix.neg_mulVec, dotProduct_neg,
        dotProduct_comm, ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec,
        Matrix.transpose_transpose]
    have ht2 : dotProduct (K *ᵥ x) (S *ᵥ u) = -dotProduct x (C *ᵥ u) := by
      rw [dotProduct_comm, ← Matrix.vecMul_transpose, hS_symm,
        Matrix.dotProduct_mulVec, ← ht1, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
    have ht3 : dotProduct (K *ᵥ x) (S *ᵥ (K *ᵥ x)) = dotProduct x ((C * S⁻¹ * Cᵀ) *ᵥ x) := by
      rw [dotProduct_mulVec_transpose_mul K S K x x, hKSK]
    rw [ht1, ht2, ht3]
    ring
  rw [hquad]
  unfold riccatiOp
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- **One-step Bellman optimality**: `xᵀ ℛ(V) x ≤ oneStepBellmanCost(x, u; V)`
for every `u ∈ ℝᵐ`, with equality at `u = K(V) x`. -/
theorem riccatiOp_le_oneStepBellmanCost
    (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (V : Matrix ι ι ℝ)
    (hV_herm : V.IsHermitian)
    (hS : (riccatiRMat P μ B R V).PosDef)
    (hint : RiccatiIntegrable P μ A B V)
    (x : ι → ℝ) (u : κ → ℝ) :
    dotProduct x (riccatiOp P μ A B Q R V *ᵥ x) ≤
      oneStepBellmanCost P μ A B Q R V x u := by
  rw [riccati_bellman_completion_of_squares P μ A B Q R V hV_herm hS hint x u]
  have hnn : 0 ≤ dotProduct (u - riccatiGain P μ A B R V *ᵥ x)
      (riccatiRMat P μ B R V *ᵥ (u - riccatiGain P μ A B R V *ᵥ x)) := by
    simpa [star_trivial] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS.posSemidef).2 (u - riccatiGain P μ A B R V *ᵥ x)
  linarith

theorem riccatiOp_eq_oneStepBellmanCost_gain
    (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (V : Matrix ι ι ℝ)
    (hV_herm : V.IsHermitian)
    (hS : (riccatiRMat P μ B R V).PosDef)
    (hint : RiccatiIntegrable P μ A B V)
    (x : ι → ℝ) :
    dotProduct x (riccatiOp P μ A B Q R V *ᵥ x) =
      oneStepBellmanCost P μ A B Q R V x (riccatiGain P μ A B R V *ᵥ x) := by
  rw [riccati_bellman_completion_of_squares P μ A B Q R V hV_herm hS hint x]
  simp

/-- `ℛ(V)` is symmetric whenever `Q`, `V` are symmetric and `S(V) > 0`. -/
lemma riccatiOp_isHermitian
    (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (V : Matrix ι ι ℝ)
    (hQ : Q.IsHermitian) (hV : V.IsHermitian)
    (hS : (riccatiRMat P μ B R V).PosDef) :
    (riccatiOp P μ A B Q R V).IsHermitian := by
  have hQ_t : Qᵀ = Q := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.eq
  have hV_t : Vᵀ = V := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hV.eq
  have hS_t : (riccatiRMat P μ B R V)ᵀ = riccatiRMat P μ B R V := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have hSinv_t : ((riccatiRMat P μ B R V)⁻¹)ᵀ = (riccatiRMat P μ B R V)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS_t]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  unfold riccatiOp
  rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul, hQ_t,
    expectedRectMatrix_transpose]
  have hstate : expectedRectMatrix P (fun ω ↦ ((stsdreStateMat μ A ω)ᵀ * V * stsdreStateMat μ A ω)ᵀ) =
      expectedRectMatrix P (fun ω ↦ (stsdreStateMat μ A ω)ᵀ * V * stsdreStateMat μ A ω) := by
    refine congrArg (expectedRectMatrix P) (funext fun ω ↦ ?_)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hV_t, Matrix.mul_assoc]
  rw [hstate, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hSinv_t, Matrix.mul_assoc]

/-- `ℛ(V)` is positive semidefinite when `𝔼[μ] > 0`, `Q ≥ 0`, `R > 0`, `V ≥ 0`. -/
theorem riccatiOp_posSemidef
    (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (V : Matrix ι ι ℝ)
    (hmean_pos : 0 < ∫ ω, μ ω ∂P)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hV : V.PosSemidef)
    (hint : RiccatiIntegrable P μ A B V) :
    (riccatiOp P μ A B Q R V).PosSemidef := by
  have hS := riccatiRMat_posDef P μ B R V hmean_pos hR hV hint.input_quad
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨riccatiOp_isHermitian P μ A B Q R V hQ.isHermitian hV.isHermitian hS, fun x ↦ ?_⟩
  simp only [star_trivial]
  rw [riccatiOp_eq_oneStepBellmanCost_gain P μ A B Q R V hV.isHermitian hS hint x]
  unfold oneStepBellmanCost
  have h1 : 0 ≤ (∫ ω, μ ω ∂P) * dotProduct x (Q *ᵥ x) :=
    mul_nonneg hmean_pos.le (by simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ).2 x)
  have h2 : 0 ≤ (∫ ω, μ ω ∂P) *
      dotProduct (riccatiGain P μ A B R V *ᵥ x) (R *ᵥ (riccatiGain P μ A B R V *ᵥ x)) :=
    mul_nonneg hmean_pos.le (by simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hR.posSemidef).2 (riccatiGain P μ A B R V *ᵥ x))
  have h3 : 0 ≤ ∫ ω, dotProduct
      (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ (riccatiGain P μ A B R V *ᵥ x))
      (V *ᵥ (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ (riccatiGain P μ A B R V *ᵥ x))) ∂P :=
    integral_nonneg fun ω ↦ by
      dsimp only [Pi.zero_apply]
      simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hV).2
        (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ (riccatiGain P μ A B R V *ᵥ x))
  linarith

/-- `ℛ(V)` is positive definite when `𝔼[μ] > 0`, `Q > 0`, `R > 0`, `V ≥ 0`. -/
theorem riccatiOp_posDef
    (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (V : Matrix ι ι ℝ)
    (hmean_pos : 0 < ∫ ω, μ ω ∂P)
    (hQ : Q.PosDef) (hR : R.PosDef) (hV : V.PosSemidef)
    (hint : RiccatiIntegrable P μ A B V) :
    (riccatiOp P μ A B Q R V).PosDef := by
  have hS := riccatiRMat_posDef P μ B R V hmean_pos hR hV hint.input_quad
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨riccatiOp_isHermitian P μ A B Q R V hQ.isHermitian hV.isHermitian hS, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  rw [riccatiOp_eq_oneStepBellmanCost_gain P μ A B Q R V hV.isHermitian hS hint x]
  unfold oneStepBellmanCost
  have h1 : 0 < (∫ ω, μ ω ∂P) * dotProduct x (Q *ᵥ x) :=
    mul_pos hmean_pos (by simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 hx)
  have h2 : 0 ≤ (∫ ω, μ ω ∂P) *
      dotProduct (riccatiGain P μ A B R V *ᵥ x) (R *ᵥ (riccatiGain P μ A B R V *ᵥ x)) :=
    mul_nonneg hmean_pos.le (by simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hR.posSemidef).2 (riccatiGain P μ A B R V *ᵥ x))
  have h3 : 0 ≤ ∫ ω, dotProduct
      (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ (riccatiGain P μ A B R V *ᵥ x))
      (V *ᵥ (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ (riccatiGain P μ A B R V *ᵥ x))) ∂P :=
    integral_nonneg fun ω ↦ by
      dsimp only [Pi.zero_apply]
      simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hV).2
        (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ (riccatiGain P μ A B R V *ᵥ x))
  linarith

/-- **Loewner monotonicity of `ℛ`**: if `0 ≤ V₁ ≤ V₂` (i.e. `V₁ ≥ 0` and
`V₂ - V₁ ≥ 0`), then `ℛ(V₁) ≤ ℛ(V₂)` in Loewner order. -/
theorem riccatiOp_mono
    (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (V₁ V₂ : Matrix ι ι ℝ)
    (hmean_pos : 0 < ∫ ω, μ ω ∂P)
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hV₁ : V₁.PosSemidef) (hV₂ : V₂.PosSemidef)
    (hle : (V₂ - V₁).PosSemidef)
    (hint₁ : RiccatiIntegrable P μ A B V₁)
    (hint₂ : RiccatiIntegrable P μ A B V₂) :
    (riccatiOp P μ A B Q R V₂ - riccatiOp P μ A B Q R V₁).PosSemidef := by
  have hS₁ := riccatiRMat_posDef P μ B R V₁ hmean_pos hR hV₁ hint₁.input_quad
  have hS₂ := riccatiRMat_posDef P μ B R V₂ hmean_pos hR hV₂ hint₂.input_quad
  have hh₁ := riccatiOp_isHermitian P μ A B Q R V₁ hQ.isHermitian hV₁.isHermitian hS₁
  have hh₂ := riccatiOp_isHermitian P μ A B Q R V₂ hQ.isHermitian hV₂.isHermitian hS₂
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hh₂.sub hh₁, fun x ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  set u₂ := riccatiGain P μ A B R V₂ *ᵥ x
  have hstep1 : dotProduct x (riccatiOp P μ A B Q R V₁ *ᵥ x) ≤
      oneStepBellmanCost P μ A B Q R V₁ x u₂ :=
    riccatiOp_le_oneStepBellmanCost P μ A B Q R V₁ hV₁.isHermitian hS₁ hint₁ x u₂
  have hstep2 : oneStepBellmanCost P μ A B Q R V₁ x u₂ ≤
      oneStepBellmanCost P μ A B Q R V₂ x u₂ := by
    unfold oneStepBellmanCost
    have hint_diff : ∀ (W : Matrix ι ι ℝ), W.IsHermitian → RiccatiIntegrable P μ A B W →
        Integrable (fun ω ↦ dotProduct (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ u₂)
          (W *ᵥ (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ u₂))) P := by
      intro W hWherm hW
      have hWt : Wᵀ = W := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hWherm.eq
      have hterm : ∀ ω,
          dotProduct (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ u₂)
            (W *ᵥ (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ u₂)) =
          dotProduct x (((stsdreStateMat μ A ω)ᵀ * W * stsdreStateMat μ A ω) *ᵥ x) +
          2 * dotProduct x (((stsdreStateMat μ A ω)ᵀ * W * stsdreInputMat μ B ω) *ᵥ u₂) +
          dotProduct u₂ (((stsdreInputMat μ B ω)ᵀ * W * stsdreInputMat μ B ω) *ᵥ u₂) := by
        intro ω
        set Φ := stsdreStateMat μ A ω
        set Γ := stsdreInputMat μ B ω
        rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
        have h1 := dotProduct_mulVec_transpose_mul Φ W Φ x x
        have h2 := dotProduct_mulVec_transpose_mul Φ W Γ x u₂
        have h3 : dotProduct (Γ *ᵥ u₂) (W *ᵥ (Φ *ᵥ x)) = dotProduct x ((Φᵀ * W * Γ) *ᵥ u₂) := by
          have hsym : (Γᵀ * W * Φ)ᵀ = Φᵀ * W * Γ := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc, hWt]
          rw [dotProduct_mulVec_transpose_mul Γ W Φ u₂ x, dotProduct_comm,
            ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, hsym,
            Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
        have h4 := dotProduct_mulVec_transpose_mul Γ W Γ u₂ u₂
        rw [h1, h2, h3, h4]
        ring
      simp_rw [hterm]
      have ha : Integrable (fun ω ↦ dotProduct x (((stsdreStateMat μ A ω)ᵀ * W * stsdreStateMat μ A ω) *ᵥ x)) P := by
        simp only [dotProduct, Matrix.mulVec]
        exact integrable_finsetSum P Finset.univ _ fun i _ ↦
          (integrable_finsetSum P Finset.univ _ fun j _ ↦ (hW.state_quad i j).mul_const (x j)).const_mul (x i)
      have hb : Integrable (fun ω ↦ 2 * dotProduct x (((stsdreStateMat μ A ω)ᵀ * W * stsdreInputMat μ B ω) *ᵥ u₂)) P := by
        refine Integrable.const_mul ?_ 2
        simp only [dotProduct, Matrix.mulVec]
        exact integrable_finsetSum P Finset.univ _ fun i _ ↦
          (integrable_finsetSum P Finset.univ _ fun j _ ↦ (hW.cross_quad i j).mul_const (u₂ j)).const_mul (x i)
      have hd : Integrable (fun ω ↦ dotProduct u₂ (((stsdreInputMat μ B ω)ᵀ * W * stsdreInputMat μ B ω) *ᵥ u₂)) P := by
        simp only [dotProduct, Matrix.mulVec]
        exact integrable_finsetSum P Finset.univ _ fun i _ ↦
          (integrable_finsetSum P Finset.univ _ fun j _ ↦ (hW.input_quad i j).mul_const (u₂ j)).const_mul (u₂ i)
      exact (ha.add hb).add hd
    have hint_le :
        ∫ ω, dotProduct (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ u₂)
            (V₁ *ᵥ (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ u₂)) ∂P ≤
        ∫ ω, dotProduct (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ u₂)
            (V₂ *ᵥ (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ u₂)) ∂P := by
      refine integral_mono (hint_diff V₁ hV₁.isHermitian hint₁) (hint_diff V₂ hV₂.isHermitian hint₂) fun ω ↦ ?_
      set z := stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ u₂
      have hnn : 0 ≤ dotProduct z ((V₂ - V₁) *ᵥ z) := by
        simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hle).2 z
      rw [Matrix.sub_mulVec, dotProduct_sub] at hnn
      linarith
    linarith
  have hstep3 : oneStepBellmanCost P μ A B Q R V₂ x u₂ =
      dotProduct x (riccatiOp P μ A B Q R V₂ *ᵥ x) :=
    (riccatiOp_eq_oneStepBellmanCost_gain P μ A B Q R V₂ hV₂.isHermitian hS₂ hint₂ x).symm
  linarith

/-- **Closed-loop Lyapunov identity** (eq. (6), p. 15430):
with `K = riccatiGain P μ A B R V` and `C(μ) = I + μ A(μ) + μ B(μ) K`,
`ℛ(V) = 𝔼[C(μ)ᵀ V C(μ)] + 𝔼[μ] (Q + Kᵀ R K)`. -/
theorem riccatiOp_eq_closedLoop
    (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (V : Matrix ι ι ℝ)
    (hV_herm : V.IsHermitian)
    (hS : (riccatiRMat P μ B R V).PosDef)
    (hint : RiccatiIntegrable P μ A B V) :
    let K := riccatiGain P μ A B R V
    riccatiOp P μ A B Q R V =
      expectedRectMatrix P (fun ω ↦
        (stsdreStateMat μ A ω + stsdreInputMat μ B ω * K)ᵀ * V *
          (stsdreStateMat μ A ω + stsdreInputMat μ B ω * K)) +
      (∫ ω, μ ω ∂P) • (Q + Kᵀ * R * K) := by
  intro K
  have hV_symm : Vᵀ = V := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hV_herm.eq
  have hS_symm : (riccatiRMat P μ B R V)ᵀ = riccatiRMat P μ B R V := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have hSinv_symm : ((riccatiRMat P μ B R V)⁻¹)ᵀ = (riccatiRMat P μ B R V)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS_symm]
  -- Expand C(μ)ᵀ V C(μ) = Φᵀ V Φ + Φᵀ V Γ K + Kᵀ Γᵀ V Φ + Kᵀ Γᵀ V Γ K
  have hexpand : ∀ ω,
      (stsdreStateMat μ A ω + stsdreInputMat μ B ω * K)ᵀ * V *
        (stsdreStateMat μ A ω + stsdreInputMat μ B ω * K) =
      ((stsdreStateMat μ A ω)ᵀ * V * stsdreStateMat μ A ω +
        (stsdreStateMat μ A ω)ᵀ * V * stsdreInputMat μ B ω * K) +
      (Kᵀ * ((stsdreStateMat μ A ω)ᵀ * V * stsdreInputMat μ B ω)ᵀ +
        Kᵀ * ((stsdreInputMat μ B ω)ᵀ * V * stsdreInputMat μ B ω) * K) := by
    intro ω
    set Φ := stsdreStateMat μ A ω
    set Γ := stsdreInputMat μ B ω
    have hcrossT : (Φᵀ * V * Γ)ᵀ = Γᵀ * V * Φ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc, hV_symm]
    rw [hcrossT, Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
    abel
  have h1 := hint.state_quad
  have h2 := integrable_matrix_mul_right P
    (fun ω ↦ (stsdreStateMat μ A ω)ᵀ * V * stsdreInputMat μ B ω) K hint.cross_quad
  have h3 := integrable_matrix_mul_left P Kᵀ
    (fun ω ↦ ((stsdreStateMat μ A ω)ᵀ * V * stsdreInputMat μ B ω)ᵀ)
    (fun i j ↦ hint.cross_quad j i)
  have h4 := integrable_matrix_mul_right P
    (fun ω ↦ Kᵀ * ((stsdreInputMat μ B ω)ᵀ * V * stsdreInputMat μ B ω)) K
    (integrable_matrix_mul_left P Kᵀ
      (fun ω ↦ (stsdreInputMat μ B ω)ᵀ * V * stsdreInputMat μ B ω) hint.input_quad)
  have h12 : ∀ i j, Integrable (fun ω ↦
      ((stsdreStateMat μ A ω)ᵀ * V * stsdreStateMat μ A ω +
        (stsdreStateMat μ A ω)ᵀ * V * stsdreInputMat μ B ω * K) i j) P :=
    fun i j ↦ (h1 i j).add (h2 i j)
  have h34 : ∀ i j, Integrable (fun ω ↦
      (Kᵀ * ((stsdreStateMat μ A ω)ᵀ * V * stsdreInputMat μ B ω)ᵀ +
        Kᵀ * ((stsdreInputMat μ B ω)ᵀ * V * stsdreInputMat μ B ω) * K) i j) P :=
    fun i j ↦ (h3 i j).add (h4 i j)
  simp_rw [hexpand]
  rw [expectedRectMatrix_add P _ _ h12 h34,
    expectedRectMatrix_add P _ _ h1 h2,
    expectedRectMatrix_add P _ _ h3 h4,
    expectedRectMatrix_mul_right P
      (fun ω ↦ (stsdreStateMat μ A ω)ᵀ * V * stsdreInputMat μ B ω) K hint.cross_quad,
    expectedRectMatrix_mul_left P Kᵀ
      (fun ω ↦ ((stsdreStateMat μ A ω)ᵀ * V * stsdreInputMat μ B ω)ᵀ) (fun i j ↦ hint.cross_quad j i),
    expectedRectMatrix_mul_right P
      (fun ω ↦ Kᵀ * ((stsdreInputMat μ B ω)ᵀ * V * stsdreInputMat μ B ω)) K
      (integrable_matrix_mul_left P Kᵀ
        (fun ω ↦ (stsdreInputMat μ B ω)ᵀ * V * stsdreInputMat μ B ω) hint.input_quad),
    expectedRectMatrix_mul_left P Kᵀ
      (fun ω ↦ (stsdreInputMat μ B ω)ᵀ * V * stsdreInputMat μ B ω) hint.input_quad,
    ← expectedRectMatrix_transpose]
  -- Now pure matrix algebra using S * K = -Cᵀ
  set S := riccatiRMat P μ B R V
  set C := riccatiCrossMat P μ A B V
  have hSK : S * K = -Cᵀ := by
    dsimp [K, riccatiGain]
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, riccatiRMat_mul_inv hS, Matrix.one_mul]
  have hKSK : Kᵀ * S * K = C * S⁻¹ * Cᵀ := by
    rw [Matrix.mul_assoc, hSK]
    dsimp [K, riccatiGain]
    rw [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose, hSinv_symm,
      Matrix.mul_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have hCK : C * K = -(C * S⁻¹ * Cᵀ) := by
    dsimp [K, riccatiGain]
    rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hKCt : Kᵀ * Cᵀ = -(C * S⁻¹ * Cᵀ) := by
    have h := congr_arg Matrix.transpose hCK
    simpa [Matrix.transpose_mul, Matrix.transpose_neg, hSinv_symm, Matrix.mul_assoc] using h
  have hR_split : expectedRectMatrix P (fun ω ↦ (stsdreInputMat μ B ω)ᵀ * V * stsdreInputMat μ B ω) =
      S - (∫ ω, μ ω ∂P) • R := by
    unfold S riccatiRMat
    abel
  change riccatiOp P μ A B Q R V =
    (expectedRectMatrix P (fun ω ↦ (stsdreStateMat μ A ω)ᵀ * V * stsdreStateMat μ A ω) + C * K) +
      (Kᵀ * Cᵀ + Kᵀ * expectedRectMatrix P (fun ω ↦ (stsdreInputMat μ B ω)ᵀ * V * stsdreInputMat μ B ω) * K) +
      (∫ ω, μ ω ∂P) • (Q + Kᵀ * R * K)
  rw [hR_split, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, hCK, hKCt, hKSK]
  unfold riccatiOp
  abel

end RiccatiOperator

end StochTimeScale
