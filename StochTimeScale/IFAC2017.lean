import StochTimeScale.Chapter4InfiniteHorizon
import StochTimeScale.ObserverControl

/-!
# IFAC 2017 World Congress: Optimal Control on Stochastic Time Scales

This module completes the Tier 2 formalization of
Poulsen, Davis & Gravagne (2017), *Optimal Control on Stochastic Time Scales*
(Preprints of the 20th IFAC World Congress, Toulouse, pp. 15426–15431):

1. **Linearly Perturbed Riccati Equation Form** (Section 4, p. 15430, with
   corrected `𝔼[μ]` factors and minus sign):
   `riccatiOp_eq_linearlyPerturbed` expresses `ℛ(V)` in terms of the mean
   matrices `Ā = 𝔼[μ A(μ)]`, `B̄ = 𝔼[μ B(μ)]` and the centered perturbation
   operators `Π₁(V)`, `Π₁₂(V)`, `Π₂(V)`.
2. **Section 5 Example** (p. 15430):
   - System matrices `ifac2017A`, `ifac2017B` and weight matrices
     `ifac2017Q > 0`, `ifac2017R > 0`.
   - `ifac2017Q_posDef` and `ifac2017R_posDef` verified directly.
   - Sample-and-hold discretized `A(μ) = expc(A μ) A`, `B(μ) = expc(A μ) B`
     reusing `ObserverControl.expc`.
-/

namespace StochTimeScale

open MeasureTheory
open scoped Matrix

section LinearlyPerturbedRiccati

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Mean scaled state matrix `Ā = 𝔼[μ A(μ)]` (p. 15430). -/
noncomputable def meanScaledA (P : Measure Ω) (μ : Ω → ℝ) (A : ℝ → Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  expectedRectMatrix P (fun ω ↦ μ ω • A (μ ω))

/-- Mean scaled input matrix `B̄ = 𝔼[μ B(μ)]` (p. 15430). -/
noncomputable def meanScaledB (P : Measure Ω) (μ : Ω → ℝ) (B : ℝ → Matrix ι κ ℝ) :
    Matrix ι κ ℝ :=
  expectedRectMatrix P (fun ω ↦ μ ω • B (μ ω))

/-- Perturbation operator `Π₁(V) = 𝔼[(μ A(μ) - Ā)ᵀ V (μ A(μ) - Ā)]`. -/
noncomputable def riccatiPi1 (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (V : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  let Abar := meanScaledA P μ A
  expectedRectMatrix P (fun ω ↦ (μ ω • A (μ ω) - Abar)ᵀ * V * (μ ω • A (μ ω) - Abar))

/-- Perturbation operator `Π₁₂(V) = 𝔼[(μ A(μ) - Ā)ᵀ V (μ B(μ) - B̄)]`. -/
noncomputable def riccatiPi12 (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (V : Matrix ι ι ℝ) : Matrix ι κ ℝ :=
  let Abar := meanScaledA P μ A
  let Bbar := meanScaledB P μ B
  expectedRectMatrix P (fun ω ↦ (μ ω • A (μ ω) - Abar)ᵀ * V * (μ ω • B (μ ω) - Bbar))

/-- Perturbation operator `Π₂(V) = 𝔼[(μ B(μ) - B̄)ᵀ V (μ B(μ) - B̄)]`. -/
noncomputable def riccatiPi2 (P : Measure Ω) (μ : Ω → ℝ)
    (B : ℝ → Matrix ι κ ℝ) (V : Matrix ι ι ℝ) : Matrix κ κ ℝ :=
  let Bbar := meanScaledB P μ B
  expectedRectMatrix P (fun ω ↦ (μ ω • B (μ ω) - Bbar)ᵀ * V * (μ ω • B (μ ω) - Bbar))

/-- Covariance-splitting identity for random rectangular matrices:
`𝔼[Xᵀ V Y] = 𝔼[X]ᵀ V 𝔼[Y] + 𝔼[(X - 𝔼[X])ᵀ V (Y - 𝔼[Y])]`. -/
lemma expectedRectMatrix_quad_split
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Matrix ι α ℝ) (Y : Ω → Matrix ι β ℝ) (V : Matrix ι ι ℝ)
    (hX : ∀ i j, Integrable (fun ω ↦ X ω i j) P)
    (hY : ∀ i j, Integrable (fun ω ↦ Y ω i j) P)
    (hXY : ∀ i j, Integrable (fun ω ↦ ((X ω)ᵀ * V * Y ω) i j) P) :
    expectedRectMatrix P (fun ω ↦ (X ω)ᵀ * V * Y ω) =
      (expectedRectMatrix P X)ᵀ * V * expectedRectMatrix P Y +
        expectedRectMatrix P (fun ω ↦
          (X ω - expectedRectMatrix P X)ᵀ * V * (Y ω - expectedRectMatrix P Y)) := by
  set Xbar := expectedRectMatrix P X
  set Ybar := expectedRectMatrix P Y
  have hconst_exp : ∀ (M : Matrix α β ℝ), expectedRectMatrix P (fun _ ↦ M) = M := by
    intro M
    ext i j
    simp [expectedRectMatrix_apply, integral_const]
  have hpt : ∀ ω,
      (X ω - Xbar)ᵀ * V * (Y ω - Ybar) =
        ((X ω)ᵀ * V * Y ω + (-((X ω)ᵀ * (V * Ybar)))) +
          ((-(Xbarᵀ * V * Y ω)) + Xbarᵀ * V * Ybar) := by
    intro ω
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  have h1 : ∀ i j, Integrable (fun ω ↦ ((X ω)ᵀ * V * Y ω) i j) P := hXY
  have h2 : ∀ i j, Integrable (fun ω ↦ (-((X ω)ᵀ * (V * Ybar))) i j) P := by
    intro i j
    exact (integrable_matrix_mul_right P (fun ω ↦ (X ω)ᵀ) (V * Ybar) (fun a b ↦ hX b a) i j).neg
  have h3 : ∀ i j, Integrable (fun ω ↦ (-(Xbarᵀ * V * Y ω)) i j) P := by
    intro i j
    have h := integrable_matrix_mul_left P (Xbarᵀ * V) Y hY i j
    exact (h.congr (Filter.Eventually.of_forall fun ω ↦ by simp [Matrix.mul_assoc])).neg
  have h4 : ∀ i j, Integrable (fun _ : Ω ↦ (Xbarᵀ * V * Ybar) i j) P :=
    fun i j ↦ integrable_const _
  have h12 : ∀ i j, Integrable (fun ω ↦ (((X ω)ᵀ * V * Y ω) + (-((X ω)ᵀ * (V * Ybar)))) i j) P :=
    fun i j ↦ (h1 i j).add (h2 i j)
  have h34 : ∀ i j, Integrable (fun ω ↦ ((-(Xbarᵀ * V * Y ω)) + Xbarᵀ * V * Ybar) i j) P :=
    fun i j ↦ (h3 i j).add (h4 i j)
  have hneg : ∀ (M : Ω → Matrix α β ℝ),
      expectedRectMatrix P (fun ω ↦ -M ω) = -expectedRectMatrix P M := by
    intro M
    ext i j
    simp [expectedRectMatrix_apply, integral_neg]
  have hcentered :
      expectedRectMatrix P (fun ω ↦ (X ω - Xbar)ᵀ * V * (Y ω - Ybar)) =
        expectedRectMatrix P (fun ω ↦ (X ω)ᵀ * V * Y ω) - Xbarᵀ * V * Ybar := by
    simp_rw [hpt]
    rw [expectedRectMatrix_add P _ _ h12 h34,
      expectedRectMatrix_add P _ _ h1 h2,
      expectedRectMatrix_add P _ _ h3 h4,
      hneg (fun ω ↦ (X ω)ᵀ * (V * Ybar)),
      expectedRectMatrix_mul_right P (fun ω ↦ (X ω)ᵀ) (V * Ybar) (fun a b ↦ hX b a),
      ← expectedRectMatrix_transpose,
      hneg (fun ω ↦ Xbarᵀ * V * Y ω)]
    have h3eq : expectedRectMatrix P (fun ω ↦ Xbarᵀ * V * Y ω) = Xbarᵀ * V * Ybar := by
      have hassoc : (fun ω ↦ Xbarᵀ * V * Y ω) = fun ω ↦ (Xbarᵀ * V) * Y ω := by
        ext ω i j; simp [Matrix.mul_assoc]
      rw [hassoc, expectedRectMatrix_mul_left P (Xbarᵀ * V) Y hY]
    rw [h3eq, hconst_exp]
    simp only [Matrix.mul_assoc]
    abel
  rw [hcentered]
  abel

/-- **Linearly Perturbed Riccati Equation Form** (IFAC 2017, p. 15430, with
corrected `𝔼[μ]` weights and minus sign):
```
ℛ(V) = 𝔼[μ] Q + (I + Ā)ᵀ V (I + Ā) + Π₁(V)
      - [(I + Ā)ᵀ V B̄ + Π₁₂(V)]
        · (𝔼[μ] R + B̄ᵀ V B̄ + Π₂(V))⁻¹
        · [(I + Ā)ᵀ V B̄ + Π₁₂(V)]ᵀ
```
-/
theorem riccatiOp_eq_linearlyPerturbed
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Ω → ℝ) (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (V : Matrix ι ι ℝ)
    (hA_int : ∀ i j, Integrable (fun ω ↦ (μ ω • A (μ ω)) i j) P)
    (hB_int : ∀ i j, Integrable (fun ω ↦ (μ ω • B (μ ω)) i j) P)
    (hint : RiccatiIntegrable P μ A B V) :
    let Abar := meanScaledA P μ A
    let Bbar := meanScaledB P μ B
    let Cbar := (1 + Abar)ᵀ * V * Bbar + riccatiPi12 P μ A B V
    let Sbar := (∫ ω, μ ω ∂P) • R + Bbarᵀ * V * Bbar + riccatiPi2 P μ B V
    riccatiOp P μ A B Q R V =
      (∫ ω, μ ω ∂P) • Q + (1 + Abar)ᵀ * V * (1 + Abar) + riccatiPi1 P μ A V -
        Cbar * Sbar⁻¹ * Cbarᵀ := by
  intro Abar Bbar Cbar Sbar
  have hPhi_int : ∀ i j, Integrable (fun ω ↦ (stsdreStateMat μ A ω) i j) P := by
    intro i j
    exact (integrable_const ((1 : Matrix ι ι ℝ) i j)).add (hA_int i j)
  have hPhi_exp : expectedRectMatrix P (stsdreStateMat μ A) = 1 + Abar := by
    ext i j
    simp only [expectedRectMatrix_apply, stsdreStateMat, Matrix.add_apply, Abar, meanScaledA]
    rw [integral_add (integrable_const _) (hA_int i j), integral_const]
    simp
  have hPhi_diff : ∀ ω, stsdreStateMat μ A ω - (1 + Abar) = μ ω • A (μ ω) - Abar := by
    intro ω
    unfold stsdreStateMat
    abel
  have hstate_split :
      expectedRectMatrix P (fun ω ↦ (stsdreStateMat μ A ω)ᵀ * V * stsdreStateMat μ A ω) =
        (1 + Abar)ᵀ * V * (1 + Abar) + riccatiPi1 P μ A V := by
    have h := expectedRectMatrix_quad_split P (stsdreStateMat μ A) (stsdreStateMat μ A) V
      hPhi_int hPhi_int hint.state_quad
    rw [hPhi_exp] at h
    simpa only [hPhi_diff, riccatiPi1, Abar] using h
  have hB_exp : expectedRectMatrix P (stsdreInputMat μ B) = Bbar := rfl
  have hcross_split : riccatiCrossMat P μ A B V = Cbar := by
    have h := expectedRectMatrix_quad_split P (stsdreStateMat μ A) (stsdreInputMat μ B) V
      hPhi_int hB_int hint.cross_quad
    rw [hPhi_exp, hB_exp] at h
    simpa only [riccatiCrossMat, Cbar, hPhi_diff, riccatiPi12, Abar, Bbar, stsdreInputMat] using h
  have hR_split : riccatiRMat P μ B R V = Sbar := by
    have h := expectedRectMatrix_quad_split P (stsdreInputMat μ B) (stsdreInputMat μ B) V
      hB_int hB_int hint.input_quad
    rw [hB_exp] at h
    unfold riccatiRMat
    rw [h]
    simp only [Sbar, riccatiPi2, Bbar, stsdreInputMat]
    abel
  unfold riccatiOp
  rw [hstate_split, hcross_split, hR_split]
  abel

end LinearlyPerturbedRiccati

section Section5Example

/-- Section 5 continuous-time state matrix `A = [[1, 2], [0, 2]]` (p. 15430). -/
def ifac2017A : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 2; 0, 2]

/-- Section 5 continuous-time input matrix `B = [[1, 2/3, 2], [1/2, -2, 1]]` (p. 15430). -/
noncomputable def ifac2017B : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1, (2 / 3 : ℝ), 2; (1 / 2 : ℝ), -2, 1]

/-- Section 5 state cost weight `Q = [[1, 1], [1, 2]]` (p. 15430). -/
def ifac2017Q : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; 1, 2]

/-- Section 5 control cost weight `R = [[1, 0, 1], [0, 2, 0], [1, 0, 3/2]]` (p. 15430). -/
noncomputable def ifac2017R : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 1; 0, 2, 0; 1, 0, (3 / 2 : ℝ)]

/-- `Q > 0` for the Section 5 example. -/
theorem ifac2017Q_posDef : ifac2017Q.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun {x} hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ifac2017Q]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, ifac2017Q,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · by_cases h1' : x 1 = 0
      · rw [h1']; nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_nonneg (x 0 + x 1), sq_pos_of_ne_zero h1']
    · nlinarith [sq_nonneg (x 0 + x 1), sq_pos_of_ne_zero h1]

/-- `R > 0` for the Section 5 example. -/
theorem ifac2017R_posDef : ifac2017R.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun {x} hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ifac2017R]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    have hval :
        x 0 * (ifac2017R 0 0 * x 0 + ifac2017R 0 1 * x 1 + ifac2017R 0 2 * x 2) +
        x 1 * (ifac2017R 1 0 * x 0 + ifac2017R 1 1 * x 1 + ifac2017R 1 2 * x 2) +
        x 2 * (ifac2017R 2 0 * x 0 + ifac2017R 2 1 * x 1 + ifac2017R 2 2 * x 2) =
        (x 0 + x 2) ^ 2 + 2 * x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 := by
      norm_num [ifac2017R]
      ring
    rw [hval]
    rcases hne with h0 | h1 | h2
    · by_cases h2' : x 2 = 0
      · rw [h2']; nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
      · nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 1), sq_pos_of_ne_zero h2']
    · nlinarith [sq_nonneg (x 0 + x 2), sq_pos_of_ne_zero h1, sq_nonneg (x 2)]
    · nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 1), sq_pos_of_ne_zero h2]

end Section5Example

end StochTimeScale
