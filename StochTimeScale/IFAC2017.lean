import StochTimeScale.Chapter4InfiniteHorizon
import StochTimeScale.ObserverControl
import StochTimeScale.Examples19MSS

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

/-!
### Section 5 `Exp(5)` Probability Measure and Exact Exponential Moments
-/

/-- Exponential density with rate `5`: `f_μ(m) = 5 * exp(-5 m)` on `(0, ∞)`. -/
noncomputable def expFivePdf (m : ℝ) : ℝ :=
  Set.indicator (Set.Ioi (0 : ℝ)) (fun x ↦ 5 * Real.exp (-5 * x)) m

lemma expFivePdf_nonneg (m : ℝ) : 0 ≤ expFivePdf m := by
  unfold expFivePdf
  by_cases hm : m ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem hm]; positivity
  · rw [Set.indicator_of_notMem hm]

lemma measurable_expFivePdf : Measurable expFivePdf := by
  unfold expFivePdf
  refine Measurable.indicator ?_ measurableSet_Ioi
  exact measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t : ℝ ↦ -c * t) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) Filter.tendsto_id
  exact Real.tendsto_exp_atBot.comp h1

private lemma hasDerivAt_exp_linear (a : ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (a * t)) (a * Real.exp (a * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  simpa [mul_comm] using hlin.exp

private lemma integrableOn_expFive_mul_exp {a : ℝ} (ha : a < 5) :
    IntegrableOn (fun x : ℝ ↦ 5 * Real.exp ((a - 5) * x)) (Set.Ioi (0 : ℝ)) volume ∧
      (∫ x in Set.Ioi (0 : ℝ), 5 * Real.exp ((a - 5) * x)) = 5 / (5 - a) := by
  have hpos5 : 0 < 5 - a := sub_pos.mpr ha
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(5 / (5 - a)) * Real.exp ((a - 5) * t))
        (5 * Real.exp ((a - 5) * x)) x := by
    intro x _
    have h := (hasDerivAt_exp_linear (a - 5) x).const_mul (-(5 / (5 - a)))
    have hval : -(5 / (5 - a)) * ((a - 5) * Real.exp ((a - 5) * x)) =
        5 * Real.exp ((a - 5) * x) := by
      field_simp [hpos5.ne']
      ring
    rwa [hval] at h
  have hnn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ 5 * Real.exp ((a - 5) * x) := fun _ _ ↦ by positivity
  have hlim : Filter.Tendsto (fun t : ℝ ↦ -(5 / (5 - a)) * Real.exp ((a - 5) * t))
      Filter.atTop (nhds 0) := by
    have hbase : Filter.Tendsto (fun t : ℝ ↦ Real.exp ((a - 5) * t)) Filter.atTop (nhds 0) := by
      have heq : (fun t : ℝ ↦ Real.exp ((a - 5) * t)) = fun t : ℝ ↦ Real.exp (-(5 - a) * t) := by
        ext t; congr 1; ring
      rw [heq]
      exact tendsto_exp_neg_mul_atTop hpos5
    simpa only [mul_zero] using hbase.const_mul (-(5 / (5 - a)))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim]
  simp

/-- The `Exp(5)` probability measure on `ℝ` from Section 5 (p. 15430). -/
noncomputable def expFiveMeasure : Measure ℝ :=
  volume.withDensity (fun m ↦ ENNReal.ofReal (expFivePdf m))

instance isProbabilityMeasure_expFiveMeasure : IsProbabilityMeasure expFiveMeasure := by
  constructor
  rw [expFiveMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint_ioi := integrableOn_expFive_mul_exp (a := 0) (by norm_num)
  have hint_pdf : Integrable expFivePdf volume := by
    change Integrable (Set.indicator (Set.Ioi (0 : ℝ)) (fun x ↦ 5 * Real.exp (-5 * x))) volume
    rw [integrable_indicator_iff measurableSet_Ioi]
    simpa using hint_ioi.1
  rw [← ofReal_integral_eq_lintegral_ofReal hint_pdf (Filter.Eventually.of_forall expFivePdf_nonneg)]
  have hint_eq : ∫ m, expFivePdf m ∂volume = 1 := by
    change ∫ m, Set.indicator (Set.Ioi (0 : ℝ)) (fun x ↦ 5 * Real.exp (-5 * x)) m ∂volume = 1
    rw [integral_indicator measurableSet_Ioi]
    have h := hint_ioi.2
    norm_num at h
    simpa only [neg_mul] using h
  rw [hint_eq, ENNReal.ofReal_one]

/-- Exact exponential moment formula under `Exp(5)`:
for every `a < 5`, `m ↦ exp(a * m)` is integrable with integral `5 / (5 - a)`. -/
theorem expFive_exp_integral {a : ℝ} (ha : a < 5) :
    Integrable (fun m : ℝ ↦ Real.exp (a * m)) expFiveMeasure ∧
      (∫ m, Real.exp (a * m) ∂expFiveMeasure) = 5 / (5 - a) := by
  have hioi := integrableOn_expFive_mul_exp ha
  have hpt : (fun x : ℝ ↦ (ENNReal.ofReal (expFivePdf x)).toReal • Real.exp (a * x)) =
      Set.indicator (Set.Ioi (0 : ℝ)) (fun x ↦ 5 * Real.exp ((a - 5) * x)) := by
    ext x
    rw [ENNReal.toReal_ofReal (expFivePdf_nonneg x), smul_eq_mul]
    by_cases hx : x ∈ Set.Ioi (0 : ℝ)
    · simp only [Set.indicator_of_mem hx, expFivePdf]
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    · simp [Set.indicator_of_notMem hx, expFivePdf]
  refine ⟨?_, ?_⟩
  · rw [expFiveMeasure, integrable_withDensity_iff_integrable_smul₀'
      measurable_expFivePdf.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      hpt, integrable_indicator_iff measurableSet_Ioi]
    exact hioi.1
  · rw [expFiveMeasure, integral_withDensity_eq_integral_toReal_smul
      measurable_expFivePdf.ennreal_ofReal (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      hpt, integral_indicator measurableSet_Ioi]
    exact hioi.2

/-- Mean of `Exp(5)`: `id` is integrable with `𝔼[μ] = 1 / 5`. -/
theorem expFive_mean :
    Integrable (fun m : ℝ ↦ m) expFiveMeasure ∧ (∫ m, m ∂expFiveMeasure) = 1 / 5 := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(t + 1 / 5) * Real.exp (-5 * t))
        (5 * x * Real.exp (-5 * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t + 1 / 5 : ℝ)) (-1) x :=
      ((hasDerivAt_id x).add_const (1 / 5 : ℝ)).neg
    have hprod := h1.mul (hasDerivAt_exp_linear (-5) x)
    have hval : -1 * Real.exp (-5 * x) + -(x + 1 / 5) * (-5 * Real.exp (-5 * x)) =
        5 * x * Real.exp (-5 * x) := by ring
    rwa [hval] at hprod
  have hnn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ 5 * x * Real.exp (-5 * x) := fun x hx ↦ by
    have hx' : 0 < x := hx
    positivity
  have hlim : Filter.Tendsto (fun t : ℝ ↦ -(t + 1 / 5) * Real.exp (-5 * t))
      Filter.atTop (nhds 0) := by
    have h5 : Filter.Tendsto (fun t : ℝ ↦ (5 : ℝ) * t) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h5
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp h5
    have hcomb := ((h1.const_mul (-(1 / 5 : ℝ))).add (h0.const_mul (-(1 / 5 : ℝ))))
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr fun t ↦ ?_
    simp only [Function.comp_apply, pow_one, pow_zero, one_mul]
    have hexp : -(5 * t) = -5 * t := by ring
    rw [hexp]
    ring
  have hpt : (fun x : ℝ ↦ (ENNReal.ofReal (expFivePdf x)).toReal • x) =
      Set.indicator (Set.Ioi (0 : ℝ)) (fun x ↦ 5 * x * Real.exp (-5 * x)) := by
    ext x
    rw [ENNReal.toReal_ofReal (expFivePdf_nonneg x), smul_eq_mul]
    by_cases hx : x ∈ Set.Ioi (0 : ℝ)
    · simp only [Set.indicator_of_mem hx, expFivePdf]; ring
    · simp [Set.indicator_of_notMem hx, expFivePdf]
  refine ⟨?_, ?_⟩
  · rw [expFiveMeasure, integrable_withDensity_iff_integrable_smul₀'
      measurable_expFivePdf.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      hpt, integrable_indicator_iff measurableSet_Ioi]
    exact integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim
  · rw [expFiveMeasure, integral_withDensity_eq_integral_toReal_smul
      measurable_expFivePdf.ennreal_ofReal (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      hpt, integral_indicator measurableSet_Ioi,
      integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim]
    norm_num

/-- Product i.i.d. probability measure for the Section 5 `Exp(5)` stochastic time scale. -/
noncomputable def expFivePiMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ expFiveMeasure)

instance isProbabilityMeasure_expFivePiMeasure : IsProbabilityMeasure expFivePiMeasure := by
  unfold expFivePiMeasure
  infer_instance

theorem isIIDGraininess_expFivePi :
    IsIIDGraininess expFivePiMeasure (fun ω n ↦ ω n) :=
  isIIDGraininess_infinitePi expFiveMeasure

/-!
### Closed-Form Discretization of `(ifac2017A, ifac2017B)`
-/

/-- Exact powers of `ifac2017A = [[1, 2], [0, 2]]`:
`A^k = [[1, 2 * (2^k - 1)], [0, 2^k]]`. -/
lemma ifac2017A_pow (k : ℕ) :
    ifac2017A ^ k = !![(1 : ℝ), 2 * ((2 : ℝ) ^ k - 1); 0, (2 : ℝ) ^ k] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ifac2017A, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    ring

private lemma tsum_pow_div_succ_factorial (x : ℝ) :
    ∑' k : ℕ, x * (((k + 1).factorial : ℝ)⁻¹ * x ^ k) = Real.exp x - 1 := by
  have hhas : HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  have hshift := (hasSum_nat_add_iff' 1).mpr hhas
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hshift
  have hterm : (fun k : ℕ ↦ x * (((k + 1).factorial : ℝ)⁻¹ * x ^ k)) =
      fun k : ℕ ↦ x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    ext k
    rw [pow_succ, div_eq_mul_inv]
    ring
  rw [hterm]
  exact hshift.tsum_eq

/-- Closed-form identity for `m • expc (m • ifac2017A)`. -/
lemma smul_expc_ifac2017A (m : ℝ) :
    m • expc (m • ifac2017A) =
      !![Real.exp m - 1, Real.exp (2 * m) - 2 * Real.exp m + 1;
         0, (Real.exp (2 * m) - 1) / 2] := by
  have hpow : ∀ k : ℕ, (m • ifac2017A) ^ k = (m ^ k) • (ifac2017A ^ k) := fun k ↦ smul_pow m ifac2017A k
  have hsum1 := tsum_pow_div_succ_factorial m
  have hsum2 := tsum_pow_div_succ_factorial (2 * m)
  have hs1 : Summable fun k : ℕ ↦ m * (((k + 1).factorial : ℝ)⁻¹ * m ^ k) := by
    have h := (Real.summable_pow_div_factorial m).comp_injective (add_left_injective 1)
    refine h.congr fun k ↦ ?_
    simp only [Function.comp_apply, pow_succ, div_eq_mul_inv]
    ring
  have hs2 : Summable fun k : ℕ ↦ (2 * m) * (((k + 1).factorial : ℝ)⁻¹ * (2 * m) ^ k) := by
    have h := (Real.summable_pow_div_factorial (2 * m)).comp_injective (add_left_injective 1)
    refine h.congr fun k ↦ ?_
    simp only [Function.comp_apply, pow_succ, div_eq_mul_inv]
    ring
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.smul_apply, smul_eq_mul, expc_apply, hpow,
      ifac2017A_pow, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, mul_one]
    rw [← tsum_mul_left]
    exact hsum1
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply, smul_eq_mul, expc_apply,
      hpow, ifac2017A_pow, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← tsum_mul_left]
    have hsplit : (fun k : ℕ ↦ m * (((k + 1).factorial : ℝ)⁻¹ * (m ^ k * (2 * ((2 : ℝ) ^ k - 1))))) =
        fun k : ℕ ↦ (2 * m) * (((k + 1).factorial : ℝ)⁻¹ * (2 * m) ^ k) -
          2 * (m * (((k + 1).factorial : ℝ)⁻¹ * m ^ k)) := by
      ext k
      rw [mul_pow]
      ring
    rw [hsplit, hs2.tsum_sub (hs1.mul_left 2), hsum2, tsum_mul_left, hsum1]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply, smul_eq_mul, expc_apply,
      hpow, ifac2017A_pow, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, tsum_zero]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.smul_apply, smul_eq_mul, expc_apply, hpow,
      ifac2017A_pow, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [← tsum_mul_left]
    have hsplit : (fun k : ℕ ↦ m * (((k + 1).factorial : ℝ)⁻¹ * (m ^ k * (2 : ℝ) ^ k))) =
        fun k : ℕ ↦ (1 / 2 : ℝ) * ((2 * m) * (((k + 1).factorial : ℝ)⁻¹ * (2 * m) ^ k)) := by
      ext k
      rw [mul_pow]
      ring
    rw [hsplit, tsum_mul_left, hsum2]
    ring

/-- Closed form for `1 + m • sampleHoldA ifac2017A m = exp(m A)`. -/
lemma stsdreStateMat_ifac2017A (m : ℝ) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) + m • sampleHoldA ifac2017A m =
      !![Real.exp m, 2 * Real.exp (2 * m) - 2 * Real.exp m;
         0, Real.exp (2 * m)] := by
  unfold sampleHoldA
  rw [← Matrix.smul_mul, smul_expc_ifac2017A]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ifac2017A]
  ring

/-- Closed form for `m • sampleHoldB ifac2017A ifac2017B m`. -/
lemma stsdreInputMat_ifac2017B (m : ℝ) :
    m • sampleHoldB ifac2017A ifac2017B m =
      !![(1 / 2 : ℝ) * Real.exp (2 * m) - 1 / 2,
         -2 * Real.exp (2 * m) + (14 / 3 : ℝ) * Real.exp m - 8 / 3,
         Real.exp (2 * m) - 1;
         (1 / 4 : ℝ) * (Real.exp (2 * m) - 1),
         -(Real.exp (2 * m) - 1),
         (1 / 2 : ℝ) * (Real.exp (2 * m) - 1)] := by
  unfold sampleHoldB
  rw [← Matrix.smul_mul, smul_expc_ifac2017A]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ifac2017B, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

/-- Helper: any linear combination of `1, exp(m), exp(2m), exp(3m), exp(4m)` is
integrable under `expFiveMeasure`. -/
private lemma integrable_expFive_lincomb (c0 c1 c2 c3 c4 : ℝ) :
    Integrable (fun m : ℝ ↦
      c0 + c1 * Real.exp m + c2 * Real.exp (2 * m) +
        c3 * Real.exp (3 * m) + c4 * Real.exp (4 * m)) expFiveMeasure := by
  have h1 := (expFive_exp_integral (a := 1) (by norm_num)).1
  have h2 := (expFive_exp_integral (a := 2) (by norm_num)).1
  have h3 := (expFive_exp_integral (a := 3) (by norm_num)).1
  have h4 := (expFive_exp_integral (a := 4) (by norm_num)).1
  have h1' : Integrable (fun m : ℝ ↦ Real.exp m) expFiveMeasure := by simpa using h1
  exact ((((integrable_const c0).add (h1'.const_mul c1)).add (h2.const_mul c2)).add
    (h3.const_mul c3)).add (h4.const_mul c4)

/-- Helper: exact integral of a linear combination of `1, exp(m), exp(2m), exp(3m), exp(4m)`
under `expFiveMeasure`. -/
private lemma integral_expFive_lincomb (c0 c1 c2 c3 c4 : ℝ) :
    (∫ m : ℝ, (c0 + c1 * Real.exp m + c2 * Real.exp (2 * m) +
        c3 * Real.exp (3 * m) + c4 * Real.exp (4 * m)) ∂expFiveMeasure) =
      c0 + c1 * (5 / 4) + c2 * (5 / 3) + c3 * (5 / 2) + c4 * 5 := by
  have h1 := expFive_exp_integral (a := 1) (by norm_num)
  have h2 := expFive_exp_integral (a := 2) (by norm_num)
  have h3 := expFive_exp_integral (a := 3) (by norm_num)
  have h4 := expFive_exp_integral (a := 4) (by norm_num)
  have h1' : Integrable (fun m : ℝ ↦ Real.exp m) expFiveMeasure := by simpa using h1.1
  have h1v : ∫ m : ℝ, Real.exp m ∂expFiveMeasure = 5 / 4 := by
    have := h1.2; norm_num at this; simpa using this
  have h2v : ∫ m : ℝ, Real.exp (2 * m) ∂expFiveMeasure = 5 / 3 := by
    have := h2.2; norm_num at this; exact this
  have h3v : ∫ m : ℝ, Real.exp (3 * m) ∂expFiveMeasure = 5 / 2 := by
    have := h3.2; norm_num at this; exact this
  have h4v : ∫ m : ℝ, Real.exp (4 * m) ∂expFiveMeasure = 5 := by
    have := h4.2; norm_num at this; exact this
  have hi0 : Integrable (fun _ : ℝ ↦ c0) expFiveMeasure := integrable_const c0
  have hi1 : Integrable (fun m : ℝ ↦ c1 * Real.exp m) expFiveMeasure := h1'.const_mul c1
  have hi2 : Integrable (fun m : ℝ ↦ c2 * Real.exp (2 * m)) expFiveMeasure := h2.1.const_mul c2
  have hi3 : Integrable (fun m : ℝ ↦ c3 * Real.exp (3 * m)) expFiveMeasure := h3.1.const_mul c3
  have hi4 : Integrable (fun m : ℝ ↦ c4 * Real.exp (4 * m)) expFiveMeasure := h4.1.const_mul c4
  have hi01 : Integrable (fun m : ℝ ↦ c0 + c1 * Real.exp m) expFiveMeasure := hi0.add hi1
  have hi012 : Integrable (fun m : ℝ ↦ c0 + c1 * Real.exp m + c2 * Real.exp (2 * m)) expFiveMeasure := hi01.add hi2
  have hi0123 : Integrable (fun m : ℝ ↦ c0 + c1 * Real.exp m + c2 * Real.exp (2 * m) + c3 * Real.exp (3 * m)) expFiveMeasure := hi012.add hi3
  rw [integral_add hi0123 hi4,
    integral_add hi012 hi3,
    integral_add hi01 hi2,
    integral_add hi0 hi1,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    h1v, h2v, h3v, h4v]
  simp

/-- Helper: product of two combinations of `1, exp(m), exp(2m)` is integrable under `expFiveMeasure`. -/
private lemma integrable_expFive_mul_exp2 (a0 a1 a2 b0 b1 b2 : ℝ) :
    Integrable (fun m : ℝ ↦
      (a0 + a1 * Real.exp m + a2 * Real.exp (2 * m)) *
        (b0 + b1 * Real.exp m + b2 * Real.exp (2 * m))) expFiveMeasure := by
  have h := integrable_expFive_lincomb
    (a0 * b0) (a0 * b1 + a1 * b0) (a0 * b2 + a1 * b1 + a2 * b0)
    (a1 * b2 + a2 * b1) (a2 * b2)
  refine h.congr (Filter.Eventually.of_forall fun m ↦ ?_)
  have he2 : Real.exp m * Real.exp m = Real.exp (2 * m) := by rw [← Real.exp_add]; congr 1; ring
  have he3 : Real.exp m * Real.exp (2 * m) = Real.exp (3 * m) := by rw [← Real.exp_add]; congr 1; ring
  have he4 : Real.exp (2 * m) * Real.exp (2 * m) = Real.exp (4 * m) := by rw [← Real.exp_add]; congr 1; ring
  linear_combination (a1 * b1) * he2.symm + (a1 * b2 + a2 * b1) * he3.symm + (a2 * b2) * he4.symm

/-- `RiccatiMomentsIntegrable` for the Section 5 discretized system under `Exp(5)`. -/
theorem ifac2017_riccatiMomentsIntegrable :
    RiccatiMomentsIntegrable expFivePiMeasure (fun ω : ℕ → ℝ ↦ ω 0)
      (sampleHoldA ifac2017A) (sampleHoldB ifac2017A ifac2017B) := by
  have hPhi_lin : ∀ a b : Fin 2, ∃ c0 c1 c2 : ℝ, ∀ m : ℝ,
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) + m • sampleHoldA ifac2017A m) a b =
        c0 + c1 * Real.exp m + c2 * Real.exp (2 * m) := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact ⟨0, 1, 0, fun m ↦ by rw [stsdreStateMat_ifac2017A]; norm_num⟩
    · exact ⟨0, -2, 2, fun m ↦ by rw [stsdreStateMat_ifac2017A]; simp [Fin.zero_eta, Fin.mk_one]; ring⟩
    · exact ⟨0, 0, 0, fun m ↦ by rw [stsdreStateMat_ifac2017A]; norm_num⟩
    · exact ⟨0, 0, 1, fun m ↦ by rw [stsdreStateMat_ifac2017A]; simp [Fin.mk_one]⟩
  have hGam_lin : ∀ a : Fin 2, ∀ c : Fin 3, ∃ c0 c1 c2 : ℝ, ∀ m : ℝ,
      (m • sampleHoldB ifac2017A ifac2017B m) a c =
        c0 + c1 * Real.exp m + c2 * Real.exp (2 * m) := by
    intro a c
    fin_cases a <;> fin_cases c
    · exact ⟨-1 / 2, 0, 1 / 2, fun m ↦ by rw [stsdreInputMat_ifac2017B]; simp [Fin.zero_eta]; ring⟩
    · exact ⟨-8 / 3, 14 / 3, -2, fun m ↦ by rw [stsdreInputMat_ifac2017B]; simp [Fin.zero_eta, Fin.mk_one]; ring⟩
    · exact ⟨-1, 0, 1, fun m ↦ by rw [stsdreInputMat_ifac2017B]; simp [Fin.zero_eta]; ring⟩
    · exact ⟨-1 / 4, 0, 1 / 4, fun m ↦ by rw [stsdreInputMat_ifac2017B]; simp [Fin.zero_eta, Fin.mk_one]; ring⟩
    · exact ⟨1, 0, -1, fun m ↦ by rw [stsdreInputMat_ifac2017B]; simp [Fin.mk_one]; ring⟩
    · exact ⟨-1 / 2, 0, 1 / 2, fun m ↦ by rw [stsdreInputMat_ifac2017B]; simp [Fin.mk_one]; ring⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i a b j
    obtain ⟨p0, p1, p2, hp⟩ := hPhi_lin a i
    obtain ⟨q0, q1, q2, hq⟩ := hPhi_lin b j
    have h1d : Integrable (fun m : ℝ ↦
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) + m • sampleHoldA ifac2017A m) a i *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) + m • sampleHoldA ifac2017A m) b j) expFiveMeasure :=
      (integrable_expFive_mul_exp2 p0 p1 p2 q0 q1 q2).congr
        (Filter.Eventually.of_forall fun m ↦ by dsimp only; rw [hp m, hq m])
    exact integrable_eval_zero_infinitePi expFiveMeasure h1d
  · intro i a b j
    obtain ⟨p0, p1, p2, hp⟩ := hPhi_lin a i
    obtain ⟨q0, q1, q2, hq⟩ := hGam_lin b j
    have h1d : Integrable (fun m : ℝ ↦
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) + m • sampleHoldA ifac2017A m) a i *
        (m • sampleHoldB ifac2017A ifac2017B m) b j) expFiveMeasure :=
      (integrable_expFive_mul_exp2 p0 p1 p2 q0 q1 q2).congr
        (Filter.Eventually.of_forall fun m ↦ by dsimp only; rw [hp m, hq m])
    exact integrable_eval_zero_infinitePi expFiveMeasure h1d
  · intro i a b j
    obtain ⟨p0, p1, p2, hp⟩ := hGam_lin a i
    obtain ⟨q0, q1, q2, hq⟩ := hGam_lin b j
    have h1d : Integrable (fun m : ℝ ↦
        (m • sampleHoldB ifac2017A ifac2017B m) a i *
        (m • sampleHoldB ifac2017A ifac2017B m) b j) expFiveMeasure :=
      (integrable_expFive_mul_exp2 p0 p1 p2 q0 q1 q2).congr
        (Filter.Eventually.of_forall fun m ↦ by dsimp only; rw [hp m, hq m])
    exact integrable_eval_zero_infinitePi expFiveMeasure h1d

/-!
### Stabilizability Witness `K₀` and Full Application of Theorem 3 to Section 5
-/

/-- Concrete rational stabilizing feedback gain `K₀` for the Section 5 example. -/
noncomputable def ifac2017K0 : Matrix (Fin 3) (Fin 2) ℝ :=
  !![0, 1; -(1 / 2 : ℝ), (1 / 2 : ℝ); -1, -2]

/-- Concrete Lyapunov certificate `P₀ = diag(1, 4) > 0` for `ifac2017K0`. -/
def ifac2017P0 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, 4]

lemma ifac2017P0_posDef : ifac2017P0.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun {x} hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ifac2017P0]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, ifac2017P0,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; apply hx; ext i; fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
    · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1]

lemma ifac2017_closedLoop_mat (m : ℝ) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) + m • sampleHoldA ifac2017A m +
      (m • sampleHoldB ifac2017A ifac2017B m) * ifac2017K0 =
      !![(7 / 3 : ℝ) - (4 / 3 : ℝ) * Real.exp m,
         (1 / 6 : ℝ) + (1 / 3 : ℝ) * Real.exp m - (1 / 2 : ℝ) * Real.exp (2 * m);
         0,
         (5 / 4 : ℝ) - (1 / 4 : ℝ) * Real.exp (2 * m)] := by
  rw [stsdreStateMat_ifac2017A, stsdreInputMat_ifac2017B]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ifac2017K0]
  all_goals ring

/-- **Stabilizability of the Section 5 `Exp(5)` example** (verified via
`paper_theorem_2` using the rational gain `ifac2017K0` and Lyapunov matrix
`ifac2017P0 = diag(1, 4)`). -/
theorem ifac2017_section5_stabilizable :
    IsStaticFeedbackStabilizable expFivePiMeasure (fun ω n ↦ ω n)
      (sampleHoldA ifac2017A) (sampleHoldB ifac2017A ifac2017B) := by
  refine ⟨ifac2017K0, ?_⟩
  have hA := measurable_sampleHoldA ifac2017A
  have hB := measurable_sampleHoldB ifac2017A ifac2017B
  have hAK := measurable_closedLoopMat (sampleHoldA ifac2017A) (sampleHoldB ifac2017A ifac2017B)
    ifac2017K0 hA hB
  have hL2 := hasSquareIntegrableGraininessCoefficient_closedLoop expFivePiMeasure
    (sampleHoldA ifac2017A) (sampleHoldB ifac2017A ifac2017B) ifac2017K0
    isIIDGraininess_expFivePi hA hB ifac2017_riccatiMomentsIntegrable
  have htfae := paper_theorem_2 expFivePiMeasure
    (fun m ↦ sampleHoldA ifac2017A m + sampleHoldB ifac2017A ifac2017B m * ifac2017K0)
    isIIDGraininess_expFivePi hAK hL2
  refine (htfae.out 4 1).mp ?_
  refine ⟨⟨ifac2017P0, ifac2017P0_posDef.isHermitian⟩, ifac2017P0_posDef, ?_⟩
  have hval := lyapSymOp_closedLoop_val expFivePiMeasure
    (sampleHoldA ifac2017A) (sampleHoldB ifac2017A ifac2017B) ifac2017K0
    isIIDGraininess_expFivePi hA hB ifac2017_riccatiMomentsIntegrable
    ⟨ifac2017P0, ifac2017P0_posDef.isHermitian⟩
  change (-(lyapSymOp expFivePiMeasure
    (fun m ↦ sampleHoldA ifac2017A m + sampleHoldB ifac2017A ifac2017B m * ifac2017K0)
    isIIDGraininess_expFivePi hAK hL2 ⟨ifac2017P0, ifac2017P0_posDef.isHermitian⟩).val).PosDef
  rw [hval]
  -- Compute exact rational entries of -(E[C(μ)ᵀ P₀ C(μ)] - P₀)
  have hmat_eq :
      -(expectedRectMatrix expFivePiMeasure (fun ω ↦
          (stsdreStateMat (fun ω' : ℕ → ℝ ↦ ω' 0) (sampleHoldA ifac2017A) ω +
            stsdreInputMat (fun ω' : ℕ → ℝ ↦ ω' 0) (sampleHoldB ifac2017A ifac2017B) ω * ifac2017K0)ᵀ *
          ifac2017P0 *
          (stsdreStateMat (fun ω' : ℕ → ℝ ↦ ω' 0) (sampleHoldA ifac2017A) ω +
            stsdreInputMat (fun ω' : ℕ → ℝ ↦ ω' 0) (sampleHoldB ifac2017A ifac2017B) ω * ifac2017K0)) -
        ifac2017P0) =
      !![(10 / 27 : ℝ), -(7 / 108 : ℝ); -(7 / 108 : ℝ), (19 / 108 : ℝ)] := by
    have hcl_eq : ∀ ω : ℕ → ℝ,
        stsdreStateMat (fun ω' : ℕ → ℝ ↦ ω' 0) (sampleHoldA ifac2017A) ω +
          stsdreInputMat (fun ω' : ℕ → ℝ ↦ ω' 0) (sampleHoldB ifac2017A ifac2017B) ω * ifac2017K0 =
        !![(7 / 3 : ℝ) - (4 / 3 : ℝ) * Real.exp (ω 0),
           (1 / 6 : ℝ) + (1 / 3 : ℝ) * Real.exp (ω 0) - (1 / 2 : ℝ) * Real.exp (2 * ω 0);
           0,
           (5 / 4 : ℝ) - (1 / 4 : ℝ) * Real.exp (2 * ω 0)] :=
      fun ω ↦ ifac2017_closedLoop_mat (ω 0)
    have hint_entry : ∀ (c0 c1 c2 c3 c4 : ℝ),
        (∫ ω : ℕ → ℝ, (c0 + c1 * Real.exp (ω 0) + c2 * Real.exp (2 * ω 0) +
            c3 * Real.exp (3 * ω 0) + c4 * Real.exp (4 * ω 0)) ∂expFivePiMeasure) =
          c0 + c1 * (5 / 4) + c2 * (5 / 3) + c3 * (5 / 2) + c4 * 5 := by
      intro c0 c1 c2 c3 c4
      rw [expFivePiMeasure,
        integral_eval_zero_infinitePi expFiveMeasure
          (integrable_expFive_lincomb c0 c1 c2 c3 c4).aestronglyMeasurable]
      exact integral_expFive_lincomb c0 c1 c2 c3 c4
    have he2 : ∀ m : ℝ, Real.exp m * Real.exp m = Real.exp (2 * m) := fun m ↦ by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : ∀ m : ℝ, Real.exp m * Real.exp (2 * m) = Real.exp (3 * m) := fun m ↦ by
      rw [← Real.exp_add]; congr 1; ring
    have he4 : ∀ m : ℝ, Real.exp (2 * m) * Real.exp (2 * m) = Real.exp (4 * m) := fun m ↦ by
      rw [← Real.exp_add]; congr 1; ring
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.neg_apply, Matrix.sub_apply,
        expectedRectMatrix_apply, hcl_eq, ifac2017P0, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hfn : (fun ω : ℕ → ℝ ↦
          (((7 / 3 - 4 / 3 * Real.exp (ω 0)) * 1 + 0 * 0) * (7 / 3 - 4 / 3 * Real.exp (ω 0)) +
            ((7 / 3 - 4 / 3 * Real.exp (ω 0)) * 0 + 0 * 4) * 0)) =
          fun ω : ℕ → ℝ ↦
            (49 / 9 : ℝ) + -(56 / 9 : ℝ) * Real.exp (ω 0) + (16 / 9 : ℝ) * Real.exp (2 * ω 0) +
              0 * Real.exp (3 * ω 0) + 0 * Real.exp (4 * ω 0) := by
        ext ω; linear_combination (16 / 9 : ℝ) * (he2 (ω 0))
      rw [hfn, hint_entry]
      norm_num
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.neg_apply, Matrix.sub_apply,
        expectedRectMatrix_apply, hcl_eq, ifac2017P0, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hfn : (fun ω : ℕ → ℝ ↦
          (((7 / 3 - 4 / 3 * Real.exp (ω 0)) * 1 + 0 * 0) *
              (1 / 6 + 1 / 3 * Real.exp (ω 0) - 1 / 2 * Real.exp (2 * ω 0)) +
            ((7 / 3 - 4 / 3 * Real.exp (ω 0)) * 0 + 0 * 4) * (5 / 4 - 1 / 4 * Real.exp (2 * ω 0)))) =
          fun ω : ℕ → ℝ ↦
            (7 / 18 : ℝ) + (5 / 9 : ℝ) * Real.exp (ω 0) + -(29 / 18 : ℝ) * Real.exp (2 * ω 0) +
              (2 / 3 : ℝ) * Real.exp (3 * ω 0) + 0 * Real.exp (4 * ω 0) := by
        ext ω
        linear_combination -(4 / 9 : ℝ) * (he2 (ω 0)) + (2 / 3 : ℝ) * (he3 (ω 0))
      rw [hfn, hint_entry]
      norm_num
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.neg_apply, Matrix.sub_apply,
        expectedRectMatrix_apply, hcl_eq, ifac2017P0, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hfn : (fun ω : ℕ → ℝ ↦
          (((1 / 6 + 1 / 3 * Real.exp (ω 0) - 1 / 2 * Real.exp (2 * ω 0)) * 1 +
              (5 / 4 - 1 / 4 * Real.exp (2 * ω 0)) * 0) * (7 / 3 - 4 / 3 * Real.exp (ω 0)) +
            ((1 / 6 + 1 / 3 * Real.exp (ω 0) - 1 / 2 * Real.exp (2 * ω 0)) * 0 +
              (5 / 4 - 1 / 4 * Real.exp (2 * ω 0)) * 4) * 0)) =
          fun ω : ℕ → ℝ ↦
            (7 / 18 : ℝ) + (5 / 9 : ℝ) * Real.exp (ω 0) + -(29 / 18 : ℝ) * Real.exp (2 * ω 0) +
              (2 / 3 : ℝ) * Real.exp (3 * ω 0) + 0 * Real.exp (4 * ω 0) := by
        ext ω
        linear_combination -(4 / 9 : ℝ) * (he2 (ω 0)) + (2 / 3 : ℝ) * (he3 (ω 0))
      rw [hfn, hint_entry]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, Matrix.neg_apply, Matrix.sub_apply,
        expectedRectMatrix_apply, hcl_eq, ifac2017P0, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hfn : (fun ω : ℕ → ℝ ↦
          (((1 / 6 + 1 / 3 * Real.exp (ω 0) - 1 / 2 * Real.exp (2 * ω 0)) * 1 +
              (5 / 4 - 1 / 4 * Real.exp (2 * ω 0)) * 0) *
              (1 / 6 + 1 / 3 * Real.exp (ω 0) - 1 / 2 * Real.exp (2 * ω 0)) +
            ((1 / 6 + 1 / 3 * Real.exp (ω 0) - 1 / 2 * Real.exp (2 * ω 0)) * 0 +
              (5 / 4 - 1 / 4 * Real.exp (2 * ω 0)) * 4) * (5 / 4 - 1 / 4 * Real.exp (2 * ω 0)))) =
          fun ω : ℕ → ℝ ↦
            (226 / 36 : ℝ) + (1 / 9 : ℝ) * Real.exp (ω 0) + -(92 / 36 : ℝ) * Real.exp (2 * ω 0) +
              -(1 / 3 : ℝ) * Real.exp (3 * ω 0) + (1 / 2 : ℝ) * Real.exp (4 * ω 0) := by
        ext ω
        linear_combination (1 / 9 : ℝ) * (he2 (ω 0)) - (1 / 3 : ℝ) * (he3 (ω 0)) +
          (1 / 2 : ℝ) * (he4 (ω 0))
      rw [hfn, hint_entry]
      norm_num
  rw [hmat_eq, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun {x} hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; apply hx; ext i; fin_cases i
      · exact h.1
      · exact h.2
    have hsq :
        x 0 * (10 / 27 * x 0 + -(7 / 108) * x 1) +
        x 1 * (-(7 / 108) * x 0 + 19 / 108 * x 1) =
        (10 / 27 : ℝ) * (x 0 - (7 / 40 : ℝ) * x 1) ^ 2 + (711 / 4320 : ℝ) * x 1 ^ 2 := by ring
    rw [hsq]
    rcases hne with h0 | h1
    · by_cases h1' : x 1 = 0
      · rw [h1']; nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_nonneg (x 0 - (7 / 40 : ℝ) * x 1), sq_pos_of_ne_zero h1']
    · nlinarith [sq_nonneg (x 0 - (7 / 40 : ℝ) * x 1), sq_pos_of_ne_zero h1]

/-- **Section 5 Main Result (IFAC 2017, p. 15430)**:
For the concrete `Exp(5)` stochastic time-scale control system
`x^Δ = sampleHoldA(ifac2017A, μ) x + sampleHoldB(ifac2017A, ifac2017B, μ) u`
with weights `ifac2017Q > 0` and `ifac2017R > 0`:
1. The `μ`-STSDRE sequence `V₀(N)` converges to a positive-definite solution
   `V > 0` of `μ`-STSARE (`V = ℛ(V)`).
2. The optimal feedback gain `K = riccatiGain ... V` yields a mean-square
   exponentially stable closed-loop system.
3. For every initial state `x₀`, the optimal stationary feedback policy
   `u*ⱼ = K *ᵥ xⱼ` is causal and achieves the exact minimum infinite-horizon
   expected cost `x₀ᵀ V x₀` over all causal control policies. -/
theorem ifac2017_section5_optimal_regulator :
    ∃ V : Matrix (Fin 2) (Fin 2) ℝ,
      V.PosDef ∧
      Filter.Tendsto
        (stsdreSeq expFivePiMeasure (fun ω : ℕ → ℝ ↦ ω 0)
          (sampleHoldA ifac2017A) (sampleHoldB ifac2017A ifac2017B) ifac2017Q ifac2017R 0)
        Filter.atTop (nhds V) ∧
      V = riccatiOp expFivePiMeasure (fun ω : ℕ → ℝ ↦ ω 0)
        (sampleHoldA ifac2017A) (sampleHoldB ifac2017A ifac2017B) ifac2017Q ifac2017R V ∧
      let K := riccatiGain expFivePiMeasure (fun ω : ℕ → ℝ ↦ ω 0)
        (sampleHoldA ifac2017A) (sampleHoldB ifac2017A ifac2017B) ifac2017R V
      IsMeanSquareExponentiallyStable expFivePiMeasure
        (closedLoopEvolution (fun ω n ↦ ω n)
          (sampleHoldA ifac2017A) (sampleHoldB ifac2017A ifac2017B) K) ∧
      (∀ x0 : Fin 2 → ℝ,
        let ustar := timeVaryingFeedbackControl (fun ω n ↦ ω n)
          (sampleHoldA ifac2017A) (sampleHoldB ifac2017A ifac2017B) (fun _ ↦ K) x0
        IsCausalPolicy expFivePiMeasure (fun ω n ↦ ω n)
          (sampleHoldA ifac2017A) (sampleHoldB ifac2017A ifac2017B) x0 ustar ∧
        Filter.Tendsto (fun N ↦ finiteHorizonCost expFivePiMeasure (fun ω n ↦ ω n)
          (sampleHoldA ifac2017A) (sampleHoldB ifac2017A ifac2017B)
          ifac2017Q ifac2017R 0 N x0 ustar) Filter.atTop (nhds (dotProduct x0 (V *ᵥ x0))) ∧
        (∀ (u : ℕ → (ℕ → ℝ) → Fin 3 → ℝ) (J : ℝ),
          IsCausalPolicy expFivePiMeasure (fun ω n ↦ ω n)
            (sampleHoldA ifac2017A) (sampleHoldB ifac2017A ifac2017B) x0 u →
          Filter.Tendsto (fun N ↦ finiteHorizonCost expFivePiMeasure (fun ω n ↦ ω n)
            (sampleHoldA ifac2017A) (sampleHoldB ifac2017A ifac2017B)
            ifac2017Q ifac2017R 0 N x0 u) Filter.atTop (nhds J) →
          dotProduct x0 (V *ᵥ x0) ≤ J)) := by
  have hμ_int : Integrable (fun ω : ℕ → ℝ ↦ ω 0) expFivePiMeasure :=
    integrable_eval_zero_infinitePi expFiveMeasure expFive_mean.1
  have hmean_pos : 0 < ∫ ω : ℕ → ℝ, ω 0 ∂expFivePiMeasure := by
    rw [expFivePiMeasure, integral_eval_zero_infinitePi expFiveMeasure expFive_mean.1.aestronglyMeasurable,
      expFive_mean.2]
    norm_num
  exact theorem_3_ifac_causal_optimal expFivePiMeasure
    (sampleHoldA ifac2017A) (sampleHoldB ifac2017A ifac2017B)
    ifac2017Q ifac2017R
    isIIDGraininess_expFivePi
    (measurable_sampleHoldA ifac2017A)
    (measurable_sampleHoldB ifac2017A ifac2017B)
    hμ_int hmean_pos ifac2017Q_posDef ifac2017R_posDef
    ifac2017_riccatiMomentsIntegrable
    ifac2017_section5_stabilizable

end Section5Example

end StochTimeScale
