import StochTimeScale.Theorem32Complete
import StochTimeScale.RanReurings

/-!
# Theorem 4 (Dissertation Theorem 3.5): Ran–Reurings Sufficient Condition

This module formalizes **Theorem 4** of Poulsen, Davis & Gravagne (2019),
*Mean square stability for systems on stochastically generated discrete time
scales* (NAHS 31: 41–55, pp. 51–52), and **Theorem 3.5** of Poulsen (2015,
pp. 63–64):

Let `Ā := 𝔼[μ A(μ)]`, and let `[μ A(μ)]_k` denote the `k`-th column of
`μ A(μ)` (correcting the dissertation's printed phrasing "column of `A(μ)`"),
with `var(v) := Cov(v, v)`. If
1. `spec(Ā) ⊆ ℋ₁`, and
2. `α := ‖∑_{j=0}^∞ (Ā + I)^j ((Ā + I)ᵀ)^j‖_op * ‖∑_k var([μ A(μ)]_k)‖_op < 1`,
then the Ran–Reurings fixed-point operator `T(X) = ∑_j ((Ā + I)ᵀ)^j Π(X) (Ā + I)^j + R`
on `(SymMatrix ι, ‖·‖_tr, ≤_L)` has a unique fixed point `X̂ > 0` solving the
STSALE `S_{A(μ)}(X̂) = -I`, and hence the zero solution of `x^Δ = A(μ) x` is
mean-square exponentially stable.
-/

namespace StochTimeScale

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `k`-th column of the random matrix `μ_0 A(μ_0)` as a random vector. -/
def scaledMatrixCol (graininess : Ω → ℕ → ℝ) (A : ℝ → Matrix ι ι ℝ) (k : ι) :
    Ω → ι → ℝ :=
  fun ω i ↦ ((graininess ω 0) • A (graininess ω 0)) i k

/-- The sum of column auto-covariance matrices
`∑_k var([μ A(μ)]_k) = ∑_k Cov([μ A(μ)]_k, [μ A(μ)]_k)`. -/
noncomputable def sumColumnVariance (P : Measure Ω)
    (graininess : Ω → ℕ → ℝ) (A : ℝ → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ k : ι, crossCovarianceMatrix P (scaledMatrixCol graininess A k)
    (scaledMatrixCol graininess A k)

/-- The transpose Stein Gramian `∑_{j=0}^∞ (F)^j (Fᵀ)^j` appearing in Theorem 4
(with `F = Ā + I`). -/
noncomputable def transposeSteinGramian (F : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑' j : ℕ, F ^ j * F.transpose ^ j

/-- The contraction constant `α` in Theorem 4 / Dissertation Theorem 3.5. -/
noncomputable def ranReuringsAlpha (P : Measure Ω)
    (graininess : Ω → ℕ → ℝ) (A : ℝ → Matrix ι ι ℝ) : ℝ :=
  spectralNorm (transposeSteinGramian (1 + meanScaledMatrix P graininess A)) *
    spectralNorm (sumColumnVariance P graininess A)

omit [DecidableEq ι] in
/-- Each column auto-covariance matrix `Cov([μ A(μ)]_k, [μ A(μ)]_k)` is PSD. -/
lemma crossCovarianceMatrix_self_posSemidef
    (P : Measure Ω) [IsProbabilityMeasure P]
    (u : Ω → ι → ℝ)
    (hu : ∀ i, Integrable (fun ω ↦ u ω i) P)
    (huu : ∀ i j, Integrable (fun ω ↦ u ω i * u ω j) P) :
    (crossCovarianceMatrix P u u).PosSemidef := by
  let v : Ω → ι → ℝ := fun ω i ↦ u ω i - expectedVec P u i
  have hv_pair : ∀ i j, Integrable (fun ω ↦ v ω i * v ω j) P := by
    intro i j
    have hpt : ∀ ω, v ω i * v ω j =
        ((u ω i * u ω j - u ω i * expectedVec P u j) - expectedVec P u i * u ω j) +
          expectedVec P u i * expectedVec P u j := by
      intro ω; dsimp [v]; ring
    have h1 := huu i j
    have h2 := (hu i).mul_const (expectedVec P u j)
    have h3 := (hu j).const_mul (expectedVec P u i)
    have h4 : Integrable (fun _ : Ω ↦ expectedVec P u i * expectedVec P u j) P :=
      integrable_const _
    exact (((h1.sub h2).sub h3).add h4).congr (Eventually.of_forall fun ω ↦ (hpt ω).symm)
  have heq : crossCovarianceMatrix P u u = secondMomentMatrix P v := by
    ext i j
    rfl
  rw [heq]
  exact secondMomentMatrix_posSemidef P v hv_pair

/-- The sum of column variance matrices `∑_k var([μ A(μ)]_k)` is PSD. -/
lemma sumColumnVariance_posSemidef
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A) :
    (sumColumnVariance P graininess A).PosSemidef := by
  have hfin : ∀ s : Finset ι,
      (∑ k ∈ s, crossCovarianceMatrix P (scaledMatrixCol graininess A k)
        (scaledMatrixCol graininess A k)).PosSemidef := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using Matrix.PosSemidef.zero (n := ι) (R := ℝ)
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      refine (crossCovarianceMatrix_self_posSemidef P (scaledMatrixCol graininess A k)
        (fun i ↦ integrable_scaledA_entry_of_hL2 P A hiid hA hL2 0 i k)
        (fun i j ↦ integrable_scaledA_mul_of_hL2 P A hiid hA hL2 0 i k j k)).add ih
  exact hfin Finset.univ

omit [DecidableEq ι] in
/-- Key trace identity on p. 52 of Poulsen, Davis & Gravagne (2019):
for any symmetric `Z`, `tr(Π(Z)) = tr((∑_k var([μ A(μ)]_k)) * Z)`. -/
theorem trace_centeredNoise_eq_trace_sumColumnVariance_mul
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A)
    (Z : SymMatrix ι) :
    ((centeredNoiseSymOp P A hiid hA hL2 Z).val).trace =
      (sumColumnVariance P graininess A * Z.val).trace := by
  let B : Ω → Matrix ι ι ℝ := fun ω ↦ (graininess ω 0) • A (graininess ω 0)
  let Bbar : Matrix ι ι ℝ := expectedMatrix P B
  let D : Ω → Matrix ι ι ℝ := fun ω ↦ B ω - Bbar
  have hZsym : Z.val.transpose = Z.val := (isHermitian_iff_transpose_eq Z.val).mp Z.isHermitian
  have hDD_int : ∀ a b c d, Integrable (fun ω ↦ D ω a b * D ω c d) P := by
    intro a b c d
    have h1 := integrable_scaledA_mul_of_hL2 P A hiid hA hL2 0 a b c d
    have h2 := (integrable_scaledA_entry_of_hL2 P A hiid hA hL2 0 a b).mul_const (Bbar c d)
    have h3 := (integrable_scaledA_entry_of_hL2 P A hiid hA hL2 0 c d).const_mul (Bbar a b)
    have h4 : Integrable (fun _ : Ω ↦ Bbar a b * Bbar c d) P := integrable_const _
    refine (((h1.sub h2).sub h3).add h4).congr (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, D, B, Matrix.sub_apply]
    ring
  have hcol_diag : ∀ k : ι,
      (centeredNoiseSymOp P A hiid hA hL2 Z).val k k =
        (crossCovarianceMatrix P (scaledMatrixCol graininess A k)
          (scaledMatrixCol graininess A k) * Z.val).trace := by
    intro k
    change (∫ ω, ((D ω).transpose * Z.val * D ω) k k ∂P) = _
    have hpt : ∀ ω, ((D ω).transpose * Z.val * D ω) k k =
        ∑ a : ι, ∑ b : ι, Z.val a b * (D ω a k * D ω b k) := by
      intro ω
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      ring
    rw [integral_congr_ae (Eventually.of_forall hpt),
      integral_finsetSum Finset.univ (fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hDD_int a k b k).const_mul (Z.val a b))]
    have hlhs :
        (∑ a : ι, ∫ ω, ∑ b : ι, Z.val a b * (D ω a k * D ω b k) ∂P) =
          ∑ a : ι, ∑ b : ι, Z.val a b * (∫ ω, D ω a k * D ω b k ∂P) := by
      apply Finset.sum_congr rfl; intro a _
      rw [integral_finsetSum Finset.univ (fun b _ ↦ (hDD_int a k b k).const_mul (Z.val a b))]
      apply Finset.sum_congr rfl; intro b _
      exact integral_const_mul (Z.val a b) _
    rw [hlhs]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, crossCovarianceMatrix, Matrix.of_apply]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    have hZab : Z.val b a = Z.val a b := congrArg (fun M : Matrix ι ι ℝ ↦ M a b) hZsym
    rw [hZab, mul_comm]
    rfl
  calc
    ((centeredNoiseSymOp P A hiid hA hL2 Z).val).trace
        = ∑ k : ι, (centeredNoiseSymOp P A hiid hA hL2 Z).val k k := rfl
    _ = ∑ k : ι, (crossCovarianceMatrix P (scaledMatrixCol graininess A k)
          (scaledMatrixCol graininess A k) * Z.val).trace :=
          Finset.sum_congr rfl fun k _ ↦ hcol_diag k
    _ = (∑ k : ι, crossCovarianceMatrix P (scaledMatrixCol graininess A k)
          (scaledMatrixCol graininess A k) * Z.val).trace := by
          rw [Matrix.trace_sum]
    _ = (sumColumnVariance P graininess A * Z.val).trace := by
          rw [sumColumnVariance, Finset.sum_mul]

/-- Spectral radius of `Fᵀ` equals spectral radius of `F` for real matrices. -/
lemma spectralRadius_matrixComplexCLM_transpose (F : Matrix ι ι ℝ) :
    spectralRadius ℂ (matrixComplexCLM F.transpose) =
      spectralRadius ℂ (matrixComplexCLM F) := by
  have hspec : spectrum ℂ (matrixComplexCLM F.transpose) =
      spectrum ℂ (matrixComplexCLM F) := by
    rw [spectrum_matrixComplexCLM, spectrum_matrixComplexCLM]
    have hmap : F.transpose.map Complex.ofReal = (F.map Complex.ofReal).transpose := by
      ext i j; simp
    rw [hmap, Matrix.spectrum_transpose]
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]

/-- If `r(F) < 1`, then the transpose Stein Gramian series
`j ↦ F ^ j * (Fᵀ) ^ j` is summable and its sum `transposeSteinGramian F` is PSD. -/
lemma summable_and_posSemidef_transposeSteinGramian (F : Matrix ι ι ℝ)
    (hF : spectralRadius ℂ (matrixComplexCLM F) < 1) :
    Summable (fun j : ℕ ↦ F ^ j * F.transpose ^ j) ∧
      (transposeSteinGramian F).PosSemidef := by
  have hFt : spectralRadius ℂ (matrixComplexCLM F.transpose) < 1 := by
    rwa [spectralRadius_matrixComplexCLM_transpose]
  have hsum_raw := summable_steinSeries_of_spectralRadius_lt_one F.transpose 1 hFt
  have hsum : Summable (fun j : ℕ ↦ F ^ j * F.transpose ^ j) := by
    simpa [Matrix.transpose_transpose, Matrix.mul_one] using hsum_raw
  have hpsd : (transposeSteinGramian F).PosSemidef := by
    rw [← isPSD_iff_posSemidef]
    have heq : transposeSteinGramian F = steinSeries F.transpose 1 := by
      simp [transposeSteinGramian, steinSeries, Matrix.transpose_transpose]
    rw [heq]
    exact steinSeries_isPSD F.transpose 1
      ((isPSD_iff_posSemidef 1).mpr Matrix.PosSemidef.one) hsum_raw
  exact ⟨hsum, hpsd⟩

/-- Continuous linear map `M ↦ tr(M * B)` on `Matrix ι ι ℝ`. -/
private lemma continuous_trace_mul_right (B : Matrix ι ι ℝ) :
    Continuous fun M : Matrix ι ι ℝ ↦ (M * B).trace := by
  have heq : (fun M : Matrix ι ι ℝ ↦ (M * B).trace) =
      fun M : Matrix ι ι ℝ ↦ ∑ i : ι, ∑ k : ι, M i k * B k i := by
    ext M
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [heq]
  have hsum : ∀ (s : Finset ι) (f : ι → Matrix ι ι ℝ → ℝ),
      (∀ a ∈ s, Continuous (f a)) → Continuous fun M ↦ ∑ a ∈ s, f a M := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
      have h' : (fun M ↦ ∑ b ∈ insert a s, f b M) = fun M ↦ f a M + ∑ b ∈ s, f b M := by
        ext M; simp [Finset.sum_insert ha]
      rw [h']
      exact h1.add h2
  refine hsum Finset.univ _ fun i _ ↦ hsum Finset.univ _ fun k _ ↦ ?_
  have hentry : Continuous fun M : Matrix ι ι ℝ ↦ M i k :=
    (continuous_apply k).comp (continuous_apply i)
  exact hentry.mul continuous_const

/-- Trace commutation with the Stein Gramian series:
if `r(F) < 1`, then `tr(steinSeries F Y) = tr(transposeSteinGramian F * Y)`. -/
lemma trace_steinSeries_eq_trace_transposeSteinGramian_mul
    (F Y : Matrix ι ι ℝ) (hF : spectralRadius ℂ (matrixComplexCLM F) < 1) :
    (steinSeries F Y).trace = (transposeSteinGramian F * Y).trace := by
  have hsumY := summable_steinSeries_of_spectralRadius_lt_one F Y hF
  have hsumG := (summable_and_posSemidef_transposeSteinGramian F hF).1
  rw [steinSeries, trace_tsum_eq_tsum_trace hsumY]
  have hcyclic : ∀ j : ℕ, (F.transpose ^ j * Y * F ^ j).trace =
      ((F ^ j * F.transpose ^ j) * Y).trace := by
    intro j
    rw [Matrix.trace_mul_comm (F.transpose ^ j * Y) (F ^ j), Matrix.mul_assoc]
  simp_rw [hcyclic]
  have hhas : HasSum (fun j : ℕ ↦ ((F ^ j * F.transpose ^ j) * Y).trace)
      ((transposeSteinGramian F) * Y).trace := by
    have hcomp := ((continuous_trace_mul_right Y).tendsto (transposeSteinGramian F)).comp
      (by simpa only [HasSum, SummationFilter.unconditional_filter, transposeSteinGramian]
        using hsumG.hasSum)
    have hfin : ∀ s : Finset ℕ,
        ((∑ j ∈ s, F ^ j * F.transpose ^ j) * Y).trace =
          ∑ j ∈ s, ((F ^ j * F.transpose ^ j) * Y).trace := by
      intro s
      rw [Finset.sum_mul, Matrix.trace_sum]
    simpa only [HasSum, SummationFilter.unconditional_filter, Function.comp_def, hfin] using hcomp
  exact hhas.tsum_eq

/-- **Theorem 4 (Poulsen, Davis & Gravagne 2019, p. 51) / Theorem 3.5 (Poulsen 2015, p. 63)**:
If `spec(Ā) ⊆ ℋ₁` and
`α := ‖∑_{j=0}^∞ (Ā + I)^j ((Ā + I)ᵀ)^j‖_op * ‖∑_k var([μ A(μ)]_k)‖_op < 1`,
then the Ran–Reurings operator `T(X) = (I - ℒ_{Ā})⁻¹(Π(X) + I)` has a unique
positive-definite fixed point `X̂` solving `S_{A(μ)}(X̂) = -I`, and hence the zero
solution of `x^Δ = A(μ) x` is globally mean-square exponentially stable. -/
theorem paper_theorem_4_with_lyapunov_solution
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A)
    (hspec : spectrum ℂ ((meanScaledMatrix P graininess A).map Complex.ofReal) ⊆ hilgerDisc 1)
    (halpha : ranReuringsAlpha P graininess A < 1) :
    (∃ Q : SymMatrix ι, Q.val.PosDef ∧ lyapSymOp P A hiid hA hL2 Q = -SymMatrix.one) ∧
      IsMeanSquareExponentiallyStable P (matrixEvolution graininess A) := by
  let Abar : Matrix ι ι ℝ := meanScaledMatrix P graininess A
  let F : Matrix ι ι ℝ := 1 + Abar
  let L := steinStepOp F
  let PiOp := centeredNoiseSymOp P A hiid hA hL2
  have hF_spec : spectralRadius ℂ (matrixComplexCLM F) < 1 := by
    have h1 := (spectrum_matrix_subset_hilgerDisc_iff_spectralRadius_lt_one Abar zero_lt_one).mp
      hspec
    simpa [F] using h1
  have hL_spec : spectralRadius ℂ (complexifySymOp L) < 1 :=
    (spectralRadius_steinStepOp_lt_one_iff F).mpr hF_spec
  let R_op := neumannSymOp L hL_spec
  let R : SymMatrix ι := R_op SymMatrix.one
  have hR_posDef : R.val.PosDef :=
    (steinStepOp_isPos F).neumannSymOp_posDef hL_spec Matrix.PosDef.one
  have hR_op_pos : IsPosSymOp R_op := (steinStepOp_isPos F).neumannSymOp_isPos hL_spec
  have hPi_pos : IsPosSymOp PiOp := centeredNoiseSymOp_isPos P A hiid hA hL2
  -- Define Ran-Reurings map T(X) = R_op (PiOp X) + R on SymMatrix ι
  let T : SymMatrix ι → SymMatrix ι := fun X ↦ R_op (PiOp X) + R
  let α : ℝ := ranReuringsAlpha P graininess A
  have hα0 : 0 ≤ α := mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _)
  have hT_cont : Continuous T :=
    ((R_op.comp PiOp).continuous_of_finiteDimensional).add continuous_const
  have hT_mono : Monotone T := by
    intro Y X hYX
    have hstep := (hR_op_pos.comp hPi_pos).mono hYX
    rw [SymMatrix.le_iff] at hstep ⊢
    have heq : (T X).val - (T Y).val = (R_op (PiOp X)).val - (R_op (PiOp Y)).val := by
      simp only [T, SymMatrix.add_val]
      abel
    rw [heq]
    exact hstep
  have hbound : ∀ X Y : SymMatrix ι,
      (∃ U : SymMatrix ι, X ≤ U ∧ Y ≤ U) ∨ (∃ L' : SymMatrix ι, L' ≤ X ∧ L' ≤ Y) :=
    fun X Y ↦ Or.inl (SymMatrix.exists_upper_bound X Y)
  have hG_psd : (transposeSteinGramian F).PosSemidef :=
    (summable_and_posSemidef_transposeSteinGramian F hF_spec).2
  have hV_psd : (sumColumnVariance P graininess A).PosSemidef :=
    sumColumnVariance_posSemidef P A hiid hA hL2
  -- Contraction condition on comparable pairs Y ≤ X
  have hT_contract : ∀ X Y : SymMatrix ι, Y ≤ X → dist (T X) (T Y) ≤ α * dist X Y := by
    intro X Y hYX
    let Z : SymMatrix ι := X - Y
    have hZ0 : 0 ≤ Z := by
      rw [SymMatrix.nonneg_iff]
      exact hYX
    have hZ_psd : Z.val.PosSemidef := hYX
    have hPiZ_psd : (PiOp Z).val.PosSemidef := (SymMatrix.nonneg_iff _).mp (hPi_pos Z hZ0)
    have hTdiff : T X - T Y = R_op (PiOp Z) := by
      dsimp only [T, Z]
      rw [map_sub, map_sub]
      abel
    rw [SymMatrix.dist_eq_trace_sub_of_le (hT_mono hYX),
      SymMatrix.dist_eq_trace_sub_of_le hYX]
    have hval_diff : (T X).val - (T Y).val = (R_op (PiOp Z)).val := by
      simpa [SymMatrix.sub_val] using congrArg SymMatrix.val hTdiff
    rw [hval_diff, neumannSymOp_steinStepOp_val F hL_spec (PiOp Z),
      trace_steinSeries_eq_trace_transposeSteinGramian_mul F (PiOp Z).val hF_spec]
    have hstep1 := (lemma_3_10_psd_trace_mul_le hG_psd hPiZ_psd).2
    have hstep2 : ((PiOp Z).val).trace = (sumColumnVariance P graininess A * Z.val).trace :=
      trace_centeredNoise_eq_trace_sumColumnVariance_mul P A hiid hA hL2 Z
    have hstep3 := (lemma_3_10_psd_trace_mul_le hV_psd hZ_psd).2
    calc
      (transposeSteinGramian F * (PiOp Z).val).trace
          ≤ spectralNorm (transposeSteinGramian F) * ((PiOp Z).val).trace := hstep1
      _ = spectralNorm (transposeSteinGramian F) *
            (sumColumnVariance P graininess A * Z.val).trace := by rw [hstep2]
      _ ≤ spectralNorm (transposeSteinGramian F) *
            (spectralNorm (sumColumnVariance P graininess A) * Z.val.trace) :=
          mul_le_mul_of_nonneg_left hstep3 (spectralNorm_nonneg _)
      _ = α * (X.val - Y.val).trace := by dsimp [α, ranReuringsAlpha, F, Abar, Z]; ring
  -- Base point x₀ = 0 satisfies 0 ≤ T(0) = R
  have hx0 : (0 : SymMatrix ι) ≤ T 0 ∨ T 0 ≤ 0 := by
    left
    have hT0 : T 0 = R := by simp [T]
    rw [hT0, SymMatrix.nonneg_iff]
    exact hR_posDef.posSemidef
  -- Apply Theorem 3 (Ran-Reurings)
  obtain ⟨Xhat, ⟨hfix, hconv⟩, _⟩ :=
    theorem_3_4_ran_reurings T α hα0 halpha hT_cont hT_mono hbound hT_contract hx0
  -- Show Xhat ≥ 0 as limit of PSD iterates T^[n] 0, hence Xhat = R_op (PiOp Xhat) + R > 0
  have hiter_nonneg : ∀ n : ℕ, 0 ≤ T^[n] 0 := by
    intro n
    induction n with
    | zero => exact le_refl 0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (by simpa [T, SymMatrix.nonneg_iff] using hR_posDef.posSemidef)
        (hT_mono ih)
  have hXhat_nonneg : 0 ≤ Xhat := by
    rw [SymMatrix.nonneg_iff]
    have hval_tend : Tendsto (fun n : ℕ ↦ (T^[n] 0).val) atTop (𝓝 Xhat.val) :=
      (SymMatrix.continuous_val.tendsto Xhat).comp (hconv 0)
    exact isClosed_setOfPred_posSemidef.mem_of_tendsto hval_tend
      (Eventually.of_forall fun n ↦ (SymMatrix.nonneg_iff _).mp (hiter_nonneg n))
  have hXhat_posDef : Xhat.val.PosDef := by
    have hRPi_psd : (R_op (PiOp Xhat)).val.PosSemidef :=
      (SymMatrix.nonneg_iff _).mp (hR_op_pos (PiOp Xhat) (hPi_pos Xhat hXhat_nonneg))
    have hval_eq : Xhat.val = R.val + (R_op (PiOp Xhat)).val := by
      have h := congrArg SymMatrix.val hfix.symm
      simpa [T, SymMatrix.add_val, add_comm] using h
    rw [hval_eq]
    exact hR_posDef.add_posSemidef hRPi_psd
  -- Fixed point Xhat satisfies S_{A(μ)}(Xhat) = -I
  have hSTSALE : lyapSymOp P A hiid hA hL2 Xhat = -SymMatrix.one := by
    have hR_eq : R_op (PiOp Xhat + SymMatrix.one) = Xhat := by
      rw [map_add]
      exact hfix
    have h1 := congrArg (fun Z : SymMatrix ι ↦ (1 - L) Z) hR_eq
    have hleft : (1 - L) (R_op (PiOp Xhat + SymMatrix.one)) = PiOp Xhat + SymMatrix.one :=
      LinearMap.congr_fun (one_sub_comp_neumannSymOp L hL_spec) (PiOp Xhat + SymMatrix.one)
    rw [hleft] at h1
    simp only [LinearMap.sub_apply, one_apply_eq_self] at h1
    -- h1 : PiOp Xhat + one = Xhat - L Xhat
    have hdecomp := LinearMap.congr_fun
      (lyapStepSymOp_eq_steinStepOp_add_centeredNoise P A hiid hA hL2) Xhat
    -- hdecomp : Xhat + S Xhat = L Xhat + PiOp Xhat
    simp only [lyapStepSymOp, LinearMap.add_apply, one_apply_eq_self] at hdecomp
    have hS_eq : lyapSymOp P A hiid hA hL2 Xhat = (L Xhat + PiOp Xhat) - Xhat := by
      calc
        lyapSymOp P A hiid hA hL2 Xhat
            = (Xhat + lyapSymOp P A hiid hA hL2 Xhat) - Xhat := by abel
        _ = (L Xhat + PiOp Xhat) - Xhat := by rw [hdecomp]
    rw [hS_eq]
    calc
      (L Xhat + PiOp Xhat) - Xhat
          = PiOp Xhat - (Xhat - L Xhat) := by abel
      _ = PiOp Xhat - (PiOp Xhat + SymMatrix.one) := by rw [← h1]
      _ = -SymMatrix.one := by abel
  -- Conclude mean-square exponential stability via Theorem 2 `(iv) → (ii)`
  have hthm2 := paper_theorem_2 P A hiid hA hL2
  have hiv : ∃ Q : SymMatrix ι, Q.val.PosDef ∧ (-(lyapSymOp P A hiid hA hL2 Q)).val.PosDef := by
    refine ⟨Xhat, hXhat_posDef, ?_⟩
    rw [hSTSALE, neg_neg]
    exact Matrix.PosDef.one
  have hii : IsMeanSquareExponentiallyStable P (matrixEvolution graininess A) :=
    (hthm2.out 4 2).mp hiv
  exact ⟨⟨Xhat, hXhat_posDef, hSTSALE⟩, hii⟩

/-- **Theorem 4 (Poulsen, Davis & Gravagne 2019, p. 51) / Theorem 3.5 (Poulsen 2015, p. 63)**:
Mean-square exponential stability under `spec(Ā) ⊆ ℋ₁` and `α < 1`. -/
theorem paper_theorem_4
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A)
    (hspec : spectrum ℂ ((meanScaledMatrix P graininess A).map Complex.ofReal) ⊆ hilgerDisc 1)
    (halpha : ranReuringsAlpha P graininess A < 1) :
    IsMeanSquareExponentiallyStable P (matrixEvolution graininess A) :=
  (paper_theorem_4_with_lyapunov_solution P A hiid hA hL2 hspec halpha).2

/-- Alias matching the dissertation numbering (Theorem 3.5, Poulsen 2015). -/
abbrev theorem_3_5 := @paper_theorem_4

end StochTimeScale
