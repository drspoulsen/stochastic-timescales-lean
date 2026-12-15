import StochTimeScale.Chapter2
import StochTimeScale.Chapter5
import StochTimeScale.RanReurings
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Spectral Norm, Trace Norm, Symmetric Matrices, Lemma 1, and Lemma 8

This module provides the finite-dimensional matrix-analysis foundation for
Poulsen, Davis & Gravagne (2019), *Mean square stability for systems on
stochastically generated discrete time scales* (NAHS 31: 41–55), and Chapter 3
of Poulsen (2015):

1. **PSD / PD bridges** (`isPSD_iff_posSemidef`, `posDef_exists_bounds`):
   Connects `RanReurings.IsPSD` / `LoewnerLE` to Mathlib's `Matrix.PosSemidef`
   and `Matrix.PosDef`, and extracts explicit quadratic-form constants
   `c₁ I ≤ P ≤ c₂ I` from `P.PosDef`.
2. **Spectral norm** (`spectralNorm`):
   The operator norm induced by the Euclidean 2-norm on `ℝ^n`, defined via
   `Matrix.toEuclideanCLM` so it never conflicts with `Matrix`'s default
   product topology. Includes unitary invariance, diagonal/Hermitian eigenvalue
   characterization, and `‖X‖_op ≤ tr(X) ≤ n ‖X‖_op` for PSD `X`.
3. **Lemma 8 / Dissertation Lemma 3.10 (Ran–Reurings)** (`paper_lemma_8`,
   `lemma_3_10_psd_trace_mul_le`):
   For PSD `A, B`, `0 ≤ tr(A B) ≤ ‖A‖_op tr(B)`.
4. **Symmetric matrix space `SymMatrix ι` (`H(n)`)**:
   Equipped with the trace norm `‖A‖_tr = ∑ i, |λ_i(A)|` (proved to be a norm
   via its variational dual characterization, giving a finite-dimensional
   `NormedSpace ℝ` and hence `CompleteSpace`), together with the Loewner
   `PartialOrder` where every pair admits upper and lower bounds.
5. **Lemma 1 (Damm)** (`paper_lemma_1_stable`, `paper_lemma_1_asymptoticallyStable`,
   `paper_lemma_1_globallyAsymptoticallyStable`, `paper_lemma_1_exponentiallyStable`):
   Full equivalence between mean-square stability (both Euclidean and sup-norm)
   and second-moment stability (in the spectral norm).
6. **Hilger-disc inclusion remark** (`hilgerDisc_muMax_subset_meanSquare`):
   `ℋ_{μ_max} ⊆ ℋ_{𝔼[μ²]/𝔼[μ]}` when `0 ≤ μ ≤ μ_max` a.e.
-/

namespace StochTimeScale

open MeasureTheory Filter Topology
open scoped Matrix RealInnerProductSpace

section PSDBridge

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- On real matrices, `Matrix.IsHermitian` is symmetry `Mᵀ = M`. -/
lemma isHermitian_iff_transpose_eq (M : Matrix ι ι ℝ) :
    M.IsHermitian ↔ M.transpose = M := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

omit [Fintype ι] in
/-- Real scalar multiple of a symmetric real matrix is symmetric. -/
lemma isHermitian_smul_real {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (r : ℝ) :
    (r • M).IsHermitian := by
  rw [isHermitian_iff_transpose_eq] at hM ⊢
  rw [Matrix.transpose_smul, hM]

/-- `RanReurings.IsPSD` coincides with Mathlib's `Matrix.PosSemidef` on real
finite matrices. -/
theorem isPSD_iff_posSemidef (M : Matrix ι ι ℝ) :
    IsPSD M ↔ M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  simp [IsPSD, Matrix.IsSymm]

/-- `LoewnerLE Y X` coincides with `(X - Y).PosSemidef`. -/
theorem loewnerLE_iff_posSemidef (Y X : Matrix ι ι ℝ) :
    LoewnerLE Y X ↔ (X - Y).PosSemidef :=
  isPSD_iff_posSemidef (X - Y)

/-- A positive definite matrix `P` satisfies `c₁ ‖v‖₂² ≤ vᵀ P v ≤ c₂ ‖v‖₂²`
for explicit constants `0 < c₁ ≤ c₂`. -/
theorem posDef_exists_bounds [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      (∀ v : ι → ℝ, c₁ * (∑ i : ι, v i ^ 2) ≤ dotProduct v (P *ᵥ v)) ∧
      (∀ v : ι → ℝ, dotProduct v (P *ᵥ v) ≤ c₂ * (∑ i : ι, v i ^ 2)) := by
  by_cases hne : Nonempty ι
  · classical
    let s : Finset ℝ := Finset.univ.image hP.isHermitian.eigenvalues
    have hs : s.Nonempty := (Finset.univ_nonempty_iff.mpr hne).image _
    let c₁ : ℝ := s.min' hs
    let c₂ : ℝ := s.max' hs
    have hc₁_pos : 0 < c₁ := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
      change 0 < s.min' hs
      rw [← hi]
      exact hP.eigenvalues_pos i
    have hc₁_le : ∀ i : ι, c₁ ≤ hP.isHermitian.eigenvalues i := fun i ↦
      Finset.min'_le s _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hc₂_ge : ∀ i : ι, hP.isHermitian.eigenvalues i ≤ c₂ := fun i ↦
      Finset.le_max' s _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hc₂_pos : 0 < c₂ := by
      obtain ⟨i₀⟩ := hne
      exact lt_of_lt_of_le hc₁_pos ((hc₁_le i₀).trans (hc₂_ge i₀))
    have hdiag_quad : ∀ v : ι → ℝ,
        dotProduct v (P *ᵥ v) =
          ∑ i : ι, hP.isHermitian.eigenvalues i *
            (((star (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)) *ᵥ v) i) ^ 2 := by
      intro v
      let U : Matrix ι ι ℝ := hP.isHermitian.eigenvectorUnitary
      let w : ι → ℝ := (star U) *ᵥ v
      have hspec : P = U * Matrix.diagonal hP.isHermitian.eigenvalues * star U := by
        simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using
          hP.isHermitian.spectral_theorem
      have hquad : dotProduct v (P *ᵥ v) =
          dotProduct w (Matrix.diagonal hP.isHermitian.eigenvalues *ᵥ w) := by
        conv_lhs => rw [hspec]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
        have hUstar : star U = U.transpose := rfl
        rw [← Matrix.mulVec_transpose]
        have hUw : U.transpose *ᵥ v = w := by simp [w, hUstar]
        rw [hUw]
      rw [hquad]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hnorm_w : ∀ v : ι → ℝ,
        (∑ i : ι,
          (((star (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)) *ᵥ v) i) ^ 2) =
          ∑ i : ι, v i ^ 2 := by
      intro v
      let U : Matrix ι ι ℝ := hP.isHermitian.eigenvectorUnitary
      have hUstar : star U = U.transpose := rfl
      have hdot : dotProduct ((star U) *ᵥ v) ((star U) *ᵥ v) = dotProduct v v := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec]
        have hUU : U * star U = 1 :=
          Unitary.coe_mul_star_self hP.isHermitian.eigenvectorUnitary
        have htrans : (star U).transpose = U := by
          rw [hUstar, Matrix.transpose_transpose]
        rw [htrans, hUU, Matrix.vecMul_one]
      simpa only [dotProduct, pow_two] using hdot
    refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, ?_, ?_⟩
    · intro v
      rw [hdiag_quad v, ← hnorm_w v, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hc₁_le i) (sq_nonneg _)
    · intro v
      rw [hdiag_quad v, ← hnorm_w v, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hc₂_ge i) (sq_nonneg _)
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_, ?_⟩ <;> intro v <;> simp [dotProduct]

/-- If `-S` is positive definite, there exists `c₃ > 0` with
`vᵀ S v ≤ -c₃ ‖v‖₂²` for all `v`. -/
theorem neg_posDef_exists_bound [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : (-S).PosDef) :
    ∃ c₃ : ℝ, 0 < c₃ ∧
      ∀ v : ι → ℝ, dotProduct v (S *ᵥ v) ≤ -c₃ * (∑ i : ι, v i ^ 2) := by
  obtain ⟨c₁, _, hc₁, _, hlow, _⟩ := posDef_exists_bounds hS
  refine ⟨c₁, hc₁, fun v ↦ ?_⟩
  have h := hlow v
  simp only [Matrix.neg_mulVec, dotProduct_neg] at h
  linarith

end PSDBridge

section SpectralNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The spectral norm (induced Euclidean 2-norm) of a square real matrix,
defined through `Matrix.toEuclideanCLM`. -/
noncomputable def spectralNorm (A : Matrix ι ι ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A‖

theorem spectralNorm_nonneg (A : Matrix ι ι ℝ) : 0 ≤ spectralNorm A :=
  norm_nonneg _

@[simp]
theorem spectralNorm_zero : spectralNorm (0 : Matrix ι ι ℝ) = 0 := by
  simp [spectralNorm]

theorem spectralNorm_neg (A : Matrix ι ι ℝ) : spectralNorm (-A) = spectralNorm A := by
  simp [spectralNorm]

theorem spectralNorm_add_le (A B : Matrix ι ι ℝ) :
    spectralNorm (A + B) ≤ spectralNorm A + spectralNorm B := by
  simpa [spectralNorm] using
    norm_add_le (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B)

theorem spectralNorm_smul (r : ℝ) (A : Matrix ι ι ℝ) :
    spectralNorm (r • A) = |r| * spectralNorm A := by
  simpa [spectralNorm, Real.norm_eq_abs] using
    norm_smul r (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A)

theorem spectralNorm_mul_le (A B : Matrix ι ι ℝ) :
    spectralNorm (A * B) ≤ spectralNorm A * spectralNorm B := by
  simpa [spectralNorm, map_mul] using
    norm_mul_le
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B)

theorem spectralNorm_transpose (A : Matrix ι ι ℝ) :
    spectralNorm A.transpose = spectralNorm A := by
  have hstar : A.transpose = star A := rfl
  rw [spectralNorm, spectralNorm, hstar, map_star]
  exact ContinuousLinearMap.adjoint.norm_map _

theorem spectralNorm_eq_zero_iff (A : Matrix ι ι ℝ) :
    spectralNorm A = 0 ↔ A = 0 := by
  simp [spectralNorm]

theorem spectralNorm_mulVec_le (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ spectralNorm A * ‖WithLp.toLp 2 v‖ := by
  have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A).le_opNorm (WithLp.toLp 2 v)
  simpa [spectralNorm, Matrix.toEuclideanCLM_toLp] using h

theorem abs_dotProduct_mulVec_le_spectralNorm (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    |dotProduct u (A *ᵥ v)| ≤
      spectralNorm A * Real.sqrt (∑ i : ι, u i ^ 2) * Real.sqrt (∑ i : ι, v i ^ 2) := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hx : ‖x‖ = Real.sqrt (∑ i : ι, u i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [x, Real.norm_eq_abs]
  have hy : ‖y‖ = Real.sqrt (∑ i : ι, v i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [y, Real.norm_eq_abs]
  have hinner : ⟪x, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A y⟫ = dotProduct u (A *ᵥ v) := by
    simpa [x, y] using Matrix.inner_toEuclideanCLM A x y
  rw [← hinner]
  calc
    |⟪x, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A y⟫|
        ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (spectralNorm A * ‖y‖) :=
        mul_le_mul_of_nonneg_left
          ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A).le_opNorm y) (norm_nonneg x)
    _ = spectralNorm A * Real.sqrt (∑ i : ι, u i ^ 2) * Real.sqrt (∑ i : ι, v i ^ 2) := by
        rw [hx, hy]; ring

theorem abs_quadForm_le_spectralNorm (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    |dotProduct v (A *ᵥ v)| ≤ spectralNorm A * (∑ i : ι, v i ^ 2) := by
  have h := abs_dotProduct_mulVec_le_spectralNorm A v v
  have hsq :
      Real.sqrt (∑ i : ι, v i ^ 2) * Real.sqrt (∑ i : ι, v i ^ 2) = ∑ i : ι, v i ^ 2 :=
    Real.mul_self_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i))
  calc
    |dotProduct v (A *ᵥ v)|
        ≤ spectralNorm A * Real.sqrt (∑ i : ι, v i ^ 2) * Real.sqrt (∑ i : ι, v i ^ 2) := h
    _ = spectralNorm A * (Real.sqrt (∑ i : ι, v i ^ 2) * Real.sqrt (∑ i : ι, v i ^ 2)) := by
        ring
    _ = spectralNorm A * (∑ i : ι, v i ^ 2) := by rw [hsq]

/-- For an orthogonal matrix `U`, `‖U‖_op ≤ 1`. -/
lemma spectralNorm_unitary_le_one (U : Matrix.unitaryGroup ι ℝ) :
    spectralNorm (U : Matrix ι ι ℝ) ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (U : Matrix ι ι ℝ) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have h1 :
        ⟪Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (U : Matrix ι ι ℝ) x,
          Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (U : Matrix ι ι ℝ) x⟫ =
          dotProduct ((U : Matrix ι ι ℝ) *ᵥ x.ofLp) ((U : Matrix ι ι ℝ) *ᵥ x.ofLp) := by
      simpa using Matrix.inner_toEuclideanCLM (U : Matrix ι ι ℝ)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (U : Matrix ι ι ℝ) x) x
    have h2 : ⟪x, x⟫ = dotProduct x.ofLp x.ofLp := by
      simpa [Matrix.one_mulVec] using Matrix.inner_toEuclideanCLM (1 : Matrix ι ι ℝ) x x
    rw [h1, h2, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec]
    have hUU : (U : Matrix ι ι ℝ).transpose * (U : Matrix ι ι ℝ) = 1 :=
      Unitary.coe_star_mul_self U
    rw [hUU, Matrix.vecMul_one]
  exact le_of_eq (by nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (U : Matrix ι ι ℝ) x), norm_nonneg x])

/-- Orthogonal conjugation preserves the spectral norm. -/
theorem spectralNorm_unitary_conj (U : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    spectralNorm ((U : Matrix ι ι ℝ) * A * star (U : Matrix ι ι ℝ)) = spectralNorm A := by
  apply le_antisymm
  · calc
      spectralNorm ((U : Matrix ι ι ℝ) * A * star (U : Matrix ι ι ℝ))
          ≤ spectralNorm ((U : Matrix ι ι ℝ) * A) * spectralNorm (star (U : Matrix ι ι ℝ)) :=
            spectralNorm_mul_le _ _
      _ ≤ (spectralNorm (U : Matrix ι ι ℝ) * spectralNorm A) *
            spectralNorm (star (U : Matrix ι ι ℝ)) :=
            mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) (spectralNorm_nonneg _)
      _ ≤ (1 * spectralNorm A) * 1 := by
            have h1 := spectralNorm_unitary_le_one U
            have h2 := spectralNorm_unitary_le_one (star U)
            exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (spectralNorm_nonneg _))
              h2 (spectralNorm_nonneg _) (mul_nonneg zero_le_one (spectralNorm_nonneg _))
      _ = spectralNorm A := by ring
  · have hinv :
        A = star (U : Matrix ι ι ℝ) * ((U : Matrix ι ι ℝ) * A * star (U : Matrix ι ι ℝ)) *
          (U : Matrix ι ι ℝ) := by
      have h1 : star (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ) = 1 := Unitary.coe_star_mul_self U
      calc
        A = 1 * A * 1 := by simp
        _ = (star (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)) * A *
              (star (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)) := by rw [h1]
        _ = star (U : Matrix ι ι ℝ) * ((U : Matrix ι ι ℝ) * A * star (U : Matrix ι ι ℝ)) *
              (U : Matrix ι ι ℝ) := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hinv]
    calc
      spectralNorm (star (U : Matrix ι ι ℝ) * ((U : Matrix ι ι ℝ) * A * star (U : Matrix ι ι ℝ)) *
            (U : Matrix ι ι ℝ))
          ≤ spectralNorm (star (U : Matrix ι ι ℝ) *
              ((U : Matrix ι ι ℝ) * A * star (U : Matrix ι ι ℝ))) *
              spectralNorm (U : Matrix ι ι ℝ) := spectralNorm_mul_le _ _
      _ ≤ (spectralNorm (star (U : Matrix ι ι ℝ)) *
            spectralNorm ((U : Matrix ι ι ℝ) * A * star (U : Matrix ι ι ℝ))) *
            spectralNorm (U : Matrix ι ι ℝ) :=
            mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) (spectralNorm_nonneg _)
      _ ≤ (1 * spectralNorm ((U : Matrix ι ι ℝ) * A * star (U : Matrix ι ι ℝ))) * 1 := by
            have h1 := spectralNorm_unitary_le_one (star U)
            have h2 := spectralNorm_unitary_le_one U
            exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (spectralNorm_nonneg _))
              h2 (spectralNorm_nonneg _) (mul_nonneg zero_le_one (spectralNorm_nonneg _))
      _ = spectralNorm ((U : Matrix ι ι ℝ) * A * star (U : Matrix ι ι ℝ)) := by ring

/-- The spectral norm of a diagonal matrix is the sup norm of its diagonal. -/
theorem spectralNorm_diagonal (v : ι → ℝ) :
    spectralNorm (Matrix.diagonal v) = ‖v‖ := by
  let _ := Matrix.instL2OpNormedAddCommGroup (m := ι) (n := ι) (𝕜 := ℝ)
  simp [spectralNorm, Matrix.l2_opNorm_toEuclideanCLM]

/-- For a symmetric matrix `A`, the spectral norm equals the sup norm of its
eigenvalues. -/
theorem spectralNorm_eq_pi_norm_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    spectralNorm A = ‖hA.eigenvalues‖ := by
  have hspec :
      A = (hA.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal hA.eigenvalues *
        star (hA.eigenvectorUnitary : Matrix ι ι ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  conv_lhs => rw [hspec]
  rw [spectralNorm_unitary_conj, spectralNorm_diagonal]

/-- Every eigenvalue of a symmetric matrix is bounded in absolute value by its
spectral norm. -/
theorem abs_eigenvalue_le_spectralNorm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    |hA.eigenvalues i| ≤ spectralNorm A := by
  rw [spectralNorm_eq_pi_norm_eigenvalues hA]
  simpa [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues i

/-- For a PSD matrix `A`, `‖A‖_op ≤ tr(A)`. -/
theorem spectralNorm_le_trace_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    spectralNorm A ≤ A.trace := by
  rw [spectralNorm_eq_pi_norm_eigenvalues hA.isHermitian,
    hA.isHermitian.trace_eq_sum_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg
    (Finset.sum_nonneg fun i _ ↦ hA.eigenvalues_nonneg i)).mpr fun i ↦ ?_
  have hi : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
  rw [Real.norm_eq_abs, abs_of_nonneg hi]
  exact Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- For a PSD matrix `A`, `tr(A) ≤ n ‖A‖_op`. -/
theorem trace_le_card_mul_spectralNorm_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    A.trace ≤ (Fintype.card ι : ℝ) * spectralNorm A := by
  rw [hA.isHermitian.trace_eq_sum_eigenvalues]
  calc
    ∑ i : ι, hA.isHermitian.eigenvalues i
        ≤ ∑ _i : ι, spectralNorm A := Finset.sum_le_sum fun i _ ↦
          (le_abs_self _).trans (abs_eigenvalue_le_spectralNorm hA.isHermitian i)
    _ = (Fintype.card ι : ℝ) * spectralNorm A := by simp [nsmul_eq_mul]

/-- Entrywise bound `|A i j| ≤ spectralNorm A`. -/
theorem abs_entry_le_spectralNorm (A : Matrix ι ι ℝ) (i j : ι) :
    |A i j| ≤ spectralNorm A := by
  have h := abs_dotProduct_mulVec_le_spectralNorm A (Pi.single i 1) (Pi.single j 1)
  have hdot : dotProduct (Pi.single i (1 : ℝ)) (A *ᵥ Pi.single j 1) = A i j := by
    simp
  have hsum : ∀ k : ι, (∑ l : ι, ((Pi.single k (1 : ℝ) : ι → ℝ) l) ^ 2) = 1 := by
    intro k
    simp [Pi.single_apply]
  rw [hdot, hsum i, hsum j, Real.sqrt_one, mul_one, mul_one] at h
  exact h

/-- **Lemma 8 (Ran–Reurings [49]) / Dissertation Lemma 3.10**
(Poulsen et al. 2019, p. 51; Poulsen 2015, p. 62):
If `A ≥ 0` and `B ≥ 0` are positive semi-definite `n × n` real matrices, then
`0 ≤ tr(A B) ≤ ‖A‖_op tr(B)`. -/
theorem lemma_3_10_psd_trace_mul_le {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace ∧ (A * B).trace ≤ spectralNorm A * B.trace := by
  let U : Matrix ι ι ℝ := hA.isHermitian.eigenvectorUnitary
  let C : Matrix ι ι ℝ := star U * B * U
  have hspec : A = U * Matrix.diagonal hA.isHermitian.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hA.isHermitian.spectral_theorem
  have hC_psd : C.PosSemidef := by
    rw [← isPSD_iff_posSemidef] at hB ⊢
    exact isPSD_conjTranspose_mul_self hB
  have hC_diag_nonneg : ∀ i : ι, 0 ≤ C i i := by
    intro i
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC_psd).2 (Pi.single i 1)
    simpa [Matrix.mulVec_single_one, dotProduct_single] using hq
  have htr_C : C.trace = B.trace := by
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
    calc
      (star U * B * U).trace = (U * (star U * B)).trace := by
        rw [Matrix.trace_mul_comm]
      _ = ((U * star U) * B).trace := by rw [Matrix.mul_assoc]
      _ = B.trace := by rw [hUU, Matrix.one_mul]
  have htr_AB : (A * B).trace = ∑ i : ι, hA.isHermitian.eigenvalues i * C i i := by
    calc
      (A * B).trace = (U * Matrix.diagonal hA.isHermitian.eigenvalues * star U * B).trace := by
        conv_lhs => rw [hspec]
      _ = (U * (Matrix.diagonal hA.isHermitian.eigenvalues * star U * B)).trace := by
        simp only [Matrix.mul_assoc]
      _ = ((Matrix.diagonal hA.isHermitian.eigenvalues * star U * B) * U).trace := by
        rw [Matrix.trace_mul_comm]
      _ = (Matrix.diagonal hA.isHermitian.eigenvalues * C).trace := by
        simp only [C, Matrix.mul_assoc]
      _ = ∑ i : ι, hA.isHermitian.eigenvalues i * C i i := by
        simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  rw [htr_AB]
  refine ⟨?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hA.eigenvalues_nonneg i) (hC_diag_nonneg i)
  · calc
      ∑ i : ι, hA.isHermitian.eigenvalues i * C i i
          ≤ ∑ i : ι, spectralNorm A * C i i := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right
              ((le_abs_self _).trans (abs_eigenvalue_le_spectralNorm hA.isHermitian i))
              (hC_diag_nonneg i)
      _ = spectralNorm A * ∑ i : ι, C i i := (Finset.mul_sum _ _ _).symm
      _ = spectralNorm A * C.trace := rfl
      _ = spectralNorm A * B.trace := by rw [htr_C]

/-- Alias matching the numbering in Poulsen, Davis & Gravagne (2019), Lemma 8. -/
abbrev paper_lemma_8 := @lemma_3_10_psd_trace_mul_le

/-- `IsPSD` version of Lemma 8 / Lemma 3.10 for convenience with `RanReurings.lean`. -/
theorem trace_mul_nonneg_and_le_of_isPSD {A B : Matrix ι ι ℝ}
    (hA : IsPSD A) (hB : IsPSD B) :
    0 ≤ (A * B).trace ∧ (A * B).trace ≤ spectralNorm A * B.trace :=
  lemma_3_10_psd_trace_mul_le ((isPSD_iff_posSemidef A).mp hA) ((isPSD_iff_posSemidef B).mp hB)

end SpectralNorm

section TraceNormAndSymMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trace (nuclear / Schatten-1) norm of a symmetric matrix `A`, defined as
the sum of the absolute values of its eigenvalues (which equal its singular
values). -/
noncomputable def traceNorm (A : Matrix ι ι ℝ) (hA : A.IsHermitian) : ℝ :=
  ∑ i : ι, |hA.eigenvalues i|

theorem traceNorm_nonneg {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    0 ≤ traceNorm A hA :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem traceNorm_eq_trace_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    traceNorm A hA.isHermitian = A.trace := by
  unfold traceNorm
  rw [hA.isHermitian.trace_eq_sum_eigenvalues]
  exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hA.eigenvalues_nonneg i)

theorem traceNorm_eq_zero_iff {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    traceNorm A hA = 0 ↔ A = 0 := by
  rw [traceNorm, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg _)]
  constructor
  · intro h
    rw [← hA.eigenvalues_eq_zero_iff]
    ext i
    exact abs_eq_zero.mp (h i (Finset.mem_univ i))
  · intro h i _
    have h0 : hA.eigenvalues = 0 := hA.eigenvalues_eq_zero_iff.mpr h
    simp [h0]

/-- Variational upper bound: `tr(S A) ≤ ‖A‖_tr` for any matrix `S` with
`‖S‖_op ≤ 1`. -/
theorem trace_mul_le_traceNorm {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {S : Matrix ι ι ℝ} (hS : spectralNorm S ≤ 1) :
    (S * A).trace ≤ traceNorm A hA := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let C : Matrix ι ι ℝ := star U * S * U
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hC_norm : spectralNorm C ≤ 1 := by
    have hstarU : star (star U) = U := by simp
    have h := spectralNorm_unitary_conj (star hA.eigenvectorUnitary) S
    simpa [C, hstarU] using h.trans_le hS
  have htr : (S * A).trace = ∑ i : ι, C i i * hA.eigenvalues i := by
    calc
      (S * A).trace = (S * (U * Matrix.diagonal hA.eigenvalues * star U)).trace := by
        conv_lhs => rw [hspec]
      _ = ((S * U * Matrix.diagonal hA.eigenvalues) * star U).trace := by
        simp only [Matrix.mul_assoc]
      _ = (star U * (S * U * Matrix.diagonal hA.eigenvalues)).trace := by
        rw [Matrix.trace_mul_comm]
      _ = (C * Matrix.diagonal hA.eigenvalues).trace := by
        simp only [C, Matrix.mul_assoc]
      _ = ∑ i : ι, C i i * hA.eigenvalues i := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  rw [htr, traceNorm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    C i i * hA.eigenvalues i ≤ |C i i * hA.eigenvalues i| := le_abs_self _
    _ = |C i i| * |hA.eigenvalues i| := abs_mul _ _
    _ ≤ 1 * |hA.eigenvalues i| :=
      mul_le_mul_of_nonneg_right ((abs_entry_le_spectralNorm C i i).trans hC_norm) (abs_nonneg _)
    _ = |hA.eigenvalues i| := one_mul _

/-- Variational attainment: there exists a symmetric matrix `S₀` with
`‖S₀‖_op ≤ 1` achieving `tr(S₀ A) = ‖A‖_tr`. -/
theorem exists_spectralNorm_le_one_trace_mul_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ S₀ : Matrix ι ι ℝ, spectralNorm S₀ ≤ 1 ∧ (S₀ * A).trace = traceNorm A hA := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let sgn : ι → ℝ := fun i ↦ if 0 ≤ hA.eigenvalues i then 1 else -1
  let S₀ : Matrix ι ι ℝ := U * Matrix.diagonal sgn * star U
  have hS₀_norm : spectralNorm S₀ ≤ 1 := by
    rw [spectralNorm_unitary_conj hA.eigenvectorUnitary, spectralNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    by_cases h : 0 ≤ hA.eigenvalues i <;> simp [sgn, h]
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have htr : (S₀ * A).trace = traceNorm A hA := by
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hUU' : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have hprod : S₀ * A =
        U * Matrix.diagonal (fun i ↦ sgn i * hA.eigenvalues i) * star U := by
      calc
        S₀ * A = (U * Matrix.diagonal sgn * star U) *
            (U * Matrix.diagonal hA.eigenvalues * star U) := by rw [← hspec]
        _ = U * Matrix.diagonal sgn * (star U * U) *
            Matrix.diagonal hA.eigenvalues * star U := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal sgn * Matrix.diagonal hA.eigenvalues) * star U := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ sgn i * hA.eigenvalues i) * star U := by
            rw [Matrix.diagonal_mul_diagonal]
    rw [hprod]
    calc
      (U * Matrix.diagonal (fun i ↦ sgn i * hA.eigenvalues i) * star U).trace
          = (star U * (U * Matrix.diagonal (fun i ↦ sgn i * hA.eigenvalues i))).trace := by
            rw [Matrix.trace_mul_comm]
      _ = ((star U * U) * Matrix.diagonal (fun i ↦ sgn i * hA.eigenvalues i)).trace := by
            rw [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i ↦ sgn i * hA.eigenvalues i)).trace := by
            rw [hUU, Matrix.one_mul]
      _ = ∑ i : ι, sgn i * hA.eigenvalues i := by simp [Matrix.trace_diagonal]
      _ = ∑ i : ι, |hA.eigenvalues i| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases h : 0 ≤ hA.eigenvalues i
            · simp [sgn, h, abs_of_nonneg h]
            · simp [sgn, h, abs_of_neg (lt_of_not_ge h)]
  exact ⟨S₀, hS₀_norm, htr⟩

/-- Triangle inequality for the trace norm on symmetric matrices. -/
theorem traceNorm_add_le {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    traceNorm (A + B) (hA.add hB) ≤ traceNorm A hA + traceNorm B hB := by
  obtain ⟨S₀, hS₀, htr⟩ := exists_spectralNorm_le_one_trace_mul_eq (hA.add hB)
  rw [← htr, Matrix.mul_add, Matrix.trace_add]
  exact add_le_add (trace_mul_le_traceNorm hA hS₀) (trace_mul_le_traceNorm hB hS₀)

/-- Positive homogeneity of the trace norm on symmetric matrices. -/
theorem traceNorm_smul {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (r : ℝ) :
    traceNorm (r • A) (isHermitian_smul_real hA r) =
      |r| * traceNorm A hA := by
  have hle : ∀ (s : ℝ) {M : Matrix ι ι ℝ} (hM : M.IsHermitian),
      traceNorm (s • M) (isHermitian_smul_real hM s) ≤ |s| * traceNorm M hM := by
    intro s M hM
    obtain ⟨S₀, hS₀, htr⟩ :=
      exists_spectralNorm_le_one_trace_mul_eq (isHermitian_smul_real hM s)
    rw [← htr, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    by_cases hs : 0 ≤ s
    · rw [abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (trace_mul_le_traceNorm hM hS₀) hs
    · have hs' : s < 0 := lt_of_not_ge hs
      rw [abs_of_neg hs']
      have hneg : spectralNorm (-S₀) ≤ 1 := by rwa [spectralNorm_neg]
      have h := trace_mul_le_traceNorm hM hneg
      simp only [Matrix.neg_mul, Matrix.trace_neg] at h
      have hmul := mul_le_mul_of_nonneg_left h (neg_nonneg.mpr hs'.le)
      linarith
  apply le_antisymm (hle r hA)
  by_cases hr : r = 0
  · subst hr
    simp only [abs_zero, zero_mul]
    exact traceNorm_nonneg _
  · have hback := hle r⁻¹ (isHermitian_smul_real hA r)
    have hinv : r⁻¹ • (r • A) = A := by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
    have htrace_eq :
        traceNorm (r⁻¹ • (r • A))
          (isHermitian_smul_real (isHermitian_smul_real hA r) r⁻¹) = traceNorm A hA := by
      congr 1
    rw [htrace_eq, abs_inv] at hback
    have hr_pos : 0 < |r| := abs_pos.mpr hr
    have hmul := mul_le_mul_of_nonneg_left hback hr_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at hmul
    exact hmul

theorem traceNorm_neg {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    traceNorm (-A) hA.neg = traceNorm A hA := by
  have h := traceNorm_smul hA (-1)
  simpa [neg_one_smul] using h

end TraceNormAndSymMatrix

/-- The space `H(n)` of `n × n` real symmetric matrices, equipped with the
trace norm `‖·‖_tr` and the Loewner partial order `≤`. -/
@[ext]
structure SymMatrix (ι : Type*) [Fintype ι] where
  val : Matrix ι ι ℝ
  isHermitian : val.IsHermitian

namespace SymMatrix

variable {ι : Type*} [Fintype ι]

instance : Zero (SymMatrix ι) := ⟨⟨0, Matrix.isHermitian_zero⟩⟩

instance : Add (SymMatrix ι) := ⟨fun X Y ↦ ⟨X.val + Y.val, X.isHermitian.add Y.isHermitian⟩⟩

instance : Neg (SymMatrix ι) := ⟨fun X ↦ ⟨-X.val, X.isHermitian.neg⟩⟩

instance : Sub (SymMatrix ι) := ⟨fun X Y ↦ ⟨X.val - Y.val, X.isHermitian.sub Y.isHermitian⟩⟩

instance : SMul ℝ (SymMatrix ι) :=
  ⟨fun r X ↦ ⟨r • X.val, isHermitian_smul_real X.isHermitian r⟩⟩

@[simp] lemma zero_val : (0 : SymMatrix ι).val = 0 := rfl
@[simp] lemma add_val (X Y : SymMatrix ι) : (X + Y).val = X.val + Y.val := rfl
@[simp] lemma neg_val (X : SymMatrix ι) : (-X).val = -X.val := rfl
@[simp] lemma sub_val (X Y : SymMatrix ι) : (X - Y).val = X.val - Y.val := rfl
@[simp] lemma smul_val (r : ℝ) (X : SymMatrix ι) : (r • X).val = r • X.val := rfl

instance : AddCommGroup (SymMatrix ι) where
  add_assoc X Y Z := by ext i j; exact add_assoc _ _ _
  zero_add X := by ext i j; exact zero_add _
  add_zero X := by ext i j; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel X := by ext i j; exact neg_add_cancel _
  add_comm X Y := by ext i j; exact add_comm _ _
  sub_eq_add_neg X Y := by ext i j; exact sub_eq_add_neg _ _

instance : Module ℝ (SymMatrix ι) where
  one_smul X := by ext i j; exact one_smul ℝ _
  mul_smul r s X := by ext i j; exact mul_smul r s _
  smul_zero r := by ext i j; exact smul_zero r
  smul_add r X Y := by ext i j; exact smul_add r _ _
  add_smul r s X := by ext i j; exact add_smul r s _
  zero_smul X := by ext i j; exact zero_smul ℝ _

/-- Canonical injective linear map from `SymMatrix ι` to `Matrix ι ι ℝ`. -/
def toMatrixLinearMap : SymMatrix ι →ₗ[ℝ] Matrix ι ι ℝ where
  toFun := SymMatrix.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma toMatrixLinearMap_injective : Function.Injective (toMatrixLinearMap (ι := ι)) :=
  fun _ _ h ↦ SymMatrix.ext h

instance : FiniteDimensional ℝ (SymMatrix ι) :=
  FiniteDimensional.of_injective toMatrixLinearMap toMatrixLinearMap_injective

section WithDecidableEq

variable [DecidableEq ι]

/-- Identity matrix as an element of `SymMatrix ι`. -/
def one : SymMatrix ι := ⟨1, Matrix.isHermitian_one⟩

@[simp] lemma one_val : (one : SymMatrix ι).val = 1 := rfl

/-- Loewner partial order on `SymMatrix ι`: `Y ≤ X` iff `X - Y` is PSD. -/
instance : PartialOrder (SymMatrix ι) where
  le Y X := (X.val - Y.val).PosSemidef
  le_refl X := by
    simpa using Matrix.PosSemidef.zero (n := ι) (R := ℝ)
  le_trans X Y Z hXY hYZ := by
    have hsum : Z.val - X.val = (Z.val - Y.val) + (Y.val - X.val) := by abel
    rw [hsum]
    exact hYZ.add hXY
  le_antisymm X Y hXY hYX := by
    apply SymMatrix.ext
    have hzero : ∀ v : ι → ℝ, dotProduct v ((Y.val - X.val) *ᵥ v) = 0 := by
      intro v
      have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hXY).2 v
      have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hYX).2 v
      have hneg : X.val - Y.val = -(Y.val - X.val) := by abel
      rw [hneg, Matrix.neg_mulVec, dotProduct_neg] at h2
      simp only [star_trivial] at h1 h2
      linarith
    have heig : hXY.isHermitian.eigenvalues = 0 := by
      ext i
      rw [hXY.isHermitian.eigenvalues_eq i]
      simpa using hzero ⇑(hXY.isHermitian.eigenvectorBasis i)
    have hdiff : Y.val - X.val = 0 := hXY.isHermitian.eigenvalues_eq_zero_iff.mp heig
    exact (sub_eq_zero.mp hdiff).symm

lemma le_iff (Y X : SymMatrix ι) : Y ≤ X ↔ (X.val - Y.val).PosSemidef := Iff.rfl

lemma nonneg_iff (X : SymMatrix ι) : 0 ≤ X ↔ X.val.PosSemidef := by
  simp [le_iff]

/-- Every symmetric matrix is bounded above by `‖X‖_op I` in Loewner order. -/
lemma le_spectralNorm_smul_one (X : SymMatrix ι) :
    X ≤ spectralNorm X.val • (one : SymMatrix ι) := by
  rw [le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_smul_real Matrix.isHermitian_one _).sub X.isHermitian,
    fun v ↦ ?_⟩
  simp only [star_trivial, smul_val, one_val, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have h1 : dotProduct v (X.val *ᵥ v) ≤ spectralNorm X.val * (∑ i : ι, v i ^ 2) :=
    (le_abs_self _).trans (abs_quadForm_le_spectralNorm X.val v)
  have h2 : dotProduct v v = ∑ i : ι, v i ^ 2 := by simp [dotProduct, pow_two]
  rw [h2]
  linarith

/-- Every symmetric matrix is bounded below by `-‖X‖_op I` in Loewner order. -/
lemma neg_spectralNorm_smul_one_le (X : SymMatrix ι) :
    -(spectralNorm X.val • (one : SymMatrix ι)) ≤ X := by
  rw [le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨X.isHermitian.sub
    (isHermitian_smul_real Matrix.isHermitian_one _).neg, fun v ↦ ?_⟩
  simp only [star_trivial, neg_val, smul_val, one_val, sub_neg_eq_add, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 : -dotProduct v (X.val *ᵥ v) ≤ spectralNorm X.val * (∑ i : ι, v i ^ 2) :=
    (neg_le_abs _).trans (abs_quadForm_le_spectralNorm X.val v)
  have h2 : dotProduct v v = ∑ i : ι, v i ^ 2 := by simp [dotProduct, pow_two]
  rw [h2]
  linarith

/-- Every pair of symmetric matrices has an upper bound in Loewner order. -/
theorem exists_upper_bound (X Y : SymMatrix ι) :
    ∃ U : SymMatrix ι, X ≤ U ∧ Y ≤ U := by
  let r : ℝ := max (spectralNorm X.val) (spectralNorm Y.val)
  refine ⟨r • one, ?_, ?_⟩
  · refine (le_spectralNorm_smul_one X).trans ?_
    rw [le_iff]
    have h : r • (1 : Matrix ι ι ℝ) - spectralNorm X.val • (1 : Matrix ι ι ℝ) =
        (r - spectralNorm X.val) • (1 : Matrix ι ι ℝ) := by rw [sub_smul]
    simpa [smul_val, one_val, h] using
      (Matrix.PosSemidef.one (n := ι) (R := ℝ)).smul
        (sub_nonneg.mpr (le_max_left (spectralNorm X.val) (spectralNorm Y.val)))
  · refine (le_spectralNorm_smul_one Y).trans ?_
    rw [le_iff]
    have h : r • (1 : Matrix ι ι ℝ) - spectralNorm Y.val • (1 : Matrix ι ι ℝ) =
        (r - spectralNorm Y.val) • (1 : Matrix ι ι ℝ) := by rw [sub_smul]
    simpa [smul_val, one_val, h] using
      (Matrix.PosSemidef.one (n := ι) (R := ℝ)).smul
        (sub_nonneg.mpr (le_max_right (spectralNorm X.val) (spectralNorm Y.val)))

/-- Every pair of symmetric matrices has a lower bound in Loewner order. -/
theorem exists_lower_bound (X Y : SymMatrix ι) :
    ∃ L : SymMatrix ι, L ≤ X ∧ L ≤ Y := by
  obtain ⟨U, hXU, hYU⟩ := exists_upper_bound (-X) (-Y)
  refine ⟨-U, ?_, ?_⟩
  · rw [le_iff] at hXU ⊢
    simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using hXU
  · rw [le_iff] at hYU ⊢
    simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using hYU

/-- Trace norm instance on `SymMatrix ι`. -/
noncomputable instance : Norm (SymMatrix ι) :=
  ⟨fun X ↦ traceNorm X.val X.isHermitian⟩

/-- Core axioms showing the trace norm defines a real normed space on `SymMatrix ι`. -/
lemma traceNormCore : NormedSpace.Core ℝ (SymMatrix ι) where
  norm_nonneg X := traceNorm_nonneg X.isHermitian
  norm_eq_zero_iff X := by
    change traceNorm X.val X.isHermitian = 0 ↔ X = 0
    rw [traceNorm_eq_zero_iff]
    exact ⟨fun h ↦ SymMatrix.ext h, fun h ↦ by simp [h]⟩
  norm_smul r X := by
    change traceNorm (r • X.val) (isHermitian_smul_real X.isHermitian r) =
      ‖r‖ * traceNorm X.val X.isHermitian
    rw [Real.norm_eq_abs]
    exact traceNorm_smul X.isHermitian r
  norm_triangle X Y := traceNorm_add_le X.isHermitian Y.isHermitian

/-- Trace-norm `NormedAddCommGroup` structure on `SymMatrix ι`. -/
noncomputable instance : NormedAddCommGroup (SymMatrix ι) :=
  NormedAddCommGroup.ofCore traceNormCore

@[simp]
lemma norm_eq_traceNorm (X : SymMatrix ι) : ‖X‖ = traceNorm X.val X.isHermitian := rfl

lemma dist_eq_traceNorm_sub (X Y : SymMatrix ι) :
    dist X Y = traceNorm (X.val - Y.val) (X.isHermitian.sub Y.isHermitian) := by
  rw [dist_eq_norm, norm_eq_traceNorm]
  rfl

lemma dist_eq_trace_sub_of_le {X Y : SymMatrix ι} (hYX : Y ≤ X) :
    dist X Y = (X.val - Y.val).trace := by
  rw [dist_eq_traceNorm_sub]
  exact traceNorm_eq_trace_of_posSemidef hYX

noncomputable instance : NormedSpace ℝ (SymMatrix ι) :=
  NormedSpace.ofCore traceNormCore

/-- Because `SymMatrix ι` is finite-dimensional over `ℝ`, it is complete under
the trace norm. -/
noncomputable instance : CompleteSpace (SymMatrix ι) :=
  FiniteDimensional.completeSpace ℝ (SymMatrix ι)

/-- The inclusion `SymMatrix ι → Matrix ι ι ℝ` is continuous. -/
theorem continuous_val : Continuous (SymMatrix.val (ι := ι)) := by
  change Continuous fun X : SymMatrix ι ↦ fun i j ↦ X.val i j
  exact continuous_pi fun i ↦ continuous_pi fun j ↦
    ({ toFun := fun X : SymMatrix ι ↦ X.val i j
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : SymMatrix ι →ₗ[ℝ] ℝ).continuous_of_finiteDimensional

end WithDecidableEq

end SymMatrix

section Lemma1Damm

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euclidean mean-square size `𝔼[xᵀ x] = 𝔼[∑ i, x_i²]` from Definition 7 of
Poulsen, Davis & Gravagne (2019). -/
noncomputable def euclideanMeanSquareSize (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω → ι → ℝ) : ℝ :=
  ∫ ω, ∑ i : ι, (x ω i) ^ 2 ∂P

/-- Induced 2-norm (spectral norm) of the second-moment matrix
`‖𝔼[x xᵀ]‖_{ℝ^{n×n}}` from Definition 8 of Poulsen, Davis & Gravagne (2019). -/
noncomputable def secondMomentOpNorm (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω → ι → ℝ) : ℝ :=
  spectralNorm (secondMomentMatrix P x)

/-- Global mean-square asymptotic stability (Definition 7): stable at zero and
`meanSquareSize P (evolution n x) → 0` for every initial state `x`. -/
def IsGloballyMeanSquareAsymptoticallyStable
    (P : Measure Ω) [IsProbabilityMeasure P]
    (evolution : ℕ → (ι → ℝ) → Ω → ι → ℝ) : Prop :=
  IsMeanSquareStable P evolution ∧
    ∀ x : ι → ℝ, Tendsto (fun n ↦ meanSquareSize P (evolution n x)) atTop (nhds 0)

/-- Second-moment asymptotic stability (local). -/
def IsSecondMomentAsymptoticallyStable
    (secondMomentSize : ℕ → (ι → ℝ) → ℝ) : Prop :=
  IsSecondMomentStable secondMomentSize ∧
    ∃ δ > 0, ∀ x : ι → ℝ, ‖x‖ < δ →
      Tendsto (fun n ↦ secondMomentSize n x) atTop (nhds 0)

/-- Global second-moment asymptotic stability. -/
def IsSecondMomentGloballyAsymptoticallyStable
    (secondMomentSize : ℕ → (ι → ℝ) → ℝ) : Prop :=
  IsSecondMomentStable secondMomentSize ∧
    ∀ x : ι → ℝ, Tendsto (fun n ↦ secondMomentSize n x) atTop (nhds 0)

/-- Second-moment exponential stability. -/
def IsSecondMomentExponentiallyStable
    (secondMomentSize : ℕ → (ι → ℝ) → ℝ) : Prop :=
  ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ x n, secondMomentSize n x ≤ C * ρ ^ n * ‖x‖ ^ 2

omit [DecidableEq ι] in
/-- The second-moment matrix `𝔼[x xᵀ]` is positive semi-definite. -/
theorem secondMomentMatrix_posSemidef
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω → ι → ℝ)
    (hx : ∀ i j, Integrable (fun ω ↦ x ω i * x ω j) P) :
    (secondMomentMatrix P x).PosSemidef := by
  rw [← isPSD_iff_posSemidef]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, secondMomentMatrix, Matrix.of_apply]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
  · intro v
    have hpt : ∀ ω, (∑ i : ι, v i * x ω i) ^ 2 =
        ∑ i : ι, ∑ j : ι, (v i * v j) * (x ω i * x ω j) := by
      intro ω
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hquad : dotProduct v ((secondMomentMatrix P x) *ᵥ v) =
        ∫ ω, (∑ i : ι, v i * x ω i) ^ 2 ∂P := by
      have h1 : dotProduct v ((secondMomentMatrix P x) *ᵥ v) =
          ∑ i : ι, ∑ j : ι, (v i * v j) * (∫ ω, x ω i * x ω j ∂P) := by
        simp only [dotProduct, Matrix.mulVec, secondMomentMatrix, Matrix.of_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hIntOuter : ∀ i : ι,
          Integrable (fun ω ↦ ∑ j : ι, (v i * v j) * (x ω i * x ω j)) P := fun i ↦ by
        refine integrable_finsetSum Finset.univ fun j _ ↦ (hx i j).const_mul (v i * v j)
      rw [h1, integral_congr_ae (Eventually.of_forall hpt),
        integral_finsetSum Finset.univ (fun i _ ↦ hIntOuter i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum Finset.univ (fun j _ ↦ (hx i j).const_mul (v i * v j))]
      apply Finset.sum_congr rfl
      intro j _
      exact (integral_const_mul (v i * v j) _).symm
    rw [hquad]
    exact integral_nonneg fun ω ↦ sq_nonneg _

omit [DecidableEq ι] in
/-- Trace of the second-moment matrix equals the Euclidean mean-square size. -/
theorem trace_secondMomentMatrix_eq_euclideanMeanSquareSize
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω → ι → ℝ)
    (hx : ∀ i, Integrable (fun ω ↦ (x ω i) ^ 2) P) :
    (secondMomentMatrix P x).trace = euclideanMeanSquareSize P x := by
  rw [trace_secondMomentMatrix_eq_secondMomentTrace, secondMomentTrace,
    euclideanMeanSquareSize, integral_finsetSum Finset.univ (fun i _ ↦ hx i)]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ (pow_two (x ω i)).symm)

theorem secondMomentOpNorm_nonneg
    (P : Measure Ω) [IsProbabilityMeasure P] (x : Ω → ι → ℝ) :
    0 ≤ secondMomentOpNorm P x :=
  spectralNorm_nonneg _

omit [DecidableEq ι] in
/-- Pointwise comparison between the sup-norm squared and Euclidean norm squared. -/
private lemma pi_norm_sq_le_sum_sq' (v : ι → ℝ) :
    ‖v‖ ^ 2 ≤ ∑ i : ι, v i ^ 2 := by
  have h1 : ‖v‖ ≤ Real.sqrt (∑ i : ι, v i ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i))
  calc
    ‖v‖ ^ 2 ≤ (Real.sqrt (∑ i : ι, v i ^ 2)) ^ 2 := by
      nlinarith [norm_nonneg v, Real.sqrt_nonneg (∑ i : ι, v i ^ 2)]
    _ = ∑ i : ι, v i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i))

omit [DecidableEq ι] in
private lemma sum_sq_le_card_mul_pi_norm_sq' (v : ι → ℝ) :
    (∑ i : ι, v i ^ 2) ≤ (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
  calc
    ∑ i : ι, v i ^ 2 ≤ ∑ _i : ι, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
      have hi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
      nlinarith [abs_nonneg (v i), sq_abs (v i)]
    _ = (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by simp [nsmul_eq_mul]

/-- Two-sided equivalence between `secondMomentOpNorm`, `euclideanMeanSquareSize`,
and `meanSquareSize` (the core inequalities behind Damm's Lemma 1). -/
theorem secondMomentOpNorm_equiv_meanSquareSize
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω → ι → ℝ)
    (hx_sq : Integrable (fun ω ↦ ‖x ω‖ ^ 2) P)
    (hx_pair : ∀ i j, Integrable (fun ω ↦ x ω i * x ω j) P) :
    secondMomentOpNorm P x ≤ euclideanMeanSquareSize P x ∧
      euclideanMeanSquareSize P x ≤ (Fintype.card ι : ℝ) * secondMomentOpNorm P x ∧
      meanSquareSize P x ≤ euclideanMeanSquareSize P x ∧
      euclideanMeanSquareSize P x ≤ (Fintype.card ι : ℝ) * meanSquareSize P x := by
  have hx_diag : ∀ i : ι, Integrable (fun ω ↦ (x ω i) ^ 2) P := fun i ↦ by
    simpa only [pow_two] using hx_pair i i
  have hpsd := secondMomentMatrix_posSemidef P x hx_pair
  have htr := trace_secondMomentMatrix_eq_euclideanMeanSquareSize P x hx_diag
  have hsum_int : Integrable (fun ω ↦ ∑ i : ι, (x ω i) ^ 2) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hx_diag i
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← htr]
    exact spectralNorm_le_trace_of_posSemidef hpsd
  · rw [← htr]
    exact trace_le_card_mul_spectralNorm_of_posSemidef hpsd
  · exact integral_mono hx_sq hsum_int fun ω ↦ pi_norm_sq_le_sum_sq' (x ω)
  · calc
      euclideanMeanSquareSize P x
          ≤ ∫ ω, (Fintype.card ι : ℝ) * ‖x ω‖ ^ 2 ∂P :=
            integral_mono hsum_int (hx_sq.const_mul _) fun ω ↦
              sum_sq_le_card_mul_pi_norm_sq' (x ω)
      _ = (Fintype.card ι : ℝ) * meanSquareSize P x := integral_const_mul _ _

omit [DecidableEq ι] in
/-- Generic stability equivalence for any two nonnegative size families bounded
by constant multiples of one another. -/
private lemma stableAtZero_iff_of_equiv {f g : ℕ → (ι → ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hfg : ∀ n x, f n x ≤ c * g n x) (hgf : ∀ n x, g n x ≤ c * f n x) :
    stableAtZero f ↔ stableAtZero g := by
  constructor
  · intro hf ε hε
    obtain ⟨δ, hδ, hb⟩ := hf (ε / c) (div_pos hε hc)
    refine ⟨δ, hδ, fun x hx n ↦ ?_⟩
    calc
      g n x ≤ c * f n x := hgf n x
      _ < c * (ε / c) := mul_lt_mul_of_pos_left (hb x hx n) hc
      _ = ε := mul_div_cancel₀ ε hc.ne'
  · intro hg ε hε
    obtain ⟨δ, hδ, hb⟩ := hg (ε / c) (div_pos hε hc)
    refine ⟨δ, hδ, fun x hx n ↦ ?_⟩
    calc
      f n x ≤ c * g n x := hfg n x
      _ < c * (ε / c) := mul_lt_mul_of_pos_left (hb x hx n) hc
      _ = ε := mul_div_cancel₀ ε hc.ne'

private lemma tendsto_zero_iff_of_equiv {f g : ℕ → ℝ} {c : ℝ} (_hc : 0 < c)
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n)
    (hfg : ∀ n, f n ≤ c * g n) (hgf : ∀ n, g n ≤ c * f n) :
    Tendsto f atTop (nhds 0) ↔ Tendsto g atTop (nhds 0) := by
  constructor
  · intro hf
    have hupper : Tendsto (fun n ↦ c * f n) atTop (nhds 0) := by
      simpa using hf.const_mul c
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall hg0) (Eventually.of_forall hgf)
  · intro hg
    have hupper : Tendsto (fun n ↦ c * g n) atTop (nhds 0) := by
      simpa using hg.const_mul c
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall hf0) (Eventually.of_forall hfg)

/-- **Lemma 1 (Damm [46])** (Poulsen, Davis & Gravagne 2019, p. 44):
Mean-square stability is equivalent to second-moment stability. -/
theorem paper_lemma_1_stable
    (P : Measure Ω) [IsProbabilityMeasure P]
    (evolution : ℕ → (ι → ℝ) → Ω → ι → ℝ)
    (hsq : ∀ n x, Integrable (fun ω ↦ ‖evolution n x ω‖ ^ 2) P)
    (hpair : ∀ n x i j, Integrable (fun ω ↦ evolution n x ω i * evolution n x ω j) P) :
    IsMeanSquareStable P evolution ↔
      IsSecondMomentStable (fun n x ↦ secondMomentOpNorm P (evolution n x)) := by
  let c : ℝ := max 1 (Fintype.card ι : ℝ)
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 : ∀ n x,
      meanSquareSize P (evolution n x) ≤ c * secondMomentOpNorm P (evolution n x) := by
    intro n x
    obtain ⟨_, h2, h3, _⟩ :=
      secondMomentOpNorm_equiv_meanSquareSize P (evolution n x) (hsq n x) (hpair n x)
    exact h3.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (secondMomentOpNorm_nonneg P _)))
  have h2 : ∀ n x,
      secondMomentOpNorm P (evolution n x) ≤ c * meanSquareSize P (evolution n x) := by
    intro n x
    obtain ⟨h1', _, _, h4⟩ :=
      secondMomentOpNorm_equiv_meanSquareSize P (evolution n x) (hsq n x) (hpair n x)
    exact h1'.trans (h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (meanSquareSize_nonneg P _)))
  exact stableAtZero_iff_of_equiv hc h1 h2

/-- **Lemma 1 (Damm [46]) — Asymptotic stability**:
Mean-square asymptotic stability is equivalent to second-moment asymptotic stability. -/
theorem paper_lemma_1_asymptoticallyStable
    (P : Measure Ω) [IsProbabilityMeasure P]
    (evolution : ℕ → (ι → ℝ) → Ω → ι → ℝ)
    (hsq : ∀ n x, Integrable (fun ω ↦ ‖evolution n x ω‖ ^ 2) P)
    (hpair : ∀ n x i j, Integrable (fun ω ↦ evolution n x ω i * evolution n x ω j) P) :
    IsMeanSquareAsymptoticallyStable P evolution ↔
      IsSecondMomentAsymptoticallyStable (fun n x ↦ secondMomentOpNorm P (evolution n x)) := by
  let c : ℝ := max 1 (Fintype.card ι : ℝ)
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hstab := paper_lemma_1_stable P evolution hsq hpair
  have hconv : ∀ x,
      Tendsto (fun n ↦ meanSquareSize P (evolution n x)) atTop (nhds 0) ↔
        Tendsto (fun n ↦ secondMomentOpNorm P (evolution n x)) atTop (nhds 0) := by
    intro x
    refine tendsto_zero_iff_of_equiv hc
      (fun n ↦ meanSquareSize_nonneg P _)
      (fun n ↦ secondMomentOpNorm_nonneg P _)
      (fun n ↦ ?_) (fun n ↦ ?_)
    · obtain ⟨_, h2, h3, _⟩ :=
        secondMomentOpNorm_equiv_meanSquareSize P (evolution n x) (hsq n x) (hpair n x)
      exact h3.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (secondMomentOpNorm_nonneg P _)))
    · obtain ⟨h1', _, _, h4⟩ :=
        secondMomentOpNorm_equiv_meanSquareSize P (evolution n x) (hsq n x) (hpair n x)
      exact h1'.trans (h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (meanSquareSize_nonneg P _)))
  exact and_congr hstab
    ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun x hx ↦ (hconv x).mp (h x hx)⟩,
     fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun x hx ↦ (hconv x).mpr (h x hx)⟩⟩

/-- **Lemma 1 (Damm [46]) — Global asymptotic stability**:
Global mean-square asymptotic stability is equivalent to global second-moment
asymptotic stability. -/
theorem paper_lemma_1_globallyAsymptoticallyStable
    (P : Measure Ω) [IsProbabilityMeasure P]
    (evolution : ℕ → (ι → ℝ) → Ω → ι → ℝ)
    (hsq : ∀ n x, Integrable (fun ω ↦ ‖evolution n x ω‖ ^ 2) P)
    (hpair : ∀ n x i j, Integrable (fun ω ↦ evolution n x ω i * evolution n x ω j) P) :
    IsGloballyMeanSquareAsymptoticallyStable P evolution ↔
      IsSecondMomentGloballyAsymptoticallyStable
        (fun n x ↦ secondMomentOpNorm P (evolution n x)) := by
  let c : ℝ := max 1 (Fintype.card ι : ℝ)
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hstab := paper_lemma_1_stable P evolution hsq hpair
  have hconv : ∀ x,
      Tendsto (fun n ↦ meanSquareSize P (evolution n x)) atTop (nhds 0) ↔
        Tendsto (fun n ↦ secondMomentOpNorm P (evolution n x)) atTop (nhds 0) := by
    intro x
    refine tendsto_zero_iff_of_equiv hc
      (fun n ↦ meanSquareSize_nonneg P _)
      (fun n ↦ secondMomentOpNorm_nonneg P _)
      (fun n ↦ ?_) (fun n ↦ ?_)
    · obtain ⟨_, h2, h3, _⟩ :=
        secondMomentOpNorm_equiv_meanSquareSize P (evolution n x) (hsq n x) (hpair n x)
      exact h3.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (secondMomentOpNorm_nonneg P _)))
    · obtain ⟨h1', _, _, h4⟩ :=
        secondMomentOpNorm_equiv_meanSquareSize P (evolution n x) (hsq n x) (hpair n x)
      exact h1'.trans (h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (meanSquareSize_nonneg P _)))
  exact and_congr hstab ⟨fun h x ↦ (hconv x).mp (h x), fun h x ↦ (hconv x).mpr (h x)⟩

/-- **Lemma 1 (Damm [46]) — Exponential stability**:
Mean-square exponential stability is equivalent to second-moment exponential
stability. -/
theorem paper_lemma_1_exponentiallyStable
    (P : Measure Ω) [IsProbabilityMeasure P]
    (evolution : ℕ → (ι → ℝ) → Ω → ι → ℝ)
    (hsq : ∀ n x, Integrable (fun ω ↦ ‖evolution n x ω‖ ^ 2) P)
    (hpair : ∀ n x i j, Integrable (fun ω ↦ evolution n x ω i * evolution n x ω j) P) :
    IsMeanSquareExponentiallyStable P evolution ↔
      IsSecondMomentExponentiallyStable (fun n x ↦ secondMomentOpNorm P (evolution n x)) := by
  let c : ℝ := max 1 (Fintype.card ι : ℝ)
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  constructor
  · rintro ⟨C, ρ, hC, hρ, hρ1, hb⟩
    refine ⟨c * C, ρ, mul_nonneg hc.le hC, hρ, hρ1, fun x n ↦ ?_⟩
    obtain ⟨h1', _, _, h4⟩ :=
      secondMomentOpNorm_equiv_meanSquareSize P (evolution n x) (hsq n x) (hpair n x)
    calc
      secondMomentOpNorm P (evolution n x)
          ≤ c * meanSquareSize P (evolution n x) :=
            h1'.trans (h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (meanSquareSize_nonneg P _)))
      _ ≤ c * (C * ρ ^ n * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (hb x n) hc.le
      _ = (c * C) * ρ ^ n * ‖x‖ ^ 2 := by ring
  · rintro ⟨C, ρ, hC, hρ, hρ1, hb⟩
    refine ⟨c * C, ρ, mul_nonneg hc.le hC, hρ, hρ1, fun x n ↦ ?_⟩
    obtain ⟨_, h2, h3, _⟩ :=
      secondMomentOpNorm_equiv_meanSquareSize P (evolution n x) (hsq n x) (hpair n x)
    calc
      meanSquareSize P (evolution n x)
          ≤ c * secondMomentOpNorm P (evolution n x) :=
            h3.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (secondMomentOpNorm_nonneg P _)))
      _ ≤ c * (C * ρ ^ n * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (hb x n) hc.le
      _ = (c * C) * ρ ^ n * ‖x‖ ^ 2 := by ring

end Lemma1Damm

section HilgerDiscRemark

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hilger discs are antitone in the graininess parameter:
if `0 < γ₁ ≤ γ₂`, then `ℋ_{γ₂} ⊆ ℋ_{γ₁}`. -/
theorem hilgerDisc_anti {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hle : γ₁ ≤ γ₂) :
    hilgerDisc γ₂ ⊆ hilgerDisc γ₁ := by
  have hγ₂ : 0 < γ₂ := lt_of_lt_of_le hγ₁ hle
  intro z hz
  rw [mem_hilgerDisc_iff hγ₁]
  rw [mem_hilgerDisc_iff hγ₂] at hz
  have hsq : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Remark on p. 47 of Poulsen, Davis & Gravagne (2019): if `0 ≤ μ ≤ μ_max`
a.e. with `𝔼[μ] > 0`, then `𝔼[μ²] / 𝔼[μ] ≤ μ_max` and hence
`ℋ_{μ_max} ⊆ ℋ_{𝔼[μ²]/𝔼[μ]}`. -/
theorem hilgerDisc_muMax_subset_meanSquare
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Ω → ℝ) {μ_max : ℝ}
    (hμ_nonneg : ∀ᵐ ω ∂P, 0 ≤ μ ω)
    (hμ_le : ∀ᵐ ω ∂P, μ ω ≤ μ_max)
    (hμ1_int : Integrable μ P)
    (hμ2_int : Integrable (fun ω ↦ μ ω ^ 2) P)
    (hμ1_pos : 0 < ∫ ω, μ ω ∂P)
    (hμ2_pos : 0 < ∫ ω, μ ω ^ 2 ∂P) :
    hilgerDisc μ_max ⊆ hilgerDisc ((∫ ω, μ ω ^ 2 ∂P) / (∫ ω, μ ω ∂P)) := by
  have hratio_pos : 0 < (∫ ω, μ ω ^ 2 ∂P) / (∫ ω, μ ω ∂P) := div_pos hμ2_pos hμ1_pos
  have hle : (∫ ω, μ ω ^ 2 ∂P) / (∫ ω, μ ω ∂P) ≤ μ_max := by
    rw [div_le_iff₀ hμ1_pos]
    have hpt : (fun ω ↦ μ ω ^ 2) ≤ᵐ[P] fun ω ↦ μ_max * μ ω := by
      filter_upwards [hμ_nonneg, hμ_le] with ω h0 hmax
      nlinarith
    calc
      ∫ ω, μ ω ^ 2 ∂P ≤ ∫ ω, μ_max * μ ω ∂P :=
        integral_mono_ae hμ2_int (hμ1_int.const_mul μ_max) hpt
      _ = μ_max * ∫ ω, μ ω ∂P := integral_const_mul μ_max μ
  exact hilgerDisc_anti hratio_pos hle

end HilgerDiscRemark

end StochTimeScale
