import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Instances.Matrix

/-!
# Theorem 3.4 (Ran–Reurings Fixed-Point Theorem) & Matrix Lemmas 3.6–3.9

This module formalizes **Theorem 3.4** and supporting matrix **Lemmas 3.6–3.9**
from Section 3.3.5 of Poulsen (2015, pp. 60–62):
- **Theorem 3.4 (Ran–Reurings, with corrected contraction constant `c`):**
  A continuous, monotone self-map `T` on a complete partially ordered metric
  space in which every pair has an upper or lower bound, contracting comparable
  pairs with factor `0 ≤ c < 1` and admitting `x₀` comparable to `T x₀`, has a
  unique fixed point `x̂` to which `T^[n] x` converges for every `x`.
- **Lemma 3.6** (`hasSum_trace`, `trace_tsum_eq_tsum_trace`): trace commutes
  with convergent matrix series.
- **Lemma 3.7** (`steinSeries_sub`, `steinSeries_add`, `steinSeries_smul`):
  linearity of the discrete Stein series `S(X) = ∑' j, (Aᵀ)^j X A^j`.
- **Lemma 3.8** (`continuous_steinSeries`): continuity of `S` on finite
  matrices.
- **Lemma 3.9** (`steinSeries_isPSD`, `steinSeries_loewner_mono`): `S` preserves
  positive semidefiniteness and the Loewner order on symmetric matrices.
-/

namespace StochTimeScale

open Filter Topology
open scoped Matrix

private lemma continuous_finsetSum {α X M : Type*} [TopologicalSpace X]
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

section RanReurings

variable {L : Type*} [PartialOrder L] [MetricSpace L]

private lemma dist_T_le_of_comparable
    {T : L → L} {c : ℝ}
    (hcontract : ∀ x y : L, y ≤ x → dist (T x) (T y) ≤ c * dist x y)
    {x y : L} (hxy : x ≤ y ∨ y ≤ x) :
    dist (T x) (T y) ≤ c * dist x y := by
  rcases hxy with h | h
  · rw [dist_comm (T x) (T y), dist_comm x y]
    exact hcontract y x h
  · exact hcontract x y h

omit [MetricSpace L] in
private lemma iterate_comparable_of_comparable
    {T : L → L} (hmono : Monotone T) {x y : L} (hxy : x ≤ y ∨ y ≤ x) :
    ∀ n : ℕ, T^[n] x ≤ T^[n] y ∨ T^[n] y ≤ T^[n] x := by
  intro n
  induction n with
  | zero => exact hxy
  | succ n ih =>
    rcases ih with h | h
    · left
      simpa only [Function.iterate_succ_apply'] using hmono h
    · right
      simpa only [Function.iterate_succ_apply'] using hmono h

private lemma dist_iterate_le_of_comparable
    {T : L → L} {c : ℝ} (hc0 : 0 ≤ c) (hmono : Monotone T)
    (hcontract : ∀ x y : L, y ≤ x → dist (T x) (T y) ≤ c * dist x y)
    {x y : L} (hxy : x ≤ y ∨ y ≤ x) :
    ∀ n : ℕ, dist (T^[n] x) (T^[n] y) ≤ c ^ n * dist x y := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hcomp := iterate_comparable_of_comparable hmono hxy n
    have hstep :
        dist (T^[n + 1] x) (T^[n + 1] y) ≤ c * dist (T^[n] x) (T^[n] y) := by
      simpa only [Function.iterate_succ_apply'] using
        dist_T_le_of_comparable hcontract hcomp
    calc
      dist (T^[n + 1] x) (T^[n + 1] y) ≤ c * dist (T^[n] x) (T^[n] y) := hstep
      _ ≤ c * (c ^ n * dist x y) := mul_le_mul_of_nonneg_left ih hc0
      _ = c ^ (n + 1) * dist x y := by rw [pow_succ']; ring

/-- **Theorem 3.4 (Ran–Reurings Fixed-Point Theorem)** (Poulsen 2015, p. 60,
with the missing contraction constant `c` restored on the RHS):
Let `(L, ≤)` be a complete partially ordered metric space in which every pair
of elements has an upper bound or a lower bound. If `T : L → L` is continuous
and monotone, contracts comparable pairs by `0 ≤ c < 1`, and there exists `x₀`
comparable to `T x₀`, then `T` has a unique fixed point `x̂`, and `T^[n] x → x̂`
for every `x : L`. -/
theorem theorem_3_4_ran_reurings [CompleteSpace L]
    (T : L → L) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hcont : Continuous T) (hmono : Monotone T)
    (hbound : ∀ x y : L, (∃ u : L, x ≤ u ∧ y ≤ u) ∨ (∃ l : L, l ≤ x ∧ l ≤ y))
    (hcontract : ∀ x y : L, y ≤ x → dist (T x) (T y) ≤ c * dist x y)
    {x₀ : L} (hx₀ : x₀ ≤ T x₀ ∨ T x₀ ≤ x₀) :
    ∃! xhat : L, T xhat = xhat ∧ ∀ x : L, Tendsto (fun n ↦ T^[n] x) atTop (𝓝 xhat) := by
  have hstep : ∀ n : ℕ, dist (T^[n] x₀) (T^[n + 1] x₀) ≤ dist x₀ (T x₀) * c ^ n := by
    intro n
    have h := dist_iterate_le_of_comparable hc0 hmono hcontract hx₀ n
    have hshift : T^[n] (T x₀) = T^[n + 1] x₀ := (Function.iterate_succ_apply T n x₀).symm
    rw [hshift] at h
    linarith
  have hcauchy : CauchySeq (fun n ↦ T^[n] x₀) :=
    cauchySeq_of_le_geometric c (dist x₀ (T x₀)) hc1 hstep
  obtain ⟨xhat, hxhat_tendsto⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hT_tendsto : Tendsto (fun n ↦ T (T^[n] x₀)) atTop (𝓝 (T xhat)) :=
    (hcont.tendsto xhat).comp hxhat_tendsto
  have hsucc_tendsto : Tendsto (fun n ↦ T (T^[n] x₀)) atTop (𝓝 xhat) := by
    have h1 : Tendsto (fun n ↦ T^[n + 1] x₀) atTop (𝓝 xhat) :=
      (tendsto_add_atTop_iff_nat 1).mpr hxhat_tendsto
    simpa only [Function.iterate_succ_apply'] using h1
  have hfix : T xhat = xhat := tendsto_nhds_unique hT_tendsto hsucc_tendsto
  have hfix_iter : ∀ n : ℕ, T^[n] xhat = xhat := fun n ↦
    Function.IsFixedPt.iterate hfix n
  have hconv : ∀ x : L, Tendsto (fun n ↦ T^[n] x) atTop (𝓝 xhat) := by
    intro x
    rw [tendsto_iff_dist_tendsto_zero]
    rcases hbound x xhat with ⟨u, hxu, hhatu⟩ | ⟨l, hlx, hlhat⟩
    · have hdom : ∀ n : ℕ,
          dist (T^[n] x) xhat ≤ c ^ n * (dist x u + dist u xhat) := by
        intro n
        have h1 := dist_iterate_le_of_comparable hc0 hmono hcontract (Or.inl hxu) n
        have h2 := dist_iterate_le_of_comparable hc0 hmono hcontract (Or.inr hhatu) n
        calc
          dist (T^[n] x) xhat = dist (T^[n] x) (T^[n] xhat) := by rw [hfix_iter n]
          _ ≤ dist (T^[n] x) (T^[n] u) + dist (T^[n] u) (T^[n] xhat) :=
            dist_triangle _ _ _
          _ ≤ c ^ n * dist x u + c ^ n * dist u xhat := add_le_add h1 h2
          _ = c ^ n * (dist x u + dist u xhat) := by ring
      have hlim : Tendsto (fun n : ℕ ↦ c ^ n * (dist x u + dist u xhat)) atTop (𝓝 0) := by
        simpa using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const
            (dist x u + dist u xhat)
      exact squeeze_zero (fun n ↦ dist_nonneg) hdom hlim
    · have hdom : ∀ n : ℕ,
          dist (T^[n] x) xhat ≤ c ^ n * (dist x l + dist l xhat) := by
        intro n
        have h1 := dist_iterate_le_of_comparable hc0 hmono hcontract (Or.inr hlx) n
        have h2 := dist_iterate_le_of_comparable hc0 hmono hcontract (Or.inl hlhat) n
        calc
          dist (T^[n] x) xhat = dist (T^[n] x) (T^[n] xhat) := by rw [hfix_iter n]
          _ ≤ dist (T^[n] x) (T^[n] l) + dist (T^[n] l) (T^[n] xhat) :=
            dist_triangle _ _ _
          _ ≤ c ^ n * dist x l + c ^ n * dist l xhat := add_le_add h1 h2
          _ = c ^ n * (dist x l + dist l xhat) := by ring
      have hlim : Tendsto (fun n : ℕ ↦ c ^ n * (dist x l + dist l xhat)) atTop (𝓝 0) := by
        simpa using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const
            (dist x l + dist l xhat)
      exact squeeze_zero (fun n ↦ dist_nonneg) hdom hlim
  refine ⟨xhat, ⟨hfix, hconv⟩, ?_⟩
  rintro y ⟨hy_fix, _⟩
  have hy_iter : ∀ n : ℕ, T^[n] y = y := fun n ↦ Function.IsFixedPt.iterate hy_fix n
  have h1 : Tendsto (fun _ : ℕ ↦ y) atTop (𝓝 xhat) := by
    simpa only [hy_iter] using hconv y
  exact tendsto_nhds_unique tendsto_const_nhds h1

end RanReurings

section MatrixSeriesLemmas

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private lemma continuous_matrix_entry (i j : ι) :
    Continuous fun M : Matrix ι ι ℝ ↦ M i j :=
  (continuous_apply j).comp (continuous_apply i)

private lemma continuous_matrix_trace :
    Continuous (Matrix.trace : Matrix ι ι ℝ → ℝ) := by
  change Continuous fun M : Matrix ι ι ℝ ↦ ∑ i : ι, M i i
  exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_matrix_entry i i

/-- **Lemma 3.6** (Poulsen 2015, p. 61): if a matrix series `∑ A_k` converges
to `S`, then `∑ tr(A_k)` converges to `tr(S)`. -/
theorem hasSum_trace {A : ℕ → Matrix ι ι ℝ} {S : Matrix ι ι ℝ} (hA : HasSum A S) :
    HasSum (fun k ↦ Matrix.trace (A k)) (Matrix.trace S) := by
  rw [HasSum, SummationFilter.unconditional_filter] at hA ⊢
  have hcomp :
      Tendsto (fun s : Finset ℕ ↦ Matrix.trace (∑ k ∈ s, A k))
        atTop (𝓝 (Matrix.trace S)) :=
    (continuous_matrix_trace.tendsto S).comp hA
  have hsum : ∀ s : Finset ℕ,
      Matrix.trace (∑ k ∈ s, A k) = ∑ k ∈ s, Matrix.trace (A k) := by
    intro s
    simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply]
    exact Finset.sum_comm
  simpa only [hsum] using hcomp

/-- **Lemma 3.6** (`tsum` form): `tr(∑' k, A k) = ∑' k, tr(A k)` for any
summable matrix series `A`. -/
theorem trace_tsum_eq_tsum_trace {A : ℕ → Matrix ι ι ℝ} (hA : Summable A) :
    Matrix.trace (∑' k, A k) = ∑' k, Matrix.trace (A k) :=
  (hasSum_trace hA.hasSum).tsum_eq.symm

/-- Discrete Stein series operator `S(X) := ∑' j, (Aᵀ)^j X A^j` used in
Lemmas 3.7–3.9 and Theorem 3.5 (Poulsen 2015, pp. 61–64). -/
noncomputable def steinSeries [DecidableEq ι] (A X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑' j : ℕ, A.transpose ^ j * X * A ^ j

/-- **Lemma 3.7** (Poulsen 2015, p. 61): difference of convergent Stein series. -/
theorem steinSeries_sub [DecidableEq ι] (A X Y : Matrix ι ι ℝ)
    (hX : Summable fun j : ℕ ↦ A.transpose ^ j * X * A ^ j)
    (hY : Summable fun j : ℕ ↦ A.transpose ^ j * Y * A ^ j) :
    steinSeries A X - steinSeries A Y = steinSeries A (X - Y) := by
  have hsub :
      HasSum (fun j : ℕ ↦ A.transpose ^ j * X * A ^ j - A.transpose ^ j * Y * A ^ j)
        (steinSeries A X - steinSeries A Y) :=
    hX.hasSum.sub hY.hasSum
  have heq :
      (fun j : ℕ ↦ A.transpose ^ j * X * A ^ j - A.transpose ^ j * Y * A ^ j) =
        fun j : ℕ ↦ A.transpose ^ j * (X - Y) * A ^ j := by
    ext j
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [heq] at hsub
  exact hsub.tsum_eq.symm

/-- Additivity of the Stein series operator. -/
theorem steinSeries_add [DecidableEq ι] (A X Y : Matrix ι ι ℝ)
    (hX : Summable fun j : ℕ ↦ A.transpose ^ j * X * A ^ j)
    (hY : Summable fun j : ℕ ↦ A.transpose ^ j * Y * A ^ j) :
    steinSeries A (X + Y) = steinSeries A X + steinSeries A Y := by
  have hadd :
      HasSum (fun j : ℕ ↦ A.transpose ^ j * X * A ^ j + A.transpose ^ j * Y * A ^ j)
        (steinSeries A X + steinSeries A Y) :=
    hX.hasSum.add hY.hasSum
  have heq :
      (fun j : ℕ ↦ A.transpose ^ j * X * A ^ j + A.transpose ^ j * Y * A ^ j) =
        fun j : ℕ ↦ A.transpose ^ j * (X + Y) * A ^ j := by
    ext j
    simp only [Matrix.mul_add, Matrix.add_mul]
  rw [heq] at hadd
  exact hadd.tsum_eq

/-- Scalar homogeneity of the Stein series operator. -/
theorem steinSeries_smul [DecidableEq ι] (A : Matrix ι ι ℝ) (r : ℝ) (X : Matrix ι ι ℝ)
    (hX : Summable fun j : ℕ ↦ A.transpose ^ j * X * A ^ j) :
    steinSeries A (r • X) = r • steinSeries A X := by
  have hsmul :
      HasSum (fun j : ℕ ↦ r • (A.transpose ^ j * X * A ^ j))
        (r • steinSeries A X) :=
    hX.hasSum.const_smul r
  have heq :
      (fun j : ℕ ↦ r • (A.transpose ^ j * X * A ^ j)) =
        fun j : ℕ ↦ A.transpose ^ j * (r • X) * A ^ j := by
    ext j
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [heq] at hsmul
  exact hsmul.tsum_eq

private def elemMatrix [DecidableEq ι] (i j : ι) : Matrix ι ι ℝ :=
  Matrix.of fun r s ↦ if r = i ∧ s = j then 1 else 0

private lemma matrix_eq_sum_elemMatrix [DecidableEq ι] (X : Matrix ι ι ℝ) :
    X = ∑ i : ι, ∑ j : ι, X i j • elemMatrix i j := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, elemMatrix,
    Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hjs
      simp [Ne.symm hjs]
    · intro h
      exact absurd (Finset.mem_univ s) h
  · intro i _ hir
    apply Finset.sum_eq_zero
    intro j _
    simp [Ne.symm hir]
  · intro h
    exact absurd (Finset.mem_univ r) h

private lemma steinSeries_finsetSum [DecidableEq ι] {α : Type*}
    (A : Matrix ι ι ℝ) (s : Finset α) (f : α → Matrix ι ι ℝ)
    (hs : ∀ X : Matrix ι ι ℝ, Summable fun j : ℕ ↦ A.transpose ^ j * X * A ^ j) :
    steinSeries A (∑ a ∈ s, f a) = ∑ a ∈ s, steinSeries A (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [steinSeries]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      steinSeries_add A (f a) (∑ b ∈ s, f b) (hs _) (hs _), ih]

/-- **Lemma 3.8** (Poulsen 2015, p. 62): when the Stein series converges for
every matrix `X`, the operator `X ↦ steinSeries A X` is continuous. -/
theorem continuous_steinSeries [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hs : ∀ X : Matrix ι ι ℝ, Summable fun j : ℕ ↦ A.transpose ^ j * X * A ^ j) :
    Continuous (steinSeries A) := by
  have heq :
      steinSeries A =
        fun X : Matrix ι ι ℝ ↦
          ∑ i : ι, ∑ j : ι, X i j • steinSeries A (elemMatrix i j) := by
    ext X r s
    have hX := matrix_eq_sum_elemMatrix X
    conv_lhs => rw [hX]
    rw [steinSeries_finsetSum A Finset.univ _ hs]
    have hinner : ∀ i : ι,
        steinSeries A (∑ j : ι, X i j • elemMatrix i j) =
          ∑ j : ι, X i j • steinSeries A (elemMatrix i j) := by
      intro i
      rw [steinSeries_finsetSum A Finset.univ _ hs]
      apply Finset.sum_congr rfl
      intro j _
      exact steinSeries_smul A (X i j) (elemMatrix i j) (hs _)
    simp_rw [hinner]
  rw [heq]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_matrix_entry i j).smul continuous_const

/-- Real symmetric positive-semidefinite matrix predicate. -/
def IsPSD (M : Matrix ι ι ℝ) : Prop :=
  M.transpose = M ∧ ∀ x : ι → ℝ, 0 ≤ dotProduct x (M *ᵥ x)

/-- Loewner partial order on real matrices: `Y ≤_L X` iff `X - Y` is PSD. -/
def LoewnerLE (Y X : Matrix ι ι ℝ) : Prop :=
  IsPSD (X - Y)

private lemma transpose_pow_eq [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ∀ j : ℕ, (A ^ j).transpose = A.transpose ^ j := by
  intro j
  induction j with
  | zero => exact Matrix.transpose_one
  | succ j ih =>
    rw [pow_succ, pow_succ', Matrix.transpose_mul, ih]

/-- Congruence `Bᵀ M B` preserves positive semidefiniteness. -/
lemma isPSD_conjTranspose_mul_self {M B : Matrix ι ι ℝ} (hM : IsPSD M) :
    IsPSD (B.transpose * M * B) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hM.1, Matrix.mul_assoc]
  · intro x
    have hquad :
        dotProduct x ((B.transpose * M * B) *ᵥ x) =
          dotProduct (B *ᵥ x) (M *ᵥ (B *ᵥ x)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad]
    exact hM.2 (B *ᵥ x)

omit [Fintype ι] in
private lemma continuous_matrix_transpose :
    Continuous (Matrix.transpose : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  change Continuous fun M : Matrix ι ι ℝ ↦ fun i j ↦ M j i
  exact continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply i).comp (continuous_apply j)

private lemma continuous_quadForm (x : ι → ℝ) :
    Continuous fun M : Matrix ι ι ℝ ↦ dotProduct x (M *ᵥ x) := by
  have heq :
      (fun M : Matrix ι ι ℝ ↦ dotProduct x (M *ᵥ x)) =
        fun M : Matrix ι ι ℝ ↦ ∑ i : ι, ∑ j : ι, x i * (M i j * x j) := by
    ext M
    simp only [dotProduct, Matrix.mulVec]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  rw [heq]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul ((continuous_matrix_entry i j).mul continuous_const)

/-- Positive semidefiniteness is preserved under convergent series. -/
theorem isPSD_of_hasSum {F : ℕ → Matrix ι ι ℝ} {S : Matrix ι ι ℝ}
    (hF : ∀ j, IsPSD (F j)) (hsum : HasSum F S) :
    IsPSD S := by
  refine ⟨?_, ?_⟩
  · have hT :
        Tendsto (fun s : Finset ℕ ↦ (∑ j ∈ s, F j).transpose)
          atTop (𝓝 S.transpose) :=
      (continuous_matrix_transpose.tendsto S).comp
        (by simpa only [HasSum, SummationFilter.unconditional_filter] using hsum)
    have heq : ∀ s : Finset ℕ, (∑ j ∈ s, F j).transpose = ∑ j ∈ s, F j := by
      intro s
      ext i k
      simp only [Matrix.transpose_apply, Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun M : Matrix ι ι ℝ ↦ M i k) (hF j).1
    have hT' : Tendsto (fun s : Finset ℕ ↦ ∑ j ∈ s, F j) atTop (𝓝 S.transpose) := by
      simpa only [heq] using hT
    exact tendsto_nhds_unique hT'
      (by simpa only [HasSum, SummationFilter.unconditional_filter] using hsum)
  · intro x
    have hQ :
        Tendsto (fun s : Finset ℕ ↦ dotProduct x ((∑ j ∈ s, F j) *ᵥ x))
          atTop (𝓝 (dotProduct x (S *ᵥ x))) :=
      ((continuous_quadForm x).tendsto S).comp
        (by simpa only [HasSum, SummationFilter.unconditional_filter] using hsum)
    refine ge_of_tendsto' hQ fun s ↦ ?_
    have hlin :
        dotProduct x ((∑ j ∈ s, F j) *ᵥ x) =
          ∑ j ∈ s, dotProduct x (F j *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc
        ∑ i, ∑ k, ∑ j ∈ s, x i * (F j i k * x k)
            = ∑ i, ∑ j ∈ s, ∑ k, x i * (F j i k * x k) := by
                apply Finset.sum_congr rfl
                intro i _
                exact Finset.sum_comm
        _ = ∑ j ∈ s, ∑ i, ∑ k, x i * (F j i k * x k) := Finset.sum_comm
    rw [hlin]
    exact Finset.sum_nonneg fun j _ ↦ (hF j).2 x

/-- The Stein series preserves positive semidefiniteness. -/
theorem steinSeries_isPSD [DecidableEq ι] (A M : Matrix ι ι ℝ)
    (hM : IsPSD M)
    (hsum : Summable fun j : ℕ ↦ A.transpose ^ j * M * A ^ j) :
    IsPSD (steinSeries A M) := by
  refine isPSD_of_hasSum (fun j ↦ ?_) hsum.hasSum
  rw [← transpose_pow_eq A j]
  exact isPSD_conjTranspose_mul_self hM

/-- **Lemma 3.9** (Poulsen 2015, p. 62): the Stein series operator `S` is
order-preserving under the Loewner order (`Y ≤_L X → S(Y) ≤_L S(X)`). -/
theorem steinSeries_loewner_mono [DecidableEq ι] (A X Y : Matrix ι ι ℝ)
    (hXY : LoewnerLE Y X)
    (hX : Summable fun j : ℕ ↦ A.transpose ^ j * X * A ^ j)
    (hY : Summable fun j : ℕ ↦ A.transpose ^ j * Y * A ^ j) :
    LoewnerLE (steinSeries A Y) (steinSeries A X) := by
  unfold LoewnerLE
  rw [steinSeries_sub A X Y hX hY]
  have hsub_sum : Summable fun j : ℕ ↦ A.transpose ^ j * (X - Y) * A ^ j := by
    have h := hX.sub hY
    have heq :
        (fun j : ℕ ↦ A.transpose ^ j * X * A ^ j - A.transpose ^ j * Y * A ^ j) =
          fun j : ℕ ↦ A.transpose ^ j * (X - Y) * A ^ j := by
      ext j
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    simpa only [heq] using h
  exact steinSeries_isPSD A (X - Y) hXY hsub_sum

end MatrixSeriesLemmas

end StochTimeScale
