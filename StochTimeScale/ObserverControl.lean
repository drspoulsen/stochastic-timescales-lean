import StochTimeScale.Theorem35
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Section 5: Stabilization via Observer-Based State Feedback

This module formalizes **Section 5** of Poulsen, Davis & Gravagne (2019),
*Mean square stability for systems on stochastically generated discrete time
scales* (NAHS 31: 41–55, pp. 52–54), including:

1. The sample-and-hold discretization `expc`, `𝒜(μ) = expc(μ A) A`,
   `ℬ(μ) = expc(μ A) B` and its continuity/measurability (p. 52).
2. The coupled state/error dynamics (eq. 13 → eq. 14) on `ι ⊕ ι` with matrix
   `𝒥(μ)` (`coupledObserverMatrix`), together with the exact algebraic
   derivation from the plant and observer updates.
3. The block upper-triangular average `J = 𝔼[μ 𝒥(μ)]` (eq. 15) when
   `Â = 𝔼[μ 𝒜(μ)]` and `B̂ = 𝔼[μ ℬ(μ)]`.
4. Block upper-triangular spectrum splitting:
   `spec(J) = spec(Â + B̂ K) ∪ spec(Â - H C)`.
5. **Corollary 3** (`paper_corollary_3`, `paper_corollary_3_exists`) and
   **Corollary 4** (`paper_corollary_4`, `paper_corollary_4_with_lyapunov_solution`,
   `paper_corollary_4_exists`), with the following printed errata from pp. 53–54
   corrected:
   - Corollary 3 operates on `H(2n)` (`SymMatrix (ι ⊕ ι)`) rather than `H(n)`,
     and `Π(X) = 𝔼[(μ 𝒥(μ) - J)ᵀ X (μ 𝒥(μ) - J)]` applies to `X` rather than `P`.
   - Both Corollaries 3 and 4 are stated for fixed `(H, K)` (since the coupled
     dynamics (14) depend on `H, K`) as well as in existential stabilization form
     (`∃ H K, ...`).
   - Corollary 4 eq. (18) and its proof use `J` and `𝒥(μ)` (correcting the
     printed `L` and `ℒ(μ)` typo).
-/

namespace StochTimeScale

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

section ExpcAndSampleHold

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Entrywise `ℓ¹` matrix norm used to bound powers of `X` in `expc`. -/
private def entryL1Norm (X : Matrix ι ι ℝ) : ℝ :=
  ∑ a : ι, ∑ b : ι, |X a b|

omit [DecidableEq ι] in
private lemma entryL1Norm_nonneg (X : Matrix ι ι ℝ) : 0 ≤ entryL1Norm X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

omit [DecidableEq ι] in
private lemma entryL1Norm_smul (r : ℝ) (X : Matrix ι ι ℝ) :
    entryL1Norm (r • X) = |r| * entryL1Norm X := by
  simp only [entryL1Norm, Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

private lemma abs_pow_apply_le (X : Matrix ι ι ℝ) (k : ℕ) (i j : ι) :
    |(X ^ k) i j| ≤ entryL1Norm X ^ k := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    calc
      |(X ^ k * X) i j|
          = |∑ l : ι, (X ^ k) i l * X l j| := by simp [Matrix.mul_apply]
      _ ≤ ∑ l : ι, |(X ^ k) i l * X l j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : ι, |(X ^ k) i l| * |X l j| := by simp_rw [abs_mul]
      _ ≤ ∑ l : ι, entryL1Norm X ^ k * |X l j| :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (ih i l) (abs_nonneg _)
      _ = entryL1Norm X ^ k * ∑ l : ι, |X l j| := by rw [← Finset.mul_sum]
      _ ≤ entryL1Norm X ^ k * entryL1Norm X := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (entryL1Norm_nonneg X) k)
          exact Finset.sum_le_sum fun l _ ↦
            Finset.single_le_sum (fun b _ ↦ abs_nonneg (X l b)) (Finset.mem_univ j)

/-- The matrix power series `expc(X) := ∑_{i=1}^∞ X^{i-1} / i! = ∑_{k=0}^∞ X^k / (k+1)!`
from Section 5 (Poulsen, Davis & Gravagne 2019, p. 52). -/
noncomputable def expc (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) • X ^ k

/-- The series defining `expc(X)` converges for every square real matrix `X`. -/
lemma summable_expc (X : Matrix ι ι ℝ) :
    Summable fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹) • X ^ k := by
  refine Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ ?_
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (entryL1Norm X)) fun k ↦ ?_
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hfac_le : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k))
  have hinv_le : (((k + 1).factorial : ℝ)⁻¹) ≤ (k.factorial : ℝ)⁻¹ :=
    inv_anti₀ hfac_pos hfac_le
  have hinv_nonneg : (0 : ℝ) ≤ (((k + 1).factorial : ℝ)⁻¹) :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  simp only [Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hinv_nonneg, div_eq_mul_inv]
  calc
    (((k + 1).factorial : ℝ)⁻¹) * |(X ^ k) i j|
        ≤ (k.factorial : ℝ)⁻¹ * entryL1Norm X ^ k :=
          mul_le_mul hinv_le (abs_pow_apply_le X k i j) (abs_nonneg _) (inv_nonneg.mpr hfac_pos.le)
    _ = entryL1Norm X ^ k * (k.factorial : ℝ)⁻¹ := mul_comm _ _

/-- Entrywise formula for `expc(X)`. -/
lemma expc_apply (X : Matrix ι ι ℝ) (i j : ι) :
    expc X i j = ∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) * (X ^ k) i j := by
  let ev : Matrix ι ι ℝ →+ ℝ :=
    { toFun := fun M ↦ M i j
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hev : Continuous ev := (continuous_apply j).comp (continuous_apply i)
  have hhas : HasSum (fun k : ℕ ↦ ev ((((k + 1).factorial : ℝ)⁻¹) • X ^ k)) (ev (expc X)) :=
    (summable_expc X).hasSum.map ev hev
  exact hhas.tsum_eq.symm

/-- Every entry of `r ↦ expc (r • A)` is continuous on `ℝ`. -/
lemma continuous_expc_smul_apply (A : Matrix ι ι ℝ) (i j : ι) :
    Continuous fun r : ℝ ↦ expc (r • A) i j := by
  simp_rw [expc_apply]
  rw [continuous_iff_continuousAt]
  intro μ₀
  let s : Set ℝ := Metric.ball μ₀ 1
  let M : ℝ := (|μ₀| + 1) * entryL1Norm A
  have hcont_on : ContinuousOn
      (fun r : ℝ ↦ ∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) * ((r • A) ^ k) i j) s := by
    refine continuousOn_tsum (u := fun k : ℕ ↦ M ^ k / (k.factorial : ℝ)) ?_
      (Real.summable_pow_div_factorial M) ?_
    · intro k
      have hpow_cont : Continuous fun r : ℝ ↦ (r • A) ^ k :=
        (continuous_id.smul continuous_const).pow k
      have hentry : Continuous fun N : Matrix ι ι ℝ ↦ N i j :=
        (continuous_apply j).comp (continuous_apply i)
      exact (continuous_const.mul (hentry.comp hpow_cont)).continuousOn
    · intro k r hr
      have hr_abs : |r| ≤ |μ₀| + 1 := by
        have hdist : |r - μ₀| < 1 := by
          simpa [s, Metric.mem_ball, Real.dist_eq] using hr
        have htri : |r| ≤ |r - μ₀| + |μ₀| := by
          simpa [sub_add_cancel] using abs_add_le (r - μ₀) μ₀
        linarith
      have hl1_le : entryL1Norm (r • A) ≤ M := by
        rw [entryL1Norm_smul]
        exact mul_le_mul_of_nonneg_right hr_abs (entryL1Norm_nonneg A)
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hinv_le : (((k + 1).factorial : ℝ)⁻¹) ≤ (k.factorial : ℝ)⁻¹ :=
        inv_anti₀ hfac_pos (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k)))
      have hinv_nonneg : (0 : ℝ) ≤ (((k + 1).factorial : ℝ)⁻¹) :=
        inv_nonneg.mpr (Nat.cast_nonneg _)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hinv_nonneg, div_eq_mul_inv]
      calc
        (((k + 1).factorial : ℝ)⁻¹) * |((r • A) ^ k) i j|
            ≤ (k.factorial : ℝ)⁻¹ * entryL1Norm (r • A) ^ k :=
              mul_le_mul hinv_le (abs_pow_apply_le (r • A) k i j) (abs_nonneg _)
                (inv_nonneg.mpr hfac_pos.le)
        _ ≤ (k.factorial : ℝ)⁻¹ * M ^ k :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (entryL1Norm_nonneg _) hl1_le k)
                (inv_nonneg.mpr hfac_pos.le)
        _ = M ^ k * (k.factorial : ℝ)⁻¹ := mul_comm _ _
  exact hcont_on.continuousAt (Metric.ball_mem_nhds μ₀ zero_lt_one)

/-- Sample-and-hold state matrix `𝒜(μ) := expc(μ A) A` (p. 52). -/
noncomputable def sampleHoldA (A : Matrix ι ι ℝ) (μ : ℝ) : Matrix ι ι ℝ :=
  expc (μ • A) * A

/-- Sample-and-hold input matrix `ℬ(μ) := expc(μ A) B` (p. 52). -/
noncomputable def sampleHoldB (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (μ : ℝ) : Matrix ι κ ℝ :=
  expc (μ • A) * B

lemma measurable_sampleHoldA (A : Matrix ι ι ℝ) (i j : ι) :
    Measurable fun r : ℝ ↦ sampleHoldA A r i j := by
  simp only [sampleHoldA, Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun l _ ↦
    (continuous_expc_smul_apply A i l).measurable.mul measurable_const

omit [Fintype κ] in
lemma measurable_sampleHoldB (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (i : ι) (j : κ) :
    Measurable fun r : ℝ ↦ sampleHoldB A B r i j := by
  simp only [sampleHoldB, Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun l _ ↦
    (continuous_expc_smul_apply A i l).measurable.mul measurable_const

/-- Matrix exponential power series `matExp(X) := ∑_{k=0}^∞ X^k / k!` used for the
continuous-time sample-and-hold discretization on p. 52. -/
noncomputable def matExp (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • X ^ k

/-- The matrix exponential power series converges for every square real matrix `X`. -/
lemma summable_matExp (X : Matrix ι ι ℝ) :
    Summable fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • X ^ k := by
  refine Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ ?_
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (entryL1Norm X)) fun k ↦ ?_
  have hinv_nonneg : (0 : ℝ) ≤ (k.factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  simp only [Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hinv_nonneg, div_eq_mul_inv]
  calc
    (k.factorial : ℝ)⁻¹ * |(X ^ k) i j|
        ≤ (k.factorial : ℝ)⁻¹ * entryL1Norm X ^ k :=
          mul_le_mul_of_nonneg_left (abs_pow_apply_le X k i j) hinv_nonneg
    _ = entryL1Norm X ^ k * (k.factorial : ℝ)⁻¹ := mul_comm _ _

/-- Entrywise series formula for `matExp(X)`. -/
lemma matExp_apply (X : Matrix ι ι ℝ) (i j : ι) :
    matExp X i j = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * (X ^ k) i j := by
  let ev : Matrix ι ι ℝ →+ ℝ :=
    { toFun := fun M ↦ M i j
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hev : Continuous ev := (continuous_apply j).comp (continuous_apply i)
  have hhas : HasSum (fun k : ℕ ↦ ev (((k.factorial : ℝ)⁻¹) • X ^ k)) (ev (matExp X)) :=
    (summable_matExp X).hasSum.map ev hev
  exact hhas.tsum_eq.symm

lemma matExp_zero : matExp (0 : Matrix ι ι ℝ) = 1 := by
  ext i j
  rw [matExp_apply]
  have hsingle : (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * ((0 : Matrix ι ι ℝ) ^ k) i j) =
      ((0 : ℕ).factorial : ℝ)⁻¹ * ((0 : Matrix ι ι ℝ) ^ 0) i j := by
    refine tsum_eq_single 0 fun k hk ↦ ?_
    rw [zero_pow hk]
    simp
  rw [hsingle]
  simp

/-- Power-series identity `matExp(t A) = I + t • (expc(t A) * A)`. -/
lemma matExp_smul_eq_one_add (A : Matrix ι ι ℝ) (t : ℝ) :
    matExp (t • A) = 1 + t • (expc (t • A) * A) := by
  rw [matExp, (summable_matExp (t • A)).tsum_eq_zero_add]
  have h0 : ((0 : ℕ).factorial : ℝ)⁻¹ • (t • A) ^ 0 = 1 := by simp
  rw [h0]
  congr 1
  let f : Matrix ι ι ℝ →+ Matrix ι ι ℝ :=
    { toFun := fun M ↦ t • (M * A)
      map_zero' := by simp
      map_add' := fun M N ↦ by rw [add_mul, smul_add] }
  have hf_cont : Continuous f := by
    change Continuous fun M : Matrix ι ι ℝ ↦ t • (M * A)
    exact (continuous_id.mul continuous_const).const_smul t
  have hhas := (summable_expc (t • A)).hasSum.map f hf_cont
  have hterm : ∀ k : ℕ,
      (((k + 1).factorial : ℝ)⁻¹) • (t • A) ^ (k + 1) =
        f ((((k + 1).factorial : ℝ)⁻¹) • (t • A) ^ k) := by
    intro k
    change (((k + 1).factorial : ℝ)⁻¹) • (t • A) ^ (k + 1) =
      t • (((((k + 1).factorial : ℝ)⁻¹) • (t • A) ^ k) * A)
    rw [pow_succ, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul, mul_comm]
  simp_rw [hterm]
  exact hhas.tsum_eq

/-- Left-factor power-series identity `matExp(t A) = I + A * (t • expc(t A))`. -/
lemma matExp_smul_eq_one_add_left (A : Matrix ι ι ℝ) (t : ℝ) :
    matExp (t • A) = 1 + A * (t • expc (t • A)) := by
  rw [matExp, (summable_matExp (t • A)).tsum_eq_zero_add]
  have h0 : ((0 : ℕ).factorial : ℝ)⁻¹ • (t • A) ^ 0 = 1 := by simp
  rw [h0]
  congr 1
  let f : Matrix ι ι ℝ →+ Matrix ι ι ℝ :=
    { toFun := fun M ↦ A * (t • M)
      map_zero' := by simp
      map_add' := fun M N ↦ by rw [smul_add, mul_add] }
  have hf_cont : Continuous f := by
    change Continuous fun M : Matrix ι ι ℝ ↦ A * (t • M)
    exact continuous_const.mul (continuous_const_smul t)
  have hhas := (summable_expc (t • A)).hasSum.map f hf_cont
  have hterm : ∀ k : ℕ,
      (((k + 1).factorial : ℝ)⁻¹) • (t • A) ^ (k + 1) =
        f ((((k + 1).factorial : ℝ)⁻¹) • (t • A) ^ k) := by
    intro k
    change (((k + 1).factorial : ℝ)⁻¹) • (t • A) ^ (k + 1) =
      A * (t • ((((k + 1).factorial : ℝ)⁻¹) • (t • A) ^ k))
    rw [pow_succ', Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm]
  simp_rw [hterm]
  exact hhas.tsum_eq

/-- Term-by-term derivative `(d/dt)(t • expc(t A))_{ij} = (matExp(t A))_{ij}`. -/
lemma hasDerivAt_smul_expc_smul_apply (A : Matrix ι ι ℝ) (i j : ι) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t • expc (t • A)) i j) (matExp (t₀ • A) i j) t₀ := by
  let g : ℕ → ℝ → ℝ := fun k y ↦ (((k + 1).factorial : ℝ)⁻¹) * (y ^ (k + 1) * (A ^ k) i j)
  let g' : ℕ → ℝ → ℝ := fun k y ↦ ((k.factorial : ℝ)⁻¹) * (y ^ k * (A ^ k) i j)
  have hfun_eq : (fun t : ℝ ↦ (t • expc (t • A)) i j) = fun t : ℝ ↦ ∑' k : ℕ, g k t := by
    ext t
    simp only [Matrix.smul_apply, smul_eq_mul, expc_apply, ← tsum_mul_left, g]
    congr 1; ext k
    rw [smul_pow]
    simp only [Matrix.smul_apply, smul_eq_mul, pow_succ']
    ring
  have hval_eq : matExp (t₀ • A) i j = ∑' k : ℕ, g' k t₀ := by
    rw [matExp_apply]
    congr 1; ext k
    rw [smul_pow]
    simp only [Matrix.smul_apply, smul_eq_mul, g']
  rw [hfun_eq, hval_eq]
  let s : Set ℝ := Metric.ball t₀ 1
  let M : ℝ := (|t₀| + 1) * entryL1Norm A
  have hu : Summable fun k : ℕ ↦ M ^ k / (k.factorial : ℝ) :=
    Real.summable_pow_div_factorial M
  have hderiv : ∀ k y, y ∈ s → HasDerivAt (g k) (g' k y) y := by
    intro k y _
    have hpow : HasDerivAt (fun z : ℝ ↦ z ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * y ^ k) y := by
      simpa [Nat.add_sub_cancel] using hasDerivAt_pow (k + 1) y
    have h1 := (hpow.mul_const ((A ^ k) i j)).const_mul (((k + 1).factorial : ℝ)⁻¹)
    have hcoef :
        (((k + 1).factorial : ℝ)⁻¹) * ((((k + 1 : ℕ) : ℝ) * y ^ k) * (A ^ k) i j) =
          g' k y := by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      dsimp only [g']
      rw [hfac, mul_inv]
      field_simp [hk1]
    rw [hcoef] at h1
    exact h1
  have hbound : ∀ k y, y ∈ s → ‖g' k y‖ ≤ M ^ k / (k.factorial : ℝ) := by
    intro k y hy
    have hy_abs : |y| ≤ |t₀| + 1 := by
      have hdist : |y - t₀| < 1 := by
        simpa [s, Metric.mem_ball, Real.dist_eq] using hy
      have htri : |y| ≤ |y - t₀| + |t₀| := by
        simpa [sub_add_cancel] using abs_add_le (y - t₀) t₀
      linarith
    have hinv_nonneg : (0 : ℝ) ≤ (k.factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    simp only [g', Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hinv_nonneg, div_eq_mul_inv]
    calc
      (k.factorial : ℝ)⁻¹ * (|y| ^ k * |(A ^ k) i j|)
          ≤ (k.factorial : ℝ)⁻¹ * ((|t₀| + 1) ^ k * entryL1Norm A ^ k) := by
            refine mul_le_mul_of_nonneg_left ?_ hinv_nonneg
            exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy_abs k)
              (abs_pow_apply_le A k i j) (abs_nonneg _) (pow_nonneg (by positivity) k)
      _ = M ^ k * (k.factorial : ℝ)⁻¹ := by
            rw [← mul_pow]
            dsimp [M]
            ring
  have hg0 : Summable fun k : ℕ ↦ g k t₀ := by
    refine Summable.of_norm_bounded (hu.mul_left (|t₀| + 1)) fun k ↦ ?_
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hinv_le : (((k + 1).factorial : ℝ)⁻¹) ≤ (k.factorial : ℝ)⁻¹ :=
      inv_anti₀ hfac_pos (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k)))
    have hinv_nonneg : (0 : ℝ) ≤ (((k + 1).factorial : ℝ)⁻¹) :=
      inv_nonneg.mpr (Nat.cast_nonneg _)
    have ht0_le : |t₀| ≤ |t₀| + 1 := by linarith
    simp only [g, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hinv_nonneg,
      pow_succ', div_eq_mul_inv]
    calc
      (((k + 1).factorial : ℝ)⁻¹) * (|t₀| * |t₀| ^ k * |(A ^ k) i j|)
          ≤ (k.factorial : ℝ)⁻¹ * ((|t₀| + 1) * (|t₀| + 1) ^ k * entryL1Norm A ^ k) := by
            refine mul_le_mul hinv_le ?_ (by positivity) (inv_nonneg.mpr hfac_pos.le)
            exact mul_le_mul
              (mul_le_mul ht0_le (pow_le_pow_left₀ (abs_nonneg _) ht0_le k) (by positivity)
                (by positivity))
              (abs_pow_apply_le A k i j) (abs_nonneg _) (by positivity)
      _ = (|t₀| + 1) * (M ^ k * (k.factorial : ℝ)⁻¹) := by
            dsimp [M]; rw [mul_pow]; ring
  exact hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball t₀ 1).isPreconnected hderiv hbound (Metric.mem_ball_self zero_lt_one) hg0
    (Metric.mem_ball_self zero_lt_one)

/-- Helper: `HasDerivAt` distributes over finite sums. -/
private lemma hasDerivAt_finsetSum {α : Type*} (s : Finset α)
    (f : α → ℝ → ℝ) (f' : α → ℝ) (x : ℝ)
    (hf : ∀ a ∈ s, HasDerivAt (f a) (f' a) x) :
    HasDerivAt (fun t ↦ ∑ a ∈ s, f a t) (∑ a ∈ s, f' a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const x (0 : ℝ)
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have heq : (fun t ↦ ∑ b ∈ insert a s, f b t) = fun t ↦ f a t + ∑ b ∈ s, f b t := by
      ext t; simp [Finset.sum_insert ha]
    rw [heq, Finset.sum_insert ha]
    exact h1.add h2

/-- Entrywise derivative `(d/dt)(matExp(t A))_{ij} = (A * matExp(t A))_{ij}`. -/
lemma hasDerivAt_matExp_smul_apply (A : Matrix ι ι ℝ) (i j : ι) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ matExp (t • A) i j) ((A * matExp (t₀ • A)) i j) t₀ := by
  have heq : (fun t : ℝ ↦ matExp (t • A) i j) =
      fun t : ℝ ↦ (1 : Matrix ι ι ℝ) i j + ∑ l : ι, A i l * (t • expc (t • A)) l j := by
    ext t
    rw [matExp_smul_eq_one_add_left]
    simp only [Matrix.add_apply, Matrix.mul_apply]
  rw [heq]
  have hsum :
      HasDerivAt (fun t : ℝ ↦ ∑ l : ι, A i l * (t • expc (t • A)) l j)
        (∑ l : ι, A i l * matExp (t₀ • A) l j) t₀ :=
    hasDerivAt_finsetSum Finset.univ _ _ t₀ fun l _ ↦
      (hasDerivAt_smul_expc_smul_apply A l j t₀).const_mul (A i l)
  simpa only [Matrix.mul_apply] using hsum.const_add ((1 : Matrix ι ι ℝ) i j)

/-- Continuous-time sample-and-hold state trajectory on `[t₀, t₀ + μ]` under constant
input `u` (Section 5, p. 52): `x(t) = exp((t - t₀) A) x₀ + (t - t₀) expc((t - t₀) A) B u`. -/
noncomputable def sampleHoldTrajectory
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (t₀ : ℝ)
    (x₀ : ι → ℝ) (u : κ → ℝ) (t : ℝ) : ι → ℝ :=
  matExp ((t - t₀) • A) *ᵥ x₀ + (((t - t₀) • expc ((t - t₀) • A)) * B) *ᵥ u

/-- **Sample-and-hold ODE discretization (Poulsen, Davis & Gravagne 2019, p. 52)**:
For constant input `u` on `[t₀, t₀ + μ]`, `x(t) := sampleHoldTrajectory A B t₀ x₀ u t`
satisfies:
1. Initial condition `x(t₀) = x₀`;
2. Continuous-time ODE `x'(t) = A x(t) + B u` for all `t ∈ ℝ`;
3. Discrete step `x(t₀ + μ) = (I + μ 𝒜(μ)) x₀ + μ ℬ(μ) u`;
4. Hilger difference quotient `(x(t₀ + μ) - x(t₀)) / μ = 𝒜(μ) x₀ + ℬ(μ) u` for `μ ≠ 0`. -/
theorem sampleHold_ode_discretization
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (t₀ : ℝ) (x₀ : ι → ℝ) (u : κ → ℝ) :
    sampleHoldTrajectory A B t₀ x₀ u t₀ = x₀ ∧
    (∀ t : ℝ, HasDerivAt (sampleHoldTrajectory A B t₀ x₀ u)
      (A *ᵥ sampleHoldTrajectory A B t₀ x₀ u t + B *ᵥ u) t) ∧
    (∀ μ : ℝ, sampleHoldTrajectory A B t₀ x₀ u (t₀ + μ) =
      (1 + μ • sampleHoldA A μ) *ᵥ x₀ + μ • (sampleHoldB A B μ *ᵥ u)) ∧
    (∀ {μ : ℝ}, μ ≠ 0 →
      μ⁻¹ • (sampleHoldTrajectory A B t₀ x₀ u (t₀ + μ) -
        sampleHoldTrajectory A B t₀ x₀ u t₀) =
        sampleHoldA A μ *ᵥ x₀ + sampleHoldB A B μ *ᵥ u) := by
  have hinit : sampleHoldTrajectory A B t₀ x₀ u t₀ = x₀ := by
    simp [sampleHoldTrajectory, matExp_zero]
  have hstep : ∀ μ : ℝ, sampleHoldTrajectory A B t₀ x₀ u (t₀ + μ) =
      (1 + μ • sampleHoldA A μ) *ᵥ x₀ + μ • (sampleHoldB A B μ *ᵥ u) := by
    intro μ
    simp only [sampleHoldTrajectory, add_sub_cancel_left, sampleHoldA, sampleHoldB]
    rw [matExp_smul_eq_one_add, Matrix.smul_mul, Matrix.smul_mulVec]
  refine ⟨hinit, ?_, hstep, ?_⟩
  · intro t
    rw [hasDerivAt_pi]
    intro i
    have hshift : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t₀
    have h1 : HasDerivAt (fun s : ℝ ↦ (matExp ((s - t₀) • A) *ᵥ x₀) i)
        (((A * matExp ((t - t₀) • A)) *ᵥ x₀) i) t := by
      simp only [Matrix.mulVec, dotProduct]
      refine hasDerivAt_finsetSum Finset.univ _ _ t fun j _ ↦ ?_
      have hd := (hasDerivAt_matExp_smul_apply A i j (t - t₀)).comp t hshift
      rw [mul_one] at hd
      exact hd.mul_const (x₀ j)
    have h2 : HasDerivAt (fun s : ℝ ↦ ((((s - t₀) • expc ((s - t₀) • A)) * B) *ᵥ u) i)
        (((matExp ((t - t₀) • A) * B) *ᵥ u) i) t := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      refine hasDerivAt_finsetSum Finset.univ _ _ t fun m _ ↦ ?_
      have hinner : HasDerivAt
          (fun s : ℝ ↦ ∑ l : ι, ((s - t₀) • expc ((s - t₀) • A)) i l * B l m)
          (∑ l : ι, matExp ((t - t₀) • A) i l * B l m) t :=
        hasDerivAt_finsetSum Finset.univ _ _ t fun l _ ↦ by
          have hd := (hasDerivAt_smul_expc_smul_apply A i l (t - t₀)).comp t hshift
          rw [mul_one] at hd
          exact hd.mul_const (B l m)
      exact hinner.mul_const (u m)
    have hsum : HasDerivAt (fun s : ℝ ↦ sampleHoldTrajectory A B t₀ x₀ u s i)
        (((A * matExp ((t - t₀) • A)) *ᵥ x₀) i + ((matExp ((t - t₀) • A) * B) *ᵥ u) i) t :=
      h1.fun_add h2
    have hrhs :
        (((A * matExp ((t - t₀) • A)) *ᵥ x₀) i + ((matExp ((t - t₀) • A) * B) *ᵥ u) i) =
          (A *ᵥ sampleHoldTrajectory A B t₀ x₀ u t + B *ᵥ u) i := by
      have hvec :
          (A * matExp ((t - t₀) • A)) *ᵥ x₀ + (matExp ((t - t₀) • A) * B) *ᵥ u =
            A *ᵥ sampleHoldTrajectory A B t₀ x₀ u t + B *ᵥ u := by
        dsimp only [sampleHoldTrajectory]
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
        conv_lhs => arg 2; rw [matExp_smul_eq_one_add_left A (t - t₀)]
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_mulVec, Matrix.mul_assoc,
          Matrix.mulVec_mulVec]
        abel
      exact congrArg (fun v : ι → ℝ ↦ v i) hvec
    rwa [hrhs] at hsum
  · intro μ hμ
    rw [hstep μ, hinit, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    have hsub :
        x₀ + μ • (sampleHoldA A μ *ᵥ x₀) + μ • (sampleHoldB A B μ *ᵥ u) - x₀ =
          μ • (sampleHoldA A μ *ᵥ x₀ + sampleHoldB A B μ *ᵥ u) := by
      rw [smul_add]; abel
    rw [hsub, smul_smul, inv_mul_cancel₀ hμ, one_smul]

end ExpcAndSampleHold

section BlockUpperTriangularSpectrum

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A complex scalar `z` lies in `spectrum ℂ M` iff `det (z I - M) = 0`. -/
lemma mem_spectrum_matrix_iff_det_eq_zero (M : Matrix ι ι ℂ) (z : ℂ) :
    z ∈ spectrum ℂ M ↔ (z • (1 : Matrix ι ι ℂ) - M).det = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]

/-- Spectrum splitting for complex block upper-triangular matrices:
`spec(fromBlocks M₁₁ M₁₂ 0 M₂₂) = spec(M₁₁) ∪ spec(M₂₂)`. -/
theorem spectrum_fromBlocks_zero₂₁
    (M₁₁ : Matrix ι ι ℂ) (M₁₂ : Matrix ι κ ℂ) (M₂₂ : Matrix κ κ ℂ) :
    spectrum ℂ (Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂) =
      spectrum ℂ M₁₁ ∪ spectrum ℂ M₂₂ := by
  ext z
  rw [Set.mem_union, mem_spectrum_matrix_iff_det_eq_zero,
    mem_spectrum_matrix_iff_det_eq_zero, mem_spectrum_matrix_iff_det_eq_zero]
  have hblock :
      z • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) - Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂ =
        Matrix.fromBlocks (z • (1 : Matrix ι ι ℂ) - M₁₁) (-M₁₂) 0
          (z • (1 : Matrix κ κ ℂ) - M₂₂) := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, mul_eq_zero]

/-- Spectrum splitting for real block upper-triangular matrices embedded into `ℂ`. -/
theorem spectrum_fromBlocks_zero₂₁_real
    (M₁₁ : Matrix ι ι ℝ) (M₁₂ : Matrix ι κ ℝ) (M₂₂ : Matrix κ κ ℝ) :
    spectrum ℂ ((Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂).map Complex.ofReal) =
      spectrum ℂ (M₁₁.map Complex.ofReal) ∪ spectrum ℂ (M₂₂.map Complex.ofReal) := by
  have hmap :
      (Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂).map Complex.ofReal =
        Matrix.fromBlocks (M₁₁.map Complex.ofReal) (M₁₂.map Complex.ofReal) 0
          (M₂₂.map Complex.ofReal) := by
    ext (i | i) (j | j) <;> simp
  rw [hmap, spectrum_fromBlocks_zero₂₁]

end BlockUpperTriangularSpectrum

section ObserverSystemAlgebra

variable {ι κ ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype ρ]

/-- Coupled state/error system matrix `𝒥(μ)` from eq. (14)
(Poulsen, Davis & Gravagne 2019, p. 53) acting on `(x, ε) ∈ ℝⁿ × ℝⁿ`
represented as `ι ⊕ ι → ℝ`. -/
noncomputable def coupledObserverMatrix
    (𝒜 : ℝ → Matrix ι ι ℝ) (ℬ : ℝ → Matrix ι κ ℝ)
    (C : Matrix ρ ι ℝ) (K : Matrix κ ι ℝ) (H : Matrix ι ρ ℝ)
    (Ahat : Matrix ι ι ℝ) (Bhat : Matrix ι κ ℝ) (μ : ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks
    (𝒜 μ + ℬ μ * K)
    (-(ℬ μ * K))
    ((𝒜 μ - μ⁻¹ • Ahat) + (ℬ μ - μ⁻¹ • Bhat) * K)
    ((μ⁻¹ • Bhat - ℬ μ) * K + μ⁻¹ • (Ahat - H * C))

/-- Block upper-triangular mean matrix `J` from eq. (15)
(Poulsen, Davis & Gravagne 2019, p. 53). -/
def observerMeanMatrix
    (Ahat : Matrix ι ι ℝ) (Bhat : Matrix ι κ ℝ)
    (C : Matrix ρ ι ℝ) (K : Matrix κ ι ℝ) (H : Matrix ι ρ ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks
    (Ahat + Bhat * K)
    (-(Bhat * K))
    0
    (Ahat - H * C)

omit [Fintype ι] [DecidableEq ι] in
/-- Cancellation of `μ⁻¹` in `μ • 𝒥(μ)` whenever `μ ≠ 0`. -/
lemma smul_coupledObserverMatrix_of_ne_zero
    (𝒜 : ℝ → Matrix ι ι ℝ) (ℬ : ℝ → Matrix ι κ ℝ)
    (C : Matrix ρ ι ℝ) (K : Matrix κ ι ℝ) (H : Matrix ι ρ ℝ)
    (Ahat : Matrix ι ι ℝ) (Bhat : Matrix ι κ ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    μ • coupledObserverMatrix 𝒜 ℬ C K H Ahat Bhat μ =
      Matrix.fromBlocks
        (μ • 𝒜 μ + (μ • ℬ μ) * K)
        (-((μ • ℬ μ) * K))
        ((μ • 𝒜 μ - Ahat) + (μ • ℬ μ - Bhat) * K)
        ((Bhat - μ • ℬ μ) * K + (Ahat - H * C)) := by
  unfold coupledObserverMatrix
  rw [Matrix.fromBlocks_smul]
  congr 1
  · rw [smul_add, Matrix.smul_mul]
  · rw [smul_neg, Matrix.smul_mul]
  · rw [smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hμ, one_smul,
      ← Matrix.smul_mul, smul_sub, smul_smul, mul_inv_cancel₀ hμ, one_smul]
  · rw [smul_add, ← Matrix.smul_mul, smul_sub, smul_smul, mul_inv_cancel₀ hμ, one_smul,
      smul_smul, mul_inv_cancel₀ hμ, one_smul]

/-- Exact algebraic derivation of the coupled state/error dynamics (eq. 13 → eq. 14,
pp. 52–53): given the sample-and-hold plant update with feedback `u = K x̂`, the
output `y = C x + D K x̂`, and the observer update (13) with `ε = x - x̂`, the
stacked vector `(x, ε)` evolves according to `(I + μ 𝒥(μ)) (x, ε)` whenever `μ ≠ 0`. -/
theorem coupledObserver_oneStep
    (𝒜 : ℝ → Matrix ι ι ℝ) (ℬ : ℝ → Matrix ι κ ℝ)
    (C : Matrix ρ ι ℝ) (D : Matrix ρ κ ℝ) (K : Matrix κ ι ℝ) (H : Matrix ι ρ ℝ)
    (Ahat : Matrix ι ι ℝ) (Bhat : Matrix ι κ ℝ) {μ : ℝ} (hμ : μ ≠ 0)
    (x xhat : ι → ℝ) :
    let u := K *ᵥ xhat
    let y := C *ᵥ x + D *ᵥ u
    let yhat := C *ᵥ xhat + D *ᵥ u
    let x_next := x + μ • (𝒜 μ *ᵥ x + ℬ μ *ᵥ u)
    let xhat_next := xhat + Ahat *ᵥ xhat + Bhat *ᵥ u + H *ᵥ (y - yhat)
    let ε := x - xhat
    let ε_next := x_next - xhat_next
    Sum.elim x_next ε_next =
      (1 + μ • coupledObserverMatrix 𝒜 ℬ C K H Ahat Bhat μ) *ᵥ (Sum.elim x ε) := by
  intro u y yhat x_next xhat_next ε ε_next
  rw [Matrix.add_mulVec, Matrix.one_mulVec,
    smul_coupledObserverMatrix_of_ne_zero 𝒜 ℬ C K H Ahat Bhat hμ,
    Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hxhat : xhat = x - ε := by
    ext i; simp [ε]
  have hy_sub : y - yhat = C *ᵥ ε := by
    have h1 : y - yhat = C *ᵥ x - C *ᵥ xhat := by
      simp only [y, yhat]; abel
    rw [h1, ← Matrix.mulVec_sub]
  ext (i | i)
  · -- Top block: state `x_next`
    simp only [Pi.add_apply, Sum.elim_inl]
    have htop :
        ((μ • 𝒜 μ + (μ • ℬ μ) * K) *ᵥ x + (-((μ • ℬ μ) * K)) *ᵥ ε) i =
          (μ • (𝒜 μ *ᵥ x + ℬ μ *ᵥ u)) i := by
      have hvec :
          (μ • 𝒜 μ + (μ • ℬ μ) * K) *ᵥ x + (-((μ • ℬ μ) * K)) *ᵥ ε =
            μ • (𝒜 μ *ᵥ x + ℬ μ *ᵥ (K *ᵥ (x - ε))) := by
        simp only [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mul,
          Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_sub, smul_add, smul_sub]
        abel
      rw [← hxhat] at hvec
      exact congrArg (fun v : ι → ℝ ↦ v i) hvec
    change x_next i = x i + ((μ • 𝒜 μ + (μ • ℬ μ) * K) *ᵥ x + (-((μ • ℬ μ) * K)) *ᵥ ε) i
    rw [htop]
    rfl
  · -- Bottom block: estimation error `ε_next`
    simp only [Pi.add_apply, Sum.elim_inr]
    have hbot :
        (((μ • 𝒜 μ - Ahat) + (μ • ℬ μ - Bhat) * K) *ᵥ x +
          ((Bhat - μ • ℬ μ) * K + (Ahat - H * C)) *ᵥ ε) i =
          (μ • (𝒜 μ *ᵥ x + ℬ μ *ᵥ u) - (Ahat *ᵥ xhat + Bhat *ᵥ u + H *ᵥ (y - yhat))) i := by
      have hvec :
          ((μ • 𝒜 μ - Ahat) + (μ • ℬ μ - Bhat) * K) *ᵥ x +
            ((Bhat - μ • ℬ μ) * K + (Ahat - H * C)) *ᵥ ε =
            μ • (𝒜 μ *ᵥ x + ℬ μ *ᵥ (K *ᵥ (x - ε))) -
              (Ahat *ᵥ (x - ε) + Bhat *ᵥ (K *ᵥ (x - ε)) + H *ᵥ (C *ᵥ ε)) := by
        simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mul,
          Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_sub, smul_add, smul_sub]
        abel
      rw [← hxhat, ← hy_sub] at hvec
      exact congrArg (fun v : ι → ℝ ↦ v i) hvec
    have herr : ε_next i =
        ε i + (μ • (𝒜 μ *ᵥ x + ℬ μ *ᵥ u) - (Ahat *ᵥ xhat + Bhat *ᵥ u + H *ᵥ (y - yhat))) i := by
      simp only [ε_next, x_next, xhat_next, ε, Pi.sub_apply, Pi.add_apply]
      ring
    rw [herr, ← hbot]
    rfl

/-- Spectrum of the block upper-triangular mean matrix `J` (eq. 15) splits into
the union of the controller and observer spectra:
`spec(J) = spec(Â + B̂ K) ∪ spec(Â - H C)`. -/
theorem spectrum_observerMeanMatrix_eq
    (Ahat : Matrix ι ι ℝ) (Bhat : Matrix ι κ ℝ)
    (C : Matrix ρ ι ℝ) (K : Matrix κ ι ℝ) (H : Matrix ι ρ ℝ) :
    spectrum ℂ ((observerMeanMatrix Ahat Bhat C K H).map Complex.ofReal) =
      spectrum ℂ ((Ahat + Bhat * K).map Complex.ofReal) ∪
        spectrum ℂ ((Ahat - H * C).map Complex.ofReal) :=
  spectrum_fromBlocks_zero₂₁_real (Ahat + Bhat * K) (-(Bhat * K)) (Ahat - H * C)

/-- `spec(J) ⊆ ℋ₁` iff both `spec(Â + B̂ K) ⊆ ℋ₁` and `spec(Â - H C) ⊆ ℋ₁`. -/
theorem spectrum_observerMeanMatrix_subset_hilgerDisc_one_iff
    (Ahat : Matrix ι ι ℝ) (Bhat : Matrix ι κ ℝ)
    (C : Matrix ρ ι ℝ) (K : Matrix κ ι ℝ) (H : Matrix ι ρ ℝ) :
    spectrum ℂ ((observerMeanMatrix Ahat Bhat C K H).map Complex.ofReal) ⊆ hilgerDisc 1 ↔
      spectrum ℂ ((Ahat + Bhat * K).map Complex.ofReal) ⊆ hilgerDisc 1 ∧
        spectrum ℂ ((Ahat - H * C).map Complex.ofReal) ⊆ hilgerDisc 1 := by
  rw [spectrum_observerMeanMatrix_eq, Set.union_subset_iff]

/-- Equivalence between `I + J` having all eigenvalues in the open unit disk and
`spec(Â + B̂ K) ⊆ ℋ₁ ∧ spec(Â - H C) ⊆ ℋ₁`. -/
theorem forall_spectrum_one_add_observerMeanMatrix_norm_lt_one_iff
    (Ahat : Matrix ι ι ℝ) (Bhat : Matrix ι κ ℝ)
    (C : Matrix ρ ι ℝ) (K : Matrix κ ι ℝ) (H : Matrix ι ρ ℝ) :
    (∀ z ∈ spectrum ℂ ((1 + observerMeanMatrix Ahat Bhat C K H).map Complex.ofReal), ‖z‖ < 1) ↔
      spectrum ℂ ((Ahat + Bhat * K).map Complex.ofReal) ⊆ hilgerDisc 1 ∧
        spectrum ℂ ((Ahat - H * C).map Complex.ofReal) ⊆ hilgerDisc 1 := by
  let J := observerMeanMatrix Ahat Bhat C K H
  have h1 : (∀ z ∈ spectrum ℂ ((1 + J).map Complex.ofReal), ‖z‖ < 1) ↔
      spectralRadius ℂ (matrixComplexCLM (1 + J)) < 1 := by
    rw [spectralRadius_lt_one_iff_forall_spectrum_norm_lt_one, spectrum_matrixComplexCLM]
  have h2 : spectrum ℂ (J.map Complex.ofReal) ⊆ hilgerDisc 1 ↔
      spectralRadius ℂ (matrixComplexCLM (1 + J)) < 1 := by
    simpa [one_smul] using
      spectrum_matrix_subset_hilgerDisc_iff_spectralRadius_lt_one J zero_lt_one
  rw [h1, ← h2]
  exact spectrum_observerMeanMatrix_subset_hilgerDisc_one_iff Ahat Bhat C K H

/-- If `spec(Â + B̂ K) ⊆ ℋ₁` and `spec(Â - H C) ⊆ ℋ₁`, then the Stein operator
`ℒ_J(P) = (I + J)ᵀ P (I + J)` on `SymMatrix (ι ⊕ ι)` has spectral radius `< 1`. -/
lemma spectralRadius_steinStepOp_observerMean_lt_one
    (Ahat : Matrix ι ι ℝ) (Bhat : Matrix ι κ ℝ)
    (C : Matrix ρ ι ℝ) (K : Matrix κ ι ℝ) (H : Matrix ι ρ ℝ)
    (hK : spectrum ℂ ((Ahat + Bhat * K).map Complex.ofReal) ⊆ hilgerDisc 1)
    (hH : spectrum ℂ ((Ahat - H * C).map Complex.ofReal) ⊆ hilgerDisc 1) :
    spectralRadius ℂ (complexifySymOp
      (steinStepOp (1 + observerMeanMatrix Ahat Bhat C K H))) < 1 := by
  have hspec :
      ∀ z ∈ spectrum ℂ ((1 + observerMeanMatrix Ahat Bhat C K H).map Complex.ofReal), ‖z‖ < 1 :=
    (forall_spectrum_one_add_observerMeanMatrix_norm_lt_one_iff Ahat Bhat C K H).mpr ⟨hK, hH⟩
  exact spectralRadius_steinStepOp_lt_one_of_spectrum (observerMeanMatrix Ahat Bhat C K H) hspec

end ObserverSystemAlgebra

section ObserverStabilityCorollaries

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι κ ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype ρ]

/-- Entrywise `L²` integrability for a rectangular graininess-scaled matrix `μ ℬ(μ)`. -/
def HasSquareIntegrableRectCoefficient (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℝ) (ℬ : ℝ → Matrix ι κ ℝ) : Prop :=
  ∀ i j, Integrable (fun ω ↦ (((graininess ω) • ℬ (graininess ω)) i j) ^ 2) P

/-- Entrywise expectation `𝔼[μ₀ ℬ(μ₀)]` for a rectangular coefficient matrix `ℬ`. -/
noncomputable def meanScaledRectMatrix (P : Measure Ω)
    (graininess : Ω → ℕ → ℝ) (ℬ : ℝ → Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ ∫ ω, ((graininess ω 0) • ℬ (graininess ω 0)) i j ∂P

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- Entrywise `L¹` integrability of `μ₀ ℬ(μ₀)` follows from `L²` integrability on a
probability space. -/
lemma integrable_scaledRect_entry_of_hL2
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (ℬ : ℝ → Matrix ι κ ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hℬ : ∀ i j, Measurable fun r : ℝ ↦ ℬ r i j)
    (hℬL2 : HasSquareIntegrableRectCoefficient P (fun ω ↦ graininess ω 0) ℬ)
    (i : ι) (j : κ) :
    Integrable (fun ω ↦ ((graininess ω 0) • ℬ (graininess ω 0)) i j) P := by
  have hmeas : Measurable fun ω ↦ ((graininess ω 0) • ℬ (graininess ω 0)) i j := by
    have hφ : Measurable fun r : ℝ ↦ r * ℬ r i j := measurable_id.mul (hℬ i j)
    simpa [Function.comp_def, Matrix.smul_apply, smul_eq_mul] using hφ.comp (hiid.1 0)
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hℬL2 i j))
    hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  let a := ((graininess ω 0) • ℬ (graininess ω 0)) i j
  have hsq : 0 ≤ (1 - |a|) ^ 2 := sq_nonneg _
  rw [Real.norm_eq_abs]
  change |a| ≤ 1 + a ^ 2
  nlinarith [sq_abs a]

/-- Helper: sum of two square-integrable functions is square-integrable. -/
private lemma integrable_sq_add {P : Measure Ω} {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) (hg2 : Integrable (fun ω ↦ g ω ^ 2) P) :
    Integrable (fun ω ↦ (f ω + g ω) ^ 2) P := by
  refine Integrable.mono' (((hf2.add hg2).const_mul (2 : ℝ)))
    ((hf.add hg).pow 2) (Eventually.of_forall fun ω ↦ ?_)
  have hsq : 0 ≤ (f ω - g ω) ^ 2 := sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (f ω + g ω) ^ 2 ≤ 2 * (f ω ^ 2 + g ω ^ 2)
  nlinarith

/-- Helper: difference of two square-integrable functions is square-integrable. -/
private lemma integrable_sq_sub {P : Measure Ω} {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) (hg2 : Integrable (fun ω ↦ g ω ^ 2) P) :
    Integrable (fun ω ↦ (f ω - g ω) ^ 2) P := by
  refine Integrable.mono' (((hf2.add hg2).const_mul (2 : ℝ)))
    ((hf.sub hg).pow 2) (Eventually.of_forall fun ω ↦ ?_)
  have hsq : 0 ≤ (f ω + g ω) ^ 2 := sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (f ω - g ω) ^ 2 ≤ 2 * (f ω ^ 2 + g ω ^ 2)
  nlinarith

/-- Helper: finite sum of square-integrable functions is square-integrable. -/
private lemma integrable_sq_finsetSum {P : Measure Ω} [IsProbabilityMeasure P]
    {α : Type*} (s : Finset α) (F : α → Ω → ℝ)
    (hmeas : ∀ m ∈ s, AEStronglyMeasurable (F m) P)
    (hsq : ∀ m ∈ s, Integrable (fun ω ↦ F m ω ^ 2) P) :
    Integrable (fun ω ↦ (∑ m ∈ s, F m ω) ^ 2) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have h1 := hsq a (Finset.mem_insert_self a s)
    have h1m := hmeas a (Finset.mem_insert_self a s)
    have h2 := ih (fun m hm ↦ hmeas m (Finset.mem_insert_of_mem hm))
      (fun m hm ↦ hsq m (Finset.mem_insert_of_mem hm))
    have h2m : AEStronglyMeasurable (fun ω ↦ ∑ m ∈ s, F m ω) P :=
      Finset.aestronglyMeasurable_fun_sum s fun m hm ↦ hmeas m (Finset.mem_insert_of_mem hm)
    have hadd := integrable_sq_add h1m h2m h1 h2
    refine hadd.congr (Eventually.of_forall fun ω ↦ ?_)
    simp [Finset.sum_insert ha]

omit [Fintype ι] [DecidableEq ι] in
/-- Entrywise measurability of the coupled matrix `r ↦ 𝒥(r)`. -/
lemma measurable_coupledObserverMatrix
    (𝒜 : ℝ → Matrix ι ι ℝ) (ℬ : ℝ → Matrix ι κ ℝ)
    (C : Matrix ρ ι ℝ) (K : Matrix κ ι ℝ) (H : Matrix ι ρ ℝ)
    (Ahat : Matrix ι ι ℝ) (Bhat : Matrix ι κ ℝ)
    (h𝒜 : ∀ i j, Measurable fun r : ℝ ↦ 𝒜 r i j)
    (hℬ : ∀ i j, Measurable fun r : ℝ ↦ ℬ r i j) :
    ∀ a b : ι ⊕ ι, Measurable fun r : ℝ ↦
      coupledObserverMatrix 𝒜 ℬ C K H Ahat Bhat r a b := by
  intro a b
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      simp only [coupledObserverMatrix, Matrix.fromBlocks_apply₁₁, Matrix.add_apply,
        Matrix.mul_apply]
      exact (h𝒜 i j).add (Finset.measurable_sum Finset.univ fun m _ ↦ (hℬ i m).mul measurable_const)
    | inr j =>
      simp only [coupledObserverMatrix, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
        Matrix.mul_apply]
      exact (Finset.measurable_sum Finset.univ fun m _ ↦ (hℬ i m).mul measurable_const).neg
  | inr i =>
    cases b with
    | inl j =>
      simp only [coupledObserverMatrix, Matrix.fromBlocks_apply₂₁, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      refine ((h𝒜 i j).sub (measurable_inv.mul measurable_const)).add ?_
      exact Finset.measurable_sum Finset.univ fun m _ ↦
        ((hℬ i m).sub (measurable_inv.mul measurable_const)).mul measurable_const
    | inr j =>
      simp only [coupledObserverMatrix, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      refine (Finset.measurable_sum Finset.univ fun m _ ↦
        ((measurable_inv.mul measurable_const).sub (hℬ i m)).mul measurable_const).add ?_
      exact measurable_inv.mul measurable_const

omit [Fintype ι] [DecidableEq ι] in
/-- Automatic `L²` integrability of `μ₀ 𝒥(μ₀)` from `L²` integrability of `μ₀ 𝒜(μ₀)`
and `μ₀ ℬ(μ₀)` when `μ₀ ≠ 0` almost surely. -/
lemma hasSquareIntegrable_coupledObserverMatrix
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ}
    (𝒜 : ℝ → Matrix ι ι ℝ) (ℬ : ℝ → Matrix ι κ ℝ)
    (C : Matrix ρ ι ℝ) (K : Matrix κ ι ℝ) (H : Matrix ι ρ ℝ)
    (Ahat : Matrix ι ι ℝ) (Bhat : Matrix ι κ ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hμ_ne : ∀ᵐ ω ∂P, graininess ω 0 ≠ 0)
    (h𝒜 : ∀ i j, Measurable fun r : ℝ ↦ 𝒜 r i j)
    (hℬ : ∀ i j, Measurable fun r : ℝ ↦ ℬ r i j)
    (h𝒜L2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) 𝒜)
    (hℬL2 : HasSquareIntegrableRectCoefficient P (fun ω ↦ graininess ω 0) ℬ) :
    HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0)
      (coupledObserverMatrix 𝒜 ℬ C K H Ahat Bhat) := by
  have h𝒜m : ∀ i j, AEStronglyMeasurable
      (fun ω ↦ ((graininess ω 0) • 𝒜 (graininess ω 0)) i j) P := fun i j ↦
    (((measurable_id.mul (h𝒜 i j)).comp (hiid.1 0)).aestronglyMeasurable)
  have hℬm : ∀ i m, AEStronglyMeasurable
      (fun ω ↦ ((graininess ω 0) • ℬ (graininess ω 0)) i m) P := fun i m ↦
    (((measurable_id.mul (hℬ i m)).comp (hiid.1 0)).aestronglyMeasurable)
  have hℬK_m : ∀ i j, AEStronglyMeasurable
      (fun ω ↦ (((graininess ω 0) • ℬ (graininess ω 0)) * K) i j) P := fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ ↦
      (hℬm i m).mul aestronglyMeasurable_const
  have hℬK_sq : ∀ i j, Integrable
      (fun ω ↦ ((((graininess ω 0) • ℬ (graininess ω 0)) * K) i j) ^ 2) P := fun i j ↦ by
    simp only [Matrix.mul_apply]
    refine integrable_sq_finsetSum Finset.univ
      (fun m ω ↦ ((graininess ω 0) • ℬ (graininess ω 0)) i m * K m j)
      (fun m _ ↦ (hℬm i m).mul aestronglyMeasurable_const) (fun m _ ↦ ?_)
    have hpt : ∀ ω, (((graininess ω 0) • ℬ (graininess ω 0)) i m * K m j) ^ 2 =
        (K m j ^ 2) * (((graininess ω 0) • ℬ (graininess ω 0)) i m) ^ 2 := fun ω ↦ by ring
    exact ((hℬL2 i m).const_mul (K m j ^ 2)).congr (Eventually.of_forall fun ω ↦ (hpt ω).symm)
  intro a b
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      have hsq := integrable_sq_add (h𝒜m i j) (hℬK_m i j) (h𝒜L2 i j) (hℬK_sq i j)
      refine hsq.congr (hμ_ne.mono fun ω hω ↦ ?_)
      dsimp only
      rw [smul_coupledObserverMatrix_of_ne_zero 𝒜 ℬ C K H Ahat Bhat hω]
      simp
    | inr j =>
      have hsq : Integrable
          (fun ω ↦ (-(((graininess ω 0) • ℬ (graininess ω 0)) * K) i j) ^ 2) P :=
        (hℬK_sq i j).congr (Eventually.of_forall fun ω ↦ by ring)
      refine hsq.congr (hμ_ne.mono fun ω hω ↦ ?_)
      dsimp only
      rw [smul_coupledObserverMatrix_of_ne_zero 𝒜 ℬ C K H Ahat Bhat hω]
      simp
  | inr i =>
    cases b with
    | inl j =>
      have h1m : AEStronglyMeasurable
          (fun ω ↦ ((graininess ω 0) • 𝒜 (graininess ω 0)) i j - Ahat i j) P :=
        (h𝒜m i j).sub aestronglyMeasurable_const
      have h1sq : Integrable
          (fun ω ↦ (((graininess ω 0) • 𝒜 (graininess ω 0)) i j - Ahat i j) ^ 2) P :=
        integrable_sq_sub (h𝒜m i j) aestronglyMeasurable_const (h𝒜L2 i j) (integrable_const _)
      have h2m : AEStronglyMeasurable
          (fun ω ↦ (((graininess ω 0) • ℬ (graininess ω 0)) * K) i j - (Bhat * K) i j) P :=
        (hℬK_m i j).sub aestronglyMeasurable_const
      have h2sq : Integrable
          (fun ω ↦ ((((graininess ω 0) • ℬ (graininess ω 0)) * K) i j - (Bhat * K) i j) ^ 2) P :=
        integrable_sq_sub (hℬK_m i j) aestronglyMeasurable_const (hℬK_sq i j) (integrable_const _)
      have hsq := integrable_sq_add h1m h2m h1sq h2sq
      refine hsq.congr (hμ_ne.mono fun ω hω ↦ ?_)
      dsimp only
      rw [smul_coupledObserverMatrix_of_ne_zero 𝒜 ℬ C K H Ahat Bhat hω]
      simp [Matrix.sub_mul]
    | inr j =>
      have h1m : AEStronglyMeasurable
          (fun ω ↦ (Bhat * K) i j - (((graininess ω 0) • ℬ (graininess ω 0)) * K) i j) P :=
        aestronglyMeasurable_const.sub (hℬK_m i j)
      have h1sq : Integrable
          (fun ω ↦ ((Bhat * K) i j - (((graininess ω 0) • ℬ (graininess ω 0)) * K) i j) ^ 2) P :=
        integrable_sq_sub aestronglyMeasurable_const (hℬK_m i j) (integrable_const _) (hℬK_sq i j)
      have hsq : Integrable
          (fun ω ↦ (((Bhat * K) i j - (((graininess ω 0) • ℬ (graininess ω 0)) * K) i j) +
            (Ahat - H * C) i j) ^ 2) P :=
        integrable_sq_add h1m aestronglyMeasurable_const h1sq (integrable_const _)
      refine hsq.congr (hμ_ne.mono fun ω hω ↦ ?_)
      dsimp only
      rw [smul_coupledObserverMatrix_of_ne_zero 𝒜 ℬ C K H Ahat Bhat hω]
      simp [Matrix.sub_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- **Equation (15) (Poulsen, Davis & Gravagne 2019, p. 53)**:
When `Â = 𝔼[μ 𝒜(μ)]` and `B̂ = 𝔼[μ ℬ(μ)]` (and `μ ≠ 0` a.s.), the expected
scaled coupled matrix `𝔼[μ 𝒥(μ)]` is the block upper-triangular matrix `J`. -/
theorem meanScaledMatrix_coupledObserverMatrix_eq
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ}
    (𝒜 : ℝ → Matrix ι ι ℝ) (ℬ : ℝ → Matrix ι κ ℝ)
    (C : Matrix ρ ι ℝ) (K : Matrix κ ι ℝ) (H : Matrix ι ρ ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hμ_ne : ∀ᵐ ω ∂P, graininess ω 0 ≠ 0)
    (h𝒜 : ∀ i j, Measurable fun r : ℝ ↦ 𝒜 r i j)
    (hℬ : ∀ i j, Measurable fun r : ℝ ↦ ℬ r i j)
    (h𝒜L2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) 𝒜)
    (hℬL2 : HasSquareIntegrableRectCoefficient P (fun ω ↦ graininess ω 0) ℬ) :
    let Ahat := meanScaledMatrix P graininess 𝒜
    let Bhat := meanScaledRectMatrix P graininess ℬ
    meanScaledMatrix P graininess (coupledObserverMatrix 𝒜 ℬ C K H Ahat Bhat) =
      observerMeanMatrix Ahat Bhat C K H := by
  intro Ahat Bhat
  have h𝒜int : ∀ i j, Integrable (fun ω ↦ ((graininess ω 0) • 𝒜 (graininess ω 0)) i j) P :=
    fun i j ↦ integrable_scaledA_entry_of_hL2 P 𝒜 hiid h𝒜 h𝒜L2 0 i j
  have hℬint : ∀ i m, Integrable (fun ω ↦ ((graininess ω 0) • ℬ (graininess ω 0)) i m) P :=
    fun i m ↦ integrable_scaledRect_entry_of_hL2 P ℬ hiid hℬ hℬL2 i m
  have hℬK_int : ∀ i j,
      Integrable (fun ω ↦ (((graininess ω 0) • ℬ (graininess ω 0)) * K) i j) P := by
    intro i j
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum Finset.univ fun m _ ↦ (hℬint i m).mul_const (K m j)
  have hℬK_exp : ∀ i j,
      (∫ ω, (((graininess ω 0) • ℬ (graininess ω 0)) * K) i j ∂P) = (Bhat * K) i j := by
    intro i j
    simp only [Matrix.mul_apply]
    rw [integral_finsetSum Finset.univ fun m _ ↦ (hℬint i m).mul_const (K m j)]
    apply Finset.sum_congr rfl; intro m _
    rw [integral_mul_const]
    rfl
  ext a b
  change (∫ ω, ((graininess ω 0) • coupledObserverMatrix 𝒜 ℬ C K H Ahat Bhat
      (graininess ω 0)) a b ∂P) = observerMeanMatrix Ahat Bhat C K H a b
  have hcongr :
      (∫ ω, ((graininess ω 0) • coupledObserverMatrix 𝒜 ℬ C K H Ahat Bhat
          (graininess ω 0)) a b ∂P) =
        ∫ ω, (Matrix.fromBlocks
          ((graininess ω 0) • 𝒜 (graininess ω 0) +
            ((graininess ω 0) • ℬ (graininess ω 0)) * K)
          (-(((graininess ω 0) • ℬ (graininess ω 0)) * K))
          (((graininess ω 0) • 𝒜 (graininess ω 0) - Ahat) +
            ((graininess ω 0) • ℬ (graininess ω 0) - Bhat) * K)
          ((Bhat - (graininess ω 0) • ℬ (graininess ω 0)) * K + (Ahat - H * C))) a b ∂P :=
    integral_congr_ae (hμ_ne.mono fun ω hω ↦ by
      dsimp only
      rw [smul_coupledObserverMatrix_of_ne_zero 𝒜 ℬ C K H Ahat Bhat hω])
  rw [hcongr]
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, observerMeanMatrix]
      rw [integral_add (h𝒜int i j) (hℬK_int i j), hℬK_exp i j]
      rfl
    | inr j =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, observerMeanMatrix]
      rw [integral_neg, hℬK_exp i j]
  | inr i =>
    cases b with
    | inl j =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.sub_apply,
        Matrix.sub_mul, observerMeanMatrix, Matrix.zero_apply]
      have h1 : Integrable (fun ω ↦ ((graininess ω 0) • 𝒜 (graininess ω 0)) i j - Ahat i j) P :=
        (h𝒜int i j).sub (integrable_const _)
      have h2 : Integrable
          (fun ω ↦ (((graininess ω 0) • ℬ (graininess ω 0)) * K) i j - (Bhat * K) i j) P :=
        (hℬK_int i j).sub (integrable_const _)
      rw [integral_add h1 h2, integral_sub (h𝒜int i j) (integrable_const _),
        integral_sub (hℬK_int i j) (integrable_const _),
        hℬK_exp i j, integral_const, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      change (Ahat i j - Ahat i j) + ((Bhat * K) i j - (Bhat * K) i j) = 0
      ring
    | inr j =>
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply,
        Matrix.sub_mul, observerMeanMatrix]
      have h1 : Integrable
          (fun ω ↦ (Bhat * K) i j - (((graininess ω 0) • ℬ (graininess ω 0)) * K) i j) P :=
        (integrable_const _).sub (hℬK_int i j)
      have h2 : Integrable (fun _ : Ω ↦ Ahat i j - (H * C) i j) P := integrable_const _
      rw [integral_add h1 h2, integral_sub (integrable_const _) (hℬK_int i j),
        hℬK_exp i j, integral_const, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      ring

/-- Helper: congruence for `neumannSymOp` when the underlying operator is equal. -/
private lemma neumannSymOp_congr {α : Type*} [Fintype α] [DecidableEq α]
    {L₁ L₂ : SymMatrix α →ₗ[ℝ] SymMatrix α} (hEq : L₁ = L₂)
    (h₁ : spectralRadius ℂ (complexifySymOp L₁) < 1)
    (h₂ : spectralRadius ℂ (complexifySymOp L₂) < 1) :
    neumannSymOp L₁ h₁ = neumannSymOp L₂ h₂ := by
  subst hEq
  rfl

/-- **Corollary 3 (Poulsen, Davis & Gravagne 2019, p. 53)** — fixed `(H, K)` form
(correcting the printed `H(n)` → `H(2n)` and `P` → `X` typos):
For observer matrices `Â = 𝔼[μ 𝒜(μ)]`, `B̂ = 𝔼[μ ℬ(μ)]` and fixed gains `(H, K)`,
the coupled error and state dynamics (14) are mean-square exponentially stable
if and only if `spec(Â + B̂ K) ⊆ ℋ₁`, `spec(Â - H C) ⊆ ℋ₁`, and
`r((I - ℒ_J)⁻¹ Π) < 1`. -/
theorem paper_corollary_3
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ}
    (𝒜 : ℝ → Matrix ι ι ℝ) (ℬ : ℝ → Matrix ι κ ℝ)
    (C : Matrix ρ ι ℝ) (K : Matrix κ ι ℝ) (H : Matrix ι ρ ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hμ_ne : ∀ᵐ ω ∂P, graininess ω 0 ≠ 0)
    (h𝒜 : ∀ i j, Measurable fun r : ℝ ↦ 𝒜 r i j)
    (hℬ : ∀ i j, Measurable fun r : ℝ ↦ ℬ r i j)
    (h𝒜L2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) 𝒜)
    (hℬL2 : HasSquareIntegrableRectCoefficient P (fun ω ↦ graininess ω 0) ℬ) :
    let Ahat := meanScaledMatrix P graininess 𝒜
    let Bhat := meanScaledRectMatrix P graininess ℬ
    let J_fn := coupledObserverMatrix 𝒜 ℬ C K H Ahat Bhat
    let J := observerMeanMatrix Ahat Bhat C K H
    let hJ_meas := measurable_coupledObserverMatrix 𝒜 ℬ C K H Ahat Bhat h𝒜 hℬ
    let hJ_L2 := hasSquareIntegrable_coupledObserverMatrix P 𝒜 ℬ C K H Ahat Bhat
      hiid hμ_ne h𝒜 hℬ h𝒜L2 hℬL2
    let PiOp := centeredNoiseSymOp P J_fn hiid hJ_meas hJ_L2
    IsMeanSquareExponentiallyStable P (matrixEvolution graininess J_fn) ↔
      ∃ (hK : spectrum ℂ ((Ahat + Bhat * K).map Complex.ofReal) ⊆ hilgerDisc 1)
        (hH : spectrum ℂ ((Ahat - H * C).map Complex.ofReal) ⊆ hilgerDisc 1),
        spectralRadius ℂ (complexifySymOp
          ((neumannSymOp (steinStepOp (1 + J))
            (spectralRadius_steinStepOp_observerMean_lt_one Ahat Bhat C K H hK hH)).comp
            PiOp)) < 1 := by
  intro Ahat Bhat J_fn J hJ_meas hJ_L2 PiOp
  have hmean : meanScaledMatrix P graininess J_fn = J :=
    meanScaledMatrix_coupledObserverMatrix_eq P 𝒜 ℬ C K H hiid hμ_ne h𝒜 hℬ h𝒜L2 hℬL2
  have hthm := (paper_theorem_2 P J_fn hiid hJ_meas hJ_L2).out 2 6
  rw [hthm]
  have hL_eq : steinStepOp (1 + meanScaledMatrix P graininess J_fn) = steinStepOp (1 + J) := by
    rw [hmean]
  constructor
  · rintro ⟨hJspec, hr⟩
    have hJspec' : ∀ z ∈ spectrum ℂ ((1 + J).map Complex.ofReal), ‖z‖ < 1 := by
      rwa [← hmean]
    obtain ⟨hK, hH⟩ :=
      (forall_spectrum_one_add_observerMeanMatrix_norm_lt_one_iff Ahat Bhat C K H).mp hJspec'
    refine ⟨hK, hH, ?_⟩
    have hneum :
        neumannSymOp (steinStepOp (1 + meanScaledMatrix P graininess J_fn))
          (spectralRadius_steinStepOp_lt_one_of_spectrum (meanScaledMatrix P graininess J_fn) hJspec) =
        neumannSymOp (steinStepOp (1 + J))
          (spectralRadius_steinStepOp_observerMean_lt_one Ahat Bhat C K H hK hH) :=
      neumannSymOp_congr hL_eq _ _
    simpa only [hneum] using hr
  · rintro ⟨hK, hH, hr⟩
    have hJspec' : ∀ z ∈ spectrum ℂ ((1 + J).map Complex.ofReal), ‖z‖ < 1 :=
      (forall_spectrum_one_add_observerMeanMatrix_norm_lt_one_iff Ahat Bhat C K H).mpr ⟨hK, hH⟩
    have hJspec :
        ∀ z ∈ spectrum ℂ ((1 + meanScaledMatrix P graininess J_fn).map Complex.ofReal), ‖z‖ < 1 := by
      rwa [hmean]
    refine ⟨hJspec, ?_⟩
    have hneum :
        neumannSymOp (steinStepOp (1 + meanScaledMatrix P graininess J_fn))
          (spectralRadius_steinStepOp_lt_one_of_spectrum (meanScaledMatrix P graininess J_fn) hJspec) =
        neumannSymOp (steinStepOp (1 + J))
          (spectralRadius_steinStepOp_observerMean_lt_one Ahat Bhat C K H hK hH) :=
      neumannSymOp_congr hL_eq _ _
    simpa only [hneum] using hr

/-- **Corollary 3 (existential stabilization form)**:
There exist gains `(H, K)` rendering the coupled dynamics (14) mean-square
exponentially stable iff there exist `(H, K)` satisfying `spec(Â + B̂ K) ⊆ ℋ₁`,
`spec(Â - H C) ⊆ ℋ₁`, and `r((I - ℒ_J)⁻¹ Π) < 1`. -/
theorem paper_corollary_3_exists
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ}
    (𝒜 : ℝ → Matrix ι ι ℝ) (ℬ : ℝ → Matrix ι κ ℝ) (C : Matrix ρ ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hμ_ne : ∀ᵐ ω ∂P, graininess ω 0 ≠ 0)
    (h𝒜 : ∀ i j, Measurable fun r : ℝ ↦ 𝒜 r i j)
    (hℬ : ∀ i j, Measurable fun r : ℝ ↦ ℬ r i j)
    (h𝒜L2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) 𝒜)
    (hℬL2 : HasSquareIntegrableRectCoefficient P (fun ω ↦ graininess ω 0) ℬ) :
    let Ahat := meanScaledMatrix P graininess 𝒜
    let Bhat := meanScaledRectMatrix P graininess ℬ
    (∃ (H : Matrix ι ρ ℝ) (K : Matrix κ ι ℝ),
      IsMeanSquareExponentiallyStable P
        (matrixEvolution graininess (coupledObserverMatrix 𝒜 ℬ C K H Ahat Bhat))) ↔
    (∃ (H : Matrix ι ρ ℝ) (K : Matrix κ ι ℝ)
      (hK : spectrum ℂ ((Ahat + Bhat * K).map Complex.ofReal) ⊆ hilgerDisc 1)
      (hH : spectrum ℂ ((Ahat - H * C).map Complex.ofReal) ⊆ hilgerDisc 1),
      spectralRadius ℂ (complexifySymOp
        ((neumannSymOp (steinStepOp (1 + observerMeanMatrix Ahat Bhat C K H))
          (spectralRadius_steinStepOp_observerMean_lt_one Ahat Bhat C K H hK hH)).comp
          (centeredNoiseSymOp P (coupledObserverMatrix 𝒜 ℬ C K H Ahat Bhat) hiid
            (measurable_coupledObserverMatrix 𝒜 ℬ C K H Ahat Bhat h𝒜 hℬ)
            (hasSquareIntegrable_coupledObserverMatrix P 𝒜 ℬ C K H Ahat Bhat
              hiid hμ_ne h𝒜 hℬ h𝒜L2 hℬL2)))) < 1) := by
  intro Ahat Bhat
  exact exists_congr fun H ↦ exists_congr fun K ↦
    paper_corollary_3 P 𝒜 ℬ C K H hiid hμ_ne h𝒜 hℬ h𝒜L2 hℬL2

/-- **Corollary 4 (Poulsen, Davis & Gravagne 2019, pp. 53–54)** — with explicit
Lyapunov solution to (16) and corrected `J, 𝒥(μ)` notation in (18):
If `spec(Â + B̂ K) ⊆ ℋ₁`, `spec(Â - H C) ⊆ ℋ₁`, and
`‖∑_{j=0}^∞ (J + I)^j ((J + I)ᵀ)^j‖_op * ‖∑_k var([μ 𝒥(μ)]_k)‖_op < 1`,
then eq. (16) admits a positive-definite solution `Q > 0` and the coupled error
and state dynamics (14) are mean-square exponentially stable. -/
theorem paper_corollary_4_with_lyapunov_solution
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ}
    (𝒜 : ℝ → Matrix ι ι ℝ) (ℬ : ℝ → Matrix ι κ ℝ)
    (C : Matrix ρ ι ℝ) (K : Matrix κ ι ℝ) (H : Matrix ι ρ ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hμ_ne : ∀ᵐ ω ∂P, graininess ω 0 ≠ 0)
    (h𝒜 : ∀ i j, Measurable fun r : ℝ ↦ 𝒜 r i j)
    (hℬ : ∀ i j, Measurable fun r : ℝ ↦ ℬ r i j)
    (h𝒜L2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) 𝒜)
    (hℬL2 : HasSquareIntegrableRectCoefficient P (fun ω ↦ graininess ω 0) ℬ)
    (hK : spectrum ℂ ((meanScaledMatrix P graininess 𝒜 +
      meanScaledRectMatrix P graininess ℬ * K).map Complex.ofReal) ⊆ hilgerDisc 1)
    (hH : spectrum ℂ ((meanScaledMatrix P graininess 𝒜 - H * C).map Complex.ofReal) ⊆
      hilgerDisc 1)
    (halpha :
      spectralNorm (transposeSteinGramian (1 + observerMeanMatrix
        (meanScaledMatrix P graininess 𝒜) (meanScaledRectMatrix P graininess ℬ) C K H)) *
      spectralNorm (sumColumnVariance P graininess (coupledObserverMatrix 𝒜 ℬ C K H
        (meanScaledMatrix P graininess 𝒜) (meanScaledRectMatrix P graininess ℬ))) < 1) :
    let Ahat := meanScaledMatrix P graininess 𝒜
    let Bhat := meanScaledRectMatrix P graininess ℬ
    let J_fn := coupledObserverMatrix 𝒜 ℬ C K H Ahat Bhat
    let hJ_meas := measurable_coupledObserverMatrix 𝒜 ℬ C K H Ahat Bhat h𝒜 hℬ
    let hJ_L2 := hasSquareIntegrable_coupledObserverMatrix P 𝒜 ℬ C K H Ahat Bhat
      hiid hμ_ne h𝒜 hℬ h𝒜L2 hℬL2
    (∃ Q : SymMatrix (ι ⊕ ι), Q.val.PosDef ∧
        lyapSymOp P J_fn hiid hJ_meas hJ_L2 Q = -SymMatrix.one) ∧
      IsMeanSquareExponentiallyStable P (matrixEvolution graininess J_fn) := by
  intro Ahat Bhat J_fn hJ_meas hJ_L2
  have hmean : meanScaledMatrix P graininess J_fn = observerMeanMatrix Ahat Bhat C K H :=
    meanScaledMatrix_coupledObserverMatrix_eq P 𝒜 ℬ C K H hiid hμ_ne h𝒜 hℬ h𝒜L2 hℬL2
  have hspec : spectrum ℂ ((meanScaledMatrix P graininess J_fn).map Complex.ofReal) ⊆
      hilgerDisc 1 := by
    rw [hmean]
    exact (spectrum_observerMeanMatrix_subset_hilgerDisc_one_iff Ahat Bhat C K H).mpr ⟨hK, hH⟩
  have halpha' : ranReuringsAlpha P graininess J_fn < 1 := by
    simpa only [ranReuringsAlpha, hmean] using halpha
  exact paper_theorem_4_with_lyapunov_solution P J_fn hiid hJ_meas hJ_L2 hspec halpha'

/-- **Corollary 4 (Poulsen, Davis & Gravagne 2019, p. 53)** — fixed `(H, K)` form. -/
theorem paper_corollary_4
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ}
    (𝒜 : ℝ → Matrix ι ι ℝ) (ℬ : ℝ → Matrix ι κ ℝ)
    (C : Matrix ρ ι ℝ) (K : Matrix κ ι ℝ) (H : Matrix ι ρ ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hμ_ne : ∀ᵐ ω ∂P, graininess ω 0 ≠ 0)
    (h𝒜 : ∀ i j, Measurable fun r : ℝ ↦ 𝒜 r i j)
    (hℬ : ∀ i j, Measurable fun r : ℝ ↦ ℬ r i j)
    (h𝒜L2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) 𝒜)
    (hℬL2 : HasSquareIntegrableRectCoefficient P (fun ω ↦ graininess ω 0) ℬ)
    (hK : spectrum ℂ ((meanScaledMatrix P graininess 𝒜 +
      meanScaledRectMatrix P graininess ℬ * K).map Complex.ofReal) ⊆ hilgerDisc 1)
    (hH : spectrum ℂ ((meanScaledMatrix P graininess 𝒜 - H * C).map Complex.ofReal) ⊆
      hilgerDisc 1)
    (halpha :
      spectralNorm (transposeSteinGramian (1 + observerMeanMatrix
        (meanScaledMatrix P graininess 𝒜) (meanScaledRectMatrix P graininess ℬ) C K H)) *
      spectralNorm (sumColumnVariance P graininess (coupledObserverMatrix 𝒜 ℬ C K H
        (meanScaledMatrix P graininess 𝒜) (meanScaledRectMatrix P graininess ℬ))) < 1) :
    IsMeanSquareExponentiallyStable P
      (matrixEvolution graininess (coupledObserverMatrix 𝒜 ℬ C K H
        (meanScaledMatrix P graininess 𝒜) (meanScaledRectMatrix P graininess ℬ))) :=
  (paper_corollary_4_with_lyapunov_solution P 𝒜 ℬ C K H hiid hμ_ne h𝒜 hℬ h𝒜L2 hℬL2
    hK hH halpha).2

/-- **Corollary 4 (existential stabilization form)**. -/
theorem paper_corollary_4_exists
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ}
    (𝒜 : ℝ → Matrix ι ι ℝ) (ℬ : ℝ → Matrix ι κ ℝ) (C : Matrix ρ ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hμ_ne : ∀ᵐ ω ∂P, graininess ω 0 ≠ 0)
    (h𝒜 : ∀ i j, Measurable fun r : ℝ ↦ 𝒜 r i j)
    (hℬ : ∀ i j, Measurable fun r : ℝ ↦ ℬ r i j)
    (h𝒜L2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) 𝒜)
    (hℬL2 : HasSquareIntegrableRectCoefficient P (fun ω ↦ graininess ω 0) ℬ)
    (hex : ∃ (H : Matrix ι ρ ℝ) (K : Matrix κ ι ℝ),
      spectrum ℂ ((meanScaledMatrix P graininess 𝒜 +
        meanScaledRectMatrix P graininess ℬ * K).map Complex.ofReal) ⊆ hilgerDisc 1 ∧
      spectrum ℂ ((meanScaledMatrix P graininess 𝒜 - H * C).map Complex.ofReal) ⊆
        hilgerDisc 1 ∧
      spectralNorm (transposeSteinGramian (1 + observerMeanMatrix
        (meanScaledMatrix P graininess 𝒜) (meanScaledRectMatrix P graininess ℬ) C K H)) *
      spectralNorm (sumColumnVariance P graininess (coupledObserverMatrix 𝒜 ℬ C K H
        (meanScaledMatrix P graininess 𝒜) (meanScaledRectMatrix P graininess ℬ))) < 1) :
    ∃ (H : Matrix ι ρ ℝ) (K : Matrix κ ι ℝ),
      IsMeanSquareExponentiallyStable P
        (matrixEvolution graininess (coupledObserverMatrix 𝒜 ℬ C K H
          (meanScaledMatrix P graininess 𝒜) (meanScaledRectMatrix P graininess ℬ))) := by
  obtain ⟨H, K, hK, hH, halpha⟩ := hex
  exact ⟨H, K, paper_corollary_4 P 𝒜 ℬ C K H hiid hμ_ne h𝒜 hℬ h𝒜L2 hℬL2 hK hH halpha⟩

/-- Specialization of **Corollary 3** to the continuous-time sample-and-hold plant
`𝒜(μ) = expc(μ A) A`, `ℬ(μ) = expc(μ A) B` on a `StochasticTimeScale`, discharging
measurability and positivity automatically. -/
theorem sampleHold_corollary_3
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : StochasticTimeScale P)
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (C : Matrix ρ ι ℝ) (K : Matrix κ ι ℝ) (H : Matrix ι ρ ℝ)
    (h𝒜L2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ T.graininess ω 0) (sampleHoldA A))
    (hℬL2 : HasSquareIntegrableRectCoefficient P (fun ω ↦ T.graininess ω 0) (sampleHoldB A B)) :
    let Ahat := meanScaledMatrix P T.graininess (sampleHoldA A)
    let Bhat := meanScaledRectMatrix P T.graininess (sampleHoldB A B)
    let J_fn := coupledObserverMatrix (sampleHoldA A) (sampleHoldB A B) C K H Ahat Bhat
    let J := observerMeanMatrix Ahat Bhat C K H
    let hμ_ne : ∀ᵐ ω ∂P, T.graininess ω 0 ≠ 0 :=
      Eventually.of_forall fun ω ↦ (T.positive ω 0).ne'
    let hJ_meas := measurable_coupledObserverMatrix (sampleHoldA A) (sampleHoldB A B)
      C K H Ahat Bhat (measurable_sampleHoldA A) (measurable_sampleHoldB A B)
    let hJ_L2 := hasSquareIntegrable_coupledObserverMatrix P (sampleHoldA A) (sampleHoldB A B)
      C K H Ahat Bhat T.iid hμ_ne (measurable_sampleHoldA A) (measurable_sampleHoldB A B)
      h𝒜L2 hℬL2
    let PiOp := centeredNoiseSymOp P J_fn T.iid hJ_meas hJ_L2
    IsMeanSquareExponentiallyStable P (matrixEvolution T.graininess J_fn) ↔
      ∃ (hK : spectrum ℂ ((Ahat + Bhat * K).map Complex.ofReal) ⊆ hilgerDisc 1)
        (hH : spectrum ℂ ((Ahat - H * C).map Complex.ofReal) ⊆ hilgerDisc 1),
        spectralRadius ℂ (complexifySymOp
          ((neumannSymOp (steinStepOp (1 + J))
            (spectralRadius_steinStepOp_observerMean_lt_one Ahat Bhat C K H hK hH)).comp
            PiOp)) < 1 :=
  paper_corollary_3 P (sampleHoldA A) (sampleHoldB A B) C K H T.iid
    (Eventually.of_forall fun ω ↦ (T.positive ω 0).ne')
    (measurable_sampleHoldA A) (measurable_sampleHoldB A B) h𝒜L2 hℬL2

/-- Specialization of **Corollary 4** to the continuous-time sample-and-hold plant
`𝒜(μ) = expc(μ A) A`, `ℬ(μ) = expc(μ A) B` on a `StochasticTimeScale`, discharging
measurability and positivity automatically. -/
theorem sampleHold_corollary_4
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : StochasticTimeScale P)
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (C : Matrix ρ ι ℝ) (K : Matrix κ ι ℝ) (H : Matrix ι ρ ℝ)
    (h𝒜L2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ T.graininess ω 0) (sampleHoldA A))
    (hℬL2 : HasSquareIntegrableRectCoefficient P (fun ω ↦ T.graininess ω 0) (sampleHoldB A B))
    (hK : spectrum ℂ ((meanScaledMatrix P T.graininess (sampleHoldA A) +
      meanScaledRectMatrix P T.graininess (sampleHoldB A B) * K).map Complex.ofReal) ⊆
        hilgerDisc 1)
    (hH : spectrum ℂ ((meanScaledMatrix P T.graininess (sampleHoldA A) - H * C).map Complex.ofReal) ⊆
        hilgerDisc 1)
    (halpha :
      spectralNorm (transposeSteinGramian (1 + observerMeanMatrix
        (meanScaledMatrix P T.graininess (sampleHoldA A))
        (meanScaledRectMatrix P T.graininess (sampleHoldB A B)) C K H)) *
      spectralNorm (sumColumnVariance P T.graininess (coupledObserverMatrix
        (sampleHoldA A) (sampleHoldB A B) C K H
        (meanScaledMatrix P T.graininess (sampleHoldA A))
        (meanScaledRectMatrix P T.graininess (sampleHoldB A B)))) < 1) :
    IsMeanSquareExponentiallyStable P
      (matrixEvolution T.graininess (coupledObserverMatrix
        (sampleHoldA A) (sampleHoldB A B) C K H
        (meanScaledMatrix P T.graininess (sampleHoldA A))
        (meanScaledRectMatrix P T.graininess (sampleHoldB A B)))) :=
  paper_corollary_4 P (sampleHoldA A) (sampleHoldB A B) C K H T.iid
    (Eventually.of_forall fun ω ↦ (T.positive ω 0).ne')
    (measurable_sampleHoldA A) (measurable_sampleHoldB A B) h𝒜L2 hℬL2 hK hH halpha

end ObserverStabilityCorollaries

end StochTimeScale
