import StochTimeScale.Chapter4Riccati
import StochTimeScale.Theorem32Complete

/-!
# Chapter 4: Infinite-Horizon Optimal Control (Theorem 3, IFAC 2017)

This module formalizes Section 4 of Poulsen, Davis & Gravagne (2017),
*Optimal Control on Stochastic Time Scales* (20th IFAC World Congress,
pp. 15428–15430):

- **Loewner monotone convergence** (`tendsto_of_loewner_mono_bdd`): any
  Loewner-increasing sequence of symmetric real matrices with bounded quadratic
  forms converges entrywise to a symmetric limit matrix `V` with `V_N ≤ V`.
- **Continuity of the Riccati operator** (`continuousAt_riccatiOp`): `ℛ` is
  continuous at any symmetric `V ≥ 0` with `S(V) > 0`.
- **Theorem 3(1)** (`theorem_3_part1_converges`): under `𝔼[μ] > 0`, `Q > 0`,
  `R > 0`, and a uniform quadratic-form upper bound on `V₀(N) = ℛ^[N](0)`
  (supplied by static feedback stabilizability), `V₀(N) → V` entrywise for a
  positive definite symmetric limit `V > 0`.
- **Theorem 3(2)** (`theorem_3_part2_stsare`): the limit `V` satisfies the
  `μ`-varying stochastic time-scale algebraic Riccati equation `V = ℛ(V)`
  (`μ`-STSARE).
- **Theorem 3(3)** (`theorem_3_part3_lyapunov`): with optimal gain
  `K = riccatiGain P μ A B R V`, the closed-loop system satisfies the strict
  Lyapunov inequality `𝔼[C(μ)ᵀ V C(μ)] - V = -𝔼[μ] (Q + Kᵀ R K) < 0` with
  `V > 0`, yielding mean-square exponential stability via Theorem 1.
- **Theorem 3(4)** (`theorem_3_part4_optimal_cost`): telescoping eq. (6)
  yields `∑_{j=0}^{N-1} 𝔼[μ] 𝔼[xⱼᵀ (Q + Kᵀ R K) xⱼ] = x₀ᵀ V x₀ - 𝔼[x_Nᵀ V x_N]`,
  so the infinite-horizon cost of `u* = K x` equals `x₀ᵀ V x₀`.
-/

namespace StochTimeScale

open Filter MeasureTheory Topology
open scoped Matrix

section LoewnerConvergence

private lemma continuous_finsetSum {X α : Type*} [TopologicalSpace X] [DecidableEq α]
    (s : Finset α) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_finsetSum {X α : Type*} [DecidableEq α] {l : Filter X}
    (s : Finset α) (f : α → X → ℝ) (c : α → ℝ)
    (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (c a))) :
    Tendsto (fun x ↦ ∑ a ∈ s, f a x) l (𝓝 (∑ a ∈ s, c a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Polarization identity for a symmetric real matrix `M`:
`M i j = (1/2) * ((e_i + e_j)ᵀ M (e_i + e_j) - e_iᵀ M e_i - e_jᵀ M e_j)`. -/
lemma symm_entry_eq_polarization (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (i j : ι) :
    let e : ι → (ι → ℝ) := fun k ↦ Pi.single k (1 : ℝ)
    M i j = (1 / 2 : ℝ) *
      (dotProduct (e i + e j) (M *ᵥ (e i + e j)) -
        dotProduct (e i) (M *ᵥ e i) -
        dotProduct (e j) (M *ᵥ e j)) := by
  intro e
  have hMt : Mᵀ = M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  have hsym : M j i = M i j := by
    have h := congr_fun (congr_fun hMt i) j
    simpa [Matrix.transpose_apply] using h
  have hquad : ∀ a b : ι, dotProduct (e a) (M *ᵥ e b) = M a b := by
    intro a b
    simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    hquad i i, hquad i j, hquad j i, hquad j j, hsym]
  ring

/-- **Loewner Monotone Convergence Theorem**: if `V : ℕ → Matrix ι ι ℝ` is a
sequence of symmetric matrices that is Loewner-increasing (`V n ≤ V (n + 1)`)
and pointwise bounded above (`∀ x, ∃ B, ∀ n, xᵀ V n x ≤ B`), then `V n`
converges entrywise (hence in `Matrix ι ι ℝ`) to a symmetric limit `V_lim`
satisfying `V n ≤ V_lim` for all `n`. -/
theorem tendsto_of_loewner_mono_bdd
    (V : ℕ → Matrix ι ι ℝ)
    (hV_herm : ∀ n, (V n).IsHermitian)
    (hmono : ∀ n, (V (n + 1) - V n).PosSemidef)
    (hbdd : ∀ x : ι → ℝ, ∃ B : ℝ, ∀ n, dotProduct x (V n *ᵥ x) ≤ B) :
    ∃ Vlim : Matrix ι ι ℝ,
      Vlim.IsHermitian ∧
      Tendsto V atTop (𝓝 Vlim) ∧
      (∀ n, (Vlim - V n).PosSemidef) := by
  -- For every vector x, the scalar sequence n ↦ xᵀ V n x is monotone and bounded above
  have hq_mono : ∀ x : ι → ℝ, Monotone (fun n ↦ dotProduct x (V n *ᵥ x)) := by
    intro x
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hmono n)).2 x
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
    exact hnn
  have hq_bdd : ∀ x : ι → ℝ, BddAbove (Set.range fun n ↦ dotProduct x (V n *ᵥ x)) := by
    intro x
    obtain ⟨B, hB⟩ := hbdd x
    exact ⟨B, by rintro _ ⟨n, rfl⟩; exact hB n⟩
  have hq_tendsto : ∀ x : ι → ℝ,
      Tendsto (fun n ↦ dotProduct x (V n *ᵥ x)) atTop
        (𝓝 (⨆ n, dotProduct x (V n *ᵥ x))) :=
    fun x ↦ tendsto_atTop_ciSup (hq_mono x) (hq_bdd x)
  let e : ι → (ι → ℝ) := fun k ↦ Pi.single k (1 : ℝ)
  let Vlim : Matrix ι ι ℝ := Matrix.of fun i j ↦
    (1 / 2 : ℝ) *
      ((⨆ n, dotProduct (e i + e j) (V n *ᵥ (e i + e j))) -
        (⨆ n, dotProduct (e i) (V n *ᵥ e i)) -
        (⨆ n, dotProduct (e j) (V n *ᵥ e j)))
  have hentry : ∀ i j, Tendsto (fun n ↦ V n i j) atTop (𝓝 (Vlim i j)) := by
    intro i j
    have heq : (fun n ↦ V n i j) = fun n ↦
        (1 / 2 : ℝ) *
          (dotProduct (e i + e j) (V n *ᵥ (e i + e j)) -
            dotProduct (e i) (V n *ᵥ e i) -
            dotProduct (e j) (V n *ᵥ e j)) := by
      ext n
      exact symm_entry_eq_polarization (V n) (hV_herm n) i j
    rw [heq]
    exact (((hq_tendsto (e i + e j)).sub (hq_tendsto (e i))).sub (hq_tendsto (e j))).const_mul (1 / 2 : ℝ)
  have hV_tendsto : Tendsto V atTop (𝓝 Vlim) := by
    erw [tendsto_pi_nhds]
    intro i
    erw [tendsto_pi_nhds]
    intro j
    exact hentry i j
  have hVlim_herm : Vlim.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Vlim, Matrix.of_apply]
    rw [add_comm (e j) (e i)]
    ring
  have hVlim_ge : ∀ n, (Vlim - V n).PosSemidef := by
    intro n
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hVlim_herm.sub (hV_herm n), fun x ↦ ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    have hquad_cont : Continuous (fun M : Matrix ι ι ℝ ↦ dotProduct x (M *ᵥ x)) := by
      simp only [dotProduct, Matrix.mulVec]
      exact continuous_finsetSum Finset.univ _ fun i _ ↦
        continuous_const.mul (continuous_finsetSum Finset.univ _ fun j _ ↦
          (continuous_apply_apply i j).mul continuous_const)
    have hquad_tendsto : Tendsto (fun m ↦ dotProduct x (V m *ᵥ x)) atTop
        (𝓝 (dotProduct x (Vlim *ᵥ x))) :=
      hquad_cont.continuousAt.tendsto.comp hV_tendsto
    have heq_lim : dotProduct x (Vlim *ᵥ x) = ⨆ m, dotProduct x (V m *ᵥ x) :=
      tendsto_nhds_unique hquad_tendsto (hq_tendsto x)
    rw [heq_lim]
    exact le_ciSup (hq_bdd x) n
  exact ⟨Vlim, hVlim_herm, hV_tendsto, hVlim_ge⟩

end LoewnerConvergence

section InfiniteHorizon

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Continuity of `V ↦ expectedRectMatrix P (fun ω ↦ L ω * V * R ω)` when
all matrix-entry products `L ω i a * R ω b j` are integrable. -/
lemma continuous_expectedRectMatrix_sandwich
    {α β : Type*} [Fintype α] [Fintype β]
    (P : Measure Ω)
    (L : Ω → Matrix α ι ℝ) (R : Ω → Matrix ι β ℝ)
    (hLR : ∀ i a b j, Integrable (fun ω ↦ L ω i a * R ω b j) P) :
    Continuous (fun V : Matrix ι ι ℝ ↦
      expectedRectMatrix P (fun ω ↦ L ω * V * R ω)) := by
  classical
  refine continuous_matrix fun i j ↦ ?_
  have hformula : ∀ V : Matrix ι ι ℝ,
      expectedRectMatrix P (fun ω ↦ L ω * V * R ω) i j =
        ∑ a : ι, ∑ b : ι, V a b * ∫ ω, L ω i a * R ω b j ∂P := by
    intro V
    simp only [expectedRectMatrix_apply, Matrix.mul_apply]
    have hpt : ∀ ω,
        ∑ b : ι, (∑ a : ι, L ω i a * V a b) * R ω b j =
          ∑ a : ι, ∑ b : ι, V a b * (L ω i a * R ω b j) := by
      intro ω
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ (fun a _ ↦
      integrable_finsetSum Finset.univ (fun b _ ↦ (hLR i a b j).const_mul (V a b)))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum Finset.univ (fun b _ ↦ (hLR i a b j).const_mul (V a b))]
    refine Finset.sum_congr rfl fun b _ ↦ integral_const_mul (V a b) _
  simp_rw [hformula]
  exact continuous_finsetSum Finset.univ _ fun a _ ↦
    continuous_finsetSum Finset.univ _ fun b _ ↦
      (continuous_apply_apply a b).mul continuous_const

/-- Entrywise second-moment integrability of `(I + μ A(μ), μ B(μ))`:
implies `RiccatiIntegrable P μ A B V` for EVERY matrix `V` and continuity of
all three expectation maps in `ℛ(V)`. -/
structure RiccatiMomentsIntegrable (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) : Prop where
  state_state : ∀ i a b j,
    Integrable (fun ω ↦ (stsdreStateMat μ A ω)ᵀ i a * stsdreStateMat μ A ω b j) P
  state_input : ∀ i a b j,
    Integrable (fun ω ↦ (stsdreStateMat μ A ω)ᵀ i a * stsdreInputMat μ B ω b j) P
  input_input : ∀ i a b j,
    Integrable (fun ω ↦ (stsdreInputMat μ B ω)ᵀ i a * stsdreInputMat μ B ω b j) P

lemma RiccatiMomentsIntegrable.toRiccatiIntegrable
    {P : Measure Ω} {μ : Ω → ℝ} {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hM : RiccatiMomentsIntegrable P μ A B) (V : Matrix ι ι ℝ) :
    RiccatiIntegrable P μ A B V := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact integrable_finsetSum Finset.univ fun b _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦ by
        have h := (hM.state_state i a b j).const_mul (V a b)
        refine h.congr (Eventually.of_forall fun ω ↦ by ring)
  · intro i j
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact integrable_finsetSum Finset.univ fun b _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦ by
        have h := (hM.state_input i a b j).const_mul (V a b)
        refine h.congr (Eventually.of_forall fun ω ↦ by ring)
  · intro i j
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact integrable_finsetSum Finset.univ fun b _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦ by
        have h := (hM.input_input i a b j).const_mul (V a b)
        refine h.congr (Eventually.of_forall fun ω ↦ by ring)

private lemma continuousAt_matrix_mul_rect
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {X : Type*} [TopologicalSpace X] {x : X}
    {f : X → Matrix α β ℝ} {g : X → Matrix β γ ℝ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y ↦ f y * g y) x := by
  classical
  erw [ContinuousAt, tendsto_pi_nhds]
  intro i
  erw [tendsto_pi_nhds]
  intro j
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum Finset.univ _ _ fun k _ ↦
    ((continuous_apply_apply i k).continuousAt.tendsto.comp hf).mul
      ((continuous_apply_apply k j).continuousAt.tendsto.comp hg)

/-- Continuity of the Riccati operator `ℛ` at any `V` where `S(V) > 0`. -/
theorem continuousAt_riccatiOp
    (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (hM : RiccatiMomentsIntegrable P μ A B)
    (V : Matrix ι ι ℝ)
    (hS : (riccatiRMat P μ B R V).PosDef) :
    ContinuousAt (riccatiOp P μ A B Q R) V := by
  have hstate : Continuous (fun W : Matrix ι ι ℝ ↦
      expectedRectMatrix P (fun ω ↦ (stsdreStateMat μ A ω)ᵀ * W * stsdreStateMat μ A ω)) :=
    continuous_expectedRectMatrix_sandwich P _ _ hM.state_state
  have hcross : Continuous (riccatiCrossMat P μ A B) :=
    continuous_expectedRectMatrix_sandwich P _ _ hM.state_input
  have hRmat : Continuous (riccatiRMat P μ B R) :=
    continuous_const.add (continuous_expectedRectMatrix_sandwich P _ _ hM.input_input)
  have hinv : ContinuousAt (fun W : Matrix ι ι ℝ ↦ (riccatiRMat P μ B R W)⁻¹) V := by
    have hdet : (riccatiRMat P μ B R V).det ≠ 0 := hS.det_pos.ne'
    have hinv_mat : ContinuousAt (fun M : Matrix κ κ ℝ ↦ M⁻¹) (riccatiRMat P μ B R V) := by
      have heq : (fun M : Matrix κ κ ℝ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate := by
        ext M i j
        simp [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [heq]
      exact (ContinuousAt.inv₀ (continuous_id.matrix_det.continuousAt) hdet).smul
        continuous_id.matrix_adjugate.continuousAt
    exact hinv_mat.comp hRmat.continuousAt
  have hcrossT : Continuous (fun W : Matrix ι ι ℝ ↦ (riccatiCrossMat P μ A B W)ᵀ) :=
    continuous_matrix fun i j ↦ (continuous_apply_apply j i).comp hcross
  unfold riccatiOp
  exact (continuousAt_const.add hstate.continuousAt).sub
    (continuousAt_matrix_mul_rect (continuousAt_matrix_mul_rect hcross.continuousAt hinv)
      hcrossT.continuousAt)

/-- Monotonicity of `V₀(N) = stsdreSeq P μ A B Q R 0 N` in Loewner order. -/
theorem stsdreSeq_zero_posSemidef_and_mono
    (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (hmean_pos : 0 < ∫ ω, μ ω ∂P)
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hM : RiccatiMomentsIntegrable P μ A B) :
    (∀ n, (stsdreSeq P μ A B Q R 0 n).PosSemidef) ∧
    (∀ n, (stsdreSeq P μ A B Q R 0 (n + 1) - stsdreSeq P μ A B Q R 0 n).PosSemidef) := by
  have hpsd : ∀ n, (stsdreSeq P μ A B Q R 0 n).PosSemidef := by
    intro n
    induction n with
    | zero => simpa [stsdreSeq_zero] using Matrix.PosSemidef.zero (n := ι) (R := ℝ)
    | succ k ih =>
      rw [stsdreSeq_succ]
      exact riccatiOp_posSemidef P μ A B Q R _ hmean_pos hQ hR ih (hM.toRiccatiIntegrable _)
  refine ⟨hpsd, ?_⟩
  intro n
  induction n with
  | zero =>
    rw [stsdreSeq_zero, sub_zero]
    exact hpsd 1
  | succ k ih =>
    rw [stsdreSeq_succ, stsdreSeq_succ]
    exact riccatiOp_mono P μ A B Q R _ _ hmean_pos hQ hR
      (hpsd k) (hpsd (k + 1)) ih (hM.toRiccatiIntegrable _) (hM.toRiccatiIntegrable _)

/-- **Theorem 3(1)–(3) (IFAC 2017, p. 15428)**:
Under `𝔼[μ] > 0`, `Q > 0`, `R > 0`, finite second moments, and a uniform
quadratic-form upper bound on `V₀(N) = ℛ^[N](0)` (supplied by static feedback
stabilizability):
1. `V₀(N) → V` exists and `V > 0` is symmetric positive definite.
2. `V` satisfies the `μ`-varying stochastic time-scale algebraic Riccati
   equation `V = ℛ(V)` (`μ`-STSARE).
3. With `K = riccatiGain P μ A B R V` (with the corrected minus sign), the
   closed-loop operator satisfies
   `𝔼[(I + μ A(μ) + μ B(μ) K)ᵀ V (I + μ A(μ) + μ B(μ) K)] - V = -𝔼[μ] (Q + Kᵀ R K) < 0`. -/
theorem theorem_3_ifac_riccati
    (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (hmean_pos : 0 < ∫ ω, μ ω ∂P)
    (hQ : Q.PosDef) (hR : R.PosDef)
    (hM : RiccatiMomentsIntegrable P μ A B)
    (hbdd : ∀ x : ι → ℝ, ∃ B_x : ℝ, ∀ n,
      dotProduct x (stsdreSeq P μ A B Q R 0 n *ᵥ x) ≤ B_x) :
    ∃ V : Matrix ι ι ℝ,
      V.PosDef ∧
      Tendsto (stsdreSeq P μ A B Q R 0) atTop (𝓝 V) ∧
      V = riccatiOp P μ A B Q R V ∧
      let K := riccatiGain P μ A B R V
      expectedRectMatrix P (fun ω ↦
        (stsdreStateMat μ A ω + stsdreInputMat μ B ω * K)ᵀ * V *
          (stsdreStateMat μ A ω + stsdreInputMat μ B ω * K)) - V =
        -((∫ ω, μ ω ∂P) • (Q + Kᵀ * R * K)) ∧
      ((∫ ω, μ ω ∂P) • (Q + Kᵀ * R * K)).PosDef := by
  obtain ⟨hpsd, hmono⟩ := stsdreSeq_zero_posSemidef_and_mono P μ A B Q R hmean_pos hQ.posSemidef hR hM
  obtain ⟨V, hV_herm, hV_tendsto, hV_ge⟩ :=
    tendsto_of_loewner_mono_bdd (stsdreSeq P μ A B Q R 0)
      (fun n ↦ (hpsd n).isHermitian) hmono hbdd
  -- V ≥ V₀(1) > 0, so V is positive definite
  have hV1_posDef : (stsdreSeq P μ A B Q R 0 1).PosDef := by
    rw [stsdreSeq_succ, stsdreSeq_zero]
    exact riccatiOp_posDef P μ A B Q R 0 hmean_pos hQ hR
      (Matrix.PosSemidef.zero (n := ι) (R := ℝ)) (hM.toRiccatiIntegrable 0)
  have hV_posDef : V.PosDef := by
    have hadd := hV1_posDef.add_posSemidef (hV_ge 1)
    have heq : stsdreSeq P μ A B Q R 0 1 + (V - stsdreSeq P μ A B Q R 0 1) = V := by abel
    rwa [heq] at hadd
  -- Part (2): V = ℛ(V) by continuity of ℛ at V
  have hS_V : (riccatiRMat P μ B R V).PosDef :=
    riccatiRMat_posDef P μ B R V hmean_pos hR hV_posDef.posSemidef (hM.toRiccatiIntegrable V).input_quad
  have hR_tendsto : Tendsto (fun n ↦ riccatiOp P μ A B Q R (stsdreSeq P μ A B Q R 0 n))
      atTop (𝓝 (riccatiOp P μ A B Q R V)) :=
    (continuousAt_riccatiOp P μ A B Q R hM V hS_V).tendsto.comp hV_tendsto
  have hshift : Tendsto (fun n ↦ stsdreSeq P μ A B Q R 0 (n + 1)) atTop (𝓝 V) :=
    hV_tendsto.comp (tendsto_add_atTop_nat 1)
  have hSTSARE : V = riccatiOp P μ A B Q R V :=
    tendsto_nhds_unique hshift hR_tendsto
  -- Part (3): closed-loop Lyapunov equation from eq. (6)
  refine ⟨V, hV_posDef, hV_tendsto, hSTSARE, ?_, ?_⟩
  · have hcl := riccatiOp_eq_closedLoop P μ A B Q R V hV_posDef.isHermitian hS_V
      (hM.toRiccatiIntegrable V)
    dsimp only at hcl
    rw [← hSTSARE] at hcl
    set E := expectedRectMatrix P (fun ω ↦
      (stsdreStateMat μ A ω + stsdreInputMat μ B ω * riccatiGain P μ A B R V)ᵀ * V *
        (stsdreStateMat μ A ω + stsdreInputMat μ B ω * riccatiGain P μ A B R V))
    set M := (∫ ω, μ ω ∂P) • (Q + (riccatiGain P μ A B R V)ᵀ * R * riccatiGain P μ A B R V)
    calc
      E - V = E - (E + M) := congrArg (E - ·) hcl
      _ = -M := by abel
  · set K := riccatiGain P μ A B R V
    have hKRK : (Kᵀ * R * K).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hR.posSemidef.conjTranspose_mul_mul_same K
    exact (hQ.add_posSemidef hKRK).smul hmean_pos

end InfiniteHorizon

section Theorem3Part4

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Closed-loop state trajectory under static linear state feedback `u_j = K x_j`. -/
noncomputable def closedLoopEvolution (graininess : Ω → ℕ → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (K : Matrix κ ι ℝ) :
    ℕ → (ι → ℝ) → Ω → ι → ℝ :=
  matrixEvolution graininess (fun m ↦ A m + B m * K)

/-- `N`-step expected quadratic cost under static linear state feedback `u_j = K x_j`. -/
noncomputable def finiteHorizonFeedbackCost (P : Measure Ω)
    (graininess : Ω → ℕ → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (K : Matrix κ ι ℝ)
    (N : ℕ) (x0 : ι → ℝ) : ℝ :=
  ∑ j ∈ Finset.range N,
    (∫ ω, graininess ω 0 ∂P) *
      ∫ ω, dotProduct (closedLoopEvolution graininess A B K j x0 ω)
        ((Q + Kᵀ * R * K) *ᵥ closedLoopEvolution graininess A B K j x0 ω) ∂P

/-- One-step quadratic expectation factorization for a closed-loop trajectory:
`𝔼[x_{j+1}ᵀ V x_{j+1}] = 𝔼[x_jᵀ E_K(V) x_j]`. -/
def ClosedLoopStepFactorizes (P : Measure Ω)
    (graininess : Ω → ℕ → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (K : Matrix κ ι ℝ)
    (V : Matrix ι ι ℝ) (x0 : ι → ℝ) : Prop :=
  ∀ j : ℕ,
    (∫ ω, dotProduct (closedLoopEvolution graininess A B K (j + 1) x0 ω)
        (V *ᵥ closedLoopEvolution graininess A B K (j + 1) x0 ω) ∂P) =
      ∫ ω, dotProduct (closedLoopEvolution graininess A B K j x0 ω)
        (expectedRectMatrix P (fun ω' ↦
          (stsdreStateMat (fun ω'' ↦ graininess ω'' 0) A ω' +
            stsdreInputMat (fun ω'' ↦ graininess ω'' 0) B ω' * K)ᵀ * V *
          (stsdreStateMat (fun ω'' ↦ graininess ω'' 0) A ω' +
            stsdreInputMat (fun ω'' ↦ graininess ω'' 0) B ω' * K)) *ᵥ
          closedLoopEvolution graininess A B K j x0 ω) ∂P

/-- **Telescoping cost identity (Theorem 3(4), eq. (6), p. 15429)**:
if `V` satisfies the closed-loop Lyapunov equation
`E_K(V) - V = -𝔼[μ] (Q + Kᵀ R K)` and the trajectory factorizes one step at a
time, then for every horizon `N`,
`J_N(x₀, K x) = x₀ᵀ V x₀ - 𝔼[x_Nᵀ V x_N]`. -/
theorem finiteHorizonFeedbackCost_eq_sub_terminal
    (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℕ → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (K : Matrix κ ι ℝ)
    (V : Matrix ι ι ℝ) (x0 : ι → ℝ)
    (hlyap :
      expectedRectMatrix P (fun ω ↦
        (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
          stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K)ᵀ * V *
        (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
          stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K)) - V =
        -((∫ ω, graininess ω 0 ∂P) • (Q + Kᵀ * R * K)))
    (hfac : ClosedLoopStepFactorizes P graininess A B K V x0)
    (hintV : ∀ j, Integrable (fun ω ↦
      dotProduct (closedLoopEvolution graininess A B K j x0 ω)
        (V *ᵥ closedLoopEvolution graininess A B K j x0 ω)) P)
    (hintQ : ∀ j, Integrable (fun ω ↦
      dotProduct (closedLoopEvolution graininess A B K j x0 ω)
        ((Q + Kᵀ * R * K) *ᵥ closedLoopEvolution graininess A B K j x0 ω)) P)
    (N : ℕ) :
    finiteHorizonFeedbackCost P graininess A B Q R K N x0 =
      dotProduct x0 (V *ᵥ x0) -
        ∫ ω, dotProduct (closedLoopEvolution graininess A B K N x0 ω)
          (V *ᵥ closedLoopEvolution graininess A B K N x0 ω) ∂P := by
  have hE_eq :
      expectedRectMatrix P (fun ω ↦
        (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
          stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K)ᵀ * V *
        (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
          stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K)) =
        V - (∫ ω, graininess ω 0 ∂P) • (Q + Kᵀ * R * K) := by
    calc
      expectedRectMatrix P (fun ω ↦
          (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
            stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K)ᵀ * V *
          (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
            stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K))
          = (expectedRectMatrix P (fun ω ↦
              (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
                stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K)ᵀ * V *
              (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
                stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K)) - V) + V := by abel
      _ = -((∫ ω, graininess ω 0 ∂P) • (Q + Kᵀ * R * K)) + V := by rw [hlyap]
      _ = V - (∫ ω, graininess ω 0 ∂P) • (Q + Kᵀ * R * K) := by abel
  have hstep : ∀ j : ℕ,
      (∫ ω, graininess ω 0 ∂P) *
        ∫ ω, dotProduct (closedLoopEvolution graininess A B K j x0 ω)
          ((Q + Kᵀ * R * K) *ᵥ closedLoopEvolution graininess A B K j x0 ω) ∂P =
      (∫ ω, dotProduct (closedLoopEvolution graininess A B K j x0 ω)
          (V *ᵥ closedLoopEvolution graininess A B K j x0 ω) ∂P) -
      (∫ ω, dotProduct (closedLoopEvolution graininess A B K (j + 1) x0 ω)
          (V *ᵥ closedLoopEvolution graininess A B K (j + 1) x0 ω) ∂P) := by
    intro j
    rw [hfac j, hE_eq]
    have hpt : ∀ ω,
        dotProduct (closedLoopEvolution graininess A B K j x0 ω)
          ((V - (∫ ω', graininess ω' 0 ∂P) • (Q + Kᵀ * R * K)) *ᵥ
            closedLoopEvolution graininess A B K j x0 ω) =
        dotProduct (closedLoopEvolution graininess A B K j x0 ω)
          (V *ᵥ closedLoopEvolution graininess A B K j x0 ω) -
        (∫ ω', graininess ω' 0 ∂P) *
          dotProduct (closedLoopEvolution graininess A B K j x0 ω)
            ((Q + Kᵀ * R * K) *ᵥ closedLoopEvolution graininess A B K j x0 ω) := by
      intro ω
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    simp_rw [hpt]
    rw [integral_sub (hintV j) ((hintQ j).const_mul _), integral_const_mul]
    ring
  unfold finiteHorizonFeedbackCost
  induction N with
  | zero =>
    simp [closedLoopEvolution, matrixEvolution_zero, integral_const]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, hstep k]
    ring

/-- **Theorem 3(4) (IFAC 2017, p. 15429)**: if `𝔼[x_Nᵀ V x_N] → 0` (which
holds for the closed-loop optimal gain `K = K(V)` by mean-square exponential
stability), then the infinite-horizon expected cost of `u* = K x` equals
`x₀ᵀ V x₀`. -/
theorem theorem_3_part4_optimal_cost
    (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℕ → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (K : Matrix κ ι ℝ)
    (V : Matrix ι ι ℝ) (x0 : ι → ℝ)
    (hlyap :
      expectedRectMatrix P (fun ω ↦
        (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
          stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K)ᵀ * V *
        (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
          stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K)) - V =
        -((∫ ω, graininess ω 0 ∂P) • (Q + Kᵀ * R * K)))
    (hfac : ClosedLoopStepFactorizes P graininess A B K V x0)
    (hintV : ∀ j, Integrable (fun ω ↦
      dotProduct (closedLoopEvolution graininess A B K j x0 ω)
        (V *ᵥ closedLoopEvolution graininess A B K j x0 ω)) P)
    (hintQ : ∀ j, Integrable (fun ω ↦
      dotProduct (closedLoopEvolution graininess A B K j x0 ω)
        ((Q + Kᵀ * R * K) *ᵥ closedLoopEvolution graininess A B K j x0 ω)) P)
    (hterm : Tendsto (fun N ↦
      ∫ ω, dotProduct (closedLoopEvolution graininess A B K N x0 ω)
        (V *ᵥ closedLoopEvolution graininess A B K N x0 ω) ∂P) atTop (𝓝 0)) :
    Tendsto (fun N ↦ finiteHorizonFeedbackCost P graininess A B Q R K N x0)
      atTop (𝓝 (dotProduct x0 (V *ᵥ x0))) := by
  have heq : (fun N ↦ finiteHorizonFeedbackCost P graininess A B Q R K N x0) =
      fun N ↦ dotProduct x0 (V *ᵥ x0) -
        ∫ ω, dotProduct (closedLoopEvolution graininess A B K N x0 ω)
          (V *ᵥ closedLoopEvolution graininess A B K N x0 ω) ∂P := by
    ext N
    exact finiteHorizonFeedbackCost_eq_sub_terminal P graininess A B Q R K V x0
      hlyap hfac hintV hintQ N
  rw [heq]
  simpa only [sub_zero] using tendsto_const_nhds.sub hterm

end Theorem3Part4

section Theorem3StabilityBridge

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- Entrywise measurability of the closed-loop coefficient `r ↦ A r + B r * K`. -/
lemma measurable_closedLoopMat
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (K : Matrix κ ι ℝ)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j) :
    ∀ i j, Measurable fun r : ℝ ↦ (A r + B r * K) i j := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply]
  refine (hA i j).add ?_
  exact Finset.measurable_sum Finset.univ fun k _ ↦ (hB i k).mul measurable_const

omit [DecidableEq κ] in
/-- `RiccatiMomentsIntegrable` for `(A, B)` automatically implies
`HasSquareIntegrableGraininessCoefficient` for any closed-loop matrix
`m ↦ A m + B m * K`. -/
theorem hasSquareIntegrableGraininessCoefficient_closedLoop
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (K : Matrix κ ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B) :
    HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0)
      (fun m ↦ A m + B m * K) := by
  classical
  set μ : Ω → ℝ := fun ω ↦ graininess ω 0
  have hμ_meas : Measurable μ := hiid.1 0
  have hA_sq : ∀ i j, Integrable (fun ω ↦ ((μ ω • A (μ ω)) i j) ^ 2) P := by
    intro i j
    have hdiag : Integrable (fun ω ↦ ((stsdreStateMat μ A ω) i j) ^ 2) P := by
      have h := hM.state_state j i i j
      refine h.congr (Eventually.of_forall fun ω ↦ ?_)
      simp [Matrix.transpose_apply, sq]
    have hmeas : Measurable (fun ω ↦ ((μ ω • A (μ ω)) i j) ^ 2) := by
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact (hμ_meas.mul ((hA i j).comp hμ_meas)).pow_const 2
    refine Integrable.mono'
      ((hdiag.const_mul 2).add (integrable_const (2 * ((1 : Matrix ι ι ℝ) i j) ^ 2)))
      hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    have hdiff : (μ ω • A (μ ω)) i j = (stsdreStateMat μ A ω) i j - (1 : Matrix ι ι ℝ) i j := by
      simp [stsdreStateMat]
    rw [hdiff]
    nlinarith [sq_nonneg ((stsdreStateMat μ A ω) i j + (1 : Matrix ι ι ℝ) i j)]
  have hB_sq : ∀ i k, Integrable (fun ω ↦ ((μ ω • B (μ ω)) i k) ^ 2) P := by
    intro i k
    have h := hM.input_input k i i k
    refine h.congr (Eventually.of_forall fun ω ↦ ?_)
    simp [stsdreInputMat, Matrix.transpose_apply, sq]
  intro i j
  have hBK_sq : Integrable (fun ω ↦ (((μ ω • B (μ ω)) * K) i j) ^ 2) P := by
    have hmeas : Measurable (fun ω ↦ (((μ ω • B (μ ω)) * K) i j) ^ 2) := by
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      exact (Finset.measurable_sum Finset.univ fun k _ ↦
        (hμ_meas.mul ((hB i k).comp hμ_meas)).mul measurable_const).pow_const 2
    have hdom : Integrable (fun ω ↦
        (Fintype.card κ : ℝ) * ∑ k : κ, (((μ ω • B (μ ω)) i k) ^ 2 * (K k j) ^ 2)) P := by
      refine Integrable.const_mul ?_ (Fintype.card κ : ℝ)
      exact integrable_finsetSum Finset.univ fun k _ ↦ (hB_sq i k).mul_const ((K k j) ^ 2)
    refine Integrable.mono' hdom hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Matrix.mul_apply]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : κ ↦ (1 : ℝ)) (fun k : κ ↦ (μ ω • B (μ ω)) i k * K k j)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      mul_pow] using hcs
  have hmeas_cl : Measurable (fun ω ↦ ((μ ω • (A (μ ω) + B (μ ω) * K)) i j) ^ 2) := by
    have hAK := measurable_closedLoopMat A B K hA hB i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact (hμ_meas.mul (hAK.comp hμ_meas)).pow_const 2
  refine Integrable.mono' ((hA_sq i j).const_mul 2 |>.add (hBK_sq.const_mul 2))
    hmeas_cl.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
  have hsplit : (μ ω • (A (μ ω) + B (μ ω) * K)) i j =
      (μ ω • A (μ ω)) i j + ((μ ω • B (μ ω)) * K) i j := by
    rw [smul_add, Matrix.smul_mul, Matrix.add_apply]
  rw [hsplit]
  nlinarith [sq_nonneg ((μ ω • A (μ ω)) i j - ((μ ω • B (μ ω)) * K) i j)]

/-- Identification of the `Theorem32Complete.lyapSymOp` value for the
closed-loop system `A(μ) + B(μ) K` with `𝔼[C(μ)ᵀ V C(μ)] - V`. -/
lemma lyapSymOp_closedLoop_val
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (K : Matrix κ ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    (V : SymMatrix ι) :
    (lyapSymOp P (fun m ↦ A m + B m * K) hiid
      (measurable_closedLoopMat A B K hA hB)
      (hasSquareIntegrableGraininessCoefficient_closedLoop P A B K hiid hA hB hM) V).val =
      expectedRectMatrix P (fun ω ↦
        (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
          stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K)ᵀ * V.val *
        (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
          stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K)) - V.val := by
  set μ : Ω → ℝ := fun ω ↦ graininess ω 0
  have hAK := measurable_closedLoopMat A B K hA hB
  have hL2 := hasSquareIntegrableGraininessCoefficient_closedLoop P A B K hiid hA hB hM
  have hint_inc := integrable_oneStepLyapunovIncrement_of_hL2 P (fun m ↦ A m + B m * K)
    hiid hAK hL2 0 V.val
  ext i j
  simp only [lyapSymOp, LinearMap.coe_mk, AddHom.coe_mk, stochasticLyapunovOperator,
    Matrix.of_apply, Matrix.sub_apply, expectedRectMatrix_apply]
  have hpt : ∀ ω,
      oneStepLyapunovIncrement (μ ω • (A (μ ω) + B (μ ω) * K)) V.val i j =
        (((stsdreStateMat μ A ω + stsdreInputMat μ B ω * K)ᵀ * V.val *
          (stsdreStateMat μ A ω + stsdreInputMat μ B ω * K)) i j) - V.val i j := by
    intro ω
    have hcl : (1 : Matrix ι ι ℝ) + μ ω • (A (μ ω) + B (μ ω) * K) =
        stsdreStateMat μ A ω + stsdreInputMat μ B ω * K := by
      unfold stsdreStateMat stsdreInputMat
      rw [smul_add, Matrix.smul_mul]
      abel
    have hinc := oneStepLyapunovIncrement_eq_update (μ ω • (A (μ ω) + B (μ ω) * K)) V.val
    rw [hcl] at hinc
    exact congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hinc.symm
  have hint_quad : Integrable (fun ω ↦
      ((stsdreStateMat μ A ω + stsdreInputMat μ B ω * K)ᵀ * V.val *
        (stsdreStateMat μ A ω + stsdreInputMat μ B ω * K)) i j) P := by
    have hsum : Integrable (fun ω ↦
        oneStepLyapunovIncrement (μ ω • (A (μ ω) + B (μ ω) * K)) V.val i j + V.val i j) P :=
      (hint_inc i j).add (integrable_const (V.val i j))
    refine hsum.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [hpt ω]
    ring
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_sub hint_quad (integrable_const (V.val i j)), integral_const]
  simp

/-- **Theorem 3(3) stability bridge (IFAC 2017, p. 15428)**:
wiring the strict closed-loop Lyapunov identity from `theorem_3_ifac_riccati`
directly into `paper_theorem_2` (`Theorem32Complete.lean`) concludes
`IsMeanSquareExponentiallyStable P (closedLoopEvolution graininess A B K)`. -/
theorem meanSquareExponentiallyStable_closedLoop_of_riccati
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (V : Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    (hV : V.PosDef)
    (hlyap :
      let K := riccatiGain P (fun ω ↦ graininess ω 0) A B R V
      expectedRectMatrix P (fun ω ↦
        (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
          stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K)ᵀ * V *
        (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
          stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K)) - V =
        -((∫ ω, graininess ω 0 ∂P) • (Q + Kᵀ * R * K)))
    (hMpos :
      let K := riccatiGain P (fun ω ↦ graininess ω 0) A B R V
      ((∫ ω, graininess ω 0 ∂P) • (Q + Kᵀ * R * K)).PosDef) :
    IsMeanSquareExponentiallyStable P
      (closedLoopEvolution graininess A B
        (riccatiGain P (fun ω ↦ graininess ω 0) A B R V)) := by
  set K := riccatiGain P (fun ω ↦ graininess ω 0) A B R V
  have hAK := measurable_closedLoopMat A B K hA hB
  have hL2 := hasSquareIntegrableGraininessCoefficient_closedLoop P A B K hiid hA hB hM
  have htfae := paper_theorem_2 P (fun m ↦ A m + B m * K) hiid hAK hL2
  refine (htfae.out 4 2).mp ?_
  refine ⟨⟨V, hV.isHermitian⟩, hV, ?_⟩
  have hval := lyapSymOp_closedLoop_val P A B K hiid hA hB hM ⟨V, hV.isHermitian⟩
  change (-(lyapSymOp P (fun m ↦ A m + B m * K) hiid hAK hL2 ⟨V, hV.isHermitian⟩).val).PosDef
  rw [hval, hlyap, neg_neg]
  exact hMpos

end Theorem3StabilityBridge

section StabilizabilityAndCompleteTheorem3

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Definition 2 (IFAC 2017, p. 15428)**: the controlled stochastic time-scale
system `x^Δ = A(μ) x + B(μ) u` is stabilizable by static linear state-feedback
if there exists a constant gain `K₀ : Matrix κ ι ℝ` such that the closed-loop
system `x^Δ = (A(μ) + B(μ) K₀) x` is globally mean-square asymptotically stable. -/
def IsStaticFeedbackStabilizable
    (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℕ → ℝ) (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) : Prop :=
  ∃ K₀ : Matrix κ ι ℝ,
    IsGloballyMeanSquareAsymptoticallyStable P (closedLoopEvolution graininess A B K₀)

omit [DecidableEq κ] in
/-- Automatic integrability of any quadratic form `xⱼᵀ W xⱼ` along the
closed-loop trajectory under `IsIIDGraininess` and `RiccatiMomentsIntegrable`. -/
theorem integrable_closedLoop_quad
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (K : Matrix κ ι ℝ) (W : Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    (j : ℕ) (x0 : ι → ℝ) :
    Integrable (fun ω ↦
      dotProduct (closedLoopEvolution graininess A B K j x0 ω)
        (W *ᵥ closedLoopEvolution graininess A B K j x0 ω)) P := by
  have hAK := measurable_closedLoopMat A B K hA hB
  have hL2 := hasSquareIntegrableGraininessCoefficient_closedLoop P A B K hiid hA hB hM
  have hpt : ∀ ω,
      dotProduct (closedLoopEvolution graininess A B K j x0 ω)
        (W *ᵥ closedLoopEvolution graininess A B K j x0 ω) =
      ∑ a : ι, ∑ b : ι,
        W a b * (closedLoopEvolution graininess A B K j x0 ω a *
          closedLoopEvolution graininess A B K j x0 ω b) := by
    intro ω
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  refine (integrable_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦
      (integrable_matrixEvolution_pair_of_hL2 P (fun m ↦ A m + B m * K) hiid hAK hL2 j x0 a b).const_mul
        (W a b)).congr ?_
  exact Eventually.of_forall fun ω ↦ (hpt ω).symm

private lemma dotProduct_mulVec_quad_self
    {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix β α ℝ) (V : Matrix β β ℝ) (x : α → ℝ) :
    dotProduct (M *ᵥ x) (V *ᵥ (M *ᵥ x)) = dotProduct x ((Mᵀ * V * M) *ᵥ x) := by
  calc
    dotProduct (M *ᵥ x) (V *ᵥ (M *ᵥ x))
        = dotProduct (x ᵥ* Mᵀ) (V *ᵥ (M *ᵥ x)) := by rw [Matrix.vecMul_transpose]
    _ = dotProduct x (Mᵀ *ᵥ (V *ᵥ (M *ᵥ x))) := (Matrix.dotProduct_mulVec x Mᵀ _).symm
    _ = dotProduct x ((Mᵀ * V * M) *ᵥ x) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Automatic derivation of `ClosedLoopStepFactorizes` from `IsIIDGraininess`,
measurability of `(A, B)`, and `RiccatiMomentsIntegrable`. -/
theorem closedLoopStepFactorizes_of_isIIDGraininess
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (K : Matrix κ ι ℝ) (V : Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    (x0 : ι → ℝ) :
    ClosedLoopStepFactorizes P graininess A B K V x0 := by
  set μ : Ω → ℝ := fun ω ↦ graininess ω 0
  have hAK := measurable_closedLoopMat A B K hA hB
  have hL2 := hasSquareIntegrableGraininessCoefficient_closedLoop P A B K hiid hA hB hM
  let F : ℝ → Matrix ι ι ℝ := fun r ↦ 1 + r • (A r + B r * K)
  have hF_meas : ∀ i j, Measurable fun r : ℝ ↦ F r i j := fun i j ↦ by
    simp only [F, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact measurable_const.add (measurable_id.mul (hAK i j))
  have hQ_meas : ∀ a b, Measurable fun r : ℝ ↦ ((F r)ᵀ * V * F r) a b := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.measurable_sum Finset.univ fun d _ ↦ ?_
    refine (Finset.measurable_sum Finset.univ fun c _ ↦
      (hF_meas c a).mul measurable_const).mul (hF_meas d b)
  have hF0_eq : ∀ ω, F (μ ω) = stsdreStateMat μ A ω + stsdreInputMat μ B ω * K := by
    intro ω
    unfold F stsdreStateMat stsdreInputMat
    rw [smul_add, Matrix.smul_mul]
    abel
  have hQ_int : ∀ j a b, Integrable (fun ω ↦ ((F (graininess ω j))ᵀ * V * F (graininess ω j)) a b) P := by
    intro j a b
    have hpt : ∀ ω,
        ((F (graininess ω j))ᵀ * V * F (graininess ω j)) a b =
          ∑ d : ι, ∑ c : ι,
            V c d * (F (graininess ω j) c a * F (graininess ω j) d b) := by
      intro ω
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    refine (integrable_finsetSum Finset.univ fun d _ ↦
      integrable_finsetSum Finset.univ fun c _ ↦
        (integrable_one_add_scaledA_mul_of_hL2 P (fun m ↦ A m + B m * K) hiid hAK hL2 j c a d b).const_mul
          (V c d)).congr ?_
    exact Eventually.of_forall fun ω ↦ (hpt ω).symm
  intro j
  have hind := indepFun_step_matrixEvolution_of_isIIDGraininess P (fun m ↦ A m + B m * K) hiid hAK j x0
  have hLHS_pt : ∀ ω,
      dotProduct (closedLoopEvolution graininess A B K (j + 1) x0 ω)
        (V *ᵥ closedLoopEvolution graininess A B K (j + 1) x0 ω) =
      ∑ a : ι, ∑ b : ι,
        ((F (graininess ω j))ᵀ * V * F (graininess ω j)) a b *
          (closedLoopEvolution graininess A B K j x0 ω a *
            closedLoopEvolution graininess A B K j x0 ω b) := by
    intro ω
    have hstep : closedLoopEvolution graininess A B K (j + 1) x0 ω =
        F (graininess ω j) *ᵥ closedLoopEvolution graininess A B K j x0 ω := rfl
    rw [hstep, dotProduct_mulVec_quad_self]
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hterm_indep : ∀ a b,
      ProbabilityTheory.IndepFun
        (fun ω ↦ ((F (graininess ω j))ᵀ * V * F (graininess ω j)) a b)
        (fun ω ↦ closedLoopEvolution graininess A B K j x0 ω a *
          closedLoopEvolution graininess A B K j x0 ω b) P :=
    fun a b ↦ hind.comp (hQ_meas a b) ((measurable_pi_apply a).mul (measurable_pi_apply b))
  have hterm_int : ∀ a b,
      Integrable (fun ω ↦
        ((F (graininess ω j))ᵀ * V * F (graininess ω j)) a b *
          (closedLoopEvolution graininess A B K j x0 ω a *
            closedLoopEvolution graininess A B K j x0 ω b)) P := fun a b ↦
    (hterm_indep a b).integrable_mul (hQ_int j a b)
      (integrable_matrixEvolution_pair_of_hL2 P (fun m ↦ A m + B m * K) hiid hAK hL2 j x0 a b)
  have hLHS_eq :
      (∫ ω, dotProduct (closedLoopEvolution graininess A B K (j + 1) x0 ω)
          (V *ᵥ closedLoopEvolution graininess A B K (j + 1) x0 ω) ∂P) =
        ∑ a : ι, ∑ b : ι,
          (∫ ω, ((F (μ ω))ᵀ * V * F (μ ω)) a b ∂P) *
            (∫ ω, closedLoopEvolution graininess A B K j x0 ω a *
              closedLoopEvolution graininess A B K j x0 ω b ∂P) := by
    simp_rw [hLHS_pt]
    rw [integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ hterm_int a b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun b _ ↦ hterm_int a b]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [(hterm_indep a b).integral_fun_mul_eq_mul_integral
      (hQ_int j a b).aestronglyMeasurable
      (integrable_matrixEvolution_pair_of_hL2 P (fun m ↦ A m + B m * K) hiid hAK hL2 j x0 a b).aestronglyMeasurable]
    congr 1
    exact ((identDistrib_of_isIIDGraininess P hiid j).comp (hQ_meas a b)).integral_eq
  rw [hLHS_eq]
  -- Expand the RHS similarly
  set E := expectedRectMatrix P (fun ω' ↦
    (stsdreStateMat μ A ω' + stsdreInputMat μ B ω' * K)ᵀ * V *
      (stsdreStateMat μ A ω' + stsdreInputMat μ B ω' * K))
  change _ = ∫ ω, dotProduct (closedLoopEvolution graininess A B K j x0 ω)
    (E *ᵥ closedLoopEvolution graininess A B K j x0 ω) ∂P
  have hRHS_pt : ∀ ω,
      dotProduct (closedLoopEvolution graininess A B K j x0 ω)
        (E *ᵥ closedLoopEvolution graininess A B K j x0 ω) =
      ∑ a : ι, ∑ b : ι,
        E a b * (closedLoopEvolution graininess A B K j x0 ω a *
          closedLoopEvolution graininess A B K j x0 ω b) := by
    intro ω
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  simp_rw [hRHS_pt]
  symm
  have hint_b : ∀ a b : ι, Integrable (fun ω ↦
      E a b * (closedLoopEvolution graininess A B K j x0 ω a *
        closedLoopEvolution graininess A B K j x0 ω b)) P := fun a b ↦
    (integrable_matrixEvolution_pair_of_hL2 P (fun m ↦ A m + B m * K) hiid hAK hL2 j x0 a b).const_mul (E a b)
  rw [integral_finsetSum Finset.univ (fun a _ ↦
    integrable_finsetSum Finset.univ (fun b _ ↦ hint_b a b))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun b _ ↦ hint_b a b)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  simp only [E, expectedRectMatrix_apply, hF0_eq]

/-- Closed-loop one-step Lyapunov operator `E_K(W) = 𝔼[(I + μ A(μ) + μ B(μ) K)ᵀ W (I + μ A(μ) + μ B(μ) K)]`. -/
noncomputable def closedLoopStepOp (P : Measure Ω) (μ : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (K : Matrix κ ι ℝ)
    (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  expectedRectMatrix P (fun ω ↦
    (stsdreStateMat μ A ω + stsdreInputMat μ B ω * K)ᵀ * W *
      (stsdreStateMat μ A ω + stsdreInputMat μ B ω * K))

lemma integrable_closedLoopStepOp_entries
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (K : Matrix κ ι ℝ) (W : Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B) :
    ∀ a b, Integrable (fun ω ↦
      ((stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
        stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K)ᵀ * W *
      (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
        stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K)) a b) P := by
  set μ : Ω → ℝ := fun ω ↦ graininess ω 0
  have hAK := measurable_closedLoopMat A B K hA hB
  have hL2 := hasSquareIntegrableGraininessCoefficient_closedLoop P A B K hiid hA hB hM
  intro a b
  have hcl : ∀ ω, stsdreStateMat μ A ω + stsdreInputMat μ B ω * K =
      (1 : Matrix ι ι ℝ) + μ ω • (A (μ ω) + B (μ ω) * K) := by
    intro ω
    unfold stsdreStateMat stsdreInputMat
    rw [smul_add, Matrix.smul_mul]
    abel
  have hpt : ∀ ω,
      ((stsdreStateMat μ A ω + stsdreInputMat μ B ω * K)ᵀ * W *
        (stsdreStateMat μ A ω + stsdreInputMat μ B ω * K)) a b =
      ∑ d : ι, ∑ c : ι,
        W c d * (((1 : Matrix ι ι ℝ) + μ ω • (A (μ ω) + B (μ ω) * K)) c a *
          ((1 : Matrix ι ι ℝ) + μ ω • (A (μ ω) + B (μ ω) * K)) d b) := by
    intro ω
    rw [hcl ω]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  refine (integrable_finsetSum Finset.univ fun d _ ↦
    integrable_finsetSum Finset.univ fun c _ ↦
      (integrable_one_add_scaledA_mul_of_hL2 P (fun m ↦ A m + B m * K) hiid hAK hL2 0 c a d b).const_mul
        (W c d)).congr ?_
  exact Eventually.of_forall fun ω ↦ (hpt ω).symm

lemma closedLoopStepOp_posSemidef
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (K : Matrix κ ι ℝ) (W : Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    (hW : W.PosSemidef) :
    (closedLoopStepOp P (fun ω ↦ graininess ω 0) A B K W).PosSemidef := by
  refine expectedRectMatrix_posSemidef P _
    (integrable_closedLoopStepOp_entries P A B K W hiid hA hB hM) fun ω ↦ ?_
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hW.conjTranspose_mul_mul_same
      (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
        stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K)

lemma closedLoopStepOp_add
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (K : Matrix κ ι ℝ) (W₁ W₂ : Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B) :
    closedLoopStepOp P (fun ω ↦ graininess ω 0) A B K (W₁ + W₂) =
      closedLoopStepOp P (fun ω ↦ graininess ω 0) A B K W₁ +
        closedLoopStepOp P (fun ω ↦ graininess ω 0) A B K W₂ := by
  unfold closedLoopStepOp
  have hpt : ∀ ω,
      (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
        stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K)ᵀ * (W₁ + W₂) *
      (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
        stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K) =
      (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
        stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K)ᵀ * W₁ *
      (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
        stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K) +
      (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
        stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K)ᵀ * W₂ *
      (stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
        stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K) := by
    intro ω
    set C := stsdreStateMat (fun ω' ↦ graininess ω' 0) A ω +
      stsdreInputMat (fun ω' ↦ graininess ω' 0) B ω * K
    rw [Matrix.mul_add Cᵀ W₁ W₂, Matrix.add_mul]
  simp_rw [hpt]
  exact expectedRectMatrix_add P _ _
    (integrable_closedLoopStepOp_entries P A B K W₁ hiid hA hB hM)
    (integrable_closedLoopStepOp_entries P A B K W₂ hiid hA hB hM)

lemma closedLoopStepOp_sub
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (K : Matrix κ ι ℝ) (W₁ W₂ : Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B) :
    closedLoopStepOp P (fun ω ↦ graininess ω 0) A B K (W₁ - W₂) =
      closedLoopStepOp P (fun ω ↦ graininess ω 0) A B K W₁ -
        closedLoopStepOp P (fun ω ↦ graininess ω 0) A B K W₂ := by
  have hadd := closedLoopStepOp_add P A B K (W₁ - W₂) W₂ hiid hA hB hM
  rw [sub_add_cancel] at hadd
  exact eq_sub_of_add_eq hadd.symm

lemma closedLoopStepOp_sum
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (K : Matrix κ ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Matrix ι ι ℝ) :
    closedLoopStepOp P (fun ω ↦ graininess ω 0) A B K (∑ a ∈ s, f a) =
      ∑ a ∈ s, closedLoopStepOp P (fun ω ↦ graininess ω 0) A B K (f a) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [closedLoopStepOp, expectedRectMatrix]
    ext i j
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      closedLoopStepOp_add P A B K (f a) (∑ b ∈ s, f b) hiid hA hB hM, ih]

/-- One-step Riccati upper bound by any static feedback gain `K₀`:
`ℛ(W) ≤ 𝔼[μ] (Q + K₀ᵀ R K₀) + E_{K₀}(W)` in Loewner order. -/
lemma riccatiOp_le_feedback_step
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (K₀ : Matrix κ ι ℝ) (W : Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hmean_pos : 0 < ∫ ω, graininess ω 0 ∂P)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hW : W.PosSemidef)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B) :
    ((∫ ω, graininess ω 0 ∂P) • (Q + K₀ᵀ * R * K₀) +
      closedLoopStepOp P (fun ω ↦ graininess ω 0) A B K₀ W -
      riccatiOp P (fun ω ↦ graininess ω 0) A B Q R W).PosSemidef := by
  set μ : Ω → ℝ := fun ω ↦ graininess ω 0
  have hintW := hM.toRiccatiIntegrable W
  have hS := riccatiRMat_posDef P μ B R W hmean_pos hR hW hintW.input_quad
  have hKRK_psd : (K₀ᵀ * R * K₀).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR.posSemidef.conjTranspose_mul_mul_same K₀
  have hM0_herm : ((∫ ω, μ ω ∂P) • (Q + K₀ᵀ * R * K₀)).IsHermitian :=
    ((hQ.add hKRK_psd).smul hmean_pos.le).isHermitian
  have hE0_herm : (closedLoopStepOp P μ A B K₀ W).IsHermitian :=
    (closedLoopStepOp_posSemidef P A B K₀ W hiid hA hB hM hW).isHermitian
  have hR_herm := riccatiOp_isHermitian P μ A B Q R W hQ.isHermitian hW.isHermitian hS
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(hM0_herm.add hE0_herm).sub hR_herm, fun x ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub,
    dotProduct_add, sub_nonneg]
  have hbell := riccatiOp_le_oneStepBellmanCost P μ A B Q R W hW.isHermitian hS hintW x (K₀ *ᵥ x)
  have hcost_eq : oneStepBellmanCost P μ A B Q R W x (K₀ *ᵥ x) =
      dotProduct x (((∫ ω, μ ω ∂P) • (Q + K₀ᵀ * R * K₀)) *ᵥ x) +
        dotProduct x (closedLoopStepOp P μ A B K₀ W *ᵥ x) := by
    unfold oneStepBellmanCost closedLoopStepOp
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.add_mulVec, dotProduct_add,
      dotProduct_expectedRectMatrix_mulVec P _
        (integrable_closedLoopStepOp_entries P A B K₀ W hiid hA hB hM) x x]
    have hRterm : dotProduct (K₀ *ᵥ x) (R *ᵥ (K₀ *ᵥ x)) = dotProduct x ((K₀ᵀ * R * K₀) *ᵥ x) :=
      dotProduct_mulVec_quad_self K₀ R x
    have hnext : ∀ ω,
        dotProduct (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ (K₀ *ᵥ x))
          (W *ᵥ (stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ (K₀ *ᵥ x))) =
        dotProduct x (((stsdreStateMat μ A ω + stsdreInputMat μ B ω * K₀)ᵀ * W *
          (stsdreStateMat μ A ω + stsdreInputMat μ B ω * K₀)) *ᵥ x) := by
      intro ω
      have hv : stsdreStateMat μ A ω *ᵥ x + stsdreInputMat μ B ω *ᵥ (K₀ *ᵥ x) =
          (stsdreStateMat μ A ω + stsdreInputMat μ B ω * K₀) *ᵥ x := by
        rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]
      rw [hv, dotProduct_mulVec_quad_self]
    simp_rw [hnext, hRterm]
    ring
  linarith

/-- Iterated closed-loop operator identity:
`x₀ᵀ (E_K^[j](W)) x₀ = 𝔼[xⱼᵀ W xⱼ]`. -/
lemma quad_iterated_closedLoopStepOp_eq
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (K : Matrix κ ι ℝ) (W : Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    (x0 : ι → ℝ) (j : ℕ) :
    dotProduct x0 (((closedLoopStepOp P (fun ω ↦ graininess ω 0) A B K)^[j] W) *ᵥ x0) =
      ∫ ω, dotProduct (closedLoopEvolution graininess A B K j x0 ω)
        (W *ᵥ closedLoopEvolution graininess A B K j x0 ω) ∂P := by
  induction j generalizing W with
  | zero =>
    simp [closedLoopEvolution, matrixEvolution_zero, integral_const]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (closedLoopStepOp P (fun ω ↦ graininess ω 0) A B K W)]
    exact (closedLoopStepFactorizes_of_isIIDGraininess P A B K W hiid hA hB hM x0 k).symm

/-- **Finite-horizon upper bound from any static feedback gain `K₀`**:
`x₀ᵀ V₀(N) x₀ ≤ J_N(x₀, K₀ x)` for every horizon `N` and initial state `x₀`. -/
theorem stsdreSeq_zero_le_finiteHorizonFeedbackCost
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (K₀ : Matrix κ ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hmean_pos : 0 < ∫ ω, graininess ω 0 ∂P)
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    (N : ℕ) (x0 : ι → ℝ) :
    dotProduct x0 (stsdreSeq P (fun ω ↦ graininess ω 0) A B Q R 0 N *ᵥ x0) ≤
      finiteHorizonFeedbackCost P graininess A B Q R K₀ N x0 := by
  set μ : Ω → ℝ := fun ω ↦ graininess ω 0
  set E0 := closedLoopStepOp P μ A B K₀
  set M0 := (∫ ω, μ ω ∂P) • (Q + K₀ᵀ * R * K₀)
  have hpsd := (stsdreSeq_zero_posSemidef_and_mono P μ A B Q R hmean_pos hQ hR hM).1
  have hmat_le : ∀ n : ℕ,
      ((∑ j ∈ Finset.range n, E0^[j] M0) - stsdreSeq P μ A B Q R 0 n).PosSemidef := by
    intro n
    induction n with
    | zero =>
      simp [stsdreSeq_zero]
      exact Matrix.PosSemidef.zero
    | succ k ih =>
      rw [stsdreSeq_succ]
      have hsum_eq : ∑ j ∈ Finset.range (k + 1), E0^[j] M0 =
          M0 + E0 (∑ j ∈ Finset.range k, E0^[j] M0) := by
        rw [Finset.sum_range_succ', Function.iterate_zero_apply]
        have hstep_sum : E0 (∑ j ∈ Finset.range k, E0^[j] M0) =
            ∑ j ∈ Finset.range k, E0 (E0^[j] M0) :=
          closedLoopStepOp_sum P A B K₀ hiid hA hB hM (Finset.range k) (fun j ↦ E0^[j] M0)
        rw [hstep_sum]
        simp_rw [Function.iterate_succ_apply']
        abel
      rw [hsum_eq]
      have hstep1 := riccatiOp_le_feedback_step P A B Q R K₀ (stsdreSeq P μ A B Q R 0 k)
        hiid hA hB hmean_pos hQ hR (hpsd k) hM
      have hstep2 : (E0 (∑ j ∈ Finset.range k, E0^[j] M0) - E0 (stsdreSeq P μ A B Q R 0 k)).PosSemidef := by
        rw [← closedLoopStepOp_sub P A B K₀ _ _ hiid hA hB hM]
        exact closedLoopStepOp_posSemidef P A B K₀ _ hiid hA hB hM ih
      have hdecomp :
          M0 + E0 (∑ j ∈ Finset.range k, E0^[j] M0) - riccatiOp P μ A B Q R (stsdreSeq P μ A B Q R 0 k) =
          (E0 (∑ j ∈ Finset.range k, E0^[j] M0) - E0 (stsdreSeq P μ A B Q R 0 k)) +
          (M0 + E0 (stsdreSeq P μ A B Q R 0 k) - riccatiOp P μ A B Q R (stsdreSeq P μ A B Q R 0 k)) := by
        abel
      rw [hdecomp]
      exact hstep2.add hstep1
  have hle_quad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hmat_le N)).2 x0
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hle_quad
  have hsum_quad :
      dotProduct x0 ((∑ j ∈ Finset.range N, E0^[j] M0) *ᵥ x0) =
        finiteHorizonFeedbackCost P graininess A B Q R K₀ N x0 := by
    have hmul_sum : ∀ (s : Finset ℕ) (f : ℕ → Matrix ι ι ℝ),
        dotProduct x0 ((∑ j ∈ s, f j) *ᵥ x0) = ∑ j ∈ s, dotProduct x0 (f j *ᵥ x0) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, dotProduct_add, ih]
    rw [hmul_sum]
    unfold finiteHorizonFeedbackCost
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [quad_iterated_closedLoopStepOp_eq P A B K₀ M0 hiid hA hB hM x0 j]
    have hpt : ∀ ω,
        dotProduct (closedLoopEvolution graininess A B K₀ j x0 ω)
          (M0 *ᵥ closedLoopEvolution graininess A B K₀ j x0 ω) =
        (∫ ω', μ ω' ∂P) *
          dotProduct (closedLoopEvolution graininess A B K₀ j x0 ω)
            ((Q + K₀ᵀ * R * K₀) *ᵥ closedLoopEvolution graininess A B K₀ j x0 ω) := by
      intro ω
      simp only [M0, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp_rw [hpt]
    exact integral_const_mul _ _
  linarith

/-- Pointwise quadratic-form bound in terms of the sup norm `‖v‖` on `ι → ℝ`. -/
lemma dotProduct_mulVec_le_entrySum_mul_norm_sq
    (W : Matrix ι ι ℝ) (v : ι → ℝ) :
    dotProduct v (W *ᵥ v) ≤ (∑ a : ι, ∑ b : ι, |W a b|) * ‖v‖ ^ 2 := by
  have hpt : dotProduct v (W *ᵥ v) = ∑ a : ι, ∑ b : ι, W a b * (v a * v b) := by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hpt, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have ha : |v a| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm v a
  have hb : |v b| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm v b
  have hprod : |v a * v b| ≤ ‖v‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
  calc
    W a b * (v a * v b) ≤ |W a b * (v a * v b)| := le_abs_self _
    _ = |W a b| * |v a * v b| := abs_mul _ _
    _ ≤ |W a b| * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)

/-- Integrated quadratic-form bound by `meanSquareSize`. -/
lemma integral_closedLoop_quad_le_meanSquareSize
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (K : Matrix κ ι ℝ) (W : Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    (j : ℕ) (x0 : ι → ℝ) :
    (∫ ω, dotProduct (closedLoopEvolution graininess A B K j x0 ω)
        (W *ᵥ closedLoopEvolution graininess A B K j x0 ω) ∂P) ≤
      (∑ a : ι, ∑ b : ι, |W a b|) *
        meanSquareSize P (closedLoopEvolution graininess A B K j x0) := by
  have hAK := measurable_closedLoopMat A B K hA hB
  have hL2 := hasSquareIntegrableGraininessCoefficient_closedLoop P A B K hiid hA hB hM
  have hnorm_int : Integrable (fun ω ↦ ‖closedLoopEvolution graininess A B K j x0 ω‖ ^ 2) P :=
    (hasIntegrableLyapunovMoments_of_hL2 P (fun m ↦ A m + B m * K) hiid hAK hL2 W).1 j x0
  have hquad_int := integrable_closedLoop_quad P A B K W hiid hA hB hM j x0
  rw [meanSquareSize, ← integral_const_mul]
  exact integral_mono hquad_int (hnorm_int.const_mul _) fun ω ↦
    dotProduct_mulVec_le_entrySum_mul_norm_sq W _

/-- **Automatic uniform upper bound `hbdd` from `IsStaticFeedbackStabilizable`**
(Milestone 2, p. 15428–15429). -/
theorem stsdreSeq_zero_bdd_of_stabilizable
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hmean_pos : 0 < ∫ ω, graininess ω 0 ∂P)
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    (hstab : IsStaticFeedbackStabilizable P graininess A B) :
    ∀ x : ι → ℝ, ∃ B_x : ℝ, ∀ n,
      dotProduct x (stsdreSeq P (fun ω ↦ graininess ω 0) A B Q R 0 n *ᵥ x) ≤ B_x := by
  obtain ⟨K₀, hgas⟩ := hstab
  have hAK₀ := measurable_closedLoopMat A B K₀ hA hB
  have hL2₀ := hasSquareIntegrableGraininessCoefficient_closedLoop P A B K₀ hiid hA hB hM
  have hexp : IsMeanSquareExponentiallyStable P (closedLoopEvolution graininess A B K₀) :=
    ((paper_theorem_2 P (fun m ↦ A m + B m * K₀) hiid hAK₀ hL2₀).out 1 2).mp hgas
  obtain ⟨C, ρ, hC, hρ_pos, hρ_lt, hbound⟩ := hexp
  set μ : Ω → ℝ := fun ω ↦ graininess ω 0
  set W₀ : Matrix ι ι ℝ := Q + K₀ᵀ * R * K₀
  set cW : ℝ := ∑ a : ι, ∑ b : ι, |W₀ a b|
  have hcW : 0 ≤ cW := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  intro x
  refine ⟨(∫ ω, μ ω ∂P) * cW * C * ‖x‖ ^ 2 / (1 - ρ), fun N ↦ ?_⟩
  have hle1 := stsdreSeq_zero_le_finiteHorizonFeedbackCost P A B Q R K₀ hiid hA hB
    hmean_pos hQ hR hM N x
  have hle2 : finiteHorizonFeedbackCost P graininess A B Q R K₀ N x ≤
      (∫ ω, μ ω ∂P) * cW * C * ‖x‖ ^ 2 * ∑ j ∈ Finset.range N, ρ ^ j := by
    unfold finiteHorizonFeedbackCost
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hq := integral_closedLoop_quad_le_meanSquareSize P A B K₀ W₀ hiid hA hB hM j x
    have hms := hbound x j
    have hmul : cW * meanSquareSize P (closedLoopEvolution graininess A B K₀ j x) ≤
        cW * (C * ρ ^ j * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hms hcW
    have hstep := mul_le_mul_of_nonneg_left (hq.trans hmul) hmean_pos.le
    linarith
  have hgeom : ∑ j ∈ Finset.range N, ρ ^ j ≤ 1 / (1 - ρ) := by
    rw [geom_sum_eq hρ_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ_pos.le N]) (by linarith)
  have hpref : 0 ≤ (∫ ω, μ ω ∂P) * cW * C * ‖x‖ ^ 2 := by positivity
  have hle3 : (∫ ω, μ ω ∂P) * cW * C * ‖x‖ ^ 2 * ∑ j ∈ Finset.range N, ρ ^ j ≤
      (∫ ω, μ ω ∂P) * cW * C * ‖x‖ ^ 2 / (1 - ρ) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hgeom hpref
  linarith

/-- **Automatic terminal decay `𝔼[x_Nᵀ V x_N] → 0`** from mean-square
exponential stability (Milestone 3). -/
theorem tendsto_closedLoop_quad_zero_of_expStable
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (K : Matrix κ ι ℝ) (V : Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    (hV : V.PosSemidef)
    (hexp : IsMeanSquareExponentiallyStable P (closedLoopEvolution graininess A B K))
    (x0 : ι → ℝ) :
    Tendsto (fun N ↦
      ∫ ω, dotProduct (closedLoopEvolution graininess A B K N x0 ω)
        (V *ᵥ closedLoopEvolution graininess A B K N x0 ω) ∂P) atTop (𝓝 0) := by
  obtain ⟨C, ρ, hC, hρ_pos, hρ_lt, hbound⟩ := hexp
  set cV : ℝ := ∑ a : ι, ∑ b : ι, |V a b|
  have hcV : 0 ≤ cV := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hupper : Tendsto (fun N ↦ cV * C * ‖x0‖ ^ 2 * ρ ^ N) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt
    simpa only [mul_zero] using hpow.const_mul (cV * C * ‖x0‖ ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun N ↦ ?_) (fun N ↦ ?_)
  · refine integral_nonneg fun ω ↦ ?_
    dsimp only [Pi.zero_apply]
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hV).2 _
  · have h1 := integral_closedLoop_quad_le_meanSquareSize P A B K V hiid hA hB hM N x0
    have h2 := mul_le_mul_of_nonneg_left (hbound x0 N) hcV
    linarith

/-- **Complete Theorem 3 (IFAC 2017, pp. 15428–15429)**:
Takes `IsStaticFeedbackStabilizable P graininess A B` directly (no manual `hbdd`
or trajectory side hypotheses!) and proves all four conclusions:
1. `V₀(N) → V` exists and `V > 0` is symmetric positive definite.
2. `V = ℛ(V)` satisfies `μ`-STSARE.
3. With `K = riccatiGain P μ A B R V`, the closed-loop system
   `x^Δ = (A(μ) + B(μ) K) x` is mean-square exponentially stable.
4. For every initial state `x₀`, the infinite-horizon expected cost of
   `u*(tⱼ) = K x(tⱼ)` equals `x₀ᵀ V x₀`, and `x₀ᵀ V x₀` is a lower bound on
   the infinite-horizon cost of every stabilizing static feedback gain `K'`. -/
theorem theorem_3_ifac_complete
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hmean_pos : 0 < ∫ ω, graininess ω 0 ∂P)
    (hQ : Q.PosDef) (hR : R.PosDef)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    (hstab : IsStaticFeedbackStabilizable P graininess A B) :
    ∃ V : Matrix ι ι ℝ,
      V.PosDef ∧
      Tendsto (stsdreSeq P (fun ω ↦ graininess ω 0) A B Q R 0) atTop (𝓝 V) ∧
      V = riccatiOp P (fun ω ↦ graininess ω 0) A B Q R V ∧
      let K := riccatiGain P (fun ω ↦ graininess ω 0) A B R V
      IsMeanSquareExponentiallyStable P (closedLoopEvolution graininess A B K) ∧
      (∀ x0 : ι → ℝ,
        Tendsto (fun N ↦ finiteHorizonFeedbackCost P graininess A B Q R K N x0)
          atTop (𝓝 (dotProduct x0 (V *ᵥ x0)))) ∧
      (∀ (K' : Matrix κ ι ℝ) (x0 : ι → ℝ) (J : ℝ),
        Tendsto (fun N ↦ finiteHorizonFeedbackCost P graininess A B Q R K' N x0) atTop (𝓝 J) →
        dotProduct x0 (V *ᵥ x0) ≤ J) := by
  have hbdd := stsdreSeq_zero_bdd_of_stabilizable P A B Q R hiid hA hB hmean_pos hQ.posSemidef hR hM hstab
  obtain ⟨V, hV_posDef, hV_tendsto, hSTSARE, hlyap, hMpos⟩ :=
    theorem_3_ifac_riccati P (fun ω ↦ graininess ω 0) A B Q R hmean_pos hQ hR hM hbdd
  set K := riccatiGain P (fun ω ↦ graininess ω 0) A B R V
  have hexp : IsMeanSquareExponentiallyStable P (closedLoopEvolution graininess A B K) :=
    meanSquareExponentiallyStable_closedLoop_of_riccati P A B Q R V hiid hA hB hM hV_posDef hlyap hMpos
  refine ⟨V, hV_posDef, hV_tendsto, hSTSARE, hexp, ?_, ?_⟩
  · intro x0
    exact theorem_3_part4_optimal_cost P graininess A B Q R K V x0 hlyap
      (closedLoopStepFactorizes_of_isIIDGraininess P A B K V hiid hA hB hM x0)
      (fun j ↦ integrable_closedLoop_quad P A B K V hiid hA hB hM j x0)
      (fun j ↦ integrable_closedLoop_quad P A B K (Q + Kᵀ * R * K) hiid hA hB hM j x0)
      (tendsto_closedLoop_quad_zero_of_expStable P A B K V hiid hA hB hM hV_posDef.posSemidef hexp x0)
  · intro K' x0 J hJ
    have hquad_cont : Continuous (fun M : Matrix ι ι ℝ ↦ dotProduct x0 (M *ᵥ x0)) := by
      simp only [dotProduct, Matrix.mulVec]
      exact continuous_finsetSum Finset.univ _ fun i _ ↦
        continuous_const.mul (continuous_finsetSum Finset.univ _ fun j _ ↦
          (continuous_apply_apply i j).mul continuous_const)
    have hV_quad : Tendsto (fun N ↦ dotProduct x0 (stsdreSeq P (fun ω ↦ graininess ω 0) A B Q R 0 N *ᵥ x0))
        atTop (𝓝 (dotProduct x0 (V *ᵥ x0))) :=
      hquad_cont.continuousAt.tendsto.comp hV_tendsto
    exact le_of_tendsto_of_tendsto hV_quad hJ (Eventually.of_forall fun N ↦
      stsdreSeq_zero_le_finiteHorizonFeedbackCost P A B Q R K' hiid hA hB hmean_pos hQ.posSemidef hR hM N x0)

end StabilizabilityAndCompleteTheorem3

section CausalOptimality

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Controlled state evolution for `x_{j+1} = (I + μⱼ A(μⱼ)) xⱼ + μⱼ B(μⱼ) uⱼ`. -/
noncomputable def controlledEvolution (graininess : Ω → ℕ → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (u : ℕ → Ω → κ → ℝ) : ℕ → (ι → ℝ) → Ω → ι → ℝ
  | 0 => fun x0 _ ↦ x0
  | j + 1 => fun x0 ω ↦
      (1 + graininess ω j • A (graininess ω j)) *ᵥ controlledEvolution graininess A B u j x0 ω +
        (graininess ω j • B (graininess ω j)) *ᵥ u j ω

@[simp]
lemma controlledEvolution_zero (graininess : Ω → ℕ → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (u : ℕ → Ω → κ → ℝ) (x0 : ι → ℝ) (ω : Ω) :
    controlledEvolution graininess A B u 0 x0 ω = x0 := rfl

lemma controlledEvolution_succ (graininess : Ω → ℕ → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (u : ℕ → Ω → κ → ℝ) (j : ℕ) (x0 : ι → ℝ) (ω : Ω) :
    controlledEvolution graininess A B u (j + 1) x0 ω =
      (1 + graininess ω j • A (graininess ω j)) *ᵥ controlledEvolution graininess A B u j x0 ω +
        (graininess ω j • B (graininess ω j)) *ᵥ u j ω := rfl

/-- Exact `N`-step expected quadratic cost functional (Section 3, p. 15427):
`𝔼[x_Nᵀ Q^f x_N] + ∑_{j=0}^{N-1} 𝔼[μⱼ (xⱼᵀ Q xⱼ + uⱼᵀ R uⱼ)]`. -/
noncomputable def finiteHorizonCost (P : Measure Ω)
    (graininess : Ω → ℕ → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (Qf : Matrix ι ι ℝ)
    (N : ℕ) (x0 : ι → ℝ) (u : ℕ → Ω → κ → ℝ) : ℝ :=
  (∫ ω, dotProduct (controlledEvolution graininess A B u N x0 ω)
      (Qf *ᵥ controlledEvolution graininess A B u N x0 ω) ∂P) +
    ∑ j ∈ Finset.range N,
      ∫ ω, graininess ω j *
        (dotProduct (controlledEvolution graininess A B u j x0 ω)
            (Q *ᵥ controlledEvolution graininess A B u j x0 ω) +
          dotProduct (u j ω) (R *ᵥ u j ω)) ∂P

/-- An admissible causal control policy `u` for initial state `x₀`:
at every step `j`, `u j` is measurable with finite second moments, and the
upcoming step graininess `μⱼ` is independent of the current state-control pair
`(xⱼ, uⱼ)`. -/
structure IsCausalPolicy (P : Measure Ω)
    (graininess : Ω → ℕ → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (x0 : ι → ℝ) (u : ℕ → Ω → κ → ℝ) : Prop where
  meas_u : ∀ j, Measurable (u j)
  indep_step : ∀ j,
    ProbabilityTheory.IndepFun (fun ω ↦ graininess ω j)
      (fun ω ↦ (controlledEvolution graininess A B u j x0 ω, u j ω)) P
  L2_u : ∀ j c, Integrable (fun ω ↦ (u j ω c) ^ 2) P

/-- Entrywise `L²` integrability of `controlledEvolution` for any causal policy. -/
lemma integrable_controlledEvolution_sq
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    {x0 : ι → ℝ} {u : ℕ → Ω → κ → ℝ}
    (hpol : IsCausalPolicy P graininess A B x0 u) :
    ∀ j a, Integrable (fun ω ↦ (controlledEvolution graininess A B u j x0 ω a) ^ 2) P := by
  let Φ : ℝ → Matrix ι ι ℝ := fun r ↦ 1 + r • A r
  let Γ : ℝ → Matrix ι κ ℝ := fun r ↦ r • B r
  have hΦ_meas : ∀ a b, Measurable fun r : ℝ ↦ Φ r a b := fun a b ↦ by
    simp only [Φ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact measurable_const.add (measurable_id.mul (hA a b))
  have hΓ_meas : ∀ a c, Measurable fun r : ℝ ↦ Γ r a c := fun a c ↦ by
    simp only [Γ, Matrix.smul_apply, smul_eq_mul]
    exact measurable_id.mul (hB a c)
  have hΦ_sq : ∀ j a b, Integrable (fun ω ↦ (Φ (graininess ω j) a b) ^ 2) P := by
    intro j a b
    have h0 : Integrable (fun ω ↦ (Φ (graininess ω 0) a b) ^ 2) P := by
      have h := hM.state_state b a a b
      refine h.congr (Eventually.of_forall fun ω ↦ ?_)
      simp [Φ, stsdreStateMat, Matrix.transpose_apply, sq]
    have hident := (identDistrib_of_isIIDGraininess P hiid j).comp ((hΦ_meas a b).pow_const 2)
    exact (hident.integrable_iff).mpr h0
  have hΓ_sq : ∀ j a c, Integrable (fun ω ↦ (Γ (graininess ω j) a c) ^ 2) P := by
    intro j a c
    have h0 : Integrable (fun ω ↦ (Γ (graininess ω 0) a c) ^ 2) P := by
      have h := hM.input_input c a a c
      refine h.congr (Eventually.of_forall fun ω ↦ ?_)
      simp [Γ, stsdreInputMat, Matrix.transpose_apply, sq]
    have hident := (identDistrib_of_isIIDGraininess P hiid j).comp ((hΓ_meas a c).pow_const 2)
    exact (hident.integrable_iff).mpr h0
  have hmeas_x : ∀ j, Measurable (controlledEvolution graininess A B u j x0) := by
    intro j
    induction j with
    | zero => exact measurable_const
    | succ k ih =>
      rw [measurable_pi_iff]
      intro a
      simp only [controlledEvolution_succ, Pi.add_apply, Matrix.mulVec, dotProduct]
      refine (Finset.measurable_sum Finset.univ fun b _ ↦ ?_).add
        (Finset.measurable_sum Finset.univ fun c _ ↦ ?_)
      · exact ((hΦ_meas a b).comp (hiid.1 k)).mul ((measurable_pi_apply b).comp ih)
      · exact ((hΓ_meas a c).comp (hiid.1 k)).mul ((measurable_pi_apply c).comp (hpol.meas_u k))
  intro j
  induction j with
  | zero =>
    intro a
    simpa [controlledEvolution_zero] using integrable_const ((x0 a) ^ 2)
  | succ k ih =>
    intro a
    have hterm1 : Integrable (fun ω ↦
        (Fintype.card ι : ℝ) * ∑ b : ι,
          (Φ (graininess ω k) a b) ^ 2 * (controlledEvolution graininess A B u k x0 ω b) ^ 2) P := by
      refine Integrable.const_mul ?_ (Fintype.card ι : ℝ)
      refine integrable_finsetSum Finset.univ fun b _ ↦ ?_
      have hind_b : ProbabilityTheory.IndepFun
          (fun ω ↦ (Φ (graininess ω k) a b) ^ 2)
          (fun ω ↦ (controlledEvolution graininess A B u k x0 ω b) ^ 2) P :=
        (hpol.indep_step k).comp ((hΦ_meas a b).pow_const 2)
          (((measurable_pi_apply b).comp measurable_fst).pow_const 2)
      exact hind_b.integrable_mul (hΦ_sq k a b) (ih b)
    have hterm2 : Integrable (fun ω ↦
        (Fintype.card κ : ℝ) * ∑ c : κ,
          (Γ (graininess ω k) a c) ^ 2 * (u k ω c) ^ 2) P := by
      refine Integrable.const_mul ?_ (Fintype.card κ : ℝ)
      refine integrable_finsetSum Finset.univ fun c _ ↦ ?_
      have hind_c : ProbabilityTheory.IndepFun
          (fun ω ↦ (Γ (graininess ω k) a c) ^ 2)
          (fun ω ↦ (u k ω c) ^ 2) P :=
        (hpol.indep_step k).comp ((hΓ_meas a c).pow_const 2)
          (((measurable_pi_apply c).comp measurable_snd).pow_const 2)
      exact hind_c.integrable_mul (hΓ_sq k a c) (hpol.L2_u k c)
    refine Integrable.mono' ((hterm1.const_mul 2).add (hterm2.const_mul 2))
      (((measurable_pi_apply a).comp (hmeas_x (k + 1))).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    simp only [controlledEvolution_succ, Pi.add_apply, Matrix.mulVec, dotProduct]
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ))
      (fun b : ι ↦ Φ (graininess ω k) a b * controlledEvolution graininess A B u k x0 ω b)
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : κ ↦ (1 : ℝ))
      (fun c : κ ↦ Γ (graininess ω k) a c * u k ω c)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      mul_pow] at hcs1 hcs2
    set s1 := ∑ b : ι, Φ (graininess ω k) a b * controlledEvolution graininess A B u k x0 ω b
    set s2 := ∑ c : κ, Γ (graininess ω k) a c * u k ω c
    have hsq_add : (s1 + s2) ^ 2 ≤ 2 * s1 ^ 2 + 2 * s2 ^ 2 := by nlinarith [sq_nonneg (s1 - s2)]
    linarith

private lemma integrable_mul_of_sq_integrable (P : Measure Ω) {f g : Ω → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf : Integrable (fun ω ↦ f ω ^ 2) P) (hg : Integrable (fun ω ↦ g ω ^ 2) P) :
    Integrable (fun ω ↦ f ω * g ω) P := by
  refine Integrable.mono' (hf.add hg) (hf_meas.mul hg_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (f ω - g ω), sq_nonneg (f ω + g ω)]

private lemma dotProduct_mulVec_eq_sum_sum {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (v : α → ℝ) (w : β → ℝ) :
    dotProduct v (M *ᵥ w) = ∑ a : α, ∑ b : β, M a b * (v a * w b) := by
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- **One-step random Bellman completion-of-squares identity**:
for any causal policy `u`, any step `j`, and any symmetric `V ≥ 0` with `S(V) > 0`:
`𝔼[μⱼ (xⱼᵀ Q xⱼ + uⱼᵀ R uⱼ)] + 𝔼[x_{j+1}ᵀ V x_{j+1}] = 𝔼[xⱼᵀ ℛ(V) xⱼ] + 𝔼[(uⱼ - K(V) xⱼ)ᵀ S(V) (uⱼ - K(V) xⱼ)]`. -/
theorem causal_oneStep_bellman_eq
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (V : Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hμ_int : Integrable (fun ω ↦ graininess ω 0) P)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    (hV_herm : V.IsHermitian)
    (hS : (riccatiRMat P (fun ω ↦ graininess ω 0) B R V).PosDef)
    {x0 : ι → ℝ} {u : ℕ → Ω → κ → ℝ}
    (hpol : IsCausalPolicy P graininess A B x0 u) (j : ℕ) :
    let μ := fun ω ↦ graininess ω 0
    (∫ ω, graininess ω j *
        (dotProduct (controlledEvolution graininess A B u j x0 ω)
            (Q *ᵥ controlledEvolution graininess A B u j x0 ω) +
          dotProduct (u j ω) (R *ᵥ u j ω)) ∂P) +
      (∫ ω, dotProduct (controlledEvolution graininess A B u (j + 1) x0 ω)
          (V *ᵥ controlledEvolution graininess A B u (j + 1) x0 ω) ∂P) =
      (∫ ω, dotProduct (controlledEvolution graininess A B u j x0 ω)
          (riccatiOp P μ A B Q R V *ᵥ controlledEvolution graininess A B u j x0 ω) ∂P) +
      (∫ ω, dotProduct (u j ω - riccatiGain P μ A B R V *ᵥ controlledEvolution graininess A B u j x0 ω)
          (riccatiRMat P μ B R V *ᵥ
            (u j ω - riccatiGain P μ A B R V *ᵥ controlledEvolution graininess A B u j x0 ω)) ∂P) := by
  intro μ
  set x := controlledEvolution graininess A B u j x0
  set x' := controlledEvolution graininess A B u (j + 1) x0
  set uj := u j
  have hV_symm : Vᵀ = V := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hV_herm.eq
  have hS_symm : (riccatiRMat P μ B R V)ᵀ = riccatiRMat P μ B R V := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have hSinv_symm : ((riccatiRMat P μ B R V)⁻¹)ᵀ = (riccatiRMat P μ B R V)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS_symm]
  let Φ : ℝ → Matrix ι ι ℝ := fun r ↦ 1 + r • A r
  let Γ : ℝ → Matrix ι κ ℝ := fun r ↦ r • B r
  have hΦ_meas : ∀ a b, Measurable fun r : ℝ ↦ Φ r a b := fun a b ↦ by
    simp only [Φ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact measurable_const.add (measurable_id.mul (hA a b))
  have hΓ_meas : ∀ a c, Measurable fun r : ℝ ↦ Γ r a c := fun a c ↦ by
    simp only [Γ, Matrix.smul_apply, smul_eq_mul]
    exact measurable_id.mul (hB a c)
  have hmeas_x : ∀ k, Measurable (controlledEvolution graininess A B u k x0) := by
    intro k
    induction k with
    | zero => exact measurable_const
    | succ m ih =>
      rw [measurable_pi_iff]; intro a
      simp only [controlledEvolution_succ, Pi.add_apply, Matrix.mulVec, dotProduct]
      refine (Finset.measurable_sum Finset.univ fun b _ ↦ ?_).add
        (Finset.measurable_sum Finset.univ fun c _ ↦ ?_)
      · exact ((hΦ_meas a b).comp (hiid.1 m)).mul ((measurable_pi_apply b).comp ih)
      · exact ((hΓ_meas a c).comp (hiid.1 m)).mul ((measurable_pi_apply c).comp (hpol.meas_u m))
  have hx_sq := integrable_controlledEvolution_sq P A B hiid hA hB hM hpol j
  have hx_pair : ∀ a b, Integrable (fun ω ↦ x ω a * x ω b) P := fun a b ↦
    integrable_mul_of_sq_integrable P ((measurable_pi_apply a).comp (hmeas_x j))
      ((measurable_pi_apply b).comp (hmeas_x j)) (hx_sq a) (hx_sq b)
  have hxu_pair : ∀ a c, Integrable (fun ω ↦ x ω a * uj ω c) P := fun a c ↦
    integrable_mul_of_sq_integrable P ((measurable_pi_apply a).comp (hmeas_x j))
      ((measurable_pi_apply c).comp (hpol.meas_u j)) (hx_sq a) (hpol.L2_u j c)
  have hu_pair : ∀ c d, Integrable (fun ω ↦ uj ω c * uj ω d) P := fun c d ↦
    integrable_mul_of_sq_integrable P ((measurable_pi_apply c).comp (hpol.meas_u j))
      ((measurable_pi_apply d).comp (hpol.meas_u j)) (hpol.L2_u j c) (hpol.L2_u j d)
  -- Integrability of the random quadratic forms in x and u_j
  have hquad_xx_int : ∀ W : Matrix ι ι ℝ, Integrable (fun ω ↦ dotProduct (x ω) (W *ᵥ x ω)) P := by
    intro W
    have hpt : ∀ ω, dotProduct (x ω) (W *ᵥ x ω) = ∑ a : ι, ∑ b : ι, W a b * (x ω a * x ω b) := by
      intro ω; simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    exact (integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hx_pair a b).const_mul (W a b)).congr
      (Eventually.of_forall fun ω ↦ (hpt ω).symm)
  have hquad_xu_int : ∀ W : Matrix ι κ ℝ, Integrable (fun ω ↦ dotProduct (x ω) (W *ᵥ uj ω)) P := by
    intro W
    have hpt : ∀ ω, dotProduct (x ω) (W *ᵥ uj ω) = ∑ a : ι, ∑ c : κ, W a c * (x ω a * uj ω c) := by
      intro ω; simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    exact (integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun c _ ↦ (hxu_pair a c).const_mul (W a c)).congr
      (Eventually.of_forall fun ω ↦ (hpt ω).symm)
  have hquad_uu_int : ∀ W : Matrix κ κ ℝ, Integrable (fun ω ↦ dotProduct (uj ω) (W *ᵥ uj ω)) P := by
    intro W
    have hpt : ∀ ω, dotProduct (uj ω) (W *ᵥ uj ω) = ∑ c : κ, ∑ d : κ, W c d * (uj ω c * uj ω d) := by
      intro ω; simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    exact (integrable_finsetSum Finset.univ fun c _ ↦
      integrable_finsetSum Finset.univ fun d _ ↦ (hu_pair c d).const_mul (W c d)).congr
      (Eventually.of_forall fun ω ↦ (hpt ω).symm)
  -- Step 1: Factor the stage cost integral using independence of μⱼ from (xⱼ, uⱼ)
  have hstage_eq :
      (∫ ω, graininess ω j * (dotProduct (x ω) (Q *ᵥ x ω) + dotProduct (uj ω) (R *ᵥ uj ω)) ∂P) =
        (∫ ω, μ ω ∂P) * (∫ ω, dotProduct (x ω) (Q *ᵥ x ω) ∂P) +
        (∫ ω, μ ω ∂P) * (∫ ω, dotProduct (uj ω) (R *ᵥ uj ω) ∂P) := by
    have hψ : Measurable (fun p : (ι → ℝ) × (κ → ℝ) ↦
        dotProduct p.1 (Q *ᵥ p.1) + dotProduct p.2 (R *ᵥ p.2)) := by
      have h1 : Measurable (fun v : ι → ℝ ↦ dotProduct v (Q *ᵥ v)) := by
        simp only [dotProduct, Matrix.mulVec]
        exact Finset.measurable_sum Finset.univ fun a _ ↦
          (measurable_pi_apply a).mul (Finset.measurable_sum Finset.univ fun b _ ↦
            measurable_const.mul (measurable_pi_apply b))
      have h2 : Measurable (fun v : κ → ℝ ↦ dotProduct v (R *ᵥ v)) := by
        simp only [dotProduct, Matrix.mulVec]
        exact Finset.measurable_sum Finset.univ fun c _ ↦
          (measurable_pi_apply c).mul (Finset.measurable_sum Finset.univ fun d _ ↦
            measurable_const.mul (measurable_pi_apply d))
      exact (h1.comp measurable_fst).add (h2.comp measurable_snd)
    have hind_stage : ProbabilityTheory.IndepFun (fun ω ↦ graininess ω j)
        (fun ω ↦ dotProduct (x ω) (Q *ᵥ x ω) + dotProduct (uj ω) (R *ᵥ uj ω)) P :=
      (hpol.indep_step j).comp measurable_id hψ
    have hμj_int : Integrable (fun ω ↦ graininess ω j) P :=
      (identDistrib_of_isIIDGraininess P hiid j).integrable_iff.mpr hμ_int
    rw [hind_stage.integral_fun_mul_eq_mul_integral hμj_int.aestronglyMeasurable
      ((hquad_xx_int Q).add (hquad_uu_int R)).aestronglyMeasurable,
      (identDistrib_of_isIIDGraininess P hiid j).integral_eq,
      integral_add (hquad_xx_int Q) (hquad_uu_int R), mul_add]
  -- Step 2: Factor 𝔼[x_{j+1}ᵀ V x_{j+1}] into the 3 expected-matrix quadratic forms
  have hintV := hM.toRiccatiIntegrable V
  have hM1_meas : ∀ a b, Measurable fun r : ℝ ↦ ((Φ r)ᵀ * V * Φ r) a b := fun a b ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun d _ ↦
      (Finset.measurable_sum Finset.univ fun c _ ↦ (hΦ_meas c a).mul measurable_const).mul (hΦ_meas d b)
  have hM2_meas : ∀ a c, Measurable fun r : ℝ ↦ ((Φ r)ᵀ * V * Γ r) a c := fun a c ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun d _ ↦
      (Finset.measurable_sum Finset.univ fun e _ ↦ (hΦ_meas e a).mul measurable_const).mul (hΓ_meas d c)
  have hM3_meas : ∀ c d, Measurable fun r : ℝ ↦ ((Γ r)ᵀ * V * Γ r) c d := fun c d ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun b _ ↦
      (Finset.measurable_sum Finset.univ fun a _ ↦ (hΓ_meas a c).mul measurable_const).mul (hΓ_meas b d)
  have hM1_int : ∀ a b, Integrable (fun ω ↦ ((Φ (graininess ω j))ᵀ * V * Φ (graininess ω j)) a b) P :=
    fun a b ↦ ((identDistrib_of_isIIDGraininess P hiid j).comp (hM1_meas a b)).integrable_iff.mpr
      (hintV.state_quad a b)
  have hM2_int : ∀ a c, Integrable (fun ω ↦ ((Φ (graininess ω j))ᵀ * V * Γ (graininess ω j)) a c) P :=
    fun a c ↦ ((identDistrib_of_isIIDGraininess P hiid j).comp (hM2_meas a c)).integrable_iff.mpr
      (hintV.cross_quad a c)
  have hM3_int : ∀ c d, Integrable (fun ω ↦ ((Γ (graininess ω j))ᵀ * V * Γ (graininess ω j)) c d) P :=
    fun c d ↦ ((identDistrib_of_isIIDGraininess P hiid j).comp (hM3_meas c d)).integrable_iff.mpr
      (hintV.input_quad c d)
  set E_xx := expectedRectMatrix P (fun ω ↦ (stsdreStateMat μ A ω)ᵀ * V * stsdreStateMat μ A ω)
  set C := riccatiCrossMat P μ A B V
  set E_uu := expectedRectMatrix P (fun ω ↦ (stsdreInputMat μ B ω)ᵀ * V * stsdreInputMat μ B ω)
  have hnext_pt : ∀ ω,
      dotProduct (x' ω) (V *ᵥ x' ω) =
        (∑ a : ι, ∑ b : ι, ((Φ (graininess ω j))ᵀ * V * Φ (graininess ω j)) a b * (x ω a * x ω b)) +
        2 * (∑ a : ι, ∑ c : κ, ((Φ (graininess ω j))ᵀ * V * Γ (graininess ω j)) a c * (x ω a * uj ω c)) +
        (∑ c : κ, ∑ d : κ, ((Γ (graininess ω j))ᵀ * V * Γ (graininess ω j)) c d * (uj ω c * uj ω d)) := by
    intro ω
    have hstep : x' ω = Φ (graininess ω j) *ᵥ x ω + Γ (graininess ω j) *ᵥ uj ω := rfl
    rw [hstep, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    have h1 : dotProduct (Φ (graininess ω j) *ᵥ x ω) (V *ᵥ (Φ (graininess ω j) *ᵥ x ω)) =
        dotProduct (x ω) (((Φ (graininess ω j))ᵀ * V * Φ (graininess ω j)) *ᵥ x ω) :=
      dotProduct_mulVec_quad_self _ _ _
    have h2 : dotProduct (Φ (graininess ω j) *ᵥ x ω) (V *ᵥ (Γ (graininess ω j) *ᵥ uj ω)) =
        dotProduct (x ω) (((Φ (graininess ω j))ᵀ * V * Γ (graininess ω j)) *ᵥ uj ω) := by
      rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h3 : dotProduct (Γ (graininess ω j) *ᵥ uj ω) (V *ᵥ (Φ (graininess ω j) *ᵥ x ω)) =
        dotProduct (x ω) (((Φ (graininess ω j))ᵀ * V * Γ (graininess ω j)) *ᵥ uj ω) := by
      have hsym : ((Γ (graininess ω j))ᵀ * V * Φ (graininess ω j))ᵀ =
          (Φ (graininess ω j))ᵀ * V * Γ (graininess ω j) := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc, hV_symm]
      calc
        dotProduct (Γ (graininess ω j) *ᵥ uj ω) (V *ᵥ (Φ (graininess ω j) *ᵥ x ω))
            = dotProduct (uj ω) (((Γ (graininess ω j))ᵀ * V * Φ (graininess ω j)) *ᵥ x ω) := by
              rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
                ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = dotProduct (x ω) (((Φ (graininess ω j))ᵀ * V * Γ (graininess ω j)) *ᵥ uj ω) := by
              rw [dotProduct_comm, ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, hsym]
    have h4 : dotProduct (Γ (graininess ω j) *ᵥ uj ω) (V *ᵥ (Γ (graininess ω j) *ᵥ uj ω)) =
        dotProduct (uj ω) (((Γ (graininess ω j))ᵀ * V * Γ (graininess ω j)) *ᵥ uj ω) :=
      dotProduct_mulVec_quad_self _ _ _
    rw [h1, h2, h3, h4,
      dotProduct_mulVec_eq_sum_sum, dotProduct_mulVec_eq_sum_sum, dotProduct_mulVec_eq_sum_sum]
    ring
  have hind1 : ∀ a b, ProbabilityTheory.IndepFun
      (fun ω ↦ ((Φ (graininess ω j))ᵀ * V * Φ (graininess ω j)) a b)
      (fun ω ↦ x ω a * x ω b) P :=
    fun a b ↦ (hpol.indep_step j).comp (hM1_meas a b)
      (((measurable_pi_apply a).comp measurable_fst).mul ((measurable_pi_apply b).comp measurable_fst))
  have hind2 : ∀ a c, ProbabilityTheory.IndepFun
      (fun ω ↦ ((Φ (graininess ω j))ᵀ * V * Γ (graininess ω j)) a c)
      (fun ω ↦ x ω a * uj ω c) P :=
    fun a c ↦ (hpol.indep_step j).comp (hM2_meas a c)
      (((measurable_pi_apply a).comp measurable_fst).mul ((measurable_pi_apply c).comp measurable_snd))
  have hind3 : ∀ c d, ProbabilityTheory.IndepFun
      (fun ω ↦ ((Γ (graininess ω j))ᵀ * V * Γ (graininess ω j)) c d)
      (fun ω ↦ uj ω c * uj ω d) P :=
    fun c d ↦ (hpol.indep_step j).comp (hM3_meas c d)
      (((measurable_pi_apply c).comp measurable_snd).mul ((measurable_pi_apply d).comp measurable_snd))
  have hm1_prod_int : ∀ a b, Integrable (fun ω ↦
      ((Φ (graininess ω j))ᵀ * V * Φ (graininess ω j)) a b * (x ω a * x ω b)) P := fun a b ↦
    (hind1 a b).integrable_mul (hM1_int a b) (hx_pair a b)
  have hm2_prod_int : ∀ a c, Integrable (fun ω ↦
      ((Φ (graininess ω j))ᵀ * V * Γ (graininess ω j)) a c * (x ω a * uj ω c)) P := fun a c ↦
    (hind2 a c).integrable_mul (hM2_int a c) (hxu_pair a c)
  have hm3_prod_int : ∀ c d, Integrable (fun ω ↦
      ((Γ (graininess ω j))ᵀ * V * Γ (graininess ω j)) c d * (uj ω c * uj ω d)) P := fun c d ↦
    (hind3 c d).integrable_mul (hM3_int c d) (hu_pair c d)
  have ht1_int : Integrable (fun ω ↦
      ∑ a : ι, ∑ b : ι, ((Φ (graininess ω j))ᵀ * V * Φ (graininess ω j)) a b * (x ω a * x ω b)) P :=
    integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦ hm1_prod_int a b
  have ht2_int : Integrable (fun ω ↦
      2 * ∑ a : ι, ∑ c : κ, ((Φ (graininess ω j))ᵀ * V * Γ (graininess ω j)) a c * (x ω a * uj ω c)) P :=
    (integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun c _ ↦ hm2_prod_int a c).const_mul 2
  have ht3_int : Integrable (fun ω ↦
      ∑ c : κ, ∑ d : κ, ((Γ (graininess ω j))ᵀ * V * Γ (graininess ω j)) c d * (uj ω c * uj ω d)) P :=
    integrable_finsetSum Finset.univ fun c _ ↦ integrable_finsetSum Finset.univ fun d _ ↦ hm3_prod_int c d
  have hnext_eq :
      (∫ ω, dotProduct (x' ω) (V *ᵥ x' ω) ∂P) =
        (∫ ω, dotProduct (x ω) (E_xx *ᵥ x ω) ∂P) +
        2 * (∫ ω, dotProduct (x ω) (C *ᵥ uj ω) ∂P) +
        (∫ ω, dotProduct (uj ω) (E_uu *ᵥ uj ω) ∂P) := by
    simp_rw [hnext_pt]
    have ht12_int : Integrable (fun ω ↦
        (∑ a : ι, ∑ b : ι, ((Φ (graininess ω j))ᵀ * V * Φ (graininess ω j)) a b * (x ω a * x ω b)) +
        2 * (∑ a : ι, ∑ c : κ, ((Φ (graininess ω j))ᵀ * V * Γ (graininess ω j)) a c * (x ω a * uj ω c))) P :=
      ht1_int.add ht2_int
    rw [integral_add ht12_int ht3_int, integral_add ht1_int ht2_int, integral_const_mul]
    congr 1
    · congr 1
      · rw [integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦ hm1_prod_int a b]
        have hR : (∫ ω, dotProduct (x ω) (E_xx *ᵥ x ω) ∂P) =
            ∑ a : ι, ∑ b : ι, E_xx a b * ∫ ω, x ω a * x ω b ∂P := by
          simp_rw [dotProduct_mulVec_eq_sum_sum]
          rw [integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
            (hx_pair a b).const_mul (E_xx a b)]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun b _ ↦ (hx_pair a b).const_mul (E_xx a b)]
          refine Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _
        rw [hR]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun b _ ↦ hm1_prod_int a b]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [(hind1 a b).integral_fun_mul_eq_mul_integral (hM1_int a b).aestronglyMeasurable
          (hx_pair a b).aestronglyMeasurable]
        congr 1
        exact ((identDistrib_of_isIIDGraininess P hiid j).comp (hM1_meas a b)).integral_eq
      · congr 1
        rw [integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun c _ ↦ hm2_prod_int a c]
        have hR : (∫ ω, dotProduct (x ω) (C *ᵥ uj ω) ∂P) =
            ∑ a : ι, ∑ c : κ, C a c * ∫ ω, x ω a * uj ω c ∂P := by
          simp_rw [dotProduct_mulVec_eq_sum_sum]
          rw [integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun c _ ↦
            (hxu_pair a c).const_mul (C a c)]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun c _ ↦ (hxu_pair a c).const_mul (C a c)]
          refine Finset.sum_congr rfl fun c _ ↦ integral_const_mul _ _
        rw [hR]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun c _ ↦ hm2_prod_int a c]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [(hind2 a c).integral_fun_mul_eq_mul_integral (hM2_int a c).aestronglyMeasurable
          (hxu_pair a c).aestronglyMeasurable]
        congr 1
        exact ((identDistrib_of_isIIDGraininess P hiid j).comp (hM2_meas a c)).integral_eq
    · rw [integral_finsetSum Finset.univ fun c _ ↦ integrable_finsetSum Finset.univ fun d _ ↦ hm3_prod_int c d]
      have hR : (∫ ω, dotProduct (uj ω) (E_uu *ᵥ uj ω) ∂P) =
          ∑ c : κ, ∑ d : κ, E_uu c d * ∫ ω, uj ω c * uj ω d ∂P := by
        simp_rw [dotProduct_mulVec_eq_sum_sum]
        rw [integral_finsetSum Finset.univ fun c _ ↦ integrable_finsetSum Finset.univ fun d _ ↦
          (hu_pair c d).const_mul (E_uu c d)]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun d _ ↦ (hu_pair c d).const_mul (E_uu c d)]
        refine Finset.sum_congr rfl fun d _ ↦ integral_const_mul _ _
      rw [hR]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun d _ ↦ hm3_prod_int c d]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [(hind3 c d).integral_fun_mul_eq_mul_integral (hM3_int c d).aestronglyMeasurable
        (hu_pair c d).aestronglyMeasurable]
      congr 1
      exact ((identDistrib_of_isIIDGraininess P hiid j).comp (hM3_meas c d)).integral_eq
  -- Step 3: Pointwise completion of squares on the RHS
  set S := riccatiRMat P μ B R V
  set K := riccatiGain P μ A B R V
  have hSK : S * K = -Cᵀ := by
    dsimp [K, riccatiGain]
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, riccatiRMat_mul_inv hS, Matrix.one_mul]
  have hKSK : Kᵀ * S * K = C * S⁻¹ * Cᵀ := by
    rw [Matrix.mul_assoc, hSK]
    dsimp [K, riccatiGain]
    rw [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose, hSinv_symm,
      Matrix.mul_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have hRHS_quad : ∀ ω,
      dotProduct (uj ω - K *ᵥ x ω) (S *ᵥ (uj ω - K *ᵥ x ω)) =
        dotProduct (uj ω) (S *ᵥ uj ω) + 2 * dotProduct (x ω) (C *ᵥ uj ω) +
          dotProduct (x ω) ((C * S⁻¹ * Cᵀ) *ᵥ x ω) := by
    intro ω
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have ht1 : dotProduct (uj ω) (S *ᵥ (K *ᵥ x ω)) = -dotProduct (x ω) (C *ᵥ uj ω) := by
      rw [Matrix.mulVec_mulVec, hSK, Matrix.neg_mulVec, dotProduct_neg,
        dotProduct_comm, ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec,
        Matrix.transpose_transpose]
    have ht2 : dotProduct (K *ᵥ x ω) (S *ᵥ uj ω) = -dotProduct (x ω) (C *ᵥ uj ω) := by
      rw [dotProduct_comm, ← Matrix.vecMul_transpose, hS_symm,
        Matrix.dotProduct_mulVec, ← ht1, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
    have ht3 : dotProduct (K *ᵥ x ω) (S *ᵥ (K *ᵥ x ω)) = dotProduct (x ω) ((C * S⁻¹ * Cᵀ) *ᵥ x ω) := by
      rw [dotProduct_mulVec_quad_self K S (x ω), hKSK]
    rw [ht1, ht2, ht3]
    ring
  have hR_split : ∀ ω,
      dotProduct (uj ω) (S *ᵥ uj ω) =
        (∫ ω', μ ω' ∂P) * dotProduct (uj ω) (R *ᵥ uj ω) + dotProduct (uj ω) (E_uu *ᵥ uj ω) := by
    intro ω
    simp only [S, riccatiRMat, E_uu, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hRic_split : ∀ ω,
      dotProduct (x ω) (riccatiOp P μ A B Q R V *ᵥ x ω) =
        (∫ ω', μ ω' ∂P) * dotProduct (x ω) (Q *ᵥ x ω) +
          dotProduct (x ω) (E_xx *ᵥ x ω) - dotProduct (x ω) ((C * S⁻¹ * Cᵀ) *ᵥ x ω) := by
    intro ω
    simp only [riccatiOp, E_xx, C, S, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hstage_eq, hnext_eq]
  simp_rw [hRHS_quad, hR_split, hRic_split]
  have hi1 : Integrable (fun ω ↦ (∫ ω', μ ω' ∂P) * dotProduct (x ω) (Q *ᵥ x ω)) P :=
    (hquad_xx_int Q).const_mul _
  have hi2 : Integrable (fun ω ↦ dotProduct (x ω) (E_xx *ᵥ x ω)) P := hquad_xx_int E_xx
  have hi3 : Integrable (fun ω ↦ dotProduct (x ω) ((C * S⁻¹ * Cᵀ) *ᵥ x ω)) P :=
    hquad_xx_int (C * S⁻¹ * Cᵀ)
  have hi4 : Integrable (fun ω ↦ (∫ ω', μ ω' ∂P) * dotProduct (uj ω) (R *ᵥ uj ω)) P :=
    (hquad_uu_int R).const_mul _
  have hi5 : Integrable (fun ω ↦ dotProduct (uj ω) (E_uu *ᵥ uj ω)) P := hquad_uu_int E_uu
  have hi6 : Integrable (fun ω ↦ 2 * dotProduct (x ω) (C *ᵥ uj ω)) P := (hquad_xu_int C).const_mul 2
  have hi12 : Integrable (fun ω ↦ (∫ ω', μ ω' ∂P) * dotProduct (x ω) (Q *ᵥ x ω) +
      dotProduct (x ω) (E_xx *ᵥ x ω)) P := hi1.add hi2
  have hi45 : Integrable (fun ω ↦ (∫ ω', μ ω' ∂P) * dotProduct (uj ω) (R *ᵥ uj ω) +
      dotProduct (uj ω) (E_uu *ᵥ uj ω)) P := hi4.add hi5
  have hi456 : Integrable (fun ω ↦
      ((∫ ω', μ ω' ∂P) * dotProduct (uj ω) (R *ᵥ uj ω) + dotProduct (uj ω) (E_uu *ᵥ uj ω)) +
        2 * dotProduct (x ω) (C *ᵥ uj ω)) P := hi45.add hi6
  rw [integral_sub hi12 hi3, integral_add hi1 hi2, integral_const_mul,
    integral_add hi456 hi3, integral_add hi45 hi6, integral_add hi4 hi5,
    integral_const_mul, integral_const_mul]
  ring

/-- **Exact finite-horizon excess-cost identity (§3, pp. 15427–15428)**:
for every horizon `N`, terminal weight `Qf ≥ 0`, and causal policy `u`,
`finiteHorizonCost P graininess A B Q R Qf N x0 u` equals
`x₀ᵀ (stsdreSeq ... Qf N) x₀` plus the sum of nonnegative quadratic excess
terms `∑_{j=0}^{N-1} 𝔼[(uⱼ - Kⱼ xⱼ)ᵀ Sⱼ (uⱼ - Kⱼ xⱼ)]`. -/
theorem finiteHorizonCost_eq_stsdreSeq_add_excess
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (Qf : Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hμ_int : Integrable (fun ω ↦ graininess ω 0) P)
    (hmean_pos : 0 < ∫ ω, graininess ω 0 ∂P)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQf : Qf.PosSemidef)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    (N : ℕ) (x0 : ι → ℝ) {u : ℕ → Ω → κ → ℝ}
    (hpol : IsCausalPolicy P graininess A B x0 u) :
    let μ := fun ω ↦ graininess ω 0
    finiteHorizonCost P graininess A B Q R Qf N x0 u =
      dotProduct x0 (stsdreSeq P μ A B Q R Qf N *ᵥ x0) +
        ∑ j ∈ Finset.range N,
          let W := stsdreSeq P μ A B Q R Qf (N - 1 - j)
          ∫ ω, dotProduct
              (u j ω - riccatiGain P μ A B R W *ᵥ controlledEvolution graininess A B u j x0 ω)
              (riccatiRMat P μ B R W *ᵥ
                (u j ω - riccatiGain P μ A B R W *ᵥ controlledEvolution graininess A B u j x0 ω)) ∂P := by
  intro μ
  have hpsd : ∀ k, (stsdreSeq P μ A B Q R Qf k).PosSemidef := by
    intro k
    induction k with
    | zero => simpa [stsdreSeq_zero] using hQf
    | succ m ih =>
      rw [stsdreSeq_succ]
      exact riccatiOp_posSemidef P μ A B Q R _ hmean_pos hQ hR ih (hM.toRiccatiIntegrable _)
  -- Telescoping sum from j = 0 to m ≤ N
  have htel : ∀ m, m ≤ N →
      (∫ ω, dotProduct (controlledEvolution graininess A B u m x0 ω)
          (stsdreSeq P μ A B Q R Qf (N - m) *ᵥ controlledEvolution graininess A B u m x0 ω) ∂P) +
        ∑ j ∈ Finset.range m,
          ∫ ω, graininess ω j *
            (dotProduct (controlledEvolution graininess A B u j x0 ω)
                (Q *ᵥ controlledEvolution graininess A B u j x0 ω) +
              dotProduct (u j ω) (R *ᵥ u j ω)) ∂P =
      dotProduct x0 (stsdreSeq P μ A B Q R Qf N *ᵥ x0) +
        ∑ j ∈ Finset.range m,
          let W := stsdreSeq P μ A B Q R Qf (N - 1 - j)
          ∫ ω, dotProduct
              (u j ω - riccatiGain P μ A B R W *ᵥ controlledEvolution graininess A B u j x0 ω)
              (riccatiRMat P μ B R W *ᵥ
                (u j ω - riccatiGain P μ A B R W *ᵥ controlledEvolution graininess A B u j x0 ω)) ∂P := by
    intro m hm
    induction m with
    | zero =>
      simp [controlledEvolution_zero, integral_const]
    | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hm
      have hsub : N - k = (N - 1 - k) + 1 := by omega
      have hsub_succ : N - (k + 1) = N - 1 - k := by omega
      set W := stsdreSeq P μ A B Q R Qf (N - 1 - k)
      have hW_psd : W.PosSemidef := hpsd (N - 1 - k)
      have hS_W : (riccatiRMat P μ B R W).PosDef :=
        riccatiRMat_posDef P μ B R W hmean_pos hR hW_psd (hM.toRiccatiIntegrable W).input_quad
      have hstep := causal_oneStep_bellman_eq P A B Q R W hiid hA hB hμ_int hM
        hW_psd.isHermitian hS_W hpol k
      dsimp only at hstep
      have hRicW : riccatiOp P μ A B Q R W = stsdreSeq P μ A B Q R Qf (N - k) := by
        rw [hsub, stsdreSeq_succ]
      rw [hRicW] at hstep
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hsub_succ]
      have hih := ih hk_le
      linarith
  have hN := htel N le_rfl
  simp only [Nat.sub_self, stsdreSeq_zero] at hN
  exact hN

/-- **Finite-horizon Bellman lower bound (§3)**:
for every causal policy `u` and terminal weight `Qf ≥ 0`,
`x₀ᵀ (stsdreSeq ... Qf N) x₀ ≤ finiteHorizonCost ... Qf N x₀ u`. -/
theorem stsdreSeq_le_finiteHorizonCost
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (Qf : Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hμ_int : Integrable (fun ω ↦ graininess ω 0) P)
    (hmean_pos : 0 < ∫ ω, graininess ω 0 ∂P)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQf : Qf.PosSemidef)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    (N : ℕ) (x0 : ι → ℝ) {u : ℕ → Ω → κ → ℝ}
    (hpol : IsCausalPolicy P graininess A B x0 u) :
    dotProduct x0 (stsdreSeq P (fun ω ↦ graininess ω 0) A B Q R Qf N *ᵥ x0) ≤
      finiteHorizonCost P graininess A B Q R Qf N x0 u := by
  rw [finiteHorizonCost_eq_stsdreSeq_add_excess P A B Q R Qf hiid hA hB hμ_int hmean_pos hQ hR hQf hM N x0 hpol]
  have hpsd : ∀ k, (stsdreSeq P (fun ω ↦ graininess ω 0) A B Q R Qf k).PosSemidef := by
    intro k
    induction k with
    | zero => simpa [stsdreSeq_zero] using hQf
    | succ m ih =>
      rw [stsdreSeq_succ]
      exact riccatiOp_posSemidef P _ A B Q R _ hmean_pos hQ hR ih (hM.toRiccatiIntegrable _)
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N,
      let W := stsdreSeq P (fun ω ↦ graininess ω 0) A B Q R Qf (N - 1 - j)
      ∫ ω, dotProduct
          (u j ω - riccatiGain P (fun ω ↦ graininess ω 0) A B R W *ᵥ controlledEvolution graininess A B u j x0 ω)
          (riccatiRMat P (fun ω ↦ graininess ω 0) B R W *ᵥ
            (u j ω - riccatiGain P (fun ω ↦ graininess ω 0) A B R W *ᵥ controlledEvolution graininess A B u j x0 ω)) ∂P := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    set W := stsdreSeq P (fun ω ↦ graininess ω 0) A B Q R Qf (N - 1 - j)
    have hS := riccatiRMat_posDef P (fun ω ↦ graininess ω 0) B R W hmean_pos hR
      (hpsd (N - 1 - j)) (hM.toRiccatiIntegrable W).input_quad
    refine integral_nonneg fun ω ↦ ?_
    dsimp only [Pi.zero_apply]
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS.posSemidef).2 _
  linarith

/-- State evolution under a deterministic time-varying linear feedback gain
sequence `Kseq : ℕ → Matrix κ ι ℝ`. -/
noncomputable def timeVaryingFeedbackState (graininess : Ω → ℕ → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Kseq : ℕ → Matrix κ ι ℝ) : ℕ → (ι → ℝ) → Ω → ι → ℝ
  | 0 => fun x0 _ ↦ x0
  | j + 1 => fun x0 ω ↦
      (1 + graininess ω j • (A (graininess ω j) + B (graininess ω j) * Kseq j)) *ᵥ
        timeVaryingFeedbackState graininess A B Kseq j x0 ω

/-- Control process `uⱼ(ω) = Kseq j *ᵥ xⱼ(ω)` induced by `Kseq`. -/
noncomputable def timeVaryingFeedbackControl (graininess : Ω → ℕ → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Kseq : ℕ → Matrix κ ι ℝ) (x0 : ι → ℝ) : ℕ → Ω → κ → ℝ :=
  fun j ω ↦ Kseq j *ᵥ timeVaryingFeedbackState graininess A B Kseq j x0 ω

lemma controlledEvolution_timeVaryingFeedbackControl
    (graininess : Ω → ℕ → ℝ) (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Kseq : ℕ → Matrix κ ι ℝ) (x0 : ι → ℝ) (j : ℕ) (ω : Ω) :
    controlledEvolution graininess A B
        (timeVaryingFeedbackControl graininess A B Kseq x0) j x0 ω =
      timeVaryingFeedbackState graininess A B Kseq j x0 ω := by
  induction j with
  | zero => rfl
  | succ k ih =>
    simp only [controlledEvolution_succ, timeVaryingFeedbackControl, timeVaryingFeedbackState, ih]
    rw [smul_add, ← Matrix.smul_mul, ← add_assoc, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]

/-- Deterministic history map for `timeVaryingFeedbackState`, showing it depends
only on `(graininess · 0, ..., graininess · (j - 1))`. -/
noncomputable def timeVaryingFeedbackStateDet
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Kseq : ℕ → Matrix κ ι ℝ) :
    (j : ℕ) → (ι → ℝ) → (Finset.range j → ℝ) → (ι → ℝ)
  | 0 => fun x0 _ ↦ x0
  | j + 1 => fun x0 g ↦
      let r := g ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j)⟩
      (1 + r • (A r + B r * Kseq j)) *ᵥ
        timeVaryingFeedbackStateDet A B Kseq j x0
          (fun k ↦ g ⟨k.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp k.2))⟩)

lemma timeVaryingFeedbackStateDet_eq
    (graininess : Ω → ℕ → ℝ) (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Kseq : ℕ → Matrix κ ι ℝ) (j : ℕ) (x0 : ι → ℝ) (ω : Ω) :
    timeVaryingFeedbackStateDet A B Kseq j x0 (fun k ↦ graininess ω k.1) =
      timeVaryingFeedbackState graininess A B Kseq j x0 ω := by
  induction j with
  | zero => rfl
  | succ k ih =>
    simp only [timeVaryingFeedbackStateDet, timeVaryingFeedbackState, ih]

lemma measurable_timeVaryingFeedbackStateDet
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Kseq : ℕ → Matrix κ ι ℝ)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (j : ℕ) (x0 : ι → ℝ) :
    Measurable (timeVaryingFeedbackStateDet A B Kseq j x0) := by
  induction j with
  | zero => exact measurable_const
  | succ k ih =>
    rw [measurable_pi_iff]
    intro a
    simp only [timeVaryingFeedbackStateDet, Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum Finset.univ fun b _ ↦ ?_
    have hr : Measurable fun g : Finset.range (k + 1) → ℝ ↦
        g ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩ := measurable_pi_apply _
    have hmat : Measurable fun g : Finset.range (k + 1) → ℝ ↦
        ((1 : Matrix ι ι ℝ) + g ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩ •
          (A (g ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩) +
            B (g ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩) * Kseq k)) a b := by
      have hAK := measurable_closedLoopMat A B (Kseq k) hA hB a b
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact measurable_const.add (hr.mul (hAK.comp hr))
    have hproj : Measurable fun (g : Finset.range (k + 1) → ℝ) (m : Finset.range k) ↦
        g ⟨m.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp m.2))⟩ := by
      rw [measurable_pi_iff]; intro m; exact measurable_pi_apply _
    exact hmat.mul ((measurable_pi_apply b).comp (ih.comp hproj))

/-- Any deterministic time-varying linear state-feedback law `uⱼ = Kseq j *ᵥ xⱼ`
is an admissible `IsCausalPolicy`. -/
theorem isCausalPolicy_timeVaryingFeedback
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Kseq : ℕ → Matrix κ ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    (x0 : ι → ℝ) :
    IsCausalPolicy P graininess A B x0
      (timeVaryingFeedbackControl graininess A B Kseq x0) := by
  have hmeas_hist : ∀ j, Measurable (fun (ω : Ω) (k : Finset.range j) ↦ graininess ω k.1) := by
    intro j; rw [measurable_pi_iff]; intro k; exact hiid.1 k.1
  have hmeas_state : ∀ j, Measurable (timeVaryingFeedbackState graininess A B Kseq j x0) := by
    intro j
    have heq : timeVaryingFeedbackState graininess A B Kseq j x0 =
        timeVaryingFeedbackStateDet A B Kseq j x0 ∘ fun ω (k : Finset.range j) ↦ graininess ω k.1 := by
      ext ω a; exact (congrFun (timeVaryingFeedbackStateDet_eq graininess A B Kseq j x0 ω) a).symm
    rw [heq]
    exact (measurable_timeVaryingFeedbackStateDet A B Kseq hA hB j x0).comp (hmeas_hist j)
  have hmeas_mulVec : ∀ (K : Matrix κ ι ℝ), Measurable (fun v : ι → ℝ ↦ K *ᵥ v) := by
    intro K; rw [measurable_pi_iff]; intro c
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun a _ ↦ measurable_const.mul (measurable_pi_apply a)
  have hind_state : ∀ j,
      ProbabilityTheory.IndepFun (fun ω ↦ graininess ω j)
        (timeVaryingFeedbackState graininess A B Kseq j x0) P := by
    intro j
    have hind := iIndepFun_of_isIIDGraininess P hiid
    have hdisj : Disjoint ({j} : Finset ℕ) (Finset.range j) := by simp
    have hfin := hind.indepFun_finset {j} (Finset.range j) hdisj hiid.1
    have hφ : Measurable fun g : ({j} : Finset ℕ) → ℝ ↦ g ⟨j, Finset.mem_singleton_self j⟩ :=
      measurable_pi_apply _
    have hψ := measurable_timeVaryingFeedbackStateDet A B Kseq hA hB j x0
    have hcomp := hfin.comp hφ hψ
    have hlhs : ((fun g : ({j} : Finset ℕ) → ℝ ↦ g ⟨j, Finset.mem_singleton_self j⟩) ∘
        fun ω (k : ({j} : Finset ℕ)) ↦ graininess ω k.1) = fun ω ↦ graininess ω j := rfl
    have hrhs : (timeVaryingFeedbackStateDet A B Kseq j x0 ∘
        fun ω (k : Finset.range j) ↦ graininess ω k.1) =
        timeVaryingFeedbackState graininess A B Kseq j x0 := by
      funext ω; exact timeVaryingFeedbackStateDet_eq graininess A B Kseq j x0 ω
    rwa [hlhs, hrhs] at hcomp
  have hstate_sq : ∀ j a, Integrable (fun ω ↦ (timeVaryingFeedbackState graininess A B Kseq j x0 ω a) ^ 2) P := by
    intro j
    induction j with
    | zero =>
      intro a; simpa [timeVaryingFeedbackState] using integrable_const ((x0 a) ^ 2)
    | succ k ih =>
      intro a
      have hAK := measurable_closedLoopMat A B (Kseq k) hA hB
      have hL2 := hasSquareIntegrableGraininessCoefficient_closedLoop P A B (Kseq k) hiid hA hB hM
      have hF_meas : ∀ b, Measurable fun r : ℝ ↦
          ((1 : Matrix ι ι ℝ) + r • (A r + B r * Kseq k)) a b := fun b ↦ by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact measurable_const.add (measurable_id.mul (hAK a b))
      have hF_sq : ∀ b, Integrable (fun ω ↦
          (((1 : Matrix ι ι ℝ) + graininess ω k • (A (graininess ω k) + B (graininess ω k) * Kseq k)) a b) ^ 2) P := by
        intro b
        have h := integrable_one_add_scaledA_mul_of_hL2 P (fun m ↦ A m + B m * Kseq k) hiid hAK hL2 k a b a b
        refine h.congr (Eventually.of_forall fun ω ↦ by simp [sq])
      have hdom : Integrable (fun ω ↦
          (Fintype.card ι : ℝ) * ∑ b : ι,
            (((1 : Matrix ι ι ℝ) + graininess ω k • (A (graininess ω k) + B (graininess ω k) * Kseq k)) a b) ^ 2 *
            (timeVaryingFeedbackState graininess A B Kseq k x0 ω b) ^ 2) P := by
        refine Integrable.const_mul ?_ (Fintype.card ι : ℝ)
        refine integrable_finsetSum Finset.univ fun b _ ↦ ?_
        have hind_b := (hind_state k).comp ((hF_meas b).pow_const 2) ((measurable_pi_apply b).pow_const 2)
        exact hind_b.integrable_mul (hF_sq b) (ih b)
      refine Integrable.mono' hdom
        (((measurable_pi_apply a).comp (hmeas_state (k + 1))).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp only [timeVaryingFeedbackState, Matrix.mulVec, dotProduct]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ))
        (fun b : ι ↦ ((1 : Matrix ι ι ℝ) + graininess ω k • (A (graininess ω k) + B (graininess ω k) * Kseq k)) a b *
          timeVaryingFeedbackState graininess A B Kseq k x0 ω b)
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        mul_pow] using hcs
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact (hmeas_mulVec (Kseq j)).comp (hmeas_state j)
  · intro j
    have heq : (fun ω ↦ (controlledEvolution graininess A B
          (timeVaryingFeedbackControl graininess A B Kseq x0) j x0 ω,
          timeVaryingFeedbackControl graininess A B Kseq x0 j ω)) =
        (fun v : ι → ℝ ↦ (v, Kseq j *ᵥ v)) ∘ timeVaryingFeedbackState graininess A B Kseq j x0 := by
      ext ω
      · exact congrFun (controlledEvolution_timeVaryingFeedbackControl graininess A B Kseq x0 j ω) _
      · rfl
    rw [heq]
    exact (hind_state j).comp measurable_id (measurable_id.prodMk (hmeas_mulVec (Kseq j)))
  · intro j c
    have hdom : Integrable (fun ω ↦
        (Fintype.card ι : ℝ) * ∑ a : ι,
          (Kseq j c a) ^ 2 * (timeVaryingFeedbackState graininess A B Kseq j x0 ω a) ^ 2) P := by
      refine Integrable.const_mul ?_ (Fintype.card ι : ℝ)
      exact integrable_finsetSum Finset.univ fun a _ ↦ (hstate_sq j a).const_mul ((Kseq j c a) ^ 2)
    refine Integrable.mono' hdom
      (((measurable_pi_apply c).comp ((hmeas_mulVec (Kseq j)).comp (hmeas_state j))).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [timeVaryingFeedbackControl, Matrix.mulVec, dotProduct]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ))
      (fun a : ι ↦ Kseq j c a * timeVaryingFeedbackState graininess A B Kseq j x0 ω a)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      mul_pow] using hcs

/-- **Finite-horizon Bellman optimality (§3, eq. (5), p. 15428)**:
the time-varying feedback policy
`u*ⱼ = riccatiGain ... (stsdreSeq ... Qf (N - 1 - j)) *ᵥ xⱼ` is causal and
achieves the exact minimum `x₀ᵀ (stsdreSeq ... Qf N) x₀` over all causal
policies `u`. -/
theorem finiteHorizon_bellman_optimal
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (Qf : Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hμ_int : Integrable (fun ω ↦ graininess ω 0) P)
    (hmean_pos : 0 < ∫ ω, graininess ω 0 ∂P)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQf : Qf.PosSemidef)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    (N : ℕ) (x0 : ι → ℝ) :
    let μ := fun ω ↦ graininess ω 0
    let Kopt : ℕ → Matrix κ ι ℝ := fun j ↦
      riccatiGain P μ A B R (stsdreSeq P μ A B Q R Qf (N - 1 - j))
    let uopt := timeVaryingFeedbackControl graininess A B Kopt x0
    IsCausalPolicy P graininess A B x0 uopt ∧
      finiteHorizonCost P graininess A B Q R Qf N x0 uopt =
        dotProduct x0 (stsdreSeq P μ A B Q R Qf N *ᵥ x0) ∧
      (∀ u, IsCausalPolicy P graininess A B x0 u →
        dotProduct x0 (stsdreSeq P μ A B Q R Qf N *ᵥ x0) ≤
          finiteHorizonCost P graininess A B Q R Qf N x0 u) := by
  intro μ Kopt uopt
  have hpol_opt : IsCausalPolicy P graininess A B x0 uopt :=
    isCausalPolicy_timeVaryingFeedback P A B Kopt hiid hA hB hM x0
  refine ⟨hpol_opt, ?_, fun u hu ↦
    stsdreSeq_le_finiteHorizonCost P A B Q R Qf hiid hA hB hμ_int hmean_pos hQ hR hQf hM N x0 hu⟩
  rw [finiteHorizonCost_eq_stsdreSeq_add_excess P A B Q R Qf hiid hA hB hμ_int hmean_pos hQ hR hQf hM N x0 hpol_opt]
  have hzero : ∀ j ∈ Finset.range N,
      let W := stsdreSeq P μ A B Q R Qf (N - 1 - j)
      (∫ ω, dotProduct
          (uopt j ω - riccatiGain P μ A B R W *ᵥ controlledEvolution graininess A B uopt j x0 ω)
          (riccatiRMat P μ B R W *ᵥ
            (uopt j ω - riccatiGain P μ A B R W *ᵥ controlledEvolution graininess A B uopt j x0 ω)) ∂P) = 0 := by
    intro j _
    dsimp only
    have hdiff : ∀ ω,
        uopt j ω - riccatiGain P μ A B R (stsdreSeq P μ A B Q R Qf (N - 1 - j)) *ᵥ
            controlledEvolution graininess A B uopt j x0 ω = 0 := by
      intro ω
      rw [controlledEvolution_timeVaryingFeedbackControl graininess A B Kopt x0 j ω]
      simp [uopt, timeVaryingFeedbackControl, Kopt]
    simp_rw [hdiff]
    simp
  rw [Finset.sum_eq_zero hzero, add_zero]

/-- For a stationary linear feedback policy `uⱼ = K *ᵥ xⱼ`, `finiteHorizonCost`
with `Qf = 0` coincides exactly with `finiteHorizonFeedbackCost`. -/
lemma finiteHorizonCost_stationaryFeedback_eq
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (K : Matrix κ ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hμ_int : Integrable (fun ω ↦ graininess ω 0) P)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    (N : ℕ) (x0 : ι → ℝ) :
    finiteHorizonCost P graininess A B Q R 0 N x0
        (timeVaryingFeedbackControl graininess A B (fun _ ↦ K) x0) =
      finiteHorizonFeedbackCost P graininess A B Q R K N x0 := by
  have hstate_eq : ∀ j ω,
      timeVaryingFeedbackState graininess A B (fun _ ↦ K) j x0 ω =
        closedLoopEvolution graininess A B K j x0 ω := by
    intro j ω
    induction j with
    | zero => rfl
    | succ k ih =>
      simp only [timeVaryingFeedbackState, closedLoopEvolution, matrixEvolution_succ, ih]
  have hpol := isCausalPolicy_timeVaryingFeedback P A B (fun _ ↦ K) hiid hA hB hM x0
  unfold finiteHorizonCost finiteHorizonFeedbackCost
  simp only [Matrix.zero_mulVec, dotProduct_zero, integral_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hquad_eq : ∀ ω,
      dotProduct (controlledEvolution graininess A B (timeVaryingFeedbackControl graininess A B (fun _ ↦ K) x0) j x0 ω)
          (Q *ᵥ controlledEvolution graininess A B (timeVaryingFeedbackControl graininess A B (fun _ ↦ K) x0) j x0 ω) +
        dotProduct (timeVaryingFeedbackControl graininess A B (fun _ ↦ K) x0 j ω)
          (R *ᵥ timeVaryingFeedbackControl graininess A B (fun _ ↦ K) x0 j ω) =
      dotProduct (closedLoopEvolution graininess A B K j x0 ω)
        ((Q + Kᵀ * R * K) *ᵥ closedLoopEvolution graininess A B K j x0 ω) := by
    intro ω
    rw [controlledEvolution_timeVaryingFeedbackControl, timeVaryingFeedbackControl, hstate_eq]
    rw [Matrix.add_mulVec, dotProduct_add, dotProduct_mulVec_quad_self K R]
  simp_rw [hquad_eq]
  have hψ : Measurable fun v : ι → ℝ ↦ dotProduct v ((Q + Kᵀ * R * K) *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      (measurable_pi_apply a).mul (Finset.measurable_sum Finset.univ fun b _ ↦
        measurable_const.mul (measurable_pi_apply b))
  have hAK := measurable_closedLoopMat A B K hA hB
  have hind : ProbabilityTheory.IndepFun (fun ω ↦ graininess ω j)
      (fun ω ↦ dotProduct (closedLoopEvolution graininess A B K j x0 ω)
        ((Q + Kᵀ * R * K) *ᵥ closedLoopEvolution graininess A B K j x0 ω)) P :=
    (indepFun_step_matrixEvolution_of_isIIDGraininess P (fun m ↦ A m + B m * K) hiid hAK j x0).comp
      measurable_id hψ
  have hμj_int : Integrable (fun ω ↦ graininess ω j) P :=
    (identDistrib_of_isIIDGraininess P hiid j).integrable_iff.mpr hμ_int
  have hq_int := integrable_closedLoop_quad P A B K (Q + Kᵀ * R * K) hiid hA hB hM j x0
  rw [hind.integral_fun_mul_eq_mul_integral hμj_int.aestronglyMeasurable hq_int.aestronglyMeasurable,
    (identDistrib_of_isIIDGraininess P hiid j).integral_eq]

/-- **Theorem 3(4) — Full infinite-horizon optimality over ALL causal policies**
(IFAC 2017, p. 15429):
under static feedback stabilizability, let `V > 0` be the `μ`-STSARE limit and
`K = riccatiGain P μ A B R V`. Then:
1. The stationary optimal feedback policy `u*ⱼ = K *ᵥ xⱼ` is an admissible
   `IsCausalPolicy` whose `N`-step cost converges to `x₀ᵀ V x₀`.
2. For EVERY admissible causal policy `u` whose `N`-step cost converges to `J`
   (as `N → ∞`), `x₀ᵀ V x₀ ≤ J`. -/
theorem theorem_3_ifac_causal_optimal
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hB : ∀ i j, Measurable fun r : ℝ ↦ B r i j)
    (hμ_int : Integrable (fun ω ↦ graininess ω 0) P)
    (hmean_pos : 0 < ∫ ω, graininess ω 0 ∂P)
    (hQ : Q.PosDef) (hR : R.PosDef)
    (hM : RiccatiMomentsIntegrable P (fun ω ↦ graininess ω 0) A B)
    (hstab : IsStaticFeedbackStabilizable P graininess A B) :
    ∃ V : Matrix ι ι ℝ,
      V.PosDef ∧
      Tendsto (stsdreSeq P (fun ω ↦ graininess ω 0) A B Q R 0) atTop (𝓝 V) ∧
      V = riccatiOp P (fun ω ↦ graininess ω 0) A B Q R V ∧
      let K := riccatiGain P (fun ω ↦ graininess ω 0) A B R V
      IsMeanSquareExponentiallyStable P (closedLoopEvolution graininess A B K) ∧
      (∀ x0 : ι → ℝ,
        let ustar := timeVaryingFeedbackControl graininess A B (fun _ ↦ K) x0
        IsCausalPolicy P graininess A B x0 ustar ∧
        Tendsto (fun N ↦ finiteHorizonCost P graininess A B Q R 0 N x0 ustar)
          atTop (𝓝 (dotProduct x0 (V *ᵥ x0))) ∧
        (∀ (u : ℕ → Ω → κ → ℝ) (J : ℝ),
          IsCausalPolicy P graininess A B x0 u →
          Tendsto (fun N ↦ finiteHorizonCost P graininess A B Q R 0 N x0 u) atTop (𝓝 J) →
          dotProduct x0 (V *ᵥ x0) ≤ J)) := by
  obtain ⟨V, hV_posDef, hV_tendsto, hSTSARE, hexp, hcost_opt, _⟩ :=
    theorem_3_ifac_complete P A B Q R hiid hA hB hmean_pos hQ hR hM hstab
  set K := riccatiGain P (fun ω ↦ graininess ω 0) A B R V
  refine ⟨V, hV_posDef, hV_tendsto, hSTSARE, hexp, fun x0 ↦ ?_⟩
  refine ⟨isCausalPolicy_timeVaryingFeedback P A B (fun _ ↦ K) hiid hA hB hM x0, ?_, ?_⟩
  · have heq : (fun N ↦ finiteHorizonCost P graininess A B Q R 0 N x0
        (timeVaryingFeedbackControl graininess A B (fun _ ↦ K) x0)) =
        fun N ↦ finiteHorizonFeedbackCost P graininess A B Q R K N x0 := by
      ext N
      exact finiteHorizonCost_stationaryFeedback_eq P A B Q R K hiid hA hB hμ_int hM N x0
    rw [heq]
    exact hcost_opt x0
  · intro u J hu hJ
    have hquad_cont : Continuous (fun M : Matrix ι ι ℝ ↦ dotProduct x0 (M *ᵥ x0)) := by
      simp only [dotProduct, Matrix.mulVec]
      exact continuous_finsetSum Finset.univ _ fun i _ ↦
        continuous_const.mul (continuous_finsetSum Finset.univ _ fun j _ ↦
          (continuous_apply_apply i j).mul continuous_const)
    have hV_quad : Tendsto (fun N ↦ dotProduct x0 (stsdreSeq P (fun ω ↦ graininess ω 0) A B Q R 0 N *ᵥ x0))
        atTop (𝓝 (dotProduct x0 (V *ᵥ x0))) :=
      hquad_cont.continuousAt.tendsto.comp hV_tendsto
    exact le_of_tendsto_of_tendsto hV_quad hJ (Eventually.of_forall fun N ↦
      stsdreSeq_le_finiteHorizonCost P A B Q R 0 hiid hA hB hμ_int hmean_pos
        hQ.posSemidef hR (Matrix.PosSemidef.zero (n := ι) (R := ℝ)) hM N x0 hu)

end CausalOptimality

end StochTimeScale
