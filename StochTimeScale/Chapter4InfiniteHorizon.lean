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

end StochTimeScale
