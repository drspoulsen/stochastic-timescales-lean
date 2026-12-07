import StochTimeScale.Chapter3

namespace StochTimeScale

open Filter MeasureTheory ProbabilityTheory Set Topology

/-!
# Refinements to Theorem 3.1

This module closes four subtle modeling and mathematical gaps from the initial
formalization of Theorem 3.1 in `StochTimeScale/Chapter3.lean`:

1. **Sample-path `TimeScale` and `deltaExp` bridge**: constructs the closed
   time scale `sampleTimeScale` on the stochastic grid `{t_n(ω)}` and proves
   that `TimeScale.deltaExp` agrees with `scalarTransition` whenever the
   one-step factors are regressive (`sampleTimeScale_deltaExp_eq_scalarTransition`).
2. **Positive-probability vanishing factor**: handles the degenerate
   `Real.log 0 = 0` case directly, proving that if `P(1 + μ₀ λ(μ₀) = 0) > 0`
   under i.i.d. graininess, the system hits `0` in finite time almost surely
   and is exponentially stable for every decay rate `α > 0`
   (`theorem_3_1_of_vanishing_pos_prob`).
3. **Sharp deterministic Lyapunov exponent and instability converse**:
   establishes exponential decay for every deterministic `α ∈ (0, -L₀ / μ₀)`
   (`theorem_3_1_sharp`) and proves almost-sure divergence and failure of
   almost-sure exponential stability when `L₀ > 0` and the one-step factor is
   almost surely nonzero (`tendsto_norm_scalarTransition_atTop_of_pos_logGrowth`,
   `theorem_3_1_not_stable`).
4. **Minimal positivity hypothesis**: derives `∀ᵐ ω, ∀ n, 0 < graininess ω n`
   directly from `IsIIDGraininess` and `HasTheorem31Integrability`, removing
   the redundant pointwise `hpos` argument (`theorem_3_1_ae`).
-/

section SampleTimeScale

private lemma sum_Ico_eq_sub_range_ref (f : ℕ → ℝ) {i k : ℕ} (hik : i ≤ k) :
    ∑ m ∈ Finset.Ico i k, f m =
      (∑ m ∈ Finset.range k, f m) - ∑ m ∈ Finset.range i, f m := by
  linarith [Finset.sum_range_add_sum_Ico f hik]

/-- The `n`-th grid point `t_n = t₀ + ∑_{m < n} μ_m` for a deterministic sample
path of graininess increments. -/
def gridPoint (t₀ : ℝ) (μ : ℕ → ℝ) (n : ℕ) : ℝ :=
  t₀ + ∑ m ∈ Finset.range n, μ m

/-- Advancing one step on the grid adds `μ n`. -/
theorem gridPoint_succ (t₀ : ℝ) (μ : ℕ → ℝ) (n : ℕ) :
    gridPoint t₀ μ (n + 1) = gridPoint t₀ μ n + μ n := by
  simp [gridPoint, Finset.sum_range_succ, add_assoc]

/-- Positive graininess increments produce a strictly increasing grid. -/
theorem strictMono_gridPoint (t₀ : ℝ) {μ : ℕ → ℝ} (hpos : ∀ n, 0 < μ n) :
    StrictMono (gridPoint t₀ μ) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [gridPoint_succ]
    linarith [hpos n]

/-- A strictly increasing, unbounded-above grid is closed in `ℝ`. -/
theorem isClosed_range_gridPoint (t₀ : ℝ) {μ : ℕ → ℝ}
    (hpos : ∀ n, 0 < μ n)
    (hunb : ∀ B : ℝ, ∃ n : ℕ, B < gridPoint t₀ μ n) :
    IsClosed (Set.range (gridPoint t₀ μ)) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hne : ∀ n, gridPoint t₀ μ n ≠ x := fun n h ↦ hx ⟨n, h⟩
  have hmono := strictMono_gridPoint t₀ hpos
  obtain ⟨N, hN⟩ := hunb x
  let S : Finset ℕ := Finset.range (N + 1)
  have hNS : N ∈ S := Finset.mem_range.mpr (Nat.lt_succ_self N)
  let ε : ℝ := S.inf' ⟨N, hNS⟩ (fun n ↦ |gridPoint t₀ μ n - x|)
  have hε : 0 < ε := by
    dsimp [ε]
    rw [Finset.lt_inf'_iff]
    intro n _
    exact abs_pos.mpr (sub_ne_zero.mpr (hne n))
  refine ⟨ε, hε, fun y hy hmem ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hmem
  rw [Metric.mem_ball, Real.dist_eq] at hy
  rcases le_or_gt k N with hkN | hNk
  · have hkS : k ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)
    have hle : ε ≤ |gridPoint t₀ μ k - x| := Finset.inf'_le _ hkS
    linarith
  · have hlt : gridPoint t₀ μ N < gridPoint t₀ μ k := hmono hNk
    have hleN : ε ≤ |gridPoint t₀ μ N - x| := Finset.inf'_le _ hNS
    have habsN : |gridPoint t₀ μ N - x| = gridPoint t₀ μ N - x :=
      abs_of_pos (by linarith)
    have habsk : |gridPoint t₀ μ k - x| = gridPoint t₀ μ k - x :=
      abs_of_pos (by linarith)
    linarith

/-- The `TimeScale` instance realized by a strictly positive, unbounded-above
sample path `{t_n}`. -/
noncomputable def sampleTimeScale (t₀ : ℝ) {μ : ℕ → ℝ}
    (hpos : ∀ n, 0 < μ n)
    (hunb : ∀ B : ℝ, ∃ n : ℕ, B < gridPoint t₀ μ n) : TimeScale where
  carrier := Set.range (gridPoint t₀ μ)
  isClosed' := isClosed_range_gridPoint t₀ hpos hunb
  nonempty' := ⟨gridPoint t₀ μ 0, 0, rfl⟩

/-- The forward jump operator `σ` on `sampleTimeScale` advances the index by `1`. -/
theorem sampleTimeScale_sigma (t₀ : ℝ) {μ : ℕ → ℝ}
    (hpos : ∀ n, 0 < μ n)
    (hunb : ∀ B : ℝ, ∃ n : ℕ, B < gridPoint t₀ μ n) (n : ℕ) :
    (sampleTimeScale t₀ hpos hunb).σ (gridPoint t₀ μ n) =
      gridPoint t₀ μ (n + 1) := by
  have hmono := strictMono_gridPoint t₀ hpos
  have hex : ∃ s ∈ sampleTimeScale t₀ hpos hunb, gridPoint t₀ μ n < s :=
    ⟨gridPoint t₀ μ (n + 1), ⟨n + 1, rfl⟩, hmono (Nat.lt_succ_self n)⟩
  rw [TimeScale.σ]
  simp only [hex, ↓reduceIte]
  refine IsLeast.csInf_eq ⟨⟨⟨n + 1, rfl⟩, hmono (Nat.lt_succ_self n)⟩, ?_⟩
  rintro s ⟨⟨k, rfl⟩, hlt⟩
  have hnk : n < k := hmono.lt_iff_lt.mp hlt
  exact hmono.monotone (Nat.succ_le_of_lt hnk)

/-- The time-scale graininess `μ` on `sampleTimeScale` recovers the sample
increment sequence `μ n`. -/
theorem sampleTimeScale_mu (t₀ : ℝ) {μ : ℕ → ℝ}
    (hpos : ∀ n, 0 < μ n)
    (hunb : ∀ B : ℝ, ∃ n : ℕ, B < gridPoint t₀ μ n) (n : ℕ) :
    (sampleTimeScale t₀ hpos hunb).μ (gridPoint t₀ μ n) = μ n := by
  rw [TimeScale.μ, sampleTimeScale_sigma, gridPoint_succ]
  ring

/-- The backward jump operator `ρ` on `sampleTimeScale` steps back by `1` for
positive indices. -/
theorem sampleTimeScale_rho_succ (t₀ : ℝ) {μ : ℕ → ℝ}
    (hpos : ∀ n, 0 < μ n)
    (hunb : ∀ B : ℝ, ∃ n : ℕ, B < gridPoint t₀ μ n) (n : ℕ) :
    (sampleTimeScale t₀ hpos hunb).ρ (gridPoint t₀ μ (n + 1)) =
      gridPoint t₀ μ n := by
  have hmono := strictMono_gridPoint t₀ hpos
  have hex : ∃ s ∈ sampleTimeScale t₀ hpos hunb, s < gridPoint t₀ μ (n + 1) :=
    ⟨gridPoint t₀ μ n, ⟨n, rfl⟩, hmono (Nat.lt_succ_self n)⟩
  rw [TimeScale.ρ]
  simp only [hex, ↓reduceIte]
  refine IsGreatest.csSup_eq ⟨⟨⟨n, rfl⟩, hmono (Nat.lt_succ_self n)⟩, ?_⟩
  rintro s ⟨⟨k, rfl⟩, hlt⟩
  have hkn : k < n + 1 := hmono.lt_iff_lt.mp hlt
  exact hmono.monotone (Nat.lt_succ_iff.mp hkn)

/-- No point of `sampleTimeScale` is left-dense. -/
theorem sampleTimeScale_not_isLeftDense (t₀ : ℝ) {μ : ℕ → ℝ}
    (hpos : ∀ n, 0 < μ n)
    (hunb : ∀ B : ℝ, ∃ n : ℕ, B < gridPoint t₀ μ n) (t : ℝ) :
    ¬ (sampleTimeScale t₀ hpos hunb).IsLeftDense t := by
  rintro ⟨⟨n, rfl⟩, hρ, ⟨s, ⟨k, rfl⟩, hlt⟩⟩
  have hmono := strictMono_gridPoint t₀ hpos
  cases n with
  | zero =>
      have hle : gridPoint t₀ μ 0 ≤ gridPoint t₀ μ k := hmono.monotone (Nat.zero_le k)
      linarith
  | succ m =>
      rw [sampleTimeScale_rho_succ] at hρ
      have hm : gridPoint t₀ μ m < gridPoint t₀ μ (m + 1) := hmono (Nat.lt_succ_self m)
      linarith

/-- Every function on `sampleTimeScale` is rd-continuous because every grid
point is right-scattered and no point is left-dense. -/
theorem sampleTimeScale_isRdContinuous {α : Type*} [TopologicalSpace α]
    (t₀ : ℝ) {μ : ℕ → ℝ}
    (hpos : ∀ n, 0 < μ n)
    (hunb : ∀ B : ℝ, ∃ n : ℕ, B < gridPoint t₀ μ n) (f : ℝ → α) :
    (sampleTimeScale t₀ hpos hunb).IsRdContinuous f where
  continuousWithinAt_of_sigma_eq t ht hσ := by
    obtain ⟨n, rfl⟩ := ht
    rw [sampleTimeScale_sigma] at hσ
    exact absurd hσ (strictMono_gridPoint t₀ hpos (Nat.lt_succ_self n)).ne'
  exists_left_limit t hld :=
    absurd hld (sampleTimeScale_not_isLeftDense t₀ hpos hunb t)

/-- If `1 + μ_n λ(μ_n) ≠ 0` at every step, then `s ↦ lam (T.μ s)` is regressive
on `sampleTimeScale`. -/
theorem sampleTimeScale_isRegressive (t₀ : ℝ) {μ : ℕ → ℝ}
    (hpos : ∀ n, 0 < μ n)
    (hunb : ∀ B : ℝ, ∃ n : ℕ, B < gridPoint t₀ μ n)
    (lam : ℝ → ℂ) (hreg : ∀ n, (1 : ℂ) + (μ n : ℂ) * lam (μ n) ≠ 0) :
    (sampleTimeScale t₀ hpos hunb).IsRegressive
      (fun s ↦ lam ((sampleTimeScale t₀ hpos hunb).μ s)) where
  rdContinuous := sampleTimeScale_isRdContinuous t₀ hpos hunb _
  regressive t ht := by
    obtain ⟨n, rfl⟩ := ht.1
    rw [sampleTimeScale_mu, Complex.real_smul]
    exact hreg n

/-- Convergence of the sample average graininess to a strictly positive limit
implies the grid is unbounded above. -/
theorem unbounded_gridPoint_of_tendsto_pos (t₀ : ℝ) {μ : ℕ → ℝ} {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀)
    (hlim : Tendsto (fun n : ℕ ↦ (∑ m ∈ Finset.range n, μ m) / n)
      atTop (nhds μ₀)) :
    ∀ B : ℝ, ∃ n : ℕ, B < gridPoint t₀ μ n := by
  have hev : ∀ᶠ n : ℕ in atTop, μ₀ / 2 < (∑ m ∈ Finset.range n, μ m) / n :=
    hlim.eventually (Ioi_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  intro B
  obtain ⟨K, hK⟩ := exists_nat_gt ((B - t₀) / (μ₀ / 2))
  let n : ℕ := max N (max K 1)
  have hnN : N ≤ n := le_max_left _ _
  have hnK : K ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have havg : μ₀ / 2 < (∑ m ∈ Finset.range n, μ m) / n := hN n hnN
  have hsum : (μ₀ / 2) * n < ∑ m ∈ Finset.range n, μ m :=
    (lt_div_iff₀ hn_pos).mp havg
  have hKn : (B - t₀) / (μ₀ / 2) < (n : ℝ) :=
    lt_of_lt_of_le hK (Nat.cast_le.mpr hnK)
  have hB : B - t₀ < (μ₀ / 2) * n := by
    have h := (div_lt_iff₀ (by linarith : (0 : ℝ) < μ₀ / 2)).mp hKn
    linarith
  refine ⟨n, ?_⟩
  unfold gridPoint
  linarith

/-- On any regressive, unbounded sample path, the `TimeScales` delta-exponential
`e_{λ∘μ}(t_k, t_i) * x` coincides identically with `scalarTransition`. -/
theorem sampleTimeScale_deltaExp_eq_scalarTransition {Ω : Type*}
    (t₀ : ℝ) {graininess : Ω → ℕ → ℝ} {lam : ℝ → ℂ} (ω : Ω)
    (hpos : ∀ n, 0 < graininess ω n)
    (hunb : ∀ B : ℝ, ∃ n : ℕ, B < gridPoint t₀ (graininess ω) n)
    (hreg : ∀ n, (1 : ℂ) + (graininess ω n : ℂ) * lam (graininess ω n) ≠ 0)
    {i k : ℕ} (hik : i ≤ k) (x : ℂ) :
    (sampleTimeScale t₀ hpos hunb).deltaExp
      (fun s ↦ lam ((sampleTimeScale t₀ hpos hunb).μ s))
      (stochasticTime t₀ graininess ω k)
      (stochasticTime t₀ graininess ω i) * x =
    scalarTransition graininess lam ω i k x := by
  let T := sampleTimeScale t₀ hpos hunb
  let p : ℝ → ℂ := fun s ↦ lam (T.μ s)
  have hp : T.IsRegressive p := sampleTimeScale_isRegressive t₀ hpos hunb lam hreg
  have hcore : ∀ m, i ≤ m →
      T.deltaExp p (gridPoint t₀ (graininess ω) m) (gridPoint t₀ (graininess ω) i) =
        ∏ j ∈ Finset.Ico i m, ((1 : ℂ) + (graininess ω j : ℂ) * lam (graininess ω j)) := by
    intro m him
    induction m, him using Nat.le_induction with
    | base =>
        simp [TimeScale.deltaExp_self]
    | succ m him ih =>
        have hσ : gridPoint t₀ (graininess ω) (m + 1) =
            T.σ (gridPoint t₀ (graininess ω) m) :=
          (sampleTimeScale_sigma t₀ hpos hunb m).symm
        rw [hσ, T.deltaExp_sigma hp ⟨m, rfl⟩ ⟨i, rfl⟩, ih]
        rw [Finset.prod_Ico_succ_top him]
        dsimp [p]
        rw [sampleTimeScale_mu t₀ hpos hunb m, mul_comm]
  unfold scalarTransition
  exact congrArg (· * x) (hcore k hik)

end SampleTimeScale

section ProbabilisticRefinements

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Under `IsIIDGraininess`, almost-sure positivity at step `0` propagates to
almost-sure positivity at every step `n`. -/
theorem ae_forall_pos_of_isIIDGraininess
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (hiid : IsIIDGraininess P graininess)
    (hpos0 : ∀ᵐ ω ∂P, 0 < graininess ω 0) :
    ∀ᵐ ω ∂P, ∀ n, 0 < graininess ω n := by
  rw [ae_all_iff]
  intro n
  have hmeas : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
  rw [ae_iff] at hpos0 ⊢
  have heq : {ω | ¬ 0 < graininess ω n} =
      {ω | graininess ω n ∈ (Set.Ioi (0 : ℝ))ᶜ} := rfl
  rw [heq, hiid.2.1 n 0 _ hmeas.compl]
  exact hpos0

/-- Under `IsIIDGraininess`, almost-sure nonvanishing of `1 + μ₀ λ(μ₀)` at
step `0` propagates to every step `n`. -/
theorem ae_forall_one_add_ne_zero_of_isIIDGraininess
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (hiid : IsIIDGraininess P graininess)
    {lam : ℝ → ℂ} (hlam : Measurable lam)
    (hne0 : ∀ᵐ ω ∂P, (1 : ℂ) + (graininess ω 0 : ℂ) * lam (graininess ω 0) ≠ 0) :
    ∀ᵐ ω ∂P, ∀ n, (1 : ℂ) + (graininess ω n : ℂ) * lam (graininess ω n) ≠ 0 := by
  let A : Set ℝ := {m : ℝ | (1 : ℂ) + (m : ℂ) * lam m = 0}
  have h1 : Measurable fun m : ℝ ↦ (1 : ℂ) + (m : ℂ) * lam m :=
    measurable_const.add (Complex.continuous_ofReal.measurable.mul hlam)
  have hA : MeasurableSet A := h1 (measurableSet_singleton 0)
  rw [ae_all_iff]
  intro n
  rw [ae_iff] at hne0 ⊢
  have heq : {ω | ¬ ((1 : ℂ) + (graininess ω n : ℂ) * lam (graininess ω n) ≠ 0)} =
      {ω | graininess ω n ∈ A} := by
    ext ω
    simp [A]
  have heq0 : {ω | ¬ ((1 : ℂ) + (graininess ω 0 : ℂ) * lam (graininess ω 0) ≠ 0)} =
      {ω | graininess ω 0 ∈ A} := by
    ext ω
    simp [A]
  rw [heq, hiid.2.1 n 0 A hA, ← heq0]
  exact hne0

/-- **Degenerate vanishing-factor case of Theorem 3.1**: if `1 + μ₀ λ(μ₀) = 0`
occurs with strictly positive probability under i.i.d. graininess, then almost
surely the state hits `0` in finite time from every start index `i`, yielding
exponential decay for *every* deterministic rate `α > 0`. -/
theorem theorem_3_1_of_vanishing_pos_prob
    (P : Measure Ω) [IsProbabilityMeasure P]
    (t₀ : ℝ) {graininess : Ω → ℕ → ℝ} (hiid : IsIIDGraininess P graininess)
    {lam : ℝ → ℂ} (hlam : Measurable lam)
    (hvan : 0 < P {ω | (1 : ℂ) + (graininess ω 0 : ℂ) * lam (graininess ω 0) = 0})
    (α : ℝ) (_hα : 0 < α) :
    ∀ᵐ ω ∂P, ∀ i, ∃ K : ℝ, 1 ≤ K ∧
      ∀ k, i ≤ k → ∀ x : ℂ,
        ‖scalarTransition graininess lam ω i k x‖ ≤
          K * Real.exp (-α * (stochasticTime t₀ graininess ω k -
            stochasticTime t₀ graininess ω i)) * ‖x‖ := by
  let A : Set ℝ := {m : ℝ | (1 : ℂ) + (m : ℂ) * lam m = 0}
  let B : Set ℝ := Aᶜ
  have h1 : Measurable fun m : ℝ ↦ (1 : ℂ) + (m : ℂ) * lam m :=
    measurable_const.add (Complex.continuous_ofReal.measurable.mul hlam)
  have hA : MeasurableSet A := h1 (measurableSet_singleton 0)
  have hB : MeasurableSet B := hA.compl
  let p : ENNReal := P {ω | graininess ω 0 ∈ A}
  let q : ENNReal := P {ω | graininess ω 0 ∈ B}
  have hp_pos : 0 < p := hvan
  have hp_ne_top : p ≠ ⊤ := measure_ne_top P _
  have hq_ne_top : q ≠ ⊤ := measure_ne_top P _
  have hpq : p + q = 1 := by
    have hdisj : Disjoint {ω | graininess ω 0 ∈ A} {ω | graininess ω 0 ∈ B} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact h2 h1
    have hunion : {ω | graininess ω 0 ∈ A} ∪ {ω | graininess ω 0 ∈ B} = Set.univ := by
      ext ω
      simp [B, em]
    rw [← measure_union hdisj (hiid.1 0 hB), hunion, measure_univ]
  have hp_real_pos : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hp_ne_top
  have hsum_real : p.toReal + q.toReal = 1 := by
    rw [← ENNReal.toReal_add hp_ne_top hq_ne_top, hpq, ENNReal.toReal_one]
  have hq_real_lt_one : q.toReal < 1 := by linarith
  have hhit : ∀ᵐ ω ∂P, ∀ i, ∃ m, i ≤ m ∧ graininess ω m ∈ A := by
    rw [ae_all_iff]
    intro i
    let E : Set Ω := {ω | ∀ m, i ≤ m → graininess ω m ∈ B}
    have hE_le : ∀ N : ℕ, P E ≤ q ^ N := by
      intro N
      have hsub : E ⊆ {ω | ∀ m ∈ Finset.Ico i (i + N), graininess ω m ∈ B} :=
        fun ω hω m hm ↦ hω m (Finset.mem_Ico.mp hm).1
      calc
        P E ≤ P {ω | ∀ m ∈ Finset.Ico i (i + N), graininess ω m ∈ B} :=
          measure_mono hsub
        _ = ∏ m ∈ Finset.Ico i (i + N), P {ω | graininess ω m ∈ B} :=
          hiid.2.2 (Finset.Ico i (i + N)) (fun _ ↦ B) (fun _ _ ↦ hB)
        _ = ∏ _m ∈ Finset.Ico i (i + N), q :=
          Finset.prod_congr rfl fun m _ ↦ hiid.2.1 m 0 B hB
        _ = q ^ N := by simp
    have hE_ne_top : P E ≠ ⊤ := measure_ne_top P _
    have hE_real_le : ∀ N : ℕ, (P E).toReal ≤ q.toReal ^ N := fun N ↦ by
      have h := ENNReal.toReal_mono (ENNReal.pow_ne_top hq_ne_top) (hE_le N)
      simpa [ENNReal.toReal_pow] using h
    have hpow : Tendsto (fun N : ℕ ↦ q.toReal ^ N) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg hq_real_lt_one
    have hE_real_le0 : (P E).toReal ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hpow hE_real_le
    have hE_real_eq0 : (P E).toReal = 0 :=
      le_antisymm hE_real_le0 ENNReal.toReal_nonneg
    have hE_zero : P E = 0 :=
      ((ENNReal.toReal_eq_zero_iff (P E)).mp hE_real_eq0).resolve_right hE_ne_top
    rw [ae_iff]
    have hcompl : {ω | ¬ ∃ m, i ≤ m ∧ graininess ω m ∈ A} = E := by
      ext ω
      simp [E, B]
    rw [hcompl]
    exact hE_zero
  filter_upwards [hhit] with ω hω i
  obtain ⟨m, him, hmA⟩ := hω i
  let f : ℕ → ℂ := fun j ↦ (1 : ℂ) + (graininess ω j : ℂ) * lam (graininess ω j)
  let Δt : ℕ → ℝ := fun k ↦
    stochasticTime t₀ graininess ω k - stochasticTime t₀ graininess ω i
  let ratio : ℕ → ℝ := fun k ↦
    (∏ j ∈ Finset.Ico i k, ‖f j‖) * Real.exp (α * Δt k)
  let K : ℝ := 1 + ∑ k ∈ Finset.range (m + 1), ratio k
  have hratio_nonneg : ∀ k, 0 ≤ ratio k := fun k ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (Real.exp_pos _).le
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (m + 1), ratio k :=
    Finset.sum_nonneg fun k _ ↦ hratio_nonneg k
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  refine ⟨K, hK1, fun k hik x ↦ ?_⟩
  rw [norm_scalarTransition]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
  rcases lt_or_ge k (m + 1) with hk | hk
  · have hratio_le_sum : ratio k ≤ ∑ j ∈ Finset.range (m + 1), ratio j :=
      Finset.single_le_sum (fun j _ ↦ hratio_nonneg j) (Finset.mem_range.mpr hk)
    have hratio_le_K : ratio k ≤ K := by dsimp [K]; linarith
    have hexp_cancel : Real.exp (α * Δt k) * Real.exp (-α * Δt k) = 1 := by
      rw [← Real.exp_add]
      have hzero_arg : α * Δt k + -α * Δt k = 0 := by ring
      rw [hzero_arg, Real.exp_zero]
    calc
      ∏ j ∈ Finset.Ico i k, ‖f j‖
        = (∏ j ∈ Finset.Ico i k, ‖f j‖) *
            (Real.exp (α * Δt k) * Real.exp (-α * Δt k)) := by
            rw [hexp_cancel, mul_one]
      _ = ratio k * Real.exp (-α * Δt k) := by
            dsimp [ratio]
            ring
      _ ≤ K * Real.exp (-α * Δt k) :=
            mul_le_mul_of_nonneg_right hratio_le_K (Real.exp_pos _).le
  · have hm_mem : m ∈ Finset.Ico i k := Finset.mem_Ico.mpr ⟨him, hk⟩
    have hfm0 : ‖f m‖ = 0 := by
      have : f m = 0 := hmA
      simp [this]
    have hprod0 : ∏ j ∈ Finset.Ico i k, ‖f j‖ = 0 :=
      Finset.prod_eq_zero hm_mem hfm0
    rw [hprod0]
    exact mul_nonneg (by linarith) (Real.exp_pos _).le

/-- **Sharp deterministic-rate version of Theorem 3.1**: for *every*
deterministic decay rate `0 < α < -𝔼[ln |1 + μ₀ λ(μ₀)|] / 𝔼[μ₀]`, almost
every trajectory satisfies the exponential decay bound with rate `α`.
Moreover, pointwise positivity `∀ ω n, 0 < μ_n(ω)` is not required beyond
`HasTheorem31Integrability`. -/
theorem theorem_3_1_sharp
    (P : Measure Ω) [IsProbabilityMeasure P]
    (t₀ : ℝ) {graininess : Ω → ℕ → ℝ} (hiid : IsIIDGraininess P graininess)
    {lam : ℝ → ℂ} (hlam : Measurable lam)
    (hint : HasTheorem31Integrability P (fun ω ↦ graininess ω 0) lam)
    (_hmean : scalarLogGrowth P (fun ω ↦ graininess ω 0) lam < 0)
    (α : ℝ) (hα_pos : 0 < α)
    (hα_lt : α < -(scalarLogGrowth P (fun ω ↦ graininess ω 0) lam) /
      (∫ ω', graininess ω' 0 ∂P)) :
    ∀ᵐ ω ∂P, ∀ i, ∃ K : ℝ, 1 ≤ K ∧
      ∀ k, i ≤ k → ∀ x : ℂ,
        ‖scalarTransition graininess lam ω i k x‖ ≤
          K * Real.exp (-α * (stochasticTime t₀ graininess ω k -
            stochasticTime t₀ graininess ω i)) * ‖x‖ := by
  let μ₀ : ℝ := ∫ ω', graininess ω' 0 ∂P
  let L₀ : ℝ := scalarLogGrowth P (fun ω' ↦ graininess ω' 0) lam
  have hμ₀ : 0 < μ₀ := hint.2.1
  have hcomb_neg : L₀ + α * μ₀ < 0 := by
    have h := (lt_div_iff₀ hμ₀).mp hα_lt
    dsimp [μ₀, L₀] at h ⊢
    linarith
  filter_upwards [graininess_slln P hiid hint.1,
    scalarLogGrowth_slln P hiid hlam hint.2.2.1,
    ae_forall_pos_of_isIIDGraininess P hiid hint.2.2.2] with ω hμ_lim hlog_lim hpos_ω
  intro i
  have hcomb_lim :
      Tendsto
        (fun n ↦ scalarLogGrowthAverage graininess lam ω n +
          α * ((∑ m ∈ Finset.range n, graininess ω m) / n))
        atTop (nhds (L₀ + α * μ₀)) :=
    hlog_lim.add (hμ_lim.const_mul α)
  have hcomb_ev : ∀ᶠ n in atTop,
      scalarLogGrowthAverage graininess lam ω n +
        α * ((∑ m ∈ Finset.range n, graininess ω m) / n) < 0 :=
    hcomb_lim.eventually (Iio_mem_nhds hcomb_neg)
  rw [Filter.eventually_atTop] at hcomb_ev
  obtain ⟨N₀, hN₀⟩ := hcomb_ev
  let N : ℕ := max N₀ (i + 1)
  let f : ℕ → ℂ := fun m ↦ (1 : ℂ) + (graininess ω m : ℂ) * lam (graininess ω m)
  let g : ℕ → ℝ := fun m ↦ Real.log ‖f m‖
  let Δt : ℕ → ℝ := fun k ↦
    stochasticTime t₀ graininess ω k - stochasticTime t₀ graininess ω i
  let C_i : ℝ := -(∑ m ∈ Finset.range i, g m)
  let ratio : ℕ → ℝ := fun k ↦
    (∏ m ∈ Finset.Ico i k, ‖f m‖) * Real.exp (α * Δt k)
  let K : ℝ := max (Real.exp C_i) (1 + ∑ k ∈ Finset.range N, ratio k)
  have hratio_nonneg : ∀ k, 0 ≤ ratio k := fun k ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (Real.exp_pos _).le
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, ratio k :=
    Finset.sum_nonneg fun k _ ↦ hratio_nonneg k
  have hK1 : 1 ≤ K := le_trans (by linarith) (le_max_right _ _)
  refine ⟨K, hK1, fun k hik x ↦ ?_⟩
  rw [norm_scalarTransition]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
  rcases lt_or_ge k N with hkN | hNk
  · have hratio_le_sum : ratio k ≤ ∑ m ∈ Finset.range N, ratio m :=
      Finset.single_le_sum (fun m _ ↦ hratio_nonneg m) (Finset.mem_range.mpr hkN)
    have hratio_le_K : ratio k ≤ K :=
      le_trans (by linarith) (le_max_right _ _)
    have hexp_cancel : Real.exp (α * Δt k) * Real.exp (-α * Δt k) = 1 := by
      rw [← Real.exp_add]
      have hzero_arg : α * Δt k + -α * Δt k = 0 := by ring
      rw [hzero_arg, Real.exp_zero]
    calc
      ∏ m ∈ Finset.Ico i k, ‖f m‖
        = (∏ m ∈ Finset.Ico i k, ‖f m‖) *
            (Real.exp (α * Δt k) * Real.exp (-α * Δt k)) := by
            rw [hexp_cancel, mul_one]
      _ = ratio k * Real.exp (-α * Δt k) := by
            dsimp [ratio]
            ring
      _ ≤ K * Real.exp (-α * Δt k) :=
            mul_le_mul_of_nonneg_right hratio_le_K (Real.exp_pos _).le
  · by_cases hzero : ∃ m ∈ Finset.Ico i k, ‖f m‖ = 0
    · obtain ⟨m, hm, hfm⟩ := hzero
      have hprod0 : ∏ m ∈ Finset.Ico i k, ‖f m‖ = 0 :=
        Finset.prod_eq_zero hm hfm
      rw [hprod0]
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
    · push Not at hzero
      have hprod_exp : ∏ m ∈ Finset.Ico i k, ‖f m‖ =
          Real.exp (∑ m ∈ Finset.Ico i k, g m) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun m hm ↦ ?_
        have hpos_m : 0 < ‖f m‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hzero m hm))
        exact (Real.exp_log hpos_m).symm
      have hk1 : 1 ≤ k :=
        le_trans (Nat.succ_le_succ (Nat.zero_le i)) (le_trans (le_max_right _ _) hNk)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hcomb_k := hN₀ k (le_trans (le_max_left _ _) hNk)
      have hcomb_sum :
          (∑ m ∈ Finset.range k, g m) +
            α * (∑ m ∈ Finset.range k, graininess ω m) < 0 := by
        have hmul :
            (scalarLogGrowthAverage graininess lam ω k +
              α * ((∑ m ∈ Finset.range k, graininess ω m) / k)) * k < 0 :=
          mul_neg_of_neg_of_pos hcomb_k hk_pos
        have heq :
            (scalarLogGrowthAverage graininess lam ω k +
              α * ((∑ m ∈ Finset.range k, graininess ω m) / k)) * k =
            (∑ m ∈ Finset.range k, g m) +
              α * (∑ m ∈ Finset.range k, graininess ω m) := by
          dsimp [scalarLogGrowthAverage, g, f]
          field_simp [hk_pos.ne']
        linarith
      have hΔt_le : Δt k ≤ ∑ m ∈ Finset.range k, graininess ω m := by
        dsimp [Δt]
        rw [stochasticTime_sub t₀ graininess ω hik,
          sum_Ico_eq_sub_range_ref (fun m ↦ graininess ω m) hik]
        have hprefix_nonneg : 0 ≤ ∑ m ∈ Finset.range i, graininess ω m :=
          Finset.sum_nonneg fun m _ ↦ (hpos_ω m).le
        linarith
      have hαΔt_le : α * Δt k ≤ α * (∑ m ∈ Finset.range k, graininess ω m) :=
        mul_le_mul_of_nonneg_left hΔt_le hα_pos.le
      have hexp_arg : ∑ m ∈ Finset.Ico i k, g m ≤ C_i + (-α * Δt k) := by
        rw [sum_Ico_eq_sub_range_ref g hik]
        dsimp [C_i]
        linarith
      calc
        ∏ m ∈ Finset.Ico i k, ‖f m‖
          = Real.exp (∑ m ∈ Finset.Ico i k, g m) := hprod_exp
        _ ≤ Real.exp (C_i + (-α * Δt k)) := Real.exp_le_exp.mpr hexp_arg
        _ = Real.exp C_i * Real.exp (-α * Δt k) := Real.exp_add _ _
        _ ≤ K * Real.exp (-α * Δt k) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- **Theorem 3.1 without redundant pointwise positivity**: `HasTheorem31Integrability`
already carries almost-sure positivity at step `0`, which suffices under
`IsIIDGraininess`. -/
theorem theorem_3_1_ae
    (P : Measure Ω) [IsProbabilityMeasure P]
    (t₀ : ℝ) {graininess : Ω → ℕ → ℝ} (hiid : IsIIDGraininess P graininess)
    {lam : ℝ → ℂ} (hlam : Measurable lam)
    (hint : HasTheorem31Integrability P (fun ω ↦ graininess ω 0) lam)
    (hmean : scalarLogGrowth P (fun ω ↦ graininess ω 0) lam < 0) :
    IsAlmostSurelyExponentiallyStable P
      (stochasticTime t₀ graininess) (scalarTransition graininess lam) := by
  let μ₀ : ℝ := ∫ ω', graininess ω' 0 ∂P
  let L₀ : ℝ := scalarLogGrowth P (fun ω' ↦ graininess ω' 0) lam
  have hμ₀ : 0 < μ₀ := hint.2.1
  let α : ℝ := (-L₀ / μ₀) / 2
  have hα_pos : 0 < α := by
    have hq : 0 < -L₀ / μ₀ := div_pos (by linarith) hμ₀
    dsimp [α]
    linarith
  have hα_lt : α < -L₀ / μ₀ := by
    have hq : 0 < -L₀ / μ₀ := div_pos (by linarith) hμ₀
    dsimp [α]
    linarith
  filter_upwards [theorem_3_1_sharp P t₀ hiid hlam hint hmean α hα_pos hα_lt] with ω hω
  exact ⟨α, hα_pos, hω⟩

/-- **Instability divergence under positive expected logarithmic growth**:
when `𝔼[ln |1 + μ₀ λ(μ₀)|] > 0` and `1 + μ₀ λ(μ₀) ≠ 0` almost surely,
solutions starting at `x = 1` diverge to `∞` almost surely. -/
theorem tendsto_norm_scalarTransition_atTop_of_pos_logGrowth
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (hiid : IsIIDGraininess P graininess)
    {lam : ℝ → ℂ} (hlam : Measurable lam)
    (hint : HasTheorem31Integrability P (fun ω ↦ graininess ω 0) lam)
    (hne0 : ∀ᵐ ω ∂P, (1 : ℂ) + (graininess ω 0 : ℂ) * lam (graininess ω 0) ≠ 0)
    (hmean_pos : 0 < scalarLogGrowth P (fun ω ↦ graininess ω 0) lam) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖scalarTransition graininess lam ω 0 k 1‖) atTop atTop := by
  let L₀ : ℝ := scalarLogGrowth P (fun ω' ↦ graininess ω' 0) lam
  filter_upwards [scalarLogGrowth_slln P hiid hlam hint.2.2.1,
    ae_forall_one_add_ne_zero_of_isIIDGraininess P hiid hlam hne0] with ω hlog_lim hne_ω
  have hev : ∀ᶠ k : ℕ in atTop, L₀ / 2 < scalarLogGrowthAverage graininess lam ω k :=
    hlog_lim.eventually (Ioi_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  rw [Filter.tendsto_atTop]
  intro B
  rw [Filter.eventually_atTop]
  obtain ⟨K, hK⟩ := exists_nat_gt (B / (L₀ / 2))
  refine ⟨max N (max K 1), fun k hk ↦ ?_⟩
  have hkN : N ≤ k := le_trans (le_max_left _ _) hk
  have hkK : K ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk1 : 1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have havg := hN k hkN
  have hsum_gt : (L₀ / 2) * k <
      ∑ m ∈ Finset.range k,
        Real.log ‖(1 : ℂ) + (graininess ω m : ℂ) * lam (graininess ω m)‖ :=
    (lt_div_iff₀ hk_pos).mp havg
  have hIco : Finset.Ico 0 k = Finset.range k := by
    ext m
    simp
  have hprod_eq : ‖scalarTransition graininess lam ω 0 k 1‖ =
      Real.exp (∑ m ∈ Finset.range k,
        Real.log ‖(1 : ℂ) + (graininess ω m : ℂ) * lam (graininess ω m)‖) := by
    rw [norm_scalarTransition, norm_one, mul_one, hIco, Real.exp_sum]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    exact (Real.exp_log (norm_pos_iff.mpr (hne_ω m))).symm
  have hB_lt : B < (L₀ / 2) * k := by
    have hKk : B / (L₀ / 2) < (k : ℝ) := lt_of_lt_of_le hK (Nat.cast_le.mpr hkK)
    have h := (div_lt_iff₀ (by linarith : (0 : ℝ) < L₀ / 2)).mp hKk
    linarith
  have hexp_ge := Real.add_one_le_exp
    (∑ m ∈ Finset.range k,
      Real.log ‖(1 : ℂ) + (graininess ω m : ℂ) * lam (graininess ω m)‖)
  rw [hprod_eq]
  linarith

/-- **Instability converse to Theorem 3.1**: if `𝔼[ln |1 + μ₀ λ(μ₀)|] > 0` and
`1 + μ₀ λ(μ₀) ≠ 0` almost surely (with finite positive mean graininess), then
the scalar stochastic dynamic equation is *not* almost surely exponentially
stable. -/
theorem theorem_3_1_not_stable
    (P : Measure Ω) [IsProbabilityMeasure P]
    (t₀ : ℝ) {graininess : Ω → ℕ → ℝ} (hiid : IsIIDGraininess P graininess)
    {lam : ℝ → ℂ} (hlam : Measurable lam)
    (hint : HasTheorem31Integrability P (fun ω ↦ graininess ω 0) lam)
    (hne0 : ∀ᵐ ω ∂P, (1 : ℂ) + (graininess ω 0 : ℂ) * lam (graininess ω 0) ≠ 0)
    (hmean_pos : 0 < scalarLogGrowth P (fun ω ↦ graininess ω 0) lam) :
    ¬ IsAlmostSurelyExponentiallyStable P
        (stochasticTime t₀ graininess) (scalarTransition graininess lam) := by
  intro hstab
  have hpos_ae := ae_forall_pos_of_isIIDGraininess P hiid hint.2.2.2
  have htop_ae :=
    tendsto_norm_scalarTransition_atTop_of_pos_logGrowth P hiid hlam hint hne0 hmean_pos
  have hall : ∀ᵐ ω ∂P,
      (∃ α : ℝ, 0 < α ∧
        ∀ i, ∃ K : ℝ, 1 ≤ K ∧
          ∀ k, i ≤ k → ∀ x : ℂ,
            ‖scalarTransition graininess lam ω i k x‖ ≤
              K * Real.exp (-α * (stochasticTime t₀ graininess ω k -
                stochasticTime t₀ graininess ω i)) * ‖x‖) ∧
      (∀ n, 0 < graininess ω n) ∧
      Tendsto (fun k ↦ ‖scalarTransition graininess lam ω 0 k 1‖) atTop atTop := by
    filter_upwards [hstab, hpos_ae, htop_ae] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hex : ∃ ω,
      (∃ α : ℝ, 0 < α ∧
        ∀ i, ∃ K : ℝ, 1 ≤ K ∧
          ∀ k, i ≤ k → ∀ x : ℂ,
            ‖scalarTransition graininess lam ω i k x‖ ≤
              K * Real.exp (-α * (stochasticTime t₀ graininess ω k -
                stochasticTime t₀ graininess ω i)) * ‖x‖) ∧
      (∀ n, 0 < graininess ω n) ∧
      Tendsto (fun k ↦ ‖scalarTransition graininess lam ω 0 k 1‖) atTop atTop := by
    by_contra hnone
    push Not at hnone
    have huniv : {ω | ¬ ((∃ α : ℝ, 0 < α ∧
        ∀ i, ∃ K : ℝ, 1 ≤ K ∧
          ∀ k, i ≤ k → ∀ x : ℂ,
            ‖scalarTransition graininess lam ω i k x‖ ≤
              K * Real.exp (-α * (stochasticTime t₀ graininess ω k -
                stochasticTime t₀ graininess ω i)) * ‖x‖) ∧
      (∀ n, 0 < graininess ω n) ∧
      Tendsto (fun k ↦ ‖scalarTransition graininess lam ω 0 k 1‖) atTop atTop)} =
        Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ by
        rintro ⟨h1, h2, h3⟩
        exact hnone ω h1 h2 h3
    rw [ae_iff, huniv, measure_univ] at hall
    exact one_ne_zero hall
  obtain ⟨ω, ⟨α, hα, hbound⟩, hpos_ω, htop⟩ := hex
  obtain ⟨K, hK1, hK⟩ := hbound 0
  rw [Filter.tendsto_atTop] at htop
  have htop' := htop (K + 1)
  rw [Filter.eventually_atTop] at htop'
  obtain ⟨k, hk⟩ := htop'
  have hbig : K + 1 ≤ ‖scalarTransition graininess lam ω 0 k 1‖ := hk k le_rfl
  have hsmall := hK k (Nat.zero_le k) 1
  have hΔt_nonneg : 0 ≤ stochasticTime t₀ graininess ω k -
      stochasticTime t₀ graininess ω 0 := by
    rw [stochasticTime_sub t₀ graininess ω (Nat.zero_le k)]
    exact Finset.sum_nonneg fun m _ ↦ (hpos_ω m).le
  have hexp_le : Real.exp (-α * (stochasticTime t₀ graininess ω k -
      stochasticTime t₀ graininess ω 0)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hleK : ‖scalarTransition graininess lam ω 0 k 1‖ ≤ K := by
    rw [norm_one, mul_one] at hsmall
    calc
      ‖scalarTransition graininess lam ω 0 k 1‖
        ≤ K * Real.exp (-α * (stochasticTime t₀ graininess ω k -
            stochasticTime t₀ graininess ω 0)) := hsmall
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left hexp_le (by linarith)
      _ = K := mul_one K
  linarith

end ProbabilisticRefinements

end StochTimeScale
