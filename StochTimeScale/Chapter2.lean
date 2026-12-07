import TimeScales
import Mathlib.Data.Matrix.Basic

namespace StochTimeScale

open Filter MeasureTheory Topology

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]

/-- The squared `L²` size used in Definition 2.15. -/
noncomputable def meanSquareSize (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω → X) : ℝ :=
  ∫ ω, ‖x ω‖ ^ 2 ∂P

/-- Stability at the origin for a nonnegative size assigned to each state and step. -/
def stableAtZero (size : ℕ → X → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, ‖x‖ < δ → ∀ n, size n x < ε

/-- Mean-square stability, in terms of the expectation of the squared state norm
as in Definition 2.15. -/
def IsMeanSquareStable (P : Measure Ω) [IsProbabilityMeasure P]
    (evolution : ℕ → X → Ω → X) : Prop :=
  stableAtZero (fun n x ↦ meanSquareSize P (evolution n x))

/-- Mean-square asymptotic stability for a discrete sequence of transition maps. -/
def IsMeanSquareAsymptoticallyStable
    (P : Measure Ω) [IsProbabilityMeasure P]
    (evolution : ℕ → X → Ω → X) : Prop :=
  IsMeanSquareStable P evolution ∧
    ∃ δ > 0, ∀ x, ‖x‖ < δ →
      Tendsto (fun n ↦ meanSquareSize P (evolution n x)) atTop (nhds 0)

/-- Mean-square exponential stability with a geometric decay bound. -/
def IsMeanSquareExponentiallyStable
    (P : Measure Ω) [IsProbabilityMeasure P]
    (evolution : ℕ → X → Ω → X) : Prop :=
  ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ x n, meanSquareSize P (evolution n x) ≤ C * ρ ^ n * ‖x‖ ^ 2

/-- Almost-sure exponential stability of a transition family, corresponding to
Definition 2.14. -/
def IsAlmostSurelyExponentiallyStable
    (P : Measure Ω) [IsProbabilityMeasure P] (time : Ω → ℕ → ℝ)
    (transition : Ω → ℕ → ℕ → X → X) : Prop :=
  ∀ᵐ ω ∂P, ∃ α : ℝ, 0 < α ∧
    ∀ i, ∃ K : ℝ, 1 ≤ K ∧
      ∀ k, i ≤ k → ∀ x,
        ‖transition ω i k x‖ ≤
          K * Real.exp (-α * (time ω k - time ω i)) * ‖x‖

/-- Stability measured by a supplied second-moment norm, as in Definition 2.16. -/
def IsSecondMomentStable (secondMomentSize : ℕ → X → ℝ) : Prop :=
  stableAtZero secondMomentSize

/-- The strict sublevel set used in Kushner's Lyapunov theorem. -/
def kushnerSublevelSet (V : X → ℝ) (level : ℝ) : Set X :=
  {x | V x < level}

/-- The one-step drift hypothesis in Theorem 2.8, restricted to the specified
sublevel set. -/
def kushnerNonincreaseCondition (P : Measure Ω) [IsProbabilityMeasure P] (V : X → ℝ)
    (next : X → Ω → X) (k : X → ℝ) (level : ℝ) : Prop :=
  ∀ x ∈ kushnerSublevelSet V level,
    Integrable (fun ω ↦ V (next x ω)) P ∧
      (∫ ω, V (next x ω) ∂P - V x = -k x ∧ 0 ≤ k x)

/-- The one-step contraction hypothesis in Theorem 2.9. -/
def kushnerExponentialDriftCondition
    (P : Measure Ω) [IsProbabilityMeasure P] (V : X → ℝ)
    (next : X → Ω → X) (α : ℝ) : Prop :=
  0 < α ∧ α < 1 ∧
    ∀ x, Integrable (fun ω ↦ V (next x ω)) P ∧
      ∫ ω, V (next x ω) ∂P - V x ≤ -α * V x

/-- The geometric estimate in Theorem 2.9 for a sequence satisfying its
one-step contraction inequality. -/
theorem kushner_geometric_bound {u : ℕ → ℝ} {α : ℝ}
    (hα1 : α < 1) (hu : ∀ n, u (n + 1) ≤ (1 - α) * u n) :
    ∀ n, u n ≤ (1 - α) ^ n * u 0 := by
  have hρ : 0 ≤ 1 - α := by linarith
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      calc
        u (n + 1) ≤ (1 - α) * u n := hu n
        _ ≤ (1 - α) * ((1 - α) ^ n * u 0) :=
          mul_le_mul_of_nonneg_left ih hρ
        _ = (1 - α) ^ (n + 1) * u 0 := by rw [pow_succ]; ring

/-- The expectation of the squared norm is nonnegative. -/
theorem meanSquareSize_nonneg (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω → X) :
    0 ≤ meanSquareSize P x := by
  apply integral_nonneg_of_ae
  exact Filter.Eventually.of_forall fun ω ↦ sq_nonneg ‖x ω‖

/-- Mean-square exponential stability implies the ε-δ stability condition
from Definition 2.15. -/
theorem meanSquareExponentiallyStable_implies_stable
    (P : Measure Ω) [IsProbabilityMeasure P] (evolution : ℕ → X → Ω → X)
    (h : IsMeanSquareExponentiallyStable P evolution) :
    IsMeanSquareStable P evolution := by
  obtain ⟨C, ρ, hC, hρ, hρ1, hbound⟩ := h
  intro ε hε
  let δ := min 1 (ε / (C + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  refine ⟨δ, hδ, ?_⟩
  intro x hx n
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hx1 : ‖x‖ ≤ 1 := hx.le.trans (min_le_left _ _)
  have hxSq : ‖x‖ ^ 2 ≤ ‖x‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hx1 hx0]
  have hρn : ρ ^ n ≤ 1 := pow_le_one₀ hρ.le hρ1.le
  have hCδ : C * δ < ε := by
    have hden : 0 < C + 1 := by linarith
    calc
      C * δ ≤ C * (ε / (C + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hC
      _ < ε := by
        rw [← mul_div_assoc]
        exact (div_lt_iff₀ hden).2 (by nlinarith)
  calc
    meanSquareSize P (evolution n x) ≤ C * ρ ^ n * ‖x‖ ^ 2 := hbound x n
    _ ≤ C * 1 * ‖x‖ ^ 2 := by gcongr
    _ = C * ‖x‖ ^ 2 := by ring
    _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_left hxSq hC
    _ ≤ C * δ := mul_le_mul_of_nonneg_left hx.le hC
    _ < ε := hCδ

/-- Mean-square exponential stability implies mean-square asymptotic stability.
-/
theorem meanSquareExponentiallyStable_implies_asymptotically_stable
    (P : Measure Ω) [IsProbabilityMeasure P] (evolution : ℕ → X → Ω → X)
    (h : IsMeanSquareExponentiallyStable P evolution) :
    IsMeanSquareAsymptoticallyStable P evolution := by
  have hstab := meanSquareExponentiallyStable_implies_stable P evolution h
  obtain ⟨C, ρ, _hC, hρ, hρ1, hbound⟩ := h
  refine ⟨hstab, 1, by norm_num, ?_⟩
  intro x _
  have hpow : Tendsto (fun n : ℕ ↦ ρ ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1
  have hupper : Tendsto
      (fun n ↦ C * ρ ^ n * ‖x‖ ^ 2) atTop (nhds 0) := by
    have h0 :
        Tendsto (fun n : ℕ ↦ ρ ^ n * (C * ‖x‖ ^ 2)) atTop (nhds (0 * (C * ‖x‖ ^ 2))) :=
      hpow.mul_const (C * ‖x‖ ^ 2)
    rw [zero_mul] at h0
    exact h0.congr fun n ↦ by ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper
  · exact Filter.Eventually.of_forall fun n ↦ meanSquareSize_nonneg P (evolution n x)
  · exact Filter.Eventually.of_forall fun n ↦ hbound x n

/-- Mean-square and second-moment stability agree whenever their size functions
agree. This separates the analytic moment identity in Lemma 2.2 from its
elementary stability consequence. -/
theorem stableAtZero_iff_of_size_eq {f g : ℕ → X → ℝ}
    (hfg : ∀ n x, f n x = g n x) :
    stableAtZero f ↔ stableAtZero g := by
  constructor
  · intro hf ε hε
    obtain ⟨δ, hδ, hbound⟩ := hf ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx n
    rw [← hfg n x]
    exact hbound x hx n
  · intro hg ε hε
    obtain ⟨δ, hδ, hbound⟩ := hg ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx n
    rw [hfg n x]
    exact hbound x hx n

/-- The matrix of entrywise second moments of a random finite-dimensional
vector. -/
noncomputable def secondMomentMatrix (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type*}
    [Fintype ι] (x : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ ω, x ω i * x ω j ∂P

/-- The sum of the coordinate second moments. -/
noncomputable def secondMomentTrace (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type*}
    [Fintype ι] (x : Ω → ι → ℝ) : ℝ :=
  ∑ i, ∫ ω, x ω i * x ω i ∂P

/-- The trace of the second-moment matrix is the sum of its diagonal
second moments, the trace identity used in Lemma 2.2. -/
theorem trace_secondMomentMatrix_eq_secondMomentTrace
    (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] (x : Ω → ι → ℝ) :
    Matrix.trace (secondMomentMatrix P x) = secondMomentTrace P x := by
  simp [secondMomentMatrix, secondMomentTrace, Matrix.trace]

/-- Pointwise, the trace of the outer product is the squared Euclidean norm. -/
theorem trace_outerProduct_eq_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    Matrix.trace (fun i j : ι ↦ x i * x j) = ∑ i, x i ^ 2 := by
  simp [Matrix.trace, Matrix.diag, pow_two]

/-- The conditional-probability characterization of a Markov chain from
Definition 2.17, expressed using a transition kernel. -/
def IsMarkovChain {S : Type*}
    (conditionalProbability : ℕ → (ℕ → S) → Set S → ℝ)
    (transitionProbability : ℕ → S → Set S → ℝ) : Prop :=
  ∀ n history event,
    conditionalProbability n history event =
      transitionProbability n (history n) event

end StochTimeScale
