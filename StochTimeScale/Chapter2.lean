import StochTimeScale.Chapter5

namespace StochTimeScale

open Filter MeasureTheory Topology

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]

/-- The squared `L²` size used in Definition 2.15. -/
noncomputable def meanSquareSize (P : Measure Ω) (x : Ω → X) : ℝ :=
  ∫ ω, ‖x ω‖ ^ 2 ∂P

/-- Stability at the origin for a nonnegative size assigned to each state and step. -/
def stableAtZero (size : ℕ → X → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, ‖x‖ < δ → ∀ n, size n x < ε

/-- Mean-square stability, in terms of the expectation of the squared state norm
as in Definition 2.15. -/
def IsMeanSquareStable (P : Measure Ω) (evolution : ℕ → X → Ω → X) : Prop :=
  stableAtZero (fun n x ↦ meanSquareSize P (evolution n x))

/-- Mean-square asymptotic stability for a discrete sequence of transition maps. -/
def IsMeanSquareAsymptoticallyStable
    (P : Measure Ω) (evolution : ℕ → X → Ω → X) : Prop :=
  IsMeanSquareStable P evolution ∧
    ∃ δ > 0, ∀ x, ‖x‖ < δ →
      Tendsto (fun n ↦ meanSquareSize P (evolution n x)) atTop (nhds 0)

/-- Mean-square exponential stability with a geometric decay bound. -/
def IsMeanSquareExponentiallyStable
    (P : Measure Ω) (evolution : ℕ → X → Ω → X) : Prop :=
  ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ x n, meanSquareSize P (evolution n x) ≤ C * ρ ^ n * ‖x‖ ^ 2

/-- Almost-sure exponential stability of a transition family, corresponding to
Definition 2.14. -/
def IsAlmostSurelyExponentiallyStable
    (P : Measure Ω) (time : Ω → ℕ → ℝ)
    (transition : Ω → ℕ → ℕ → X → X) : Prop :=
  ∀ᵐ ω ∂P, ∃ α : ℝ, 0 < α ∧
    ∀ i, ∃ K : ℝ, 1 ≤ K ∧
      ∀ k, i ≤ k → ∀ x,
        ‖transition ω i k x‖ ≤
          K * Real.exp (-α * (time ω k - time ω i)) * ‖x‖

/-- Stability measured by a supplied second-moment norm, as in Definition 2.16. -/
def IsSecondMomentStable (secondMomentSize : ℕ → X → ℝ) : Prop :=
  stableAtZero secondMomentSize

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

/-- The conditional-probability characterization of a Markov chain from
Definition 2.17, expressed using a transition kernel. -/
def IsMarkovChain {S : Type*}
    (conditionalProbability : ℕ → (ℕ → S) → Set S → ℝ)
    (transitionProbability : ℕ → S → Set S → ℝ) : Prop :=
  ∀ n history event,
    conditionalProbability n history event =
      transitionProbability n (history n) event

end StochTimeScale
