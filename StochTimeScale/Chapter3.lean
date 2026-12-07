import StochTimeScale.Chapter2
import StochTimeScale.Chapter5
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NoncommRing

namespace StochTimeScale

open Filter MeasureTheory Set Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An i.i.d. graininess sequence on a probability space, stated through
measurability, equality of one-dimensional distributions, and finite-event
independence. -/
def IsIIDGraininess (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℕ → ℝ) : Prop :=
  (∀ n, Measurable fun ω ↦ graininess ω n) ∧
    (∀ i j s, MeasurableSet s →
      P {ω | graininess ω i ∈ s} = P {ω | graininess ω j ∈ s}) ∧
    (∀ (I : Finset ℕ) (events : ℕ → Set ℝ),
      (∀ i ∈ I, MeasurableSet (events i)) →
        P {ω | ∀ i ∈ I, graininess ω i ∈ events i} =
          ∏ i ∈ I, P {ω | graininess ω i ∈ events i})

/-- A probability space with an i.i.d. positive graininess process, the
stochastic time-scale setup used in Chapter 3. -/
structure StochasticTimeScale (P : Measure Ω) [IsProbabilityMeasure P] where
  graininess : Ω → ℕ → ℝ
  positive : ∀ ω n, 0 < graininess ω n
  iid : IsIIDGraininess P graininess

/-- The expected logarithmic one-step growth in Theorem 3.1. -/
noncomputable def scalarLogGrowth
    (P : Measure Ω) (graininess : Ω → ℝ) (lam : ℝ → ℂ) : ℝ :=
  ∫ ω, Real.log ‖(1 : ℂ) + (graininess ω : ℂ) * lam (graininess ω)‖ ∂P

/-- The set of constant scalar coefficients satisfying the logarithmic
criterion in Definition 3.1. -/
noncomputable def stochasticStabilityRegion
    (P : Measure Ω) (graininess : Ω → ℝ) : Set ℂ :=
  {z | ∫ ω, Real.log ‖(1 : ℂ) + z * (graininess ω : ℂ)‖ ∂P < 0}

/-- Integrability hypotheses needed for the continuous-time rate in
Theorem 3.1: finite, strictly positive mean graininess and integrable
logarithmic growth. -/
def HasTheorem31Integrability (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℝ) (lam : ℝ → ℂ) : Prop :=
  Integrable graininess P ∧
    0 < ∫ ω, graininess ω ∂P ∧
    Integrable
      (fun ω ↦ Real.log
        ‖(1 : ℂ) + (graininess ω : ℂ) * lam (graininess ω)‖) P ∧
    ∀ᵐ ω ∂P, 0 < graininess ω

/-- The sample average of scalar logarithmic one-step growth through step `n`.
-/
noncomputable def scalarLogGrowthAverage
    (graininess : Ω → ℕ → ℝ) (lam : ℝ → ℂ) (ω : Ω) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n,
    Real.log ‖(1 : ℂ) + (graininess ω k : ℂ) * lam (graininess ω k)‖) / n

/-- An almost-sure upper bound on elapsed time per step. This hypothesis is
needed to turn a negative step-index growth rate into decay in elapsed time,
as required by the continuous-time conclusions in Corollaries 3.2 and 3.3. -/
def HasBoundedAsymptoticTimeGrowth (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℕ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∃ M : ℝ, 0 < M ∧
    ∀ᶠ n in atTop,
      (∑ k ∈ Finset.range n, graininess ω k) / n ≤ M

/-- The strong-law hypothesis for the logarithmic increments in Theorem 3.1.
This isolates the analytic probability step from the subsequent stability
argument. -/
def HasScalarLogStrongLaw (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℕ → ℝ) (lam : ℝ → ℂ) : Prop :=
  IsIIDGraininess P graininess ∧
    HasTheorem31Integrability P (fun ω ↦ graininess ω 0) lam ∧
    ∀ᵐ ω ∂P,
    Tendsto (fun n ↦ scalarLogGrowthAverage graininess lam ω n) atTop
      (nhds (scalarLogGrowth P (fun ω ↦ graininess ω 0) lam))

/-- The negative expected logarithmic growth in Theorem 3.1, together with the
strong-law hypothesis, gives an almost-sure strictly negative sample growth
rate eventually. -/
theorem theorem_3_1_slln_decay_rate
    (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℕ → ℝ) (lam : ℝ → ℂ)
    (hmean : scalarLogGrowth P (fun ω ↦ graininess ω 0) lam < 0)
    (hslln : HasScalarLogStrongLaw P graininess lam) :
    ∀ᵐ ω ∂P, ∃ α : ℝ, 0 < α ∧
      ∀ᶠ n in atTop,
        scalarLogGrowthAverage graininess lam ω n < -α := by
  filter_upwards [hslln.2.2] with ω hω
  refine ⟨-(scalarLogGrowth P (fun ω ↦ graininess ω 0) lam) / 2, by linarith, ?_⟩
  have hthreshold :
      scalarLogGrowth P (fun ω ↦ graininess ω 0) lam <
        scalarLogGrowth P (fun ω ↦ graininess ω 0) lam / 2 := by
    linarith
  have hevent := hω.eventually (Iio_mem_nhds hthreshold)
  simpa [neg_div, neg_neg] using hevent

/-- The deterministic one-step stability region for constant graininess. -/
def deterministicOneStepRegion (γ : ℝ) : Set ℂ :=
  {z | ‖(1 : ℂ) + (γ : ℂ) * z‖ < 1}

/-- For positive constant graininess, the deterministic one-step contraction
region is the Hilger disc. -/
theorem deterministicOneStepRegion_eq_hilgerDisc {γ : ℝ} (hγ : 0 < γ) :
    deterministicOneStepRegion γ = hilgerDisc γ := by
  ext z
  have hnorm :
      ‖(1 : ℂ) + (γ : ℂ) * z‖ ^ 2 =
        1 + 2 * z.re * γ + ‖z‖ ^ 2 * γ ^ 2 := by
    simpa [quadratic_eq, quadratic, mul_comm, mul_left_comm, mul_assoc] using
      quadratic_eq z γ
  have hfactor :
      1 + 2 * z.re * γ + ‖z‖ ^ 2 * γ ^ 2 =
        1 + γ * (2 * z.re + ‖z‖ ^ 2 * γ) := by ring
  constructor
  · intro hz
    have hz' : ‖(1 : ℂ) + (γ : ℂ) * z‖ < 1 := hz
    have hsquare : ‖(1 : ℂ) + (γ : ℂ) * z‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg ((1 : ℂ) + (γ : ℂ) * z)]
    rw [hnorm, hfactor] at hsquare
    have hnegative : γ * (2 * z.re + ‖z‖ ^ 2 * γ) < 0 := by linarith
    have hneg : 2 * z.re + ‖z‖ ^ 2 * γ < 0 := by
      by_contra h
      exact not_le_of_gt hnegative (mul_nonneg hγ.le (not_lt.mp h))
    exact (mem_hilgerDisc_iff hγ z).2 hneg
  · intro hz
    have hnegative := (mem_hilgerDisc_iff hγ z).1 hz
    have hsquare : ‖(1 : ℂ) + (γ : ℂ) * z‖ ^ 2 < 1 := by
      rw [hnorm, hfactor]
      have hprod :
          γ * (2 * z.re + ‖z‖ ^ 2 * γ) < 0 :=
        mul_neg_of_pos_of_neg hγ hnegative
      linarith
    change ‖(1 : ℂ) + (γ : ℂ) * z‖ < 1
    nlinarith [norm_nonneg ((1 : ℂ) + (γ : ℂ) * z)]

section Lyapunov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every entry of the graininess-scaled random coefficient has a finite
second moment, the L² hypothesis used for stochastic Lyapunov equations. -/
def HasSquareIntegrableGraininessCoefficient (P : Measure Ω)
    [IsProbabilityMeasure P] (graininess : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) : Prop :=
  ∀ i j, Integrable
    (fun ω ↦ (((graininess ω) • A (graininess ω)) i j) ^ 2) P

/-- The algebraic one-step change in a quadratic Lyapunov matrix. -/
def oneStepLyapunovIncrement (B P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  B.transpose * P + P * B + B.transpose * P * B

/-- The adjoint one-step increment used for the evolution of second moments
in Theorem 3.2. -/
def oneStepAdjointLyapunovIncrement (B P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  B * P + P * B.transpose + B * P * B.transpose

/-- Expanding the quadratic Lyapunov function after one state update gives
the increment used in the stochastic time-scale Lyapunov equation. -/
theorem oneStepLyapunovIncrement_eq_update (B P : Matrix ι ι ℝ) :
    (1 + B).transpose * P * (1 + B) - P =
      oneStepLyapunovIncrement B P := by
  simp [oneStepLyapunovIncrement, Matrix.transpose_add, Matrix.transpose_one]
  noncomm_ring

/-- The corresponding expansion for the covariance/second-moment update. -/
theorem oneStepAdjointLyapunovIncrement_eq_update (B P : Matrix ι ι ℝ) :
    (1 + B) * P * (1 + B).transpose - P =
      oneStepAdjointLyapunovIncrement B P := by
  simp [oneStepAdjointLyapunovIncrement, Matrix.transpose_add, Matrix.transpose_one]
  noncomm_ring

/-- The stochastic Lyapunov operator from Theorem 3.2, integrated entrywise. -/
noncomputable def stochasticLyapunovOperator
    (P : Measure Ω) [IsProbabilityMeasure P] (graininess : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ)
    (_hL2 : HasSquareIntegrableGraininessCoefficient P graininess A)
    (_hIntegrable : ∀ i j, Integrable
      (fun ω ↦ oneStepLyapunovIncrement
        ((graininess ω) • A (graininess ω)) Q i j) P) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    ∫ ω, oneStepLyapunovIncrement
      ((graininess ω) • A (graininess ω)) Q i j ∂P

/-- The adjoint stochastic Lyapunov operator from Theorem 3.2, integrated entrywise. -/
noncomputable def stochasticAdjointLyapunovOperator
    (P : Measure Ω) [IsProbabilityMeasure P] (graininess : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ)
    (_hL2 : HasSquareIntegrableGraininessCoefficient P graininess A)
    (_hIntegrable : ∀ i j, Integrable
      (fun ω ↦ oneStepAdjointLyapunovIncrement
        ((graininess ω) • A (graininess ω)) Q i j) P) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    ∫ ω, oneStepAdjointLyapunovIncrement
      ((graininess ω) • A (graininess ω)) Q i j ∂P

end Lyapunov

/-- In the scalar case, the one-step change of `x² p` is the Lyapunov
increment in (μ-STSALE). -/
theorem scalar_quadratic_lyapunov_increment
    (a μ p x : ℝ) :
    ((1 + μ * a) * x) ^ 2 * p - x ^ 2 * p =
      x ^ 2 * ((μ * a) * p + p * (μ * a) + (μ * a) * p * (μ * a)) := by
  ring

/-- A geometric one-step bound implies the corresponding bound at every step;
this is the algebraic iteration used in Theorem 2.9 and Theorem 3.2. -/
theorem geometric_decay_of_step_bound {u : ℕ → ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hstep : ∀ n, u (n + 1) ≤ ρ * u n) :
    ∀ n, u n ≤ ρ ^ n * u 0 := by
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      calc
        u (n + 1) ≤ ρ * u n := hstep n
        _ ≤ ρ * (ρ ^ n * u 0) :=
          mul_le_mul_of_nonneg_left ih hρ
        _ = ρ ^ (n + 1) * u 0 := by rw [pow_succ]; ring

end StochTimeScale
