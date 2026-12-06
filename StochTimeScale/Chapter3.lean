import StochTimeScale.Chapter2
import Mathlib.Data.Matrix.Basic

namespace StochTimeScale

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The expected logarithmic one-step growth in Theorem 3.1. -/
noncomputable def scalarLogGrowth
    (P : Measure Ω) (graininess : Ω → ℝ) (lam : ℝ → ℂ) : ℝ :=
  ∫ ω, Real.log ‖(1 : ℂ) + (graininess ω : ℂ) * lam (graininess ω)‖ ∂P

/-- The set of constant scalar coefficients satisfying the logarithmic
criterion in Definition 3.1. -/
noncomputable def stochasticStabilityRegion
    (P : Measure Ω) (graininess : Ω → ℝ) : Set ℂ :=
  {z | ∫ ω, Real.log ‖(1 : ℂ) + z * (graininess ω : ℂ)‖ ∂P < 0}

section Lyapunov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The algebraic one-step change in a quadratic Lyapunov matrix. -/
def oneStepLyapunovIncrement (B P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  B.transpose * P + P * B + B.transpose * P * B

/-- The adjoint one-step increment used for the evolution of second moments
in Theorem 3.2. -/
def oneStepAdjointLyapunovIncrement (B P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  B * P + P * B.transpose + B * P * B.transpose

/-- The stochastic Lyapunov operator from Theorem 3.2, integrated entrywise. -/
noncomputable def stochasticLyapunovOperator
    (P : Measure Ω) (graininess : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    ∫ ω, oneStepLyapunovIncrement
      ((graininess ω) • A (graininess ω)) Q i j ∂P

/-- The adjoint stochastic Lyapunov operator from Theorem 3.2, integrated entrywise. -/
noncomputable def stochasticAdjointLyapunovOperator
    (P : Measure Ω) (graininess : Ω → ℝ)
    (A : ℝ → Matrix ι ι ℝ) (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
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
