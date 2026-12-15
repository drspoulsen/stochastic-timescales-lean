import StochTimeScale.Theorem32
import StochTimeScale.OperatorSpectral

/-!
# Complete Theorem 2 (Dissertation Theorem 3.2) & Corollary 2 (Corollary 3.5)

This module completes the full six-way equivalences of **Theorem 2** and
**Corollary 2** in Poulsen, Davis & Gravagne (2019), *Mean square stability for
systems on stochastically generated discrete time scales* (NAHS 31: 41–55), and
Section 3.3 of Poulsen (2015):

1. **Independence & moment integrability from `IsIIDGraininess` + `L²`**:
   - `iIndepFun_of_isIIDGraininess` and `indepFun_step_matrixEvolution_of_isIIDGraininess`
     derive step-vs-state independence directly from `IsIIDGraininess`.
   - `integrable_matrixEvolution_pair_of_hL2` derives all state second-moment
     and Lyapunov-increment integrabilities automatically from `HasSquareIntegrableGraininessCoefficient`.
2. **Symmetric-matrix Lyapunov operators `S_{A(μ)}`, `S_{A(μ)}*`, `ℒ_{Ā}`, `Π`**:
   - Proves `I + S_{A(μ)}` and `I + S_{A(μ)}*` are PSD-preserving Frobenius
     adjoints with identical complex spectra.
   - Proves the perturbed Stein decomposition `I + S_{A(μ)} = ℒ_{Ā} + Π` (eq. (9)).
   - Proves the deterministic second-moment iteration
     `X(n) = (I + S_{A(μ)}*)^n (x xᵀ)` and the adjoint fundamental-solution
     Neumann-series representation `𝔼[Φ(t_n) M Φ(t_n)ᵀ] = (I + S_{A(μ)})^n (M)`.
3. **Theorem 2 (`paper_theorem_2` / `theorem_3_2_complete`)**:
   Full six-way `List.TFAE` equivalence of:
   - (i) global mean-square asymptotic stability,
   - (ii) global mean-square exponential stability,
   - (iii) `spec(S_{A(μ)}) ⊆ ℋ₁`,
   - (iv) `∃ P > 0, S_{A(μ)}(P) < 0`,
   - (v) `∀ M > 0, ∃ P > 0, S_{A(μ)}(P) = -M`,
   - (vi) all eigenvalues of `Ā + I` lie in the open unit disk and
     `r((I - ℒ_{Ā})⁻¹ Π) < 1`.
4. **Corollary 2 (`paper_corollary_2` / `corollary_3_5_complete`)**:
   Full six-way `List.TFAE` equivalence for LTI systems `x^Δ = A x`, including
   `(vi) spec(A) ⊆ ℋ_{𝔼[μ²]/𝔼[μ]}`.
-/

namespace StochTimeScale

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix ENNReal

section IndependenceAndIntegrability

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An `IsIIDGraininess` process is mutually independent (`iIndepFun`). -/
theorem iIndepFun_of_isIIDGraininess
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (hiid : IsIIDGraininess P graininess) :
    iIndepFun (fun n ω ↦ graininess ω n) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have h1 := hiid.2.2 S sets hsets
  have hset_eq : (⋂ i ∈ S, (fun ω ↦ graininess ω i) ⁻¹' sets i) =
      {ω | ∀ i ∈ S, graininess ω i ∈ sets i} := by
    ext ω
    simp
  rw [hset_eq, h1]
  rfl

/-- Deterministic `n`-step matrix evolution evaluated on a finite history of
graininess samples `g : Finset.range n → ℝ`. -/
noncomputable def matrixEvolutionDet (A : ℝ → Matrix ι ι ℝ) :
    (n : ℕ) → (ι → ℝ) → (Finset.range n → ℝ) → (ι → ℝ)
  | 0, x, _ => x
  | n + 1, x, g =>
      let r : ℝ := g ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩
      (1 + r • A r) *ᵥ
        matrixEvolutionDet A n x (fun k ↦ g ⟨k.1, Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (Finset.mem_range.mp k.2))⟩)

omit [MeasurableSpace Ω] in
private lemma matrixEvolutionDet_eq (graininess : Ω → ℕ → ℝ) (A : ℝ → Matrix ι ι ℝ)
    (n : ℕ) (x : ι → ℝ) (ω : Ω) :
    matrixEvolutionDet A n x (fun k : Finset.range n ↦ graininess ω k.1) =
      matrixEvolution graininess A n x ω := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [matrixEvolutionDet, matrixEvolution_succ]
    congr 1

private lemma measurable_matrixEvolutionDet (A : ℝ → Matrix ι ι ℝ)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j) (n : ℕ) (x : ι → ℝ) :
    Measurable (matrixEvolutionDet A n x) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    rw [measurable_pi_iff]
    intro i
    simp only [matrixEvolutionDet, Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hr : Measurable fun g : Finset.range (n + 1) → ℝ ↦
        g ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩ :=
      measurable_pi_apply _
    have hmat : Measurable fun g : Finset.range (n + 1) → ℝ ↦
        ((1 : Matrix ι ι ℝ) +
          g ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩ •
            A (g ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩)) i j := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact measurable_const.add (hr.mul ((hA i j).comp hr))
    have hproj : Measurable fun (g : Finset.range (n + 1) → ℝ) (k : Finset.range n) ↦
        g ⟨k.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp k.2))⟩ := by
      rw [measurable_pi_iff]
      intro k
      exact measurable_pi_apply _
    have hprev : Measurable fun g : Finset.range (n + 1) → ℝ ↦
        matrixEvolutionDet A n x
          (fun k : Finset.range n ↦
            g ⟨k.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp k.2))⟩) j :=
      (measurable_pi_apply j).comp (ih.comp hproj)
    exact hmat.mul hprev

/-- Under `IsIIDGraininess` and measurable `A`, the step graininess `μ_n` is
automatically independent of the current state `x(t_n)`. -/
theorem indepFun_step_matrixEvolution_of_isIIDGraininess
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (n : ℕ) (x : ι → ℝ) :
    IndepFun (fun ω ↦ graininess ω n) (matrixEvolution graininess A n x) P := by
  have hind := iIndepFun_of_isIIDGraininess P hiid
  have hdisj : Disjoint ({n} : Finset ℕ) (Finset.range n) := by
    simp
  have hfin := hind.indepFun_finset {n} (Finset.range n) hdisj hiid.1
  have hφ : Measurable fun g : ({n} : Finset ℕ) → ℝ ↦ g ⟨n, Finset.mem_singleton_self n⟩ :=
    measurable_pi_apply _
  have hψ : Measurable (matrixEvolutionDet A n x) := measurable_matrixEvolutionDet A hA n x
  have hcomp := hfin.comp hφ hψ
  have hlhs : ((fun g : ({n} : Finset ℕ) → ℝ ↦ g ⟨n, Finset.mem_singleton_self n⟩) ∘
      fun ω (k : ({n} : Finset ℕ)) ↦ graininess ω k.1) = fun ω ↦ graininess ω n := rfl
  have hrhs : (matrixEvolutionDet A n x ∘
      fun ω (k : Finset.range n) ↦ graininess ω k.1) = matrixEvolution graininess A n x := by
    funext ω
    exact matrixEvolutionDet_eq graininess A n x ω
  rwa [hlhs, hrhs] at hcomp

/-- Identical distribution transfers integrability of measurable compositions
from step `0` to any step `n`. -/
lemma integrable_comp_of_isIIDGraininess
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (hiid : IsIIDGraininess P graininess) (n : ℕ)
    {φ : ℝ → ℝ} (hφ : Measurable φ)
    (h0 : Integrable (fun ω ↦ φ (graininess ω 0)) P) :
    Integrable (fun ω ↦ φ (graininess ω n)) P := by
  have hmap := map_eq_of_isIIDGraininess P hiid n
  have h0' : Integrable φ (P.map fun ω ↦ graininess ω 0) :=
    (integrable_map_measure hφ.aestronglyMeasurable (hiid.1 0).aemeasurable).mpr h0
  rw [← hmap] at h0'
  exact (integrable_map_measure hφ.aestronglyMeasurable (hiid.1 n).aemeasurable).mp h0'

omit [Fintype ι] [DecidableEq ι] in
/-- From `HasSquareIntegrableGraininessCoefficient` at step `0`, every entry
`(μ_n A(μ_n))_{ij}` is integrable at every step `n`. -/
lemma integrable_scaledA_entry_of_hL2
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A)
    (n : ℕ) (i j : ι) :
    Integrable (fun ω ↦ ((graininess ω n) • A (graininess ω n)) i j) P := by
  have hφ : Measurable fun r : ℝ ↦ (r • A r) i j := measurable_id.mul (hA i j)
  have h0 : Integrable (fun ω ↦ ((graininess ω 0) • A (graininess ω 0)) i j) P := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hL2 i j))
      (hφ.comp (hiid.1 0)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hsq : 0 ≤ (1 - |((graininess ω 0) • A (graininess ω 0)) i j|) ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs]
    change |((graininess ω 0) • A (graininess ω 0)) i j| ≤
      1 + (((graininess ω 0) • A (graininess ω 0)) i j) ^ 2
    nlinarith [sq_abs (((graininess ω 0) • A (graininess ω 0)) i j)]
  exact integrable_comp_of_isIIDGraininess P hiid n hφ h0

omit [Fintype ι] [DecidableEq ι] in
/-- From `HasSquareIntegrableGraininessCoefficient` at step `0`, every product
of entries `(μ_n A(μ_n))_{ij} * (μ_n A(μ_n))_{kl}` is integrable at every step `n`. -/
lemma integrable_scaledA_mul_of_hL2
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A)
    (n : ℕ) (i j k l : ι) :
    Integrable (fun ω ↦
      ((graininess ω n) • A (graininess ω n)) i j *
        ((graininess ω n) • A (graininess ω n)) k l) P := by
  have hφ : Measurable fun r : ℝ ↦ (r • A r) i j * (r • A r) k l :=
    (measurable_id.mul (hA i j)).mul (measurable_id.mul (hA k l))
  have h0 : Integrable (fun ω ↦
      ((graininess ω 0) • A (graininess ω 0)) i j *
        ((graininess ω 0) • A (graininess ω 0)) k l) P := by
    refine Integrable.mono' ((hL2 i j).add (hL2 k l))
      (hφ.comp (hiid.1 0)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    let a := ((graininess ω 0) • A (graininess ω 0)) i j
    let b := ((graininess ω 0) • A (graininess ω 0)) k l
    have hsq : 0 ≤ (|a| - |b|) ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs, abs_mul]
    change |a| * |b| ≤ a ^ 2 + b ^ 2
    nlinarith [sq_abs a, sq_abs b]
  exact integrable_comp_of_isIIDGraininess P hiid n hφ h0

omit [Fintype ι] in
/-- Entrywise integrability of `(1 + μ_n A(μ_n))_{ij} * (1 + μ_n A(μ_n))_{kl}`. -/
lemma integrable_one_add_scaledA_mul_of_hL2
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A)
    (n : ℕ) (i j k l : ι) :
    Integrable (fun ω ↦
      ((1 : Matrix ι ι ℝ) + (graininess ω n) • A (graininess ω n)) i j *
        ((1 : Matrix ι ι ℝ) + (graininess ω n) • A (graininess ω n)) k l) P := by
  have h1 := integrable_scaledA_entry_of_hL2 P A hiid hA hL2 n i j
  have h2 := integrable_scaledA_entry_of_hL2 P A hiid hA hL2 n k l
  have h3 := integrable_scaledA_mul_of_hL2 P A hiid hA hL2 n i j k l
  have hpt : ∀ ω,
      ((1 : Matrix ι ι ℝ) + (graininess ω n) • A (graininess ω n)) i j *
          ((1 : Matrix ι ι ℝ) + (graininess ω n) • A (graininess ω n)) k l =
        (((1 : Matrix ι ι ℝ) i j * (1 : Matrix ι ι ℝ) k l +
            (1 : Matrix ι ι ℝ) i j * ((graininess ω n) • A (graininess ω n)) k l) +
          ((graininess ω n) • A (graininess ω n)) i j * (1 : Matrix ι ι ℝ) k l) +
          ((graininess ω n) • A (graininess ω n)) i j *
            ((graininess ω n) • A (graininess ω n)) k l := by
    intro ω
    simp only [Matrix.add_apply]
    ring
  exact ((((integrable_const _).add (h2.const_mul _)).add (h1.mul_const _)).add h3).congr
    (Eventually.of_forall fun ω ↦ (hpt ω).symm)

omit [DecidableEq ι] in
/-- Automatic integrability of the one-step Lyapunov increment entries. -/
lemma integrable_oneStepLyapunovIncrement_of_hL2
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A)
    (n : ℕ) (Q : Matrix ι ι ℝ) (i j : ι) :
    Integrable (fun ω ↦
      oneStepLyapunovIncrement ((graininess ω n) • A (graininess ω n)) Q i j) P := by
  have hpt : ∀ ω,
      oneStepLyapunovIncrement ((graininess ω n) • A (graininess ω n)) Q i j =
        (∑ k, ((graininess ω n) • A (graininess ω n)) k i * Q k j) +
        (∑ k, Q i k * ((graininess ω n) • A (graininess ω n)) k j) +
        (∑ k, ∑ l, Q l k * (((graininess ω n) • A (graininess ω n)) l i *
          ((graininess ω n) • A (graininess ω n)) k j)) := by
    intro ω
    simp only [oneStepLyapunovIncrement, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have h1 : Integrable (fun ω ↦ ∑ k, ((graininess ω n) • A (graininess ω n)) k i * Q k j) P :=
    integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_scaledA_entry_of_hL2 P A hiid hA hL2 n k i).mul_const (Q k j)
  have h2 : Integrable (fun ω ↦ ∑ k, Q i k * ((graininess ω n) • A (graininess ω n)) k j) P :=
    integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_scaledA_entry_of_hL2 P A hiid hA hL2 n k j).const_mul (Q i k)
  have h3 : Integrable (fun ω ↦ ∑ k, ∑ l, Q l k *
      (((graininess ω n) • A (graininess ω n)) l i *
        ((graininess ω n) • A (graininess ω n)) k j)) P :=
    integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦
        (integrable_scaledA_mul_of_hL2 P A hiid hA hL2 n l i k j).const_mul (Q l k)
  exact ((h1.add h2).add h3).congr (Eventually.of_forall fun ω ↦ (hpt ω).symm)

omit [DecidableEq ι] in
/-- Automatic integrability of the one-step adjoint Lyapunov increment entries. -/
lemma integrable_oneStepAdjointLyapunovIncrement_of_hL2
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A)
    (n : ℕ) (Q : Matrix ι ι ℝ) (i j : ι) :
    Integrable (fun ω ↦
      oneStepAdjointLyapunovIncrement ((graininess ω n) • A (graininess ω n)) Q i j) P := by
  have hpt : ∀ ω,
      oneStepAdjointLyapunovIncrement ((graininess ω n) • A (graininess ω n)) Q i j =
        (∑ k, ((graininess ω n) • A (graininess ω n)) i k * Q k j) +
        (∑ k, Q i k * ((graininess ω n) • A (graininess ω n)) j k) +
        (∑ k, ∑ l, Q l k * (((graininess ω n) • A (graininess ω n)) i l *
          ((graininess ω n) • A (graininess ω n)) j k)) := by
    intro ω
    simp only [oneStepAdjointLyapunovIncrement, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have h1 : Integrable (fun ω ↦ ∑ k, ((graininess ω n) • A (graininess ω n)) i k * Q k j) P :=
    integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_scaledA_entry_of_hL2 P A hiid hA hL2 n i k).mul_const (Q k j)
  have h2 : Integrable (fun ω ↦ ∑ k, Q i k * ((graininess ω n) • A (graininess ω n)) j k) P :=
    integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_scaledA_entry_of_hL2 P A hiid hA hL2 n j k).const_mul (Q i k)
  have h3 : Integrable (fun ω ↦ ∑ k, ∑ l, Q l k *
      (((graininess ω n) • A (graininess ω n)) i l *
        ((graininess ω n) • A (graininess ω n)) j k)) P :=
    integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦
        (integrable_scaledA_mul_of_hL2 P A hiid hA hL2 n i l j k).const_mul (Q l k)
  exact ((h1.add h2).add h3).congr (Eventually.of_forall fun ω ↦ (hpt ω).symm)

/-- Measurability of `matrixEvolution graininess A n x`. -/
lemma measurable_matrixEvolution
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (n : ℕ) (x : ι → ℝ) :
    Measurable (matrixEvolution graininess A n x) := by
  have heq : matrixEvolution graininess A n x =
      matrixEvolutionDet A n x ∘ fun ω (k : Finset.range n) ↦ graininess ω k.1 := by
    funext ω
    exact (matrixEvolutionDet_eq graininess A n x ω).symm
  rw [heq]
  refine (measurable_matrixEvolutionDet A hA n x).comp ?_
  rw [measurable_pi_iff]
  intro k
  exact hiid.1 k.1

/-- Inductive derivation of all state cross-product integrabilities from `hiid`,
`hA`, and `hL2`. -/
theorem integrable_matrixEvolution_pair_of_hL2
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A)
    (n : ℕ) (x : ι → ℝ) (i j : ι) :
    Integrable (fun ω ↦
      matrixEvolution graininess A n x ω i * matrixEvolution graininess A n x ω j) P := by
  induction n generalizing i j with
  | zero =>
    simpa [matrixEvolution_zero] using integrable_const (x i * x j)
  | succ n ih =>
    have hind := indepFun_step_matrixEvolution_of_isIIDGraininess P A hiid hA n x
    have hpt : ∀ ω,
        matrixEvolution graininess A (n + 1) x ω i *
            matrixEvolution graininess A (n + 1) x ω j =
          ∑ k : ι, ∑ l : ι,
            (((1 : Matrix ι ι ℝ) + (graininess ω n) • A (graininess ω n)) i k *
              ((1 : Matrix ι ι ℝ) + (graininess ω n) • A (graininess ω n)) j l) *
            (matrixEvolution graininess A n x ω k * matrixEvolution graininess A n x ω l) := by
      intro ω
      simp only [matrixEvolution_succ, Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    have hterm : ∀ k l : ι,
        Integrable (fun ω ↦
          (((1 : Matrix ι ι ℝ) + (graininess ω n) • A (graininess ω n)) i k *
            ((1 : Matrix ι ι ℝ) + (graininess ω n) • A (graininess ω n)) j l) *
          (matrixEvolution graininess A n x ω k * matrixEvolution graininess A n x ω l)) P := by
      intro k l
      have hFmeas : ∀ a b, Measurable fun r : ℝ ↦ ((1 : Matrix ι ι ℝ) + r • A r) a b :=
        fun a b ↦ by
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          exact measurable_const.add (measurable_id.mul (hA a b))
      have hind_kl :
          IndepFun
            (fun ω ↦ ((1 : Matrix ι ι ℝ) + (graininess ω n) • A (graininess ω n)) i k *
              ((1 : Matrix ι ι ℝ) + (graininess ω n) • A (graininess ω n)) j l)
            (fun ω ↦ matrixEvolution graininess A n x ω k *
              matrixEvolution graininess A n x ω l) P :=
        hind.comp ((hFmeas i k).mul (hFmeas j l))
          ((measurable_pi_apply k).mul (measurable_pi_apply l))
      exact (hind_kl.integrable_mul
        (integrable_one_add_scaledA_mul_of_hL2 P A hiid hA hL2 n i k j l) (ih k l)).congr
        (Eventually.of_forall fun _ ↦ rfl)
    refine (integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hterm k l).congr ?_
    exact Eventually.of_forall fun ω ↦ (hpt ω).symm

/-- Automatic `HasIntegrableLyapunovMoments` from `hiid`, `hA`, and `hL2`. -/
theorem hasIntegrableLyapunovMoments_of_hL2
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A)
    (Q : Matrix ι ι ℝ) :
    HasIntegrableLyapunovMoments P (matrixEvolution graininess A) Q := by
  refine ⟨fun n x ↦ ?_, fun n x ↦ ?_⟩
  · have hsum_int : Integrable
        (fun ω ↦ ∑ i : ι, matrixEvolution graininess A n x ω i *
          matrixEvolution graininess A n x ω i) P :=
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_matrixEvolution_pair_of_hL2 P A hiid hA hL2 n x i i
    refine Integrable.mono' hsum_int
      (((continuous_norm.pow 2).measurable).comp
        (measurable_matrixEvolution P A hiid hA n x)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : ‖matrixEvolution graininess A n x ω‖ ^ 2 ≤
        ∑ i : ι, (matrixEvolution graininess A n x ω i) ^ 2 :=
      pi_norm_sq_le_sum_sq _
    simpa only [pow_two] using hle
  · have hpt : ∀ ω,
        quadraticEnergyIntegrand (matrixEvolution graininess A) Q n x ω =
          ∑ i : ι, ∑ j : ι, Q i j *
            (matrixEvolution graininess A n x ω i * matrixEvolution graininess A n x ω j) := by
      intro ω
      simp only [quadraticEnergyIntegrand]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    refine (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (integrable_matrixEvolution_pair_of_hL2 P A hiid hA hL2 n x i j).const_mul (Q i j)).congr ?_
    exact Eventually.of_forall fun ω ↦ (hpt ω).symm

end IndependenceAndIntegrability

section SymmetricLyapunovOperators

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric-matrix Lyapunov operator `S_{A(μ)} : H(n) → H(n)` from Theorem 2
of Poulsen, Davis & Gravagne (2019). -/
noncomputable def lyapSymOp
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A) :
    SymMatrix ι →ₗ[ℝ] SymMatrix ι where
  toFun Q :=
    ⟨stochasticLyapunovOperator P (fun ω ↦ graininess ω 0) A Q.val hL2
        (integrable_oneStepLyapunovIncrement_of_hL2 P A hiid hA hL2 0 Q.val), by
      rw [isHermitian_iff_transpose_eq]
      have hQ := (isHermitian_iff_transpose_eq Q.val).mp Q.isHermitian
      ext i j
      simp only [Matrix.transpose_apply, stochasticLyapunovOperator, Matrix.of_apply]
      apply integral_congr_ae
      refine Eventually.of_forall fun ω ↦ ?_
      have hsym : (oneStepLyapunovIncrement ((graininess ω 0) • A (graininess ω 0)) Q.val).transpose =
          oneStepLyapunovIncrement ((graininess ω 0) • A (graininess ω 0)) Q.val := by
        simp only [oneStepLyapunovIncrement, Matrix.transpose_add, Matrix.transpose_mul,
          Matrix.transpose_transpose, hQ, Matrix.mul_assoc]
        abel
      exact congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hsym⟩
  map_add' Q₁ Q₂ := by
    ext i j
    simp only [SymMatrix.add_val, Matrix.add_apply, stochasticLyapunovOperator, Matrix.of_apply]
    have hpt : ∀ ω,
        oneStepLyapunovIncrement ((graininess ω 0) • A (graininess ω 0)) (Q₁.val + Q₂.val) i j =
          oneStepLyapunovIncrement ((graininess ω 0) • A (graininess ω 0)) Q₁.val i j +
          oneStepLyapunovIncrement ((graininess ω 0) • A (graininess ω 0)) Q₂.val i j := by
      intro ω
      simp only [oneStepLyapunovIncrement, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
      ring
    rw [integral_congr_ae (Eventually.of_forall hpt),
      integral_add (integrable_oneStepLyapunovIncrement_of_hL2 P A hiid hA hL2 0 Q₁.val i j)
        (integrable_oneStepLyapunovIncrement_of_hL2 P A hiid hA hL2 0 Q₂.val i j)]
  map_smul' r Q := by
    ext i j
    simp only [SymMatrix.smul_val, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      stochasticLyapunovOperator, Matrix.of_apply]
    have hpt : ∀ ω,
        oneStepLyapunovIncrement ((graininess ω 0) • A (graininess ω 0)) (r • Q.val) i j =
          r * oneStepLyapunovIncrement ((graininess ω 0) • A (graininess ω 0)) Q.val i j := by
      intro ω
      simp only [oneStepLyapunovIncrement, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul]

/-- Adjoint symmetric-matrix Lyapunov operator `S_{A(μ)}* : H(n) → H(n)`. -/
noncomputable def adjLyapSymOp
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A) :
    SymMatrix ι →ₗ[ℝ] SymMatrix ι where
  toFun X :=
    ⟨stochasticAdjointLyapunovOperator P (fun ω ↦ graininess ω 0) A X.val hL2
        (integrable_oneStepAdjointLyapunovIncrement_of_hL2 P A hiid hA hL2 0 X.val), by
      rw [isHermitian_iff_transpose_eq]
      have hX := (isHermitian_iff_transpose_eq X.val).mp X.isHermitian
      ext i j
      simp only [Matrix.transpose_apply, stochasticAdjointLyapunovOperator, Matrix.of_apply]
      apply integral_congr_ae
      refine Eventually.of_forall fun ω ↦ ?_
      have hsym : (oneStepAdjointLyapunovIncrement ((graininess ω 0) • A (graininess ω 0))
          X.val).transpose =
          oneStepAdjointLyapunovIncrement ((graininess ω 0) • A (graininess ω 0)) X.val := by
        simp only [oneStepAdjointLyapunovIncrement, Matrix.transpose_add, Matrix.transpose_mul,
          Matrix.transpose_transpose, hX, Matrix.mul_assoc]
        abel
      exact congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hsym⟩
  map_add' X₁ X₂ := by
    ext i j
    simp only [SymMatrix.add_val, Matrix.add_apply, stochasticAdjointLyapunovOperator,
      Matrix.of_apply]
    have hpt : ∀ ω,
        oneStepAdjointLyapunovIncrement ((graininess ω 0) • A (graininess ω 0))
            (X₁.val + X₂.val) i j =
          oneStepAdjointLyapunovIncrement ((graininess ω 0) • A (graininess ω 0)) X₁.val i j +
          oneStepAdjointLyapunovIncrement ((graininess ω 0) • A (graininess ω 0)) X₂.val i j := by
      intro ω
      simp only [oneStepAdjointLyapunovIncrement, Matrix.mul_add, Matrix.add_mul,
        Matrix.add_apply]
      ring
    rw [integral_congr_ae (Eventually.of_forall hpt),
      integral_add (integrable_oneStepAdjointLyapunovIncrement_of_hL2 P A hiid hA hL2 0 X₁.val i j)
        (integrable_oneStepAdjointLyapunovIncrement_of_hL2 P A hiid hA hL2 0 X₂.val i j)]
  map_smul' r X := by
    ext i j
    simp only [SymMatrix.smul_val, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      stochasticAdjointLyapunovOperator, Matrix.of_apply]
    have hpt : ∀ ω,
        oneStepAdjointLyapunovIncrement ((graininess ω 0) • A (graininess ω 0)) (r • X.val) i j =
          r * oneStepAdjointLyapunovIncrement ((graininess ω 0) • A (graininess ω 0)) X.val i j := by
      intro ω
      simp only [oneStepAdjointLyapunovIncrement, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul]

/-- The one-step Lyapunov propagator `Φ = I + S_{A(μ)}` on `H(n)`. -/
noncomputable def lyapStepSymOp
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A) :
    SymMatrix ι →ₗ[ℝ] SymMatrix ι :=
  1 + lyapSymOp P A hiid hA hL2

/-- The one-step adjoint propagator `Φ* = I + S_{A(μ)}*` on `H(n)`. -/
noncomputable def adjLyapStepSymOp
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A) :
    SymMatrix ι →ₗ[ℝ] SymMatrix ι :=
  1 + adjLyapSymOp P A hiid hA hL2

/-- Expected one-step matrix `Ā = 𝔼[μ A(μ)]`. -/
noncomputable def meanScaledMatrix
    (P : Measure Ω) (graininess : Ω → ℕ → ℝ) (A : ℝ → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  expectedMatrix P fun ω ↦ (graininess ω 0) • A (graininess ω 0)

/-- Centered noise operator `Π(X) = 𝔼[(μ A(μ) - Ā)ᵀ X (μ A(μ) - Ā)]` on `H(n)`. -/
noncomputable def centeredNoiseSymOp
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A) :
    SymMatrix ι →ₗ[ℝ] SymMatrix ι where
  toFun X :=
    ⟨centeredLyapunovNoise P (fun ω ↦ (graininess ω 0) • A (graininess ω 0)) X.val, by
      rw [isHermitian_iff_transpose_eq]
      have hX := (isHermitian_iff_transpose_eq X.val).mp X.isHermitian
      ext i j
      simp only [Matrix.transpose_apply, centeredLyapunovNoise, expectedMatrix, Matrix.of_apply]
      apply integral_congr_ae
      refine Eventually.of_forall fun ω ↦ ?_
      let D : Matrix ι ι ℝ :=
        (graininess ω 0) • A (graininess ω 0) -
          expectedMatrix P (fun ω' ↦ (graininess ω' 0) • A (graininess ω' 0))
      have hsym : (D.transpose * X.val * D).transpose = D.transpose * X.val * D := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX,
          Matrix.mul_assoc]
      exact congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hsym⟩
  map_add' X₁ X₂ := by
    let Bbar := expectedMatrix P (fun ω' ↦ (graininess ω' 0) • A (graininess ω' 0))
    have hDD_int : ∀ a b c d, Integrable (fun ω ↦
        ((graininess ω 0) • A (graininess ω 0) - Bbar) a b *
        ((graininess ω 0) • A (graininess ω 0) - Bbar) c d) P := by
      intro a b c d
      have h1 := integrable_scaledA_mul_of_hL2 P A hiid hA hL2 0 a b c d
      have h2 := (integrable_scaledA_entry_of_hL2 P A hiid hA hL2 0 a b).mul_const (Bbar c d)
      have h3 := (integrable_scaledA_entry_of_hL2 P A hiid hA hL2 0 c d).const_mul (Bbar a b)
      have h4 : Integrable (fun _ : Ω ↦ Bbar a b * Bbar c d) P := integrable_const _
      refine (((h1.sub h2).sub h3).add h4).congr (Eventually.of_forall fun ω ↦ ?_)
      simp only [Pi.add_apply, Pi.sub_apply, Matrix.sub_apply]
      ring
    have hDMD_int : ∀ (M : Matrix ι ι ℝ) (i j : ι), Integrable (fun ω ↦
        (((graininess ω 0) • A (graininess ω 0) - Bbar).transpose *
          M * ((graininess ω 0) • A (graininess ω 0) - Bbar)) i j) P := by
      intro M i j
      have hpt : ∀ ω,
          (((graininess ω 0) • A (graininess ω 0) - Bbar).transpose *
            M * ((graininess ω 0) • A (graininess ω 0) - Bbar)) i j =
            ∑ k, ∑ l, M l k *
              (((graininess ω 0) • A (graininess ω 0) - Bbar) l i *
              ((graininess ω 0) • A (graininess ω 0) - Bbar) k j) := by
        intro ω
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro l _
        ring
      exact (integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦
          (hDD_int l i k j).const_mul (M l k)).congr (Eventually.of_forall fun ω ↦ (hpt ω).symm)
    ext i j
    change (∫ ω, (((graininess ω 0) • A (graininess ω 0) - Bbar).transpose *
          (X₁.val + X₂.val) * ((graininess ω 0) • A (graininess ω 0) - Bbar)) i j ∂P) =
      (∫ ω, (((graininess ω 0) • A (graininess ω 0) - Bbar).transpose *
          X₁.val * ((graininess ω 0) • A (graininess ω 0) - Bbar)) i j ∂P) +
      (∫ ω, (((graininess ω 0) • A (graininess ω 0) - Bbar).transpose *
          X₂.val * ((graininess ω 0) • A (graininess ω 0) - Bbar)) i j ∂P)
    have hpt : ∀ ω,
        (((graininess ω 0) • A (graininess ω 0) - Bbar).transpose *
          (X₁.val + X₂.val) * ((graininess ω 0) • A (graininess ω 0) - Bbar)) i j =
        (((graininess ω 0) • A (graininess ω 0) - Bbar).transpose *
          X₁.val * ((graininess ω 0) • A (graininess ω 0) - Bbar)) i j +
        (((graininess ω 0) • A (graininess ω 0) - Bbar).transpose *
          X₂.val * ((graininess ω 0) • A (graininess ω 0) - Bbar)) i j := by
      intro ω
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    rw [integral_congr_ae (Eventually.of_forall hpt),
      integral_add (hDMD_int X₁.val i j) (hDMD_int X₂.val i j)]
  map_smul' r X := by
    let Bbar := expectedMatrix P (fun ω' ↦ (graininess ω' 0) • A (graininess ω' 0))
    ext i j
    change (∫ ω, (((graininess ω 0) • A (graininess ω 0) - Bbar).transpose *
          (r • X.val) * ((graininess ω 0) • A (graininess ω 0) - Bbar)) i j ∂P) =
      r * (∫ ω, (((graininess ω 0) • A (graininess ω 0) - Bbar).transpose *
          X.val * ((graininess ω 0) • A (graininess ω 0) - Bbar)) i j ∂P)
    have hpt : ∀ ω,
        (((graininess ω 0) • A (graininess ω 0) - Bbar).transpose *
          (r • X.val) * ((graininess ω 0) • A (graininess ω 0) - Bbar)) i j =
        r * (((graininess ω 0) • A (graininess ω 0) - Bbar).transpose *
          X.val * ((graininess ω 0) • A (graininess ω 0) - Bbar)) i j := by
      intro ω
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul]

/-- Entrywise integral of a random congruence `D(ω)ᵀ X D(ω)` preserves PSD. -/
private lemma expectedMatrix_conj_posSemidef
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → Matrix ι ι ℝ) (X : SymMatrix ι) (hX : 0 ≤ X)
    (hInt : ∀ i j, Integrable (fun ω ↦ ((D ω).transpose * X.val * D ω) i j) P) :
    (expectedMatrix P fun ω ↦ (D ω).transpose * X.val * D ω).PosSemidef := by
  have hXpsd : IsPSD X.val := (isPSD_iff_posSemidef X.val).mpr ((SymMatrix.nonneg_iff X).mp hX)
  rw [← isPSD_iff_posSemidef]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, expectedMatrix, Matrix.of_apply]
    apply integral_congr_ae
    refine Eventually.of_forall fun ω ↦ ?_
    exact congrArg (fun M : Matrix ι ι ℝ ↦ M i j) (isPSD_conjTranspose_mul_self (B := D ω) hXpsd).1
  · intro v
    have hquad : dotProduct v ((expectedMatrix P fun ω ↦ (D ω).transpose * X.val * D ω) *ᵥ v) =
        ∫ ω, dotProduct v (((D ω).transpose * X.val * D ω) *ᵥ v) ∂P := by
      have hpt : ∀ ω, dotProduct v (((D ω).transpose * X.val * D ω) *ᵥ v) =
          ∑ i : ι, ∑ j : ι, (v i * v j) * ((D ω).transpose * X.val * D ω) i j := by
        intro ω
        simp only [dotProduct, Matrix.mulVec]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        ring
      rw [integral_congr_ae (Eventually.of_forall hpt),
        integral_finsetSum Finset.univ (fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ (hInt i j).const_mul (v i * v j))]
      simp only [dotProduct, Matrix.mulVec, expectedMatrix, Matrix.of_apply]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum,
        integral_finsetSum Finset.univ (fun j _ ↦ (hInt i j).const_mul (v i * v j))]
      apply Finset.sum_congr rfl; intro j _
      rw [integral_const_mul]
      ring
    rw [hquad]
    exact integral_nonneg fun ω ↦ (isPSD_conjTranspose_mul_self (B := D ω) hXpsd).2 v

/-- The centered noise operator `Π` is PSD-preserving (`IsPosSymOp`). -/
theorem centeredNoiseSymOp_isPos
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A) :
    IsPosSymOp (centeredNoiseSymOp P A hiid hA hL2) := by
  intro X hX
  rw [SymMatrix.nonneg_iff]
  let D : Ω → Matrix ι ι ℝ := fun ω ↦
    (graininess ω 0) • A (graininess ω 0) -
      expectedMatrix P (fun ω' ↦ (graininess ω' 0) • A (graininess ω' 0))
  have hDD_int : ∀ a b c d, Integrable (fun ω ↦ D ω a b * D ω c d) P := by
    intro a b c d
    let μ := expectedMatrix P (fun ω' ↦ (graininess ω' 0) • A (graininess ω' 0))
    have h1 := integrable_scaledA_mul_of_hL2 P A hiid hA hL2 0 a b c d
    have h2 := (integrable_scaledA_entry_of_hL2 P A hiid hA hL2 0 a b).mul_const (μ c d)
    have h3 := (integrable_scaledA_entry_of_hL2 P A hiid hA hL2 0 c d).const_mul (μ a b)
    have h4 : Integrable (fun _ : Ω ↦ μ a b * μ c d) P := integrable_const _
    refine (((h1.sub h2).sub h3).add h4).congr (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, D, Matrix.sub_apply, μ]
    ring
  refine expectedMatrix_conj_posSemidef P D X hX fun i j ↦ ?_
  have hpt : ∀ ω, ((D ω).transpose * X.val * D ω) i j =
      ∑ k, ∑ l, X.val l k * (D ω l i * D ω k j) := by
    intro ω
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro l _
    ring
  exact (integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦
      (hDD_int l i k j).const_mul (X.val l k)).congr (Eventually.of_forall fun ω ↦ (hpt ω).symm)

/-- **Equation (9) of Poulsen, Davis & Gravagne (2019)**:
`I + S_{A(μ)} = ℒ_{Ā} + Π`, i.e., `S_{A(μ)}(P) = (I + Ā)ᵀ P (I + Ā) - P + Π(P)`. -/
theorem lyapStepSymOp_eq_steinStepOp_add_centeredNoise
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A) :
    lyapStepSymOp P A hiid hA hL2 =
      steinStepOp (1 + meanScaledMatrix P graininess A) +
        centeredNoiseSymOp P A hiid hA hL2 := by
  ext1 Q
  apply SymMatrix.ext
  have hB : ∀ i j, Integrable (fun ω ↦ ((graininess ω 0) • A (graininess ω 0)) i j) P :=
    fun i j ↦ integrable_scaledA_entry_of_hL2 P A hiid hA hL2 0 i j
  have hBB : ∀ i j k l, Integrable (fun ω ↦
      ((graininess ω 0) • A (graininess ω 0)) k i *
        ((graininess ω 0) • A (graininess ω 0)) l j) P :=
    fun i j k l ↦ integrable_scaledA_mul_of_hL2 P A hiid hA hL2 0 k i l j
  have hdecomp := expected_oneStepLyapunovIncrement_eq_mean_add_centered P
    (fun ω ↦ (graininess ω 0) • A (graininess ω 0)) Q.val hB hBB
  have hupd := oneStepLyapunovIncrement_eq_update (meanScaledMatrix P graininess A) Q.val
  change Q.val + expectedMatrix P
      (fun ω ↦ oneStepLyapunovIncrement ((graininess ω 0) • A (graininess ω 0)) Q.val) =
    (1 + meanScaledMatrix P graininess A).transpose * Q.val *
        (1 + meanScaledMatrix P graininess A) +
      centeredLyapunovNoise P (fun ω ↦ (graininess ω 0) • A (graininess ω 0)) Q.val
  rw [hdecomp]
  change Q.val + (oneStepLyapunovIncrement (meanScaledMatrix P graininess A) Q.val +
      centeredLyapunovNoise P (fun ω ↦ (graininess ω 0) • A (graininess ω 0)) Q.val) = _
  rw [← hupd]
  abel

/-- `I + S_{A(μ)}` is PSD-preserving (`IsPosSymOp`). -/
theorem lyapStepSymOp_isPos
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A) :
    IsPosSymOp (lyapStepSymOp P A hiid hA hL2) := by
  rw [lyapStepSymOp_eq_steinStepOp_add_centeredNoise]
  exact (steinStepOp_isPos _).add (centeredNoiseSymOp_isPos P A hiid hA hL2)

/-- `I + S_{A(μ)}*` is PSD-preserving (`IsPosSymOp`). -/
theorem adjLyapStepSymOp_isPos
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A) :
    IsPosSymOp (adjLyapStepSymOp P A hiid hA hL2) := by
  intro X hX
  rw [SymMatrix.nonneg_iff]
  let D : Ω → Matrix ι ι ℝ := fun ω ↦
    ((1 : Matrix ι ι ℝ) + (graininess ω 0) • A (graininess ω 0)).transpose
  have hD_int : ∀ i j, Integrable (fun ω ↦ ((D ω).transpose * X.val * D ω) i j) P := by
    intro i j
    have hpt : ∀ ω, ((D ω).transpose * X.val * D ω) i j =
        ∑ k, ∑ l, X.val l k *
          (((1 : Matrix ι ι ℝ) + (graininess ω 0) • A (graininess ω 0)) i l *
            ((1 : Matrix ι ι ℝ) + (graininess ω 0) • A (graininess ω 0)) j k) := by
      intro ω
      simp only [D, Matrix.transpose_transpose, Matrix.mul_apply, Matrix.transpose_apply]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro l _
      ring
    exact (integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦
        (integrable_one_add_scaledA_mul_of_hL2 P A hiid hA hL2 0 i l j k).const_mul (X.val l k)).congr
      (Eventually.of_forall fun ω ↦ (hpt ω).symm)
  have heq : (adjLyapStepSymOp P A hiid hA hL2 X).val =
      expectedMatrix P fun ω ↦ (D ω).transpose * X.val * D ω := by
    ext i j
    change X.val i j + ∫ ω, oneStepAdjointLyapunovIncrement
        ((graininess ω 0) • A (graininess ω 0)) X.val i j ∂P =
      ∫ ω, ((D ω).transpose * X.val * D ω) i j ∂P
    have hconst : X.val i j = ∫ _ω : Ω, X.val i j ∂P := by simp [integral_const]
    rw [hconst, ← integral_add (integrable_const _)
      (integrable_oneStepAdjointLyapunovIncrement_of_hL2 P A hiid hA hL2 0 X.val i j)]
    apply integral_congr_ae
    refine Eventually.of_forall fun ω ↦ ?_
    have hupd := oneStepAdjointLyapunovIncrement_eq_update
      ((graininess ω 0) • A (graininess ω 0)) X.val
    have hij := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hupd
    simp only [D, Matrix.transpose_transpose, Matrix.sub_apply] at hij ⊢
    linarith
  rw [heq]
  exact expectedMatrix_conj_posSemidef P D X hX hD_int

/-- Frobenius trace duality on `H(n)` between `S_{A(μ)}` and `S_{A(μ)}*`. -/
theorem lyapSymOp_trace_adjoint
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A)
    (Q X : SymMatrix ι) :
    ((lyapSymOp P A hiid hA hL2 Q).val * X.val).trace =
      (Q.val * (adjLyapSymOp P A hiid hA hL2 X).val).trace := by
  have hQ := (isHermitian_iff_transpose_eq Q.val).mp Q.isHermitian
  have hSQ := (isHermitian_iff_transpose_eq _).mp (lyapSymOp P A hiid hA hL2 Q).isHermitian
  have h := trace_stochasticLyapunovOperator_transpose_mul P (fun ω ↦ graininess ω 0) A Q.val X.val
    hL2 (integrable_oneStepLyapunovIncrement_of_hL2 P A hiid hA hL2 0 Q.val)
    (integrable_oneStepAdjointLyapunovIncrement_of_hL2 P A hiid hA hL2 0 X.val)
  change ((lyapSymOp P A hiid hA hL2 Q).val.transpose * X.val).trace =
      (Q.val.transpose * (adjLyapSymOp P A hiid hA hL2 X).val).trace at h
  rwa [hSQ, hQ] at h

/-- `S_{A(μ)}` and `S_{A(μ)}*` have identical complex spectra on `H(n)`. -/
theorem spectrum_lyapSymOp_eq_adjLyapSymOp
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A) :
    spectrum ℂ (complexifySymOp (lyapSymOp P A hiid hA hL2)) =
      spectrum ℂ (complexifySymOp (adjLyapSymOp P A hiid hA hL2)) :=
  spectrum_complexifySymOp_eq_of_adjoint (lyapSymOp_trace_adjoint P A hiid hA hL2)

/-- Rank-one symmetric PSD outer product `x xᵀ` as an element of `SymMatrix ι`. -/
def rankOneSym (x : ι → ℝ) : SymMatrix ι :=
  ⟨Matrix.of fun i j ↦ x i * x j, by
    rw [isHermitian_iff_transpose_eq]
    ext i j
    simp [Matrix.of_apply, mul_comm]⟩

/-- The sum of standard-basis rank-one matrices `∑ i, e_i e_iᵀ` is `SymMatrix.one`. -/
lemma sum_rankOneSym_single :
    (∑ i : ι, rankOneSym (Pi.single i (1 : ℝ))) = SymMatrix.one := by
  ext a b
  have hval : ∀ s : Finset ι,
      (∑ i ∈ s, rankOneSym (Pi.single i (1 : ℝ))).val a b =
        ∑ i ∈ s, (Pi.single i (1 : ℝ) : ι → ℝ) a * (Pi.single i (1 : ℝ) : ι → ℝ) b := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, SymMatrix.add_val, Matrix.add_apply, ih, Finset.sum_insert hi]
      rfl
  rw [hval Finset.univ]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp [SymMatrix.one]
    · intro i _ hia; simp [Pi.single_eq_of_ne (Ne.symm hia)]
    · intro h; exact absurd (Finset.mem_univ a) h
  · rw [Finset.sum_eq_zero]
    · simp [SymMatrix.one, hab]
    · intro i _
      by_cases hia : a = i
      · subst hia
        simp [Pi.single_eq_of_ne (Ne.symm hab)]
      · simp [Pi.single_eq_of_ne hia]

/-- Deterministic second-moment evolution identity:
`𝔼[x(t_n) x(t_n)ᵀ] = (I + S_{A(μ)}*)^n (x₀ x₀ᵀ)`. -/
theorem matrixEvolutionSecondMoment_eq_pow_adjLyapStep
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A)
    (n : ℕ) (x : ι → ℝ) :
    matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x =
      ((adjLyapStepSymOp P A hiid hA hL2 ^ n) (rankOneSym x)).val := by
  induction n with
  | zero =>
    ext i j
    simp [matrixEvolutionSecondMoment, expectedMatrix, matrixEvolution_zero, integral_const,
      rankOneSym]
  | succ n ih =>
    have hind := indepFun_step_matrixEvolution_of_isIIDGraininess P A hiid hA n x
    have hZInt : ∀ i j k l, Integrable
        (fun ω ↦ ((1 + (graininess ω n) • A (graininess ω n)).transpose) k i *
          ((1 + (graininess ω n) • A (graininess ω n)).transpose) l j) P := by
      intro i j k l
      simpa [Matrix.transpose_apply] using
        integrable_one_add_scaledA_mul_of_hL2 P A hiid hA hL2 n i k j l
    have hYInt : ∀ k l, Integrable
        (fun ω ↦ matrixEvolution graininess A n x ω k *
          matrixEvolution graininess A n x ω l) P :=
      fun k l ↦ integrable_matrixEvolution_pair_of_hL2 P A hiid hA hL2 n x k l
    have hFmeas : ∀ a b, Measurable fun r : ℝ ↦ ((1 : Matrix ι ι ℝ) + r • A r) a b :=
      fun a b ↦ by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact measurable_const.add (measurable_id.mul (hA a b))
    have hTripleInt : ∀ i j k l, Integrable
        (fun ω ↦
          ((1 + (graininess ω n) • A (graininess ω n)).transpose) k i *
            ((1 + (graininess ω n) • A (graininess ω n)).transpose) l j *
            (matrixEvolution graininess A n x ω k * matrixEvolution graininess A n x ω l -
              matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x k l)) P := by
      intro i j k l
      have hind_kl :
          IndepFun
            (fun ω ↦ ((1 + (graininess ω n) • A (graininess ω n)).transpose) k i *
              ((1 + (graininess ω n) • A (graininess ω n)).transpose) l j)
            (fun ω ↦ matrixEvolution graininess A n x ω k * matrixEvolution graininess A n x ω l -
              matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x k l) P := by
        simpa [Function.comp_def, Matrix.transpose_apply] using
          hind.comp ((hFmeas i k).mul (hFmeas j l))
            (((measurable_pi_apply k).mul (measurable_pi_apply l)).sub measurable_const)
      exact (hind_kl.integrable_mul (hZInt i j k l) ((hYInt k l).sub (integrable_const _))).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hOuterInt : ∀ i j k, Integrable
        (fun ω ↦ ∑ l,
          ((1 + (graininess ω n) • A (graininess ω n)).transpose) k i *
            ((1 + (graininess ω n) • A (graininess ω n)).transpose) l j *
            (matrixEvolution graininess A n x ω k * matrixEvolution graininess A n x ω l -
              matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x k l)) P :=
      fun i j k ↦ integrable_finsetSum Finset.univ fun l _ ↦ hTripleInt i j k l
    have hMatrixIntLeft : ∀ i j, Integrable
        (fun ω ↦
          ((1 + (graininess ω n) • A (graininess ω n)) *
            (Matrix.of fun k l ↦
              matrixEvolution graininess A n x ω k * matrixEvolution graininess A n x ω l) *
            (1 + (graininess ω n) • A (graininess ω n)).transpose) i j) P := by
      intro i j
      have hpt : ∀ ω,
          ((1 + (graininess ω n) • A (graininess ω n)) *
            (Matrix.of fun k l ↦
              matrixEvolution graininess A n x ω k * matrixEvolution graininess A n x ω l) *
            (1 + (graininess ω n) • A (graininess ω n)).transpose) i j =
            matrixEvolution graininess A (n + 1) x ω i *
              matrixEvolution graininess A (n + 1) x ω j := by
        intro ω
        simp only [matrixEvolution_succ, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.of_apply, Matrix.transpose_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro l _
        ring
      exact (integrable_matrixEvolution_pair_of_hL2 P A hiid hA hL2 (n + 1) x i j).congr
        (Eventually.of_forall fun ω ↦ (hpt ω).symm)
    have hMatrixIntRight : ∀ i j, Integrable
        (fun ω ↦
          ((1 + (graininess ω n) • A (graininess ω n)) *
            matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x *
            (1 + (graininess ω n) • A (graininess ω n)).transpose) i j) P := by
      intro i j
      let Xn := matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x
      have hpt : ∀ ω,
          ((1 + (graininess ω n) • A (graininess ω n)) * Xn *
            (1 + (graininess ω n) • A (graininess ω n)).transpose) i j =
            ∑ k, ∑ l, Xn l k *
              (((1 : Matrix ι ι ℝ) + (graininess ω n) • A (graininess ω n)) i l *
                ((1 : Matrix ι ι ℝ) + (graininess ω n) • A (graininess ω n)) j k) := by
        intro ω
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro l _
        ring
      exact (integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦
          (integrable_one_add_scaledA_mul_of_hL2 P A hiid hA hL2 n i l j k).const_mul (Xn l k)).congr
        (Eventually.of_forall fun ω ↦ (hpt ω).symm)
    have hAdjInt : ∀ i j, Integrable
        (fun ω ↦ oneStepAdjointLyapunovIncrement
          ((graininess ω 0) • A (graininess ω 0))
          (matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x) i j) P :=
      integrable_oneStepAdjointLyapunovIncrement_of_hL2 P A hiid hA hL2 0 _
    have hstep := matrixEvolutionSecondMoment_succ_sub_eq_adjoint P graininess A n x
      hiid hA hind hL2 hZInt hYInt hTripleInt hOuterInt hMatrixIntLeft hMatrixIntRight hAdjInt
    rw [pow_succ', mul_apply_eq_comp]
    have hadd :
        matrixEvolutionSecondMoment P (matrixEvolution graininess A) (n + 1) x =
          matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x +
            stochasticAdjointLyapunovOperator P (fun ω ↦ graininess ω 0) A
              (matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x) hL2 hAdjInt := by
      calc
        matrixEvolutionSecondMoment P (matrixEvolution graininess A) (n + 1) x
            = matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x +
                (matrixEvolutionSecondMoment P (matrixEvolution graininess A) (n + 1) x -
                  matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x) := by abel
        _ = _ := by rw [hstep]
    ext i j
    have hadd_ij := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hadd
    rw [hadd_ij]
    change matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x i j +
        ∫ ω, oneStepAdjointLyapunovIncrement ((graininess ω 0) • A (graininess ω 0))
          (matrixEvolutionSecondMoment P (matrixEvolution graininess A) n x) i j ∂P =
      ((adjLyapStepSymOp P A hiid hA hL2 ^ n) (rankOneSym x)).val i j +
        ∫ ω, oneStepAdjointLyapunovIncrement ((graininess ω 0) • A (graininess ω 0))
          ((adjLyapStepSymOp P A hiid hA hL2 ^ n) (rankOneSym x)).val i j ∂P
    rw [ih]

end SymmetricLyapunovOperators

section Theorem2AndCorollary2

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Helper lemma converting eigenvalue unit-disk containment of `1 + Abar` into
`r(ℒ_{Abar}) < 1` for the Stein operator `steinStepOp (1 + Abar)`. -/
lemma spectralRadius_steinStepOp_lt_one_of_spectrum
    (Abar : Matrix ι ι ℝ)
    (hAbar : ∀ z ∈ spectrum ℂ ((1 + Abar).map Complex.ofReal), ‖z‖ < 1) :
    spectralRadius ℂ (complexifySymOp (steinStepOp (1 + Abar))) < 1 := by
  rw [spectralRadius_steinStepOp_lt_one_iff (1 + Abar),
    spectralRadius_lt_one_iff_forall_spectrum_norm_lt_one,
    spectrum_matrixComplexCLM]
  exact hAbar

/-- **Theorem 2 (Poulsen, Davis & Gravagne 2019, p. 45) / Complete Theorem 3.2
(Poulsen 2015, p. 46)**:
For the stochastic dynamic equation `x^Δ = A(μ) x` on an i.i.d. stochastic time
scale with measurable `A` and square-integrable `μ A(μ)`, all six conditions
`(i)–(vi)` are mutually equivalent:
- `(i)` globally asymptotically mean-square stable;
- `(ii)` globally exponentially mean-square stable;
- `(iii)` `spec(S_{A(μ)}) ⊆ ℋ₁`;
- `(iv)` `∃ P > 0, S_{A(μ)}(P) < 0`;
- `(v)` `∀ M > 0, ∃ P > 0, S_{A(μ)}(P) = -M`;
- `(vi)` all eigenvalues of `Ā + I` lie in the open unit disk and
  `r((I - ℒ_{Ā})⁻¹ Π) < 1`. -/
theorem paper_theorem_2
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A) :
    let S := lyapSymOp P A hiid hA hL2
    let Abar := meanScaledMatrix P graininess A
    let L := steinStepOp (1 + Abar)
    let PiOp := centeredNoiseSymOp P A hiid hA hL2
    List.TFAE
      [ IsGloballyMeanSquareAsymptoticallyStable P (matrixEvolution graininess A),
        IsMeanSquareExponentiallyStable P (matrixEvolution graininess A),
        spectrum ℂ (complexifySymOp S) ⊆ hilgerDisc 1,
        ∃ Q : SymMatrix ι, Q.val.PosDef ∧ (-(S Q)).val.PosDef,
        ∀ M : SymMatrix ι, M.val.PosDef → ∃ Q : SymMatrix ι, Q.val.PosDef ∧ S Q = -M,
        ∃ hAbar : ∀ z ∈ spectrum ℂ ((1 + Abar).map Complex.ofReal), ‖z‖ < 1,
          spectralRadius ℂ (complexifySymOp
            ((neumannSymOp L (spectralRadius_steinStepOp_lt_one_of_spectrum Abar hAbar)).comp
              PiOp)) < 1 ] := by
  intro S Abar L PiOp
  let Φ := lyapStepSymOp P A hiid hA hL2
  let Φadj := adjLyapStepSymOp P A hiid hA hL2
  have hΦpos : IsPosSymOp Φ := lyapStepSymOp_isPos P A hiid hA hL2
  have hΦadj_pos : IsPosSymOp Φadj := adjLyapStepSymOp_isPos P A hiid hA hL2
  -- Bridge between spec(S) ⊆ ℋ₁ and r(Φ) < 1
  have hspec_iff :
      spectrum ℂ (complexifySymOp S) ⊆ hilgerDisc 1 ↔
        spectralRadius ℂ (complexifySymOp Φ) < 1 := by
    rw [spectrum_subset_hilgerDisc_one_iff]
    have h1 : (1 : ComplexSym ι →L[ℂ] ComplexSym ι) + complexifySymOp S =
        complexifySymOp Φ := by
      simp [Φ, lyapStepSymOp, S]
    rw [h1]
  -- Bridge between spec(S) ⊆ ℋ₁ and r(Φ*) < 1
  have hspec_adj_iff :
      spectrum ℂ (complexifySymOp S) ⊆ hilgerDisc 1 ↔
        spectralRadius ℂ (complexifySymOp Φadj) < 1 := by
    rw [spectrum_lyapSymOp_eq_adjLyapSymOp P A hiid hA hL2, spectrum_subset_hilgerDisc_one_iff]
    have h1 : (1 : ComplexSym ι →L[ℂ] ComplexSym ι) +
        complexifySymOp (adjLyapSymOp P A hiid hA hL2) = complexifySymOp Φadj := by
      simp [Φadj, adjLyapStepSymOp]
    rw [h1]
  -- (ii) → (i)
  tfae_have 2 → 1 := by
    intro hexp
    refine ⟨meanSquareExponentiallyStable_implies_stable P (matrixEvolution graininess A) hexp,
      fun x ↦ ?_⟩
    obtain ⟨C, ρ, _, hρ0, hρ1, hbound⟩ := hexp
    have hupper : Tendsto (fun n : ℕ ↦ C * ρ ^ n * ‖x‖ ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (C * ‖x‖ ^ 2) * ρ ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul (C * ‖x‖ ^ 2)
      exact h0.congr fun n ↦ by ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun n ↦ meanSquareSize_nonneg P _)
      (Eventually.of_forall fun n ↦ hbound x n)
  -- (i) → (iii)
  tfae_have 1 → 3 := by
    intro hgas
    rw [hspec_adj_iff, hΦadj_pos.spectralRadius_lt_one_iff_tendsto_one]
    have hsingle : ∀ i : ι,
        Tendsto (fun n : ℕ ↦ (Φadj ^ n) (rankOneSym (Pi.single i (1 : ℝ)))) atTop (𝓝 0) := by
      intro i
      have hconv_ms : Tendsto (fun n ↦ meanSquareSize P
          (matrixEvolution graininess A n (Pi.single i 1))) atTop (𝓝 0) :=
        hgas.2 (Pi.single i 1)
      have hconv_op : Tendsto (fun n ↦ secondMomentOpNorm P
          (matrixEvolution graininess A n (Pi.single i 1))) atTop (𝓝 0) := by
        have h1 := (paper_lemma_1_globallyAsymptoticallyStable P (matrixEvolution graininess A)
          (fun n x ↦ (hasIntegrableLyapunovMoments_of_hL2 P A hiid hA hL2 1).1 n x)
          (fun n x a b ↦ integrable_matrixEvolution_pair_of_hL2 P A hiid hA hL2 n x a b)).mp hgas
        exact h1.2 (Pi.single i 1)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hupper : Tendsto (fun n : ℕ ↦ (Fintype.card ι : ℝ) *
          secondMomentOpNorm P (matrixEvolution graininess A n (Pi.single i 1))) atTop (𝓝 0) := by
        simpa using hconv_op.const_mul (Fintype.card ι : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun n ↦ ?_)
      have hmat : ((Φadj ^ n) (rankOneSym (Pi.single i (1 : ℝ)))).val =
          secondMomentMatrix P (matrixEvolution graininess A n (Pi.single i 1)) := by
        exact (matrixEvolutionSecondMoment_eq_pow_adjLyapStep P A hiid hA hL2 n
          (Pi.single i 1)).symm
      have hpsd : ((Φadj ^ n) (rankOneSym (Pi.single i (1 : ℝ)))).val.PosSemidef := by
        rw [hmat]
        exact secondMomentMatrix_posSemidef P _ (fun a b ↦
          integrable_matrixEvolution_pair_of_hL2 P A hiid hA hL2 n (Pi.single i 1) a b)
      rw [SymMatrix.norm_eq_traceNorm, traceNorm_eq_trace_of_posSemidef hpsd]
      have hle := trace_le_card_mul_spectralNorm_of_posSemidef hpsd
      simpa [secondMomentOpNorm, hmat] using hle
    have hsum_tend :
        Tendsto (fun n : ℕ ↦ ∑ i : ι, (Φadj ^ n) (rankOneSym (Pi.single i (1 : ℝ))))
          atTop (𝓝 0) := by
      have hfin : ∀ s : Finset ι,
          Tendsto (fun n : ℕ ↦ ∑ i ∈ s, (Φadj ^ n) (rankOneSym (Pi.single i (1 : ℝ))))
            atTop (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have hadd := (hsingle a).add ih
          rw [add_zero] at hadd
          refine hadd.congr fun n ↦ ?_
          simp [Finset.sum_insert ha]
      exact hfin Finset.univ
    refine hsum_tend.congr fun n ↦ ?_
    rw [← map_sum, sum_rankOneSym_single]
  -- (iii) → (v)
  tfae_have 3 → 5 := by
    intro hspec M hM
    have hΦspec : spectralRadius ℂ (complexifySymOp Φ) < 1 := hspec_iff.mp hspec
    refine ⟨neumannSymOp Φ hΦspec M, hΦpos.neumannSymOp_posDef hΦspec hM, ?_⟩
    have htel := apply_neumannSymOp Φ hΦspec M
    have hS : S (neumannSymOp Φ hΦspec M) = Φ (neumannSymOp Φ hΦspec M) - neumannSymOp Φ hΦspec M := by
      simp [Φ, lyapStepSymOp, S]
    rw [hS, htel]
    abel
  -- (v) → (iv)
  tfae_have 5 → 4 := by
    intro h
    obtain ⟨Q, hQ, hEq⟩ := h SymMatrix.one Matrix.PosDef.one
    refine ⟨Q, hQ, ?_⟩
    rw [hEq, neg_neg]
    exact Matrix.PosDef.one
  -- (iv) → (ii)
  tfae_have 4 → 2 := by
    rintro ⟨Q, hQ, hnegSQ⟩
    obtain ⟨c₁, c₂, hc₁, hc₂, hQ_low, hQ_up⟩ := posDef_exists_bounds hQ
    obtain ⟨c₃, hc₃, hS_drift⟩ := neg_posDef_exists_bound hnegSQ
    exact meanSquareExponentiallyStable_of_lyapunovEquation P graininess A Q.val
      hc₁ hc₂ hc₃ hiid hA
      (indepFun_step_matrixEvolution_of_isIIDGraininess P A hiid hA)
      hL2
      (integrable_oneStepLyapunovIncrement_of_hL2 P A hiid hA hL2 0 Q.val)
      (fun n ↦ integrable_oneStepLyapunovIncrement_of_hL2 P A hiid hA hL2 n Q.val)
      (hasIntegrableLyapunovMoments_of_hL2 P A hiid hA hL2 Q.val)
      (fun n x i j ↦ integrable_matrixEvolution_pair_of_hL2 P A hiid hA hL2 n x i j)
      hQ_low hQ_up hS_drift
  -- (iv) ↔ (vi)
  tfae_have 4 ↔ 6 := by
    have hL_pos : IsPosSymOp L := steinStepOp_isPos (1 + Abar)
    have hPi_pos : IsPosSymOp PiOp := centeredNoiseSymOp_isPos P A hiid hA hL2
    have hdecomp : Φ = L + PiOp :=
      lyapStepSymOp_eq_steinStepOp_add_centeredNoise P A hiid hA hL2
    have hsub_eq : ∀ Q : SymMatrix ι, -(S Q) = Q - (L + PiOp) Q := by
      intro Q
      have h1 : Φ Q = Q + S Q := by simp [Φ, lyapStepSymOp, S]
      rw [← hdecomp, h1]
      abel
    have h_ak := abouKandil_perturbed_stein_iff hL_pos hPi_pos
    have hlhs_iff :
        (∃ Q : SymMatrix ι, Q.val.PosDef ∧ (-(S Q)).val.PosDef) ↔
          (∃ Q : SymMatrix ι, Q.val.PosDef ∧ (Q - (L + PiOp) Q).val.PosDef) := by
      constructor <;> rintro ⟨Q, hQ, hS⟩ <;> refine ⟨Q, hQ, ?_⟩
      · rwa [← hsub_eq Q]
      · rwa [hsub_eq Q]
    rw [hlhs_iff, h_ak]
    constructor
    · rintro ⟨hLspec, hKspec⟩
      have hF : spectralRadius ℂ (matrixComplexCLM (1 + Abar)) < 1 :=
        (spectralRadius_steinStepOp_lt_one_iff (1 + Abar)).mp hLspec
      have hAbar : ∀ z ∈ spectrum ℂ ((1 + Abar).map Complex.ofReal), ‖z‖ < 1 := by
        rw [← spectrum_matrixComplexCLM]
        exact (spectralRadius_lt_one_iff_forall_spectrum_norm_lt_one _).mp hF
      exact ⟨hAbar, hKspec⟩
    · rintro ⟨hAbar, hKspec⟩
      exact ⟨spectralRadius_steinStepOp_lt_one_of_spectrum Abar hAbar, hKspec⟩
  tfae_finish

/-- Alias matching the dissertation numbering (Theorem 3.2, Poulsen 2015). -/
abbrev theorem_3_2_complete := @paper_theorem_2

/-- **Corollary 2 (Poulsen, Davis & Gravagne 2019, p. 47) / Complete Corollary 3.5
(Poulsen 2015, p. 49)**:
For the LTI system `x^Δ = A x` on an i.i.d. stochastic time scale with
`𝔼[μ] > 0` and `0 < 𝔼[μ²] < ∞`, all six conditions are mutually equivalent,
including `(vi) spec(A) ⊆ ℋ_{𝔼[μ²]/𝔼[μ]}`. -/
theorem paper_corollary_2
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hμ2_int : Integrable (fun ω ↦ graininess ω 0 ^ 2) P)
    (hμ1_pos : 0 < ∫ ω, graininess ω 0 ∂P)
    (hμ2_pos : 0 < ∫ ω, graininess ω 0 ^ 2 ∂P) :
    let hA : ∀ i j, Measurable fun _ : ℝ ↦ A i j := fun _ _ ↦ measurable_const
    let hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) (fun _ ↦ A) :=
      fun i j ↦ by
        have hpt : ∀ ω, (((graininess ω 0) • A) i j) ^ 2 = (A i j ^ 2) * graininess ω 0 ^ 2 := by
          intro ω; simp only [Matrix.smul_apply, smul_eq_mul]; ring
        exact (hμ2_int.const_mul (A i j ^ 2)).congr (Eventually.of_forall fun ω ↦ (hpt ω).symm)
    let S := lyapSymOp P (fun _ ↦ A) hiid hA hL2
    List.TFAE
      [ IsGloballyMeanSquareAsymptoticallyStable P (matrixEvolution graininess (fun _ ↦ A)),
        IsMeanSquareExponentiallyStable P (matrixEvolution graininess (fun _ ↦ A)),
        spectrum ℂ (complexifySymOp S) ⊆ hilgerDisc 1,
        ∃ Q : SymMatrix ι, Q.val.PosDef ∧ (-(S Q)).val.PosDef,
        ∀ M : SymMatrix ι, M.val.PosDef → ∃ Q : SymMatrix ι, Q.val.PosDef ∧ S Q = -M,
        spectrum ℂ (A.map Complex.ofReal) ⊆
          hilgerDisc ((∫ ω, graininess ω 0 ^ 2 ∂P) / (∫ ω, graininess ω 0 ∂P)) ] := by
  intro hA hL2 S
  have hthm := paper_theorem_2 P (fun _ ↦ A) hiid hA hL2
  have hμ1_int : Integrable (fun ω ↦ graininess ω 0) P := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hμ2_int)
      (hiid.1 0).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hsq : 0 ≤ (1 - |graininess ω 0|) ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs]
    change |graininess ω 0| ≤ 1 + graininess ω 0 ^ 2
    nlinarith [sq_abs (graininess ω 0)]
  let m1 : ℝ := ∫ ω, graininess ω 0 ∂P
  let m2 : ℝ := ∫ ω, graininess ω 0 ^ 2 ∂P
  let γ : ℝ := m2 / m1
  let F : Matrix ι ι ℝ := 1 + γ • A
  have hγ_pos : 0 < γ := div_pos hμ2_pos hμ1_pos
  have hc_pos : 0 < m2 / m1 ^ 2 := div_pos hμ2_pos (sq_pos_of_pos hμ1_pos)
  -- Rescaled LTI Lyapunov operator equals `ℒ_F - I`
  have hrescaled : ∀ Q : SymMatrix ι,
      (m2 / m1 ^ 2) • (S Q).val = (steinStepOp F Q).val - Q.val := by
    intro Q
    simpa [S, lyapSymOp, steinStepOp, F, γ, m1, m2] using
      stochasticLyapunovOperator_const_rescaled_eq_stein P (fun ω ↦ graininess ω 0) A Q.val
        hμ1_pos.ne' hμ1_int hμ2_int hL2
        (integrable_oneStepLyapunovIncrement_of_hL2 P (fun _ ↦ A) hiid hA hL2 0 Q.val)
  have h4_iff_6 :
      (∃ Q : SymMatrix ι, Q.val.PosDef ∧ (-(S Q)).val.PosDef) ↔
        spectrum ℂ (A.map Complex.ofReal) ⊆ hilgerDisc γ := by
    rw [spectrum_matrix_subset_hilgerDisc_iff_spectralRadius_lt_one A hγ_pos,
      ← spectralRadius_steinStepOp_lt_one_iff F]
    have hstein_iff :
        spectralRadius ℂ (complexifySymOp (steinStepOp F)) < 1 ↔
          ∃ Q : SymMatrix ι, Q.val.PosDef ∧ (Q - steinStepOp F Q).val.PosDef := by
      constructor
      · intro h
        let Q := neumannSymOp (steinStepOp F) h SymMatrix.one
        refine ⟨Q, (steinStepOp_isPos F).neumannSymOp_posDef h Matrix.PosDef.one, ?_⟩
        have hEq : Q - steinStepOp F Q = SymMatrix.one := by
          have htel := apply_neumannSymOp (steinStepOp F) h SymMatrix.one
          change Q - steinStepOp F Q = SymMatrix.one
          calc
            Q - steinStepOp F Q = Q - (Q - SymMatrix.one) := by rw [htel]
            _ = SymMatrix.one := by abel
        rw [hEq]
        exact Matrix.PosDef.one
      · rintro ⟨Q, hQ, hsub⟩
        obtain ⟨δ, hδ0, hδ1, hstep⟩ := exists_contraction_of_posDef_sub hQ hsub
        exact (steinStepOp_isPos F).spectralRadius_lt_one_of_le_smul hQ
          (by linarith) (by linarith) hstep
    rw [hstein_iff]
    constructor
    · rintro ⟨Q, hQ, hnegSQ⟩
      refine ⟨Q, hQ, ?_⟩
      have heq : (Q - steinStepOp F Q).val = (m2 / m1 ^ 2) • (-(S Q)).val := by
        have hr := hrescaled Q
        ext i j
        have hrij := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hr
        simp only [SymMatrix.sub_val, SymMatrix.neg_val, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.smul_apply, smul_eq_mul] at hrij ⊢
        linarith
      rw [heq]
      exact hnegSQ.smul hc_pos
    · rintro ⟨Q, hQ, hsub⟩
      refine ⟨Q, hQ, ?_⟩
      have heq : (-(S Q)).val = (m1 ^ 2 / m2) • (Q - steinStepOp F Q).val := by
        have hr := hrescaled Q
        have hinv : (m1 ^ 2 / m2) * (m2 / m1 ^ 2) = 1 := by
          have hm1 : m1 ^ 2 ≠ 0 := (sq_pos_of_pos hμ1_pos).ne'
          have hm2 : m2 ≠ 0 := hμ2_pos.ne'
          rw [div_mul_div_cancel₀ hm2, div_self hm1]
        have h1 : (Q - steinStepOp F Q).val = (m2 / m1 ^ 2) • (-(S Q)).val := by
          ext i j
          have hrij := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hr
          simp only [SymMatrix.sub_val, SymMatrix.neg_val, Matrix.sub_apply, Matrix.neg_apply,
            Matrix.smul_apply, smul_eq_mul] at hrij ⊢
          linarith
        rw [h1, smul_smul, hinv, one_smul]
      rw [heq]
      exact hsub.smul (div_pos (sq_pos_of_pos hμ1_pos) hμ2_pos)
  tfae_have 1 ↔ 2 := hthm.out 1 2
  tfae_have 2 ↔ 3 := hthm.out 2 3
  tfae_have 3 ↔ 4 := hthm.out 3 4
  tfae_have 4 ↔ 5 := hthm.out 4 5
  tfae_have 4 ↔ 6 := h4_iff_6
  tfae_finish

/-- Alias matching the dissertation numbering (Corollary 3.5, Poulsen 2015). -/
abbrev corollary_3_5_complete := @paper_corollary_2

end Theorem2AndCorollary2

end StochTimeScale
