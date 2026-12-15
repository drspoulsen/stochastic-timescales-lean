import StochTimeScale.MatrixSpectral
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.Matrix.GelfandRadius
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Spectral Theory of Symmetric Matrix Operators & Perturbed Stein Equations

This module develops the finite-dimensional operator-spectral machinery needed
for the full six-way equivalences of Theorem 2 and Corollary 2 in Poulsen, Davis
& Gravagne (2019), *Mean square stability for systems on stochastically generated
discrete time scales* (NAHS 31: 41–55), and for Theorem 4 (Dissertation
Theorem 3.5) and Section 5:

1. **Banach-algebra spectral-radius / Gelfand-radius / Hilger-disc bridges**:
   `spectralRadius ℂ a < 1 ↔ gelfandRadius a < 1 ↔ ∀ z ∈ spectrum ℂ a, ‖z‖ < 1`,
   `spectrum ℂ a ⊆ hilgerDisc γ ↔ spectralRadius ℂ (1 + (γ : ℂ) • a) < 1`,
   and equivalence with geometric decay and convergence `a ^ k → 0`.
2. **Complexification of `H(n) = SymMatrix ι`** (`ComplexSym ι`,
   `complexifySymOp`): embeds real linear operators `L : SymMatrix ι →ₗ[ℝ] SymMatrix ι`
   into the complex Banach algebra `ComplexSym ι →L[ℂ] ComplexSym ι`.
3. **PSD-preserving (`IsPosSymOp`) operators on `H(n)`**:
   Monotone operator norm bound via `Φ^k(I)`, Neumann series `neumannSymOp`,
   4-way TFAE characterization of `r(Φ) < 1` via Lyapunov inequalities,
   Frobenius-adjoint spectral equality, and a self-contained proof of
   **Abou-Kandil Theorem 6.8.1** (`abouKandil_perturbed_stein_iff`).
4. **Discrete Stein operator `ℒ_F(P) = Fᵀ P F`**:
   `r(ℒ_F) < 1 ↔ r(F) < 1`, `spec(A) ⊆ ℋ_γ ↔ r(I + γ A) < 1`, and convergence
   of `steinSeries F X` whenever `r(F) < 1`.
-/

namespace StochTimeScale

open Filter Topology
open scoped Matrix NNReal ENNReal

section BanachSpectralBridges

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- In any complex Banach algebra, `spectralRadius ℂ a < 1 ↔ gelfandRadius a < 1`. -/
theorem spectralRadius_lt_one_iff_gelfandRadius_lt_one (a : A) :
    spectralRadius ℂ a < 1 ↔ gelfandRadius a < 1 := by
  rw [spectrum.spectralRadius_eq_gelfandRadius]
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
  rw [h1, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]

/-- In any complex Banach algebra, `spectralRadius ℂ a < 1` iff every spectral
value lies in the open unit disk. -/
theorem spectralRadius_lt_one_iff_forall_spectrum_norm_lt_one (a : A) :
    spectralRadius ℂ a < 1 ↔ ∀ z ∈ spectrum ℂ a, ‖z‖ < 1 := by
  by_cases hnt : Nontrivial A
  · constructor
    · intro h z hz
      have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ a := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂ (f := fun w (_ : w ∈ spectrum ℂ a) ↦ (‖w‖₊ : ℝ≥0∞)) z hz
      have hlt : (‖z‖₊ : ℝ≥0∞) < ((1 : ℝ≥0) : ℝ≥0∞) := by
        simpa using lt_of_le_of_lt hle h
      have hnn : ‖z‖₊ < (1 : ℝ≥0) := ENNReal.coe_lt_coe.mp hlt
      exact_mod_cast hnn
    · intro h
      have h' : ∀ z ∈ spectrum ℂ a, ‖z‖₊ < (1 : ℝ≥0) := fun z hz ↦ by
        exact_mod_cast h z hz
      simpa using spectrum.spectralRadius_lt_of_forall_lt a (r := 1) h'
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    constructor
    · intro _ z hz
      have hempty : spectrum ℂ a = ∅ := by
        ext w
        simp [Subsingleton.elim _ (1 : A)]
      rw [hempty] at hz
      exact False.elim hz
    · intro _
      rw [spectrum.SpectralRadius.of_subsingleton]
      exact zero_lt_one

/-- For `γ > 0`, membership in `hilgerDisc γ` is equivalent to `‖1 + γ z‖ < 1`. -/
lemma mem_hilgerDisc_iff_norm_one_add_mul_lt_one {γ : ℝ} (hγ : 0 < γ) (z : ℂ) :
    z ∈ hilgerDisc γ ↔ ‖(1 : ℂ) + (γ : ℂ) * z‖ < 1 := by
  rw [mem_hilgerDisc_iff hγ]
  have hsq : ‖(1 : ℂ) + (γ : ℂ) * z‖ ^ 2 = 1 + γ * (2 * z.re + ‖z‖ ^ 2 * γ) := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one, Complex.normSq_mul,
      Complex.normSq_ofReal, ← Complex.sq_norm]
    simp only [one_mul, Complex.conj_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  have hlt : ‖(1 : ℂ) + (γ : ℂ) * z‖ < 1 ↔ ‖(1 : ℂ) + (γ : ℂ) * z‖ ^ 2 < 1 := by
    constructor <;> intro h <;> nlinarith [norm_nonneg ((1 : ℂ) + (γ : ℂ) * z)]
  rw [hlt, hsq]
  constructor <;> intro h <;> nlinarith

/-- Spectral mapping to the Hilger disc: for `γ > 0`,
`spectrum ℂ a ⊆ hilgerDisc γ ↔ spectralRadius ℂ (1 + (γ : ℂ) • a) < 1`. -/
theorem spectrum_subset_hilgerDisc_iff_spectralRadius_lt_one (a : A) {γ : ℝ} (hγ : 0 < γ) :
    spectrum ℂ a ⊆ hilgerDisc γ ↔ spectralRadius ℂ (1 + (γ : ℂ) • a) < 1 := by
  rw [spectralRadius_lt_one_iff_forall_spectrum_norm_lt_one]
  open Polynomial in
  have hmap : spectrum ℂ (1 + (γ : ℂ) • a) = (fun z : ℂ ↦ 1 + (γ : ℂ) * z) '' spectrum ℂ a := by
    have hpoly : (1 : A) + (γ : ℂ) • a = aeval a (1 + C (γ : ℂ) * X) := by
      simp [Algebra.smul_def]
    rw [hpoly, spectrum.map_polynomial_aeval]
    congr 1
    ext z
    simp
  rw [hmap]
  constructor
  · rintro h w ⟨z, hz, rfl⟩
    exact (mem_hilgerDisc_iff_norm_one_add_mul_lt_one hγ z).mp (h hz)
  · intro h z hz
    rw [mem_hilgerDisc_iff_norm_one_add_mul_lt_one hγ]
    exact h _ ⟨z, hz, rfl⟩

/-- Special case `γ = 1`: `spectrum ℂ a ⊆ hilgerDisc 1 ↔ spectralRadius ℂ (1 + a) < 1`. -/
theorem spectrum_subset_hilgerDisc_one_iff (a : A) :
    spectrum ℂ a ⊆ hilgerDisc 1 ↔ spectralRadius ℂ (1 + a) < 1 := by
  simpa using spectrum_subset_hilgerDisc_iff_spectralRadius_lt_one a zero_lt_one

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
/-- `gelfandRadius a < 1` iff powers of `a` decay geometrically. -/
theorem gelfandRadius_lt_one_iff_exists_geom_bound (a : A) :
    gelfandRadius a < 1 ↔
      ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧ ∀ k : ℕ, ‖a ^ k‖ ≤ C * r ^ k := by
  constructor
  · intro h
    let r : ℝ := (gelfandRadius a + 1) / 2
    have hr0 : 0 < r := by
      have hg := gelfandRadius_nonneg a
      dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hgr : gelfandRadius a < r := by dsimp [r]; linarith
    obtain ⟨C, hC, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt a hgr
    exact ⟨C, r, hC.le, hr0, hr1, hbound⟩
  · rintro ⟨C, r, _, hr0, hr1, hbound⟩
    exact (gelfandRadius_le_of_bound hr0.le hbound).trans_lt hr1

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
/-- `gelfandRadius a < 1` iff `a ^ k → 0` as `k → ∞`. -/
theorem gelfandRadius_lt_one_iff_tendsto_pow_zero (a : A) :
    gelfandRadius a < 1 ↔ Tendsto (fun k : ℕ ↦ a ^ k) atTop (𝓝 0) := by
  constructor
  · intro h
    obtain ⟨C, r, _, hr0, hr1, hbound⟩ :=
      (gelfandRadius_lt_one_iff_exists_geom_bound a).mp h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun k : ℕ ↦ C * r ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall hbound)
  · intro h
    rw [tendsto_zero_iff_norm_tendsto_zero] at h
    have hev := (tendsto_order.mp h).2 (1 / 2) (by norm_num)
    rw [eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    let N : ℕ := max N₀ 1
    have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hN_lt : ‖a ^ N‖ < 1 / 2 := hN₀ N (le_max_left _ _)
    let r : ℝ := (1 / 2 : ℝ) ^ ((N : ℝ)⁻¹)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    have hr_lt_one : r < 1 := by
      have hinv : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN_pos)
      exact Real.rpow_lt_one (by norm_num) (by norm_num) hinv
    have hN_pow : r ^ N = 1 / 2 := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      rw [inv_mul_cancel₀ hne, Real.rpow_one]
    let M : ℝ := (Finset.range N).sup' ⟨0, Finset.mem_range.mpr hN_pos⟩
      (fun j ↦ ‖a ^ j‖ / r ^ j)
    have hbound : ∀ k : ℕ, ‖a ^ k‖ ≤ M * r ^ k := by
      intro k
      let q : ℕ := k / N
      let rem : ℕ := k % N
      have hk : k = N * q + rem := (Nat.div_add_mod k N).symm
      have hrem : rem < N := Nat.mod_lt k hN_pos
      have hrem_le : ‖a ^ rem‖ ≤ M * r ^ rem := by
        have h1 : ‖a ^ rem‖ / r ^ rem ≤ M :=
          Finset.le_sup' (fun j ↦ ‖a ^ j‖ / r ^ j) (Finset.mem_range.mpr hrem)
        exact (div_le_iff₀ (pow_pos hr_pos rem)).mp h1
      by_cases hq : q = 0
      · have hkr : k = rem := by rw [hk, hq]; simp
        rw [hkr]
        exact hrem_le
      · calc
          ‖a ^ k‖ = ‖(a ^ N) ^ q * a ^ rem‖ := by
            rw [hk, pow_add, pow_mul]
          _ ≤ ‖(a ^ N) ^ q‖ * ‖a ^ rem‖ := norm_mul_le _ _
          _ ≤ ‖a ^ N‖ ^ q * ‖a ^ rem‖ :=
            mul_le_mul_of_nonneg_right (norm_pow_le' _ (Nat.pos_of_ne_zero hq)) (norm_nonneg _)
          _ ≤ (1 / 2) ^ q * (M * r ^ rem) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hN_lt.le q)
              hrem_le (norm_nonneg _) (pow_nonneg (by norm_num) q)
          _ = M * ((r ^ N) ^ q * r ^ rem) := by rw [hN_pow]; ring
          _ = M * r ^ k := by rw [hk, pow_add, pow_mul]
    exact (gelfandRadius_le_of_bound hr_pos.le hbound).trans_lt hr_lt_one

end BanachSpectralBridges

section ComplexSymAndOperators

variable {ι : Type*} [Fintype ι]

/-- Complexification `H_ℂ(n)` of the real symmetric matrix space `H(n)`, equipped
with the entrywise sup norm as a finite-dimensional complete complex normed
space. -/
@[ext]
structure ComplexSym (ι : Type*) [Fintype ι] where
  val : ι × ι → ℂ
  symm : ∀ i j, val (j, i) = val (i, j)

namespace ComplexSym

instance : Zero (ComplexSym ι) := ⟨⟨0, fun _ _ ↦ rfl⟩⟩
instance : Add (ComplexSym ι) := ⟨fun M N ↦ ⟨M.val + N.val, fun i j ↦ by simp [M.symm i j, N.symm i j]⟩⟩
instance : Neg (ComplexSym ι) := ⟨fun M ↦ ⟨-M.val, fun i j ↦ by simp [M.symm i j]⟩⟩
instance : Sub (ComplexSym ι) := ⟨fun M N ↦ ⟨M.val - N.val, fun i j ↦ by simp [M.symm i j, N.symm i j]⟩⟩
instance : SMul ℂ (ComplexSym ι) := ⟨fun c M ↦ ⟨c • M.val, fun i j ↦ by simp [M.symm i j]⟩⟩

@[simp] lemma zero_val : (0 : ComplexSym ι).val = 0 := rfl
@[simp] lemma add_val (M N : ComplexSym ι) : (M + N).val = M.val + N.val := rfl
@[simp] lemma neg_val (M : ComplexSym ι) : (-M).val = -M.val := rfl
@[simp] lemma sub_val (M N : ComplexSym ι) : (M - N).val = M.val - N.val := rfl
@[simp] lemma smul_val (c : ℂ) (M : ComplexSym ι) : (c • M).val = c • M.val := rfl

instance : AddCommGroup (ComplexSym ι) where
  add_assoc _ _ _ := by ext p; exact add_assoc _ _ _
  zero_add _ := by ext p; exact zero_add _
  add_zero _ := by ext p; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext p; exact neg_add_cancel _
  add_comm _ _ := by ext p; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext p; exact sub_eq_add_neg _ _

instance : Module ℂ (ComplexSym ι) where
  one_smul _ := by ext p; exact one_smul ℂ _
  mul_smul c d _ := by ext p; exact mul_smul c d _
  smul_zero c := by ext p; exact smul_zero c
  smul_add c _ _ := by ext p; exact smul_add c _ _
  add_smul c d _ := by ext p; exact add_smul c d _
  zero_smul _ := by ext p; exact zero_smul ℂ _

instance : SMul ℝ (ComplexSym ι) := ⟨fun r M ↦ (r : ℂ) • M⟩

instance : Module ℝ (ComplexSym ι) where
  one_smul M := by change ((1 : ℝ) : ℂ) • M = M; simp
  mul_smul r s M := by change ((r * s : ℝ) : ℂ) • M = (r : ℂ) • ((s : ℂ) • M); simp [mul_smul]
  smul_zero r := by change (r : ℂ) • (0 : ComplexSym ι) = 0; simp
  smul_add r M N := by change (r : ℂ) • (M + N) = (r : ℂ) • M + (r : ℂ) • N; simp [smul_add]
  add_smul r s M := by change ((r + s : ℝ) : ℂ) • M = (r : ℂ) • M + (s : ℂ) • M; simp [add_smul]
  zero_smul M := by change ((0 : ℝ) : ℂ) • M = 0; simp

instance : IsScalarTower ℝ ℂ (ComplexSym ι) where
  smul_assoc r c M := by
    change ((r • c : ℂ) • M) = (r : ℂ) • (c • M)
    rw [Complex.real_smul, mul_smul]

noncomputable instance : Norm (ComplexSym ι) := ⟨fun M ↦ ‖M.val‖⟩

lemma normCore : NormedSpace.Core ℂ (ComplexSym ι) where
  norm_nonneg M := norm_nonneg M.val
  norm_eq_zero_iff M := by
    change ‖M.val‖ = 0 ↔ M = 0
    rw [norm_eq_zero]
    exact ⟨fun h ↦ ComplexSym.ext h, fun h ↦ by simp [h]⟩
  norm_smul c M := norm_smul c M.val
  norm_triangle M N := norm_add_le M.val N.val

noncomputable instance : NormedAddCommGroup (ComplexSym ι) :=
  NormedAddCommGroup.ofCore normCore

noncomputable instance : NormedSpace ℂ (ComplexSym ι) :=
  NormedSpace.ofCore normCore

noncomputable instance : NormedSpace ℝ (ComplexSym ι) where
  norm_smul_le r M := by
    change ‖(r : ℂ) • M.val‖ ≤ ‖r‖ * ‖M.val‖
    rw [norm_smul, Complex.norm_real]

def toFunLinearMap : ComplexSym ι →ₗ[ℂ] (ι × ι → ℂ) where
  toFun := ComplexSym.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℂ (ComplexSym ι) :=
  FiniteDimensional.of_injective toFunLinearMap (fun _ _ h ↦ ComplexSym.ext h)

noncomputable instance : CompleteSpace (ComplexSym ι) :=
  FiniteDimensional.completeSpace ℂ (ComplexSym ι)

/-- Real part of a complex symmetric matrix as an element of `SymMatrix ι`. -/
def rePart : ComplexSym ι →ₗ[ℝ] SymMatrix ι where
  toFun M :=
    ⟨Matrix.of fun i j ↦ (M.val (i, j)).re, by
      rw [isHermitian_iff_transpose_eq]
      ext i j
      simp [Matrix.of_apply, M.symm i j]⟩
  map_add' _ _ := by ext i j; simp [Matrix.of_apply]
  map_smul' r M := by
    ext i j
    change (((r : ℂ) * M.val (i, j)).re) = r * (M.val (i, j)).re
    simp [Complex.mul_re]

/-- Imaginary part of a complex symmetric matrix as an element of `SymMatrix ι`. -/
def imPart : ComplexSym ι →ₗ[ℝ] SymMatrix ι where
  toFun M :=
    ⟨Matrix.of fun i j ↦ (M.val (i, j)).im, by
      rw [isHermitian_iff_transpose_eq]
      ext i j
      simp [Matrix.of_apply, M.symm i j]⟩
  map_add' _ _ := by ext i j; simp [Matrix.of_apply]
  map_smul' r M := by
    ext i j
    change (((r : ℂ) * M.val (i, j)).im) = r * (M.val (i, j)).im
    simp [Complex.mul_im]

/-- Real-to-complex embedding `SymMatrix ι →ₗ[ℝ] ComplexSym ι`. -/
def ofSym : SymMatrix ι →ₗ[ℝ] ComplexSym ι where
  toFun X :=
    ⟨fun p ↦ (X.val p.1 p.2 : ℂ), fun i j ↦ by
      have hsym : X.val.transpose = X.val := (isHermitian_iff_transpose_eq X.val).mp X.isHermitian
      have hij : X.val j i = X.val i j := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hsym
      simp [hij]⟩
  map_add' _ _ := by ext p; simp
  map_smul' r X := by
    ext p
    change ((r * X.val p.1 p.2 : ℝ) : ℂ) = (r : ℂ) * (X.val p.1 p.2 : ℂ)
    simp

@[simp] lemma rePart_ofSym (X : SymMatrix ι) : rePart (ofSym X) = X := by
  ext i j; simp [rePart, ofSym]

@[simp] lemma imPart_ofSym (X : SymMatrix ι) : imPart (ofSym X) = 0 := by
  ext i j; simp [imPart, ofSym]

lemma eq_ofSym_rePart_add_I_smul_imPart (M : ComplexSym ι) :
    M = ofSym (rePart M) + Complex.I • ofSym (imPart M) := by
  ext ⟨i, j⟩
  change M.val (i, j) = ((M.val (i, j)).re : ℂ) + Complex.I * ((M.val (i, j)).im : ℂ)
  have h := Complex.re_add_im (M.val (i, j))
  linear_combination h.symm

lemma rePart_I_smul (M : ComplexSym ι) : rePart (Complex.I • M) = -imPart M := by
  ext i j; simp [rePart, imPart]

lemma imPart_I_smul (M : ComplexSym ι) : imPart (Complex.I • M) = rePart M := by
  ext i j; simp [rePart, imPart]

lemma rePart_smul_complex (c : ℂ) (M : ComplexSym ι) :
    rePart (c • M) = c.re • rePart M - c.im • imPart M := by
  ext i j; simp [rePart, imPart, Complex.mul_re]

lemma imPart_smul_complex (c : ℂ) (M : ComplexSym ι) :
    imPart (c • M) = c.re • imPart M + c.im • rePart M := by
  ext i j; simp [rePart, imPart, Complex.mul_im]

end ComplexSym

/-- Complexification of a real linear operator `L : SymMatrix ι →ₗ[ℝ] SymMatrix ι`
as a continuous `ℂ`-linear operator on `ComplexSym ι`. -/
noncomputable def complexifySymOp (L : SymMatrix ι →ₗ[ℝ] SymMatrix ι) :
    ComplexSym ι →L[ℂ] ComplexSym ι :=
  let f : ComplexSym ι →ₗ[ℂ] ComplexSym ι :=
    { toFun := fun M ↦
        ComplexSym.ofSym (L (ComplexSym.rePart M)) +
          Complex.I • ComplexSym.ofSym (L (ComplexSym.imPart M))
      map_add' := fun M N ↦ by
        simp only [map_add, smul_add]
        abel
      map_smul' := fun c M ↦ by
        simp only [ComplexSym.rePart_smul_complex, ComplexSym.imPart_smul_complex,
          map_sub, map_add, map_smul, RingHom.id_apply]
        ext ⟨i, j⟩
        simp only [ComplexSym.add_val, ComplexSym.sub_val, ComplexSym.smul_val,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ComplexSym.ofSym,
          LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
        change (c.re : ℂ) * ((L (ComplexSym.rePart M)).val i j : ℂ) -
            (c.im : ℂ) * ((L (ComplexSym.imPart M)).val i j : ℂ) +
            Complex.I * ((c.re : ℂ) * ((L (ComplexSym.imPart M)).val i j : ℂ) +
              (c.im : ℂ) * ((L (ComplexSym.rePart M)).val i j : ℂ)) =
          c * (((L (ComplexSym.rePart M)).val i j : ℂ) +
            Complex.I * ((L (ComplexSym.imPart M)).val i j : ℂ))
        have hc : c = (c.re : ℂ) + Complex.I * (c.im : ℂ) := by
          have h := Complex.re_add_im c
          linear_combination h.symm
        conv_rhs => rw [hc]
        ring_nf
        simp [Complex.I_sq]
        ring }
  { f with cont := f.continuous_of_finiteDimensional }

@[simp]
lemma complexifySymOp_apply (L : SymMatrix ι →ₗ[ℝ] SymMatrix ι) (M : ComplexSym ι) :
    complexifySymOp L M =
      ComplexSym.ofSym (L (ComplexSym.rePart M)) +
        Complex.I • ComplexSym.ofSym (L (ComplexSym.imPart M)) := rfl

@[simp]
lemma complexifySymOp_ofSym (L : SymMatrix ι →ₗ[ℝ] SymMatrix ι) (X : SymMatrix ι) :
    complexifySymOp L (ComplexSym.ofSym X) = ComplexSym.ofSym (L X) := by
  simp [complexifySymOp_apply]

@[simp]
lemma complexifySymOp_one :
    complexifySymOp (1 : SymMatrix ι →ₗ[ℝ] SymMatrix ι) = 1 := by
  ext1 M
  simpa [complexifySymOp_apply] using (ComplexSym.eq_ofSym_rePart_add_I_smul_imPart M).symm

@[simp]
lemma complexifySymOp_zero :
    complexifySymOp (0 : SymMatrix ι →ₗ[ℝ] SymMatrix ι) = 0 := by
  ext1 M
  simp [complexifySymOp_apply]

@[simp]
lemma complexifySymOp_add (L₁ L₂ : SymMatrix ι →ₗ[ℝ] SymMatrix ι) :
    complexifySymOp (L₁ + L₂) = complexifySymOp L₁ + complexifySymOp L₂ := by
  ext1 M
  simp only [complexifySymOp_apply, LinearMap.add_apply, map_add, smul_add, add_apply]
  abel

@[simp]
lemma complexifySymOp_sub (L₁ L₂ : SymMatrix ι →ₗ[ℝ] SymMatrix ι) :
    complexifySymOp (L₁ - L₂) = complexifySymOp L₁ - complexifySymOp L₂ := by
  ext1 M
  simp only [complexifySymOp_apply, LinearMap.sub_apply, map_sub, smul_sub, sub_apply]
  abel

@[simp]
lemma complexifySymOp_comp (L₁ L₂ : SymMatrix ι →ₗ[ℝ] SymMatrix ι) :
    complexifySymOp (L₁.comp L₂) = complexifySymOp L₁ * complexifySymOp L₂ := by
  ext1 M
  have hre : ComplexSym.rePart (complexifySymOp L₂ M) = L₂ (ComplexSym.rePart M) := by
    simp [complexifySymOp_apply, ComplexSym.rePart_I_smul]
  have him : ComplexSym.imPart (complexifySymOp L₂ M) = L₂ (ComplexSym.imPart M) := by
    simp [complexifySymOp_apply, ComplexSym.imPart_I_smul]
  change complexifySymOp (L₁.comp L₂) M = complexifySymOp L₁ (complexifySymOp L₂ M)
  rw [complexifySymOp_apply, complexifySymOp_apply, hre, him]
  rfl

@[simp]
lemma complexifySymOp_pow (L : SymMatrix ι →ₗ[ℝ] SymMatrix ι) (k : ℕ) :
    complexifySymOp (L ^ k) = (complexifySymOp L) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact complexifySymOp_comp (L ^ k) L

section WithDecidableEq

variable [DecidableEq ι]

/-- Promote any real linear operator on `SymMatrix ι` to a continuous linear
operator (automatic by finite-dimensionality). -/
noncomputable def symOpCLM (L : SymMatrix ι →ₗ[ℝ] SymMatrix ι) :
    SymMatrix ι →L[ℝ] SymMatrix ι :=
  { L with cont := L.continuous_of_finiteDimensional }

@[simp] lemma symOpCLM_apply (L : SymMatrix ι →ₗ[ℝ] SymMatrix ι) (X : SymMatrix ι) :
    symOpCLM L X = L X := rfl

/-- `ofSym` as a continuous real-linear map. -/
noncomputable def ofSymCLM : SymMatrix ι →L[ℝ] ComplexSym ι :=
  { ComplexSym.ofSym with cont := ComplexSym.ofSym.continuous_of_finiteDimensional }

/-- `rePart` as a continuous real-linear map. -/
noncomputable def rePartCLM : ComplexSym ι →L[ℝ] SymMatrix ι :=
  { ComplexSym.rePart with cont := ComplexSym.rePart.continuous_of_finiteDimensional }

/-- `imPart` as a continuous real-linear map. -/
noncomputable def imPartCLM : ComplexSym ι →L[ℝ] SymMatrix ι :=
  { ComplexSym.imPart with cont := ComplexSym.imPart.continuous_of_finiteDimensional }

/-- For any real linear operator `L : SymMatrix ι →ₗ[ℝ] SymMatrix ι`,
`r(L_ℂ) < 1` iff `(L ^ k) X → 0` for every `X : SymMatrix ι`. -/
theorem spectralRadius_complexifySymOp_lt_one_iff_tendsto
    (L : SymMatrix ι →ₗ[ℝ] SymMatrix ι) :
    spectralRadius ℂ (complexifySymOp L) < 1 ↔
      ∀ X : SymMatrix ι, Tendsto (fun k : ℕ ↦ (L ^ k) X) atTop (𝓝 0) := by
  rw [spectralRadius_lt_one_iff_gelfandRadius_lt_one,
    gelfandRadius_lt_one_iff_tendsto_pow_zero]
  constructor
  · intro h X
    have hM : Tendsto (fun k : ℕ ↦ ((complexifySymOp L) ^ k) (ComplexSym.ofSym X))
        atTop (𝓝 0) := by
      have heval : Continuous (fun T : ComplexSym ι →L[ℂ] ComplexSym ι ↦
          T (ComplexSym.ofSym X)) :=
        ContinuousLinearMap.apply ℂ (ComplexSym ι) (ComplexSym.ofSym X) |>.continuous
      simpa [Function.comp_def] using (heval.tendsto 0).comp h
    have hre : Tendsto (fun k : ℕ ↦
        rePartCLM (((complexifySymOp L) ^ k) (ComplexSym.ofSym X))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (rePartCLM.continuous.tendsto 0).comp hM
    refine hre.congr fun k ↦ ?_
    simp [rePartCLM, ← complexifySymOp_pow]
  · intro h
    -- Express operator norm via a finite basis of ComplexSym ι
    let b := Module.finBasis ℂ (ComplexSym ι)
    have hbasis : ∀ j, Tendsto (fun k : ℕ ↦ ((complexifySymOp L) ^ k) (b j)) atTop (𝓝 0) := by
      intro j
      have hre := h (ComplexSym.rePart (b j))
      have him := h (ComplexSym.imPart (b j))
      have h1 : Tendsto (fun k : ℕ ↦ ofSymCLM ((L ^ k) (ComplexSym.rePart (b j))))
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using (ofSymCLM.continuous.tendsto 0).comp hre
      have h2 : Tendsto (fun k : ℕ ↦ Complex.I • ofSymCLM ((L ^ k) (ComplexSym.imPart (b j))))
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using ((ofSymCLM.continuous.tendsto 0).comp him).const_smul Complex.I
      have hsum := h1.add h2
      rw [add_zero] at hsum
      refine hsum.congr fun k ↦ ?_
      simp [ofSymCLM, ← complexifySymOp_pow, complexifySymOp_apply]
    obtain ⟨C, _, hC⟩ := b.exists_opNorm_le (F := ComplexSym ι)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hs : Tendsto (fun k : ℕ ↦ ∑ j, ‖((complexifySymOp L) ^ k) (b j)‖) atTop (𝓝 0) := by
      have hfin : ∀ s : Finset (Fin (Module.finrank ℂ (ComplexSym ι))),
          Tendsto (fun k : ℕ ↦ ∑ j ∈ s, ‖((complexifySymOp L) ^ k) (b j)‖) atTop (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have h1 := tendsto_zero_iff_norm_tendsto_zero.mp (hbasis a)
          have hadd := h1.add ih
          rw [add_zero] at hadd
          refine hadd.congr fun k ↦ ?_
          simp [Finset.sum_insert ha]
      exact hfin Finset.univ
    have hsum_tend :
        Tendsto (fun k : ℕ ↦ C * ∑ j, ‖((complexifySymOp L) ^ k) (b j)‖) atTop (𝓝 0) := by
      simpa using hs.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun k ↦ ?_)
    exact hC (Finset.sum_nonneg fun j _ ↦ norm_nonneg _) fun j ↦
      Finset.single_le_sum (fun m _ ↦ norm_nonneg _) (Finset.mem_univ j)

/-- Geometric decay of real iterates `(L ^ k) X` when `r(L_ℂ) < 1`. -/
theorem exists_geom_bound_of_spectralRadius_lt_one
    (L : SymMatrix ι →ₗ[ℝ] SymMatrix ι)
    (hL : spectralRadius ℂ (complexifySymOp L) < 1) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧
      ∀ k : ℕ, ∀ X : SymMatrix ι, ‖(L ^ k) X‖ ≤ C * r ^ k * ‖X‖ := by
  obtain ⟨C₀, r, hC₀, hr0, hr1, hb⟩ :=
    (gelfandRadius_lt_one_iff_exists_geom_bound (complexifySymOp L)).mp
      ((spectralRadius_lt_one_iff_gelfandRadius_lt_one _).mp hL)
  let C : ℝ := ‖rePartCLM (ι := ι)‖ * C₀ * ‖ofSymCLM (ι := ι)‖
  refine ⟨C, r, mul_nonneg (mul_nonneg (norm_nonneg _) hC₀) (norm_nonneg _), hr0, hr1, fun k X ↦ ?_⟩
  have heq : (L ^ k) X = rePartCLM (((complexifySymOp L) ^ k) (ofSymCLM X)) := by
    simp [rePartCLM, ofSymCLM, ← complexifySymOp_pow]
  rw [heq]
  calc
    ‖rePartCLM (((complexifySymOp L) ^ k) (ofSymCLM X))‖
        ≤ ‖rePartCLM (ι := ι)‖ * ‖((complexifySymOp L) ^ k) (ofSymCLM X)‖ :=
          rePartCLM.le_opNorm _
    _ ≤ ‖rePartCLM (ι := ι)‖ * (‖(complexifySymOp L) ^ k‖ * ‖ofSymCLM X‖) :=
          mul_le_mul_of_nonneg_left (((complexifySymOp L) ^ k).le_opNorm _) (norm_nonneg _)
    _ ≤ ‖rePartCLM (ι := ι)‖ * ((C₀ * r ^ k) * (‖ofSymCLM (ι := ι)‖ * ‖X‖)) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact mul_le_mul (hb k) (ofSymCLM.le_opNorm X) (norm_nonneg _)
            (mul_nonneg hC₀ (pow_nonneg hr0.le k))
    _ = C * r ^ k * ‖X‖ := by dsimp [C]; ring

/-- Summability of the Neumann series `∑' k, (L ^ k) X` when `r(L_ℂ) < 1`. -/
theorem summable_pow_apply_of_spectralRadius_lt_one
    (L : SymMatrix ι →ₗ[ℝ] SymMatrix ι)
    (hL : spectralRadius ℂ (complexifySymOp L) < 1) (X : SymMatrix ι) :
    Summable fun k : ℕ ↦ (L ^ k) X := by
  obtain ⟨C, r, _, hr0, hr1, hb⟩ := exists_geom_bound_of_spectralRadius_lt_one L hL
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ (C * ‖X‖) * r ^ k) ?_ ?_
  · exact (summable_geometric_of_lt_one hr0.le hr1).mul_left (C * ‖X‖)
  · intro k
    simpa [mul_assoc, mul_comm, mul_left_comm] using hb k X

/-- The Neumann inverse `(I - L)⁻¹ = ∑' k, L ^ k` as a real linear operator on
`SymMatrix ι` whenever `r(L_ℂ) < 1`. -/
noncomputable def neumannSymOp (L : SymMatrix ι →ₗ[ℝ] SymMatrix ι)
    (hL : spectralRadius ℂ (complexifySymOp L) < 1) :
    SymMatrix ι →ₗ[ℝ] SymMatrix ι where
  toFun X := ∑' k : ℕ, (L ^ k) X
  map_add' X Y := by
    have hX := summable_pow_apply_of_spectralRadius_lt_one L hL X
    have hY := summable_pow_apply_of_spectralRadius_lt_one L hL Y
    simpa only [map_add] using hX.tsum_add hY
  map_smul' r X := by
    have hX := summable_pow_apply_of_spectralRadius_lt_one L hL X
    have h1 := (hX.hasSum.const_smul r).tsum_eq
    simpa only [map_smul, RingHom.id_apply] using h1

lemma neumannSymOp_apply (L : SymMatrix ι →ₗ[ℝ] SymMatrix ι)
    (hL : spectralRadius ℂ (complexifySymOp L) < 1) (X : SymMatrix ι) :
    neumannSymOp L hL X = ∑' k : ℕ, (L ^ k) X := rfl

/-- Telescoping identity: `L (neumannSymOp L hL X) = neumannSymOp L hL X - X`. -/
theorem apply_neumannSymOp (L : SymMatrix ι →ₗ[ℝ] SymMatrix ι)
    (hL : spectralRadius ℂ (complexifySymOp L) < 1) (X : SymMatrix ι) :
    L (neumannSymOp L hL X) = neumannSymOp L hL X - X := by
  have hsum := summable_pow_apply_of_spectralRadius_lt_one L hL X
  have hmap : L (∑' k : ℕ, (L ^ k) X) = ∑' k : ℕ, (L ^ (k + 1)) X := by
    have h1 := (symOpCLM L).map_tsum hsum
    simpa [symOpCLM_apply, pow_succ'] using h1
  have hsplit := hsum.tsum_eq_zero_add
  rw [neumannSymOp_apply, hmap, hsplit]
  simp only [pow_zero, one_apply_eq_self, add_sub_cancel_left]

/-- Left inverse identity: `(1 - L) ∘ neumannSymOp L hL = 1`. -/
theorem one_sub_comp_neumannSymOp (L : SymMatrix ι →ₗ[ℝ] SymMatrix ι)
    (hL : spectralRadius ℂ (complexifySymOp L) < 1) :
    (1 - L).comp (neumannSymOp L hL) = 1 := by
  ext1 X
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, one_apply_eq_self]
  rw [apply_neumannSymOp]
  abel

/-- Right inverse identity: `neumannSymOp L hL ∘ (1 - L) = 1`. -/
theorem neumannSymOp_comp_one_sub (L : SymMatrix ι →ₗ[ℝ] SymMatrix ι)
    (hL : spectralRadius ℂ (complexifySymOp L) < 1) :
    (neumannSymOp L hL).comp (1 - L) = 1 := by
  ext1 X
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, one_apply_eq_self]
  rw [map_sub]
  have hsum := summable_pow_apply_of_spectralRadius_lt_one L hL X
  have hLx : neumannSymOp L hL (L X) = ∑' k : ℕ, (L ^ (k + 1)) X := by
    rw [neumannSymOp_apply]
    refine tsum_congr fun k ↦ ?_
    simp [pow_succ]
  rw [neumannSymOp_apply, hLx, hsum.tsum_eq_zero_add]
  simp [pow_zero]

end WithDecidableEq

end ComplexSymAndOperators

section PositiveSymOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real linear operator on `SymMatrix ι` is positive (PSD-preserving) if it
maps positive semidefinite matrices to positive semidefinite matrices. -/
def IsPosSymOp (Φ : SymMatrix ι →ₗ[ℝ] SymMatrix ι) : Prop :=
  ∀ X : SymMatrix ι, 0 ≤ X → 0 ≤ Φ X

lemma IsPosSymOp.mono {Φ : SymMatrix ι →ₗ[ℝ] SymMatrix ι} (hΦ : IsPosSymOp Φ)
    {Y X : SymMatrix ι} (hYX : Y ≤ X) : Φ Y ≤ Φ X := by
  rw [SymMatrix.le_iff] at hYX ⊢
  have h0 : 0 ≤ X - Y := by simpa [SymMatrix.nonneg_iff] using hYX
  have h1 := hΦ (X - Y) h0
  simpa [SymMatrix.nonneg_iff, map_sub] using h1

lemma IsPosSymOp.add {Φ Ψ : SymMatrix ι →ₗ[ℝ] SymMatrix ι}
    (hΦ : IsPosSymOp Φ) (hΨ : IsPosSymOp Ψ) : IsPosSymOp (Φ + Ψ) := by
  intro X hX
  rw [SymMatrix.nonneg_iff]
  exact ((SymMatrix.nonneg_iff _).mp (hΦ X hX)).add ((SymMatrix.nonneg_iff _).mp (hΨ X hX))

lemma IsPosSymOp.comp {Φ Ψ : SymMatrix ι →ₗ[ℝ] SymMatrix ι}
    (hΦ : IsPosSymOp Φ) (hΨ : IsPosSymOp Ψ) : IsPosSymOp (Φ.comp Ψ) :=
  fun X hX ↦ hΦ (Ψ X) (hΨ X hX)

lemma IsPosSymOp.pow {Φ : SymMatrix ι →ₗ[ℝ] SymMatrix ι} (hΦ : IsPosSymOp Φ) (k : ℕ) :
    IsPosSymOp (Φ ^ k) := by
  induction k with
  | zero => intro X hX; simpa using hX
  | succ k ih =>
    rw [pow_succ']
    exact hΦ.comp ih

/-- Spectral norm is bounded above by the trace norm on `SymMatrix ι`. -/
lemma spectralNorm_le_traceNorm (X : SymMatrix ι) :
    spectralNorm X.val ≤ ‖X‖ := by
  rw [spectralNorm_eq_pi_norm_eigenvalues X.isHermitian, SymMatrix.norm_eq_traceNorm, traceNorm]
  refine (pi_norm_le_iff_of_nonneg
    (Finset.sum_nonneg fun j _ ↦ abs_nonneg (X.isHermitian.eigenvalues j))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (X.isHermitian.eigenvalues j))
    (Finset.mem_univ i)

/-- If `-B ≤ A ≤ B` in Loewner order (with `0 ≤ B`), then
`‖A‖_tr ≤ card ι * ‖B‖_tr`. -/
lemma traceNorm_le_of_loewner_abs_le {A B : SymMatrix ι} (hB : 0 ≤ B)
    (hlow : -B ≤ A) (hhigh : A ≤ B) :
    ‖A‖ ≤ (Fintype.card ι : ℝ) * ‖B‖ := by
  have hBpsd : B.val.PosSemidef := (SymMatrix.nonneg_iff B).mp hB
  have hquad : ∀ v : ι → ℝ, |dotProduct v (A.val *ᵥ v)| ≤ spectralNorm B.val * (∑ i, v i ^ 2) := by
    intro v
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hhigh).2 v
    have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hlow).2 v
    simp only [star_trivial, SymMatrix.neg_val, sub_neg_eq_add,
      Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add] at h1 h2
    have hBbound : dotProduct v (B.val *ᵥ v) ≤ spectralNorm B.val * (∑ i, v i ^ 2) :=
      (le_abs_self _).trans (abs_quadForm_le_spectralNorm B.val v)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  rw [SymMatrix.norm_eq_traceNorm, traceNorm]
  calc
    ∑ i : ι, |A.isHermitian.eigenvalues i|
        ≤ ∑ _i : ι, spectralNorm B.val := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [A.isHermitian.eigenvalues_eq i]
          have hv : (∑ j : ι, (⇑(A.isHermitian.eigenvectorBasis i) j) ^ 2) = 1 := by
            have hnorm := A.isHermitian.eigenvectorBasis.orthonormal.1 i
            have hsq := EuclideanSpace.norm_sq_eq (A.isHermitian.eigenvectorBasis i)
            rw [hnorm, one_pow] at hsq
            simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
          simpa [hv] using hquad ⇑(A.isHermitian.eigenvectorBasis i)
    _ = (Fintype.card ι : ℝ) * spectralNorm B.val := by simp [nsmul_eq_mul]
    _ ≤ (Fintype.card ι : ℝ) * ‖B‖ :=
          mul_le_mul_of_nonneg_left (spectralNorm_le_traceNorm B) (Nat.cast_nonneg _)

/-- Monotone operator norm bound on `H(n)`: every PSD-preserving linear map `Φ`
satisfies `‖Φ X‖ ≤ card ι * ‖Φ I‖ * ‖X‖`. -/
theorem IsPosSymOp.norm_apply_le {Φ : SymMatrix ι →ₗ[ℝ] SymMatrix ι}
    (hΦ : IsPosSymOp Φ) (X : SymMatrix ι) :
    ‖Φ X‖ ≤ (Fintype.card ι : ℝ) * ‖Φ SymMatrix.one‖ * ‖X‖ := by
  let r : ℝ := spectralNorm X.val
  have hr : 0 ≤ r := spectralNorm_nonneg X.val
  have hhigh : Φ X ≤ r • Φ SymMatrix.one := by
    simpa [map_smul] using hΦ.mono (SymMatrix.le_spectralNorm_smul_one X)
  have hlow : -(r • Φ SymMatrix.one) ≤ Φ X := by
    simpa [map_neg, map_smul] using hΦ.mono (SymMatrix.neg_spectralNorm_smul_one_le X)
  have hone0 : (0 : SymMatrix ι) ≤ SymMatrix.one := by
    rw [SymMatrix.nonneg_iff]
    exact Matrix.PosSemidef.one
  have hB0 : 0 ≤ r • Φ SymMatrix.one := by
    rw [SymMatrix.nonneg_iff]
    exact ((SymMatrix.nonneg_iff _).mp (hΦ SymMatrix.one hone0)).smul hr
  have h1 := traceNorm_le_of_loewner_abs_le hB0 hlow hhigh
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr] at h1
  calc
    ‖Φ X‖ ≤ (Fintype.card ι : ℝ) * (r * ‖Φ SymMatrix.one‖) := h1
    _ = (Fintype.card ι : ℝ) * ‖Φ SymMatrix.one‖ * r := by ring
    _ ≤ (Fintype.card ι : ℝ) * ‖Φ SymMatrix.one‖ * ‖X‖ :=
      mul_le_mul_of_nonneg_left (spectralNorm_le_traceNorm X)
        (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

/-- For a PSD-preserving operator `Φ` on `H(n)`, `r(Φ_ℂ) < 1` iff `Φ ^ k (I) → 0`. -/
theorem IsPosSymOp.spectralRadius_lt_one_iff_tendsto_one
    {Φ : SymMatrix ι →ₗ[ℝ] SymMatrix ι} (hΦ : IsPosSymOp Φ) :
    spectralRadius ℂ (complexifySymOp Φ) < 1 ↔
      Tendsto (fun k : ℕ ↦ (Φ ^ k) SymMatrix.one) atTop (𝓝 0) := by
  rw [spectralRadius_complexifySymOp_lt_one_iff_tendsto]
  constructor
  · intro h; exact h SymMatrix.one
  · intro h X
    rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
    have hupper :
        Tendsto (fun k : ℕ ↦ (Fintype.card ι : ℝ) * ‖(Φ ^ k) SymMatrix.one‖ * ‖X‖)
          atTop (𝓝 0) := by
      simpa using (h.const_mul (Fintype.card ι : ℝ)).mul_const ‖X‖
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun k ↦ (hΦ.pow k).norm_apply_le X)

/-- Convergent series of PSD elements of `SymMatrix ι` is PSD. -/
lemma symMatrix_nonneg_of_hasSum {F : ℕ → SymMatrix ι} {S : SymMatrix ι}
    (hF : ∀ k, 0 ≤ F k) (hsum : HasSum F S) : 0 ≤ S := by
  rw [SymMatrix.nonneg_iff, ← isPSD_iff_posSemidef]
  have hval : HasSum (fun k ↦ (F k).val) S.val := by
    have hcomp := (SymMatrix.continuous_val.tendsto S).comp
      (by simpa only [HasSum, SummationFilter.unconditional_filter] using hsum)
    have hfin : ∀ s : Finset ℕ, (∑ k ∈ s, F k).val = ∑ k ∈ s, (F k).val := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        simp [Finset.sum_insert ha, ih]
    simpa only [HasSum, SummationFilter.unconditional_filter, Function.comp_def, hfin] using hcomp
  exact isPSD_of_hasSum (fun k ↦ (isPSD_iff_posSemidef _).mpr ((SymMatrix.nonneg_iff _).mp (hF k)))
    hval

/-- The Neumann inverse of a PSD-preserving operator with `r(Φ_ℂ) < 1` is itself
PSD-preserving and maps positive definite matrices to positive definite matrices. -/
theorem IsPosSymOp.neumannSymOp_isPos {Φ : SymMatrix ι →ₗ[ℝ] SymMatrix ι}
    (hΦ : IsPosSymOp Φ) (hspec : spectralRadius ℂ (complexifySymOp Φ) < 1) :
    IsPosSymOp (neumannSymOp Φ hspec) := by
  intro X hX
  exact symMatrix_nonneg_of_hasSum (fun k ↦ (hΦ.pow k) X hX)
    (summable_pow_apply_of_spectralRadius_lt_one Φ hspec X).hasSum

theorem IsPosSymOp.neumannSymOp_ge_self {Φ : SymMatrix ι →ₗ[ℝ] SymMatrix ι}
    (hΦ : IsPosSymOp Φ) (hspec : spectralRadius ℂ (complexifySymOp Φ) < 1)
    {X : SymMatrix ι} (hX : 0 ≤ X) :
    X ≤ neumannSymOp Φ hspec X := by
  have hsum := summable_pow_apply_of_spectralRadius_lt_one Φ hspec X
  have htail_sum : Summable fun k : ℕ ↦ (Φ ^ (k + 1)) X :=
    (summable_nat_add_iff 1).mpr hsum
  have htail_nonneg : 0 ≤ ∑' k : ℕ, (Φ ^ (k + 1)) X :=
    symMatrix_nonneg_of_hasSum (fun k ↦ (hΦ.pow (k + 1)) X hX) htail_sum.hasSum
  rw [neumannSymOp_apply, hsum.tsum_eq_zero_add]
  simpa [SymMatrix.le_iff, SymMatrix.nonneg_iff] using htail_nonneg

theorem IsPosSymOp.neumannSymOp_posDef {Φ : SymMatrix ι →ₗ[ℝ] SymMatrix ι}
    (hΦ : IsPosSymOp Φ) (hspec : spectralRadius ℂ (complexifySymOp Φ) < 1)
    {M : SymMatrix ι} (hM : M.val.PosDef) :
    (neumannSymOp Φ hspec M).val.PosDef := by
  have hM0 : 0 ≤ M := (SymMatrix.nonneg_iff M).mpr hM.posSemidef
  have hge := hΦ.neumannSymOp_ge_self hspec hM0
  have hdiff_psd : ((neumannSymOp Φ hspec M).val - M.val).PosSemidef := hge
  have heq : (neumannSymOp Φ hspec M).val = M.val + ((neumannSymOp Φ hspec M).val - M.val) := by
    abel
  rw [heq]
  exact hM.add_posSemidef hdiff_psd

/-- If `P > 0` and `Φ(P) ≤ r • P` with `0 ≤ r < 1` for a PSD-preserving
operator `Φ`, then `r(Φ_ℂ) < 1`. -/
theorem IsPosSymOp.spectralRadius_lt_one_of_le_smul
    {Φ : SymMatrix ι →ₗ[ℝ] SymMatrix ι} (hΦ : IsPosSymOp Φ)
    {P : SymMatrix ι} (hP : P.val.PosDef) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : Φ P ≤ r • P) :
    spectralRadius ℂ (complexifySymOp Φ) < 1 := by
  obtain ⟨c₁, _, hc₁, _, hlow, _⟩ := posDef_exists_bounds hP
  have hiter : ∀ k : ℕ, (Φ ^ k) P ≤ r ^ k • P := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      calc
        Φ ((Φ ^ k) P) ≤ Φ (r ^ k • P) := hΦ.mono ih
        _ = r ^ k • Φ P := map_smul Φ (r ^ k) P
        _ ≤ r ^ k • (r • P) := by
          rw [SymMatrix.le_iff] at hstep ⊢
          have heq : r ^ k • (r • P).val - r ^ k • (Φ P).val =
              r ^ k • ((r • P).val - (Φ P).val) := by rw [smul_sub]
          change (r ^ k • (r • P).val - r ^ k • (Φ P).val).PosSemidef
          rw [heq]
          exact hstep.smul (pow_nonneg hr0 k)
        _ = r ^ (k + 1) • P := by rw [smul_smul, pow_succ]
  have hI_le_P : SymMatrix.one ≤ c₁⁻¹ • P := by
    rw [SymMatrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(isHermitian_smul_real P.isHermitian _).sub Matrix.isHermitian_one, fun v ↦ ?_⟩
    simp only [star_trivial, SymMatrix.smul_val, SymMatrix.one_val, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hdot : dotProduct v v = ∑ i : ι, v i ^ 2 := by simp [dotProduct, pow_two]
    have hmul := mul_le_mul_of_nonneg_left (hlow v) (inv_nonneg.mpr hc₁.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul] at hmul
    rw [hdot]
    linarith
  have hI_nonneg : (0 : SymMatrix ι) ≤ SymMatrix.one := by
    rw [SymMatrix.nonneg_iff]; exact Matrix.PosSemidef.one
  rw [hΦ.spectralRadius_lt_one_iff_tendsto_one, tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Tendsto (fun k : ℕ ↦ (c₁⁻¹ * ‖P‖) * r ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (c₁⁻¹ * ‖P‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun k ↦ ?_)
  have hk_nonneg : 0 ≤ (Φ ^ k) SymMatrix.one := (hΦ.pow k) SymMatrix.one hI_nonneg
  have hk_le : (Φ ^ k) SymMatrix.one ≤ (c₁⁻¹ * r ^ k) • P := by
    calc
      (Φ ^ k) SymMatrix.one ≤ (Φ ^ k) (c₁⁻¹ • P) := (hΦ.pow k).mono hI_le_P
      _ = c₁⁻¹ • (Φ ^ k) P := map_smul _ _ _
      _ ≤ c₁⁻¹ • (r ^ k • P) := by
        rw [SymMatrix.le_iff]
        have heq : c₁⁻¹ • (r ^ k • P).val - c₁⁻¹ • ((Φ ^ k) P).val =
            c₁⁻¹ • ((r ^ k • P).val - ((Φ ^ k) P).val) := by rw [smul_sub]
        change (c₁⁻¹ • (r ^ k • P).val - c₁⁻¹ • ((Φ ^ k) P).val).PosSemidef
        rw [heq]
        exact (hiter k).smul (inv_nonneg.mpr hc₁.le)
      _ = (c₁⁻¹ * r ^ k) • P := by rw [smul_smul]
  have hP0 : 0 ≤ P := (SymMatrix.nonneg_iff P).mpr hP.posSemidef
  have hdiff_psd : (((c₁⁻¹ * r ^ k) • P).val - ((Φ ^ k) SymMatrix.one).val).PosSemidef := hk_le
  have htr_diff : 0 ≤ (((c₁⁻¹ * r ^ k) • P).val - ((Φ ^ k) SymMatrix.one).val).trace :=
    hdiff_psd.trace_nonneg
  have htr_lhs : ‖(Φ ^ k) SymMatrix.one‖ = ((Φ ^ k) SymMatrix.one).val.trace :=
    traceNorm_eq_trace_of_posSemidef ((SymMatrix.nonneg_iff _).mp hk_nonneg)
  have htr_P : ‖P‖ = P.val.trace :=
    traceNorm_eq_trace_of_posSemidef hP.posSemidef
  rw [htr_lhs, htr_P]
  simp only [SymMatrix.smul_val, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at htr_diff
  linarith

/-- If `P > 0` and `P - Φ(P) > 0`, then `Φ(P) ≤ (1 - δ) • P` for some `0 < δ < 1`. -/
lemma exists_contraction_of_posDef_sub
    {Φ : SymMatrix ι →ₗ[ℝ] SymMatrix ι} {P : SymMatrix ι}
    (hP : P.val.PosDef) (hsub : (P - Φ P).val.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Φ P ≤ (1 - δ) • P := by
  obtain ⟨_, c₂, _, hc₂, _, hupper⟩ := posDef_exists_bounds hP
  obtain ⟨c₃, _, hc₃, _, hlow, _⟩ := posDef_exists_bounds hsub
  let δ : ℝ := min (1 / 2) (c₃ / c₂)
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hc₃ hc₂)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_le : δ ≤ c₃ / c₂ := min_le_right _ _
  refine ⟨δ, hδ0, hδ1, ?_⟩
  rw [SymMatrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_smul_real P.isHermitian _).sub (Φ P).isHermitian, fun v ↦ ?_⟩
  simp only [star_trivial, SymMatrix.smul_val, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have h1 := hlow v
  simp only [SymMatrix.sub_val, Matrix.sub_mulVec, dotProduct_sub] at h1
  have h2 := hupper v
  have h3 : δ * dotProduct v (P.val *ᵥ v) ≤ c₃ * (∑ i : ι, v i ^ 2) := by
    have hP0 : 0 ≤ dotProduct v (P.val *ᵥ v) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP.posSemidef).2 v
    calc
      δ * dotProduct v (P.val *ᵥ v) ≤ (c₃ / c₂) * dotProduct v (P.val *ᵥ v) :=
        mul_le_mul_of_nonneg_right hδ_le hP0
      _ ≤ (c₃ / c₂) * (c₂ * ∑ i : ι, v i ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hc₃.le hc₂.le)
      _ = c₃ * ∑ i : ι, v i ^ 2 := by field_simp [hc₂.ne']
  linarith

/-- Four-way equivalence characterizing `r(Φ_ℂ) < 1` for any PSD-preserving
operator `Φ` on `H(n)`. -/
theorem IsPosSymOp.tfae_stability {Φ : SymMatrix ι →ₗ[ℝ] SymMatrix ι}
    (hΦ : IsPosSymOp Φ) :
    List.TFAE
      [ spectralRadius ℂ (complexifySymOp Φ) < 1,
        Tendsto (fun k : ℕ ↦ (Φ ^ k) SymMatrix.one) atTop (𝓝 0),
        ∃ P : SymMatrix ι, P.val.PosDef ∧ (P - Φ P).val.PosDef,
        ∀ M : SymMatrix ι, M.val.PosDef → ∃ P : SymMatrix ι, P.val.PosDef ∧ P - Φ P = M ] := by
  tfae_have 1 ↔ 2 := hΦ.spectralRadius_lt_one_iff_tendsto_one
  tfae_have 1 → 4 := by
    intro hspec M hM
    refine ⟨neumannSymOp Φ hspec M, hΦ.neumannSymOp_posDef hspec hM, ?_⟩
    calc
      neumannSymOp Φ hspec M - Φ (neumannSymOp Φ hspec M)
          = neumannSymOp Φ hspec M - (neumannSymOp Φ hspec M - M) := by rw [apply_neumannSymOp]
      _ = M := by abel
  tfae_have 4 → 3 := by
    intro h
    obtain ⟨P, hP, hEq⟩ := h SymMatrix.one Matrix.PosDef.one
    exact ⟨P, hP, by simpa [hEq] using Matrix.PosDef.one (n := ι) (R := ℝ)⟩
  tfae_have 3 → 1 := by
    rintro ⟨P, hP, hsub⟩
    obtain ⟨δ, hδ0, hδ1, hstep⟩ := exists_contraction_of_posDef_sub hP hsub
    exact hΦ.spectralRadius_lt_one_of_le_smul hP (by linarith) (by linarith) hstep
  tfae_finish

/-- **Abou-Kandil Perturbed Stein Theorem** (Theorem 6.8.1 of Abou-Kandil et al.
[45], used for `(iv) ↔ (vi)` in Theorem 2 of Poulsen, Davis & Gravagne 2019):
For any two PSD-preserving linear operators `L, PiOp : H(n) → H(n)`, there exists
`P > 0` with `(L + PiOp)(P) < P` if and only if `r(L) < 1` and
`r((I - L)⁻¹ PiOp) < 1`. -/
theorem abouKandil_perturbed_stein_iff
    {L PiOp : SymMatrix ι →ₗ[ℝ] SymMatrix ι}
    (hL : IsPosSymOp L) (hPi : IsPosSymOp PiOp) :
    (∃ P : SymMatrix ι, P.val.PosDef ∧ (P - (L + PiOp) P).val.PosDef) ↔
      (∃ hLspec : spectralRadius ℂ (complexifySymOp L) < 1,
        spectralRadius ℂ (complexifySymOp ((neumannSymOp L hLspec).comp PiOp)) < 1) := by
  constructor
  · rintro ⟨P, hP, hsub⟩
    have hP0 : 0 ≤ P := (SymMatrix.nonneg_iff P).mpr hP.posSemidef
    have hPiP0 : 0 ≤ PiOp P := hPi P hP0
    have hLP0 : 0 ≤ L P := hL P hP0
    have hsubL : (P - L P).val.PosDef := by
      have heq : (P - L P).val = (P - (L + PiOp) P).val + (PiOp P).val := by
        simp only [SymMatrix.sub_val, LinearMap.add_apply, SymMatrix.add_val]
        abel
      rw [heq]
      exact hsub.add_posSemidef ((SymMatrix.nonneg_iff _).mp hPiP0)
    obtain ⟨δ₀, hδ₀0, hδ₀1, hstepL⟩ := exists_contraction_of_posDef_sub hP hsubL
    have hLspec : spectralRadius ℂ (complexifySymOp L) < 1 :=
      hL.spectralRadius_lt_one_of_le_smul hP (by linarith) (by linarith) hstepL
    refine ⟨hLspec, ?_⟩
    obtain ⟨δ, hδ0, hδ1, hstep⟩ := exists_contraction_of_posDef_sub hP hsub
    have hPi_le : PiOp P ≤ (1 - δ) • (P - L P) := by
      rw [SymMatrix.le_iff] at hstep ⊢
      have h1 : ((1 - δ) • P - (L + PiOp) P).val.PosSemidef := hstep
      have h2 : (δ • L P).val.PosSemidef :=
        ((SymMatrix.nonneg_iff _).mp hLP0).smul hδ0.le
      have heq : ((1 - δ) • (P - L P) - PiOp P).val =
          ((1 - δ) • P - (L + PiOp) P).val + (δ • L P).val := by
        simp only [SymMatrix.sub_val, SymMatrix.smul_val, LinearMap.add_apply,
          SymMatrix.add_val, sub_smul, smul_sub, one_smul]
        abel
      change (((1 - δ) • (P - L P) - PiOp P).val).PosSemidef
      rw [heq]
      exact h1.add h2
    let R := neumannSymOp L hLspec
    have hR : IsPosSymOp R := hL.neumannSymOp_isPos hLspec
    have hRP_eq : R (P - L P) = P := by
      have h := LinearMap.congr_fun (neumannSymOp_comp_one_sub L hLspec) P
      simpa [R] using h
    have hK_step : (R.comp PiOp) P ≤ (1 - δ) • P := by
      calc
        R (PiOp P) ≤ R ((1 - δ) • (P - L P)) := hR.mono hPi_le
        _ = (1 - δ) • R (P - L P) := map_smul R (1 - δ) (P - L P)
        _ = (1 - δ) • P := by rw [hRP_eq]
    exact (hR.comp hPi).spectralRadius_lt_one_of_le_smul hP (by linarith) (by linarith) hK_step
  · rintro ⟨hLspec, hKspec⟩
    let R := neumannSymOp L hLspec
    let K := R.comp PiOp
    have hR : IsPosSymOp R := hL.neumannSymOp_isPos hLspec
    have hK : IsPosSymOp K := hR.comp hPi
    let R₀ : SymMatrix ι := R SymMatrix.one
    have hR₀ : R₀.val.PosDef := hL.neumannSymOp_posDef hLspec Matrix.PosDef.one
    let P : SymMatrix ι := neumannSymOp K hKspec R₀
    have hP : P.val.PosDef := hK.neumannSymOp_posDef hKspec hR₀
    have hP_eq : P - K P = R₀ := by
      have h := apply_neumannSymOp K hKspec R₀
      calc
        P - K P = P - (P - R₀) := by rw [h]
        _ = R₀ := by abel
    have hR_eq : R (PiOp P + SymMatrix.one) = P := by
      rw [map_add]
      change K P + R₀ = P
      calc
        K P + R₀ = K P + (P - K P) := by rw [hP_eq]
        _ = P := by abel
    have hLyap : P - (L + PiOp) P = SymMatrix.one := by
      have h1 := congrArg (fun Z : SymMatrix ι ↦ (1 - L) Z) hR_eq
      have hleft : (1 - L) (R (PiOp P + SymMatrix.one)) = PiOp P + SymMatrix.one :=
        LinearMap.congr_fun (one_sub_comp_neumannSymOp L hLspec) (PiOp P + SymMatrix.one)
      rw [hleft] at h1
      simp only [LinearMap.sub_apply, one_apply_eq_self] at h1
      calc
        P - (L + PiOp) P = (P - L P) - PiOp P := by simp only [LinearMap.add_apply]; abel
        _ = (PiOp P + SymMatrix.one) - PiOp P := by rw [← h1]
        _ = SymMatrix.one := by abel
    have hLyap_val : (P - (L + PiOp) P).val = (1 : Matrix ι ι ℝ) := by
      rw [hLyap]; rfl
    exact ⟨P, hP, by rw [hLyap_val]; exact Matrix.PosDef.one⟩

end PositiveSymOperators

section FrobeniusAdjointSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bilinear trace pairing on `ComplexSym ι`: `B(M, N) = ∑ i j, M(i, j) * N(i, j)`. -/
def complexSymTracePairing (M N : ComplexSym ι) : ℂ :=
  ∑ i : ι, ∑ j : ι, M.val (i, j) * N.val (i, j)

omit [DecidableEq ι] in
lemma complexSymTracePairing_ofSym (X Y : SymMatrix ι) :
    complexSymTracePairing (ComplexSym.ofSym X) (ComplexSym.ofSym Y) =
      ((X.val * Y.val).trace : ℂ) := by
  have hY : Y.val.transpose = Y.val := (isHermitian_iff_transpose_eq Y.val).mp Y.isHermitian
  simp only [complexSymTracePairing, ComplexSym.ofSym, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.trace, Matrix.diag, Matrix.mul_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hji : Y.val j i = Y.val i j := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hY
  rw [hji]

omit [DecidableEq ι] in
lemma complexSymTracePairing_bilinear :
    (∀ M₁ M₂ N : ComplexSym ι,
      complexSymTracePairing (M₁ + M₂) N =
        complexSymTracePairing M₁ N + complexSymTracePairing M₂ N) ∧
    (∀ (c : ℂ) (M N : ComplexSym ι),
      complexSymTracePairing (c • M) N = c * complexSymTracePairing M N) ∧
    (∀ M N₁ N₂ : ComplexSym ι,
      complexSymTracePairing M (N₁ + N₂) =
        complexSymTracePairing M N₁ + complexSymTracePairing M N₂) ∧
    (∀ (c : ℂ) (M N : ComplexSym ι),
      complexSymTracePairing M (c • N) = c * complexSymTracePairing M N) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M₁ M₂ N
    simp only [complexSymTracePairing, ComplexSym.add_val, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
  · intro c M N
    simp only [complexSymTracePairing, ComplexSym.smul_val, Pi.smul_apply, smul_eq_mul,
      mul_assoc, ← Finset.mul_sum]
  · intro M N₁ N₂
    simp only [complexSymTracePairing, ComplexSym.add_val, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
  · intro c M N
    simp only [complexSymTracePairing, ComplexSym.smul_val, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The complex symmetric trace pairing is nondegenerate. -/
lemma complexSymTracePairing_nondegenerate {M : ComplexSym ι}
    (hM : ∀ N : ComplexSym ι, complexSymTracePairing M N = 0) : M = 0 := by
  ext ⟨i, j⟩
  let E : ComplexSym ι :=
    ⟨fun p ↦ (if p = (i, j) then (1 : ℂ) else 0) + (if p = (j, i) then 1 else 0), by
      intro a b
      have h1 : ((b, a) = (i, j)) ↔ ((a, b) = (j, i)) := by simp [Prod.mk.injEq, and_comm]
      have h2 : ((b, a) = (j, i)) ↔ ((a, b) = (i, j)) := by simp [Prod.mk.injEq, and_comm]
      simp only [h1, h2]
      ring⟩
  have hE := hM E
  have hcalc : complexSymTracePairing M E = 2 * M.val (i, j) := by
    simp only [complexSymTracePairing, E]
    have hsplit :
        (∑ a : ι, ∑ b : ι, M.val (a, b) *
          ((if (a, b) = (i, j) then (1 : ℂ) else 0) + (if (a, b) = (j, i) then 1 else 0))) =
        (∑ a : ι, ∑ b : ι, M.val (a, b) * (if (a, b) = (i, j) then (1 : ℂ) else 0)) +
        (∑ a : ι, ∑ b : ι, M.val (a, b) * (if (a, b) = (j, i) then (1 : ℂ) else 0)) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hsplit]
    have hsum1 :
        (∑ a : ι, ∑ b : ι, M.val (a, b) * (if (a, b) = (i, j) then (1 : ℂ) else 0)) =
          M.val (i, j) := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [ha]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hsum2 :
        (∑ a : ι, ∑ b : ι, M.val (a, b) * (if (a, b) = (j, i) then (1 : ℂ) else 0)) =
          M.val (j, i) := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [ha]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum1, hsum2, M.symm i j, two_mul]
  rw [hcalc] at hE
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  simpa using (mul_eq_zero.mp hE).resolve_left h2

omit [DecidableEq ι] in
lemma complexSymTracePairing_adjoint
    {S Sadj : SymMatrix ι →ₗ[ℝ] SymMatrix ι}
    (hadj : ∀ Q X : SymMatrix ι, ((S Q).val * X.val).trace = (Q.val * (Sadj X).val).trace)
    (M N : ComplexSym ι) :
    complexSymTracePairing (complexifySymOp S M) N =
      complexSymTracePairing M (complexifySymOp Sadj N) := by
  have hb := complexSymTracePairing_bilinear (ι := ι)
  have hreal : ∀ X Y : SymMatrix ι,
      complexSymTracePairing (ComplexSym.ofSym (S X)) (ComplexSym.ofSym Y) =
        complexSymTracePairing (ComplexSym.ofSym X) (ComplexSym.ofSym (Sadj Y)) := by
    intro X Y
    rw [complexSymTracePairing_ofSym, complexSymTracePairing_ofSym, hadj X Y]
  conv_lhs =>
    rw [ComplexSym.eq_ofSym_rePart_add_I_smul_imPart N, complexifySymOp_apply]
  conv_rhs =>
    rw [ComplexSym.eq_ofSym_rePart_add_I_smul_imPart M, complexifySymOp_apply]
  simp only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, hreal]

/-- In a finite-dimensional complex normed space, `z ∈ spectrum ℂ T` iff
`z • 1 - T` is not injective. -/
lemma mem_spectrum_clm_iff_not_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →L[ℂ] E) (z : ℂ) :
    z ∈ spectrum ℂ T ↔ ¬ Function.Injective ((z • (1 : E →L[ℂ] E) - T) : E → E) := by
  rw [spectrum.mem_iff]
  change ¬ IsUnit (z • (1 : E →L[ℂ] E) - T) ↔ _
  constructor
  · intro hnot hinj
    apply hnot
    let f : E →ₗ[ℂ] E := (z • (1 : E →L[ℂ] E) - T).toLinearMap
    have hbij : Function.Bijective f :=
      ⟨hinj, LinearMap.surjective_of_injective hinj⟩
    let e : E ≃ₗ[ℂ] E := LinearEquiv.ofBijective f hbij
    let invCLM : E →L[ℂ] E :=
      { e.symm.toLinearMap with cont := e.symm.toLinearMap.continuous_of_finiteDimensional }
    refine isUnit_iff_exists.mpr ⟨invCLM, ?_, ?_⟩
    · ext x
      exact e.apply_symm_apply x
    · ext x
      exact e.symm_apply_apply x
  · intro hnot hu
    apply hnot
    obtain ⟨u, hu⟩ := hu
    intro x y hxy
    have hu' : ∀ v : E, (u : E →L[ℂ] E) v = ((z • (1 : E →L[ℂ] E) - T) : E → E) v :=
      fun v ↦ congrArg (fun f : E →L[ℂ] E ↦ f v) hu
    have h := congrArg (fun v ↦ (u⁻¹ : (E →L[ℂ] E)ˣ).val v) hxy
    rw [← hu' x, ← hu' y] at h
    have hl : (u⁻¹ : (E →L[ℂ] E)ˣ).val * (u : E →L[ℂ] E) = 1 := by
      exact_mod_cast Units.inv_mul u
    change ((u⁻¹ : (E →L[ℂ] E)ˣ).val * (u : E →L[ℂ] E)) x =
      ((u⁻¹ : (E →L[ℂ] E)ˣ).val * (u : E →L[ℂ] E)) y at h
    rw [hl] at h
    exact h

/-- Frobenius adjoint operators on `H(n)` have identical complex spectra. -/
theorem spectrum_complexifySymOp_eq_of_adjoint
    {S Sadj : SymMatrix ι →ₗ[ℝ] SymMatrix ι}
    (hadj : ∀ Q X : SymMatrix ι, ((S Q).val * X.val).trace = (Q.val * (Sadj X).val).trace) :
    spectrum ℂ (complexifySymOp S) = spectrum ℂ (complexifySymOp Sadj) := by
  have hsub : ∀ {A B : SymMatrix ι →ₗ[ℝ] SymMatrix ι},
      (∀ Q X : SymMatrix ι, ((A Q).val * X.val).trace = (Q.val * (B X).val).trace) →
      spectrum ℂ (complexifySymOp A) ⊆ spectrum ℂ (complexifySymOp B) := by
    intro A B hAB z hz
    rw [mem_spectrum_clm_iff_not_injective] at hz ⊢
    -- Pairing induces linear equivalence `ComplexSym ι ≃ₗ[ℂ] Dual ℂ (ComplexSym ι)`
    let Φ : ComplexSym ι →ₗ[ℂ] Module.Dual ℂ (ComplexSym ι) :=
      { toFun := fun N ↦
          { toFun := fun M ↦ complexSymTracePairing M N
            map_add' := fun M₁ M₂ ↦ complexSymTracePairing_bilinear.1 M₁ M₂ N
            map_smul' := fun c M ↦ complexSymTracePairing_bilinear.2.1 c M N }
        map_add' := fun N₁ N₂ ↦ by
          ext M; exact complexSymTracePairing_bilinear.2.2.1 M N₁ N₂
        map_smul' := fun c N ↦ by
          ext M; exact complexSymTracePairing_bilinear.2.2.2 c M N }
    have hΦ_inj : Function.Injective Φ := by
      intro N₁ N₂ h
      have hdiff : ∀ M, complexSymTracePairing M (N₁ - N₂) = 0 := by
        intro M
        have h1 : Φ N₁ M = Φ N₂ M := congrArg (fun f : Module.Dual ℂ (ComplexSym ι) ↦ f M) h
        have hsub' : complexSymTracePairing M (N₁ - N₂) =
            complexSymTracePairing M N₁ - complexSymTracePairing M N₂ := by
          have := complexSymTracePairing_bilinear.2.2.1 M (N₁ - N₂) N₂
          simp only [sub_add_cancel] at this
          linear_combination -this
        rw [hsub']
        exact sub_eq_zero.mpr h1
      have hsym : ∀ M, complexSymTracePairing (N₁ - N₂) M = 0 := by
        intro M
        have hcomm : complexSymTracePairing (N₁ - N₂) M = complexSymTracePairing M (N₁ - N₂) := by
          simp only [complexSymTracePairing]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [hcomm]
        exact hdiff M
      exact sub_eq_zero.mp (complexSymTracePairing_nondegenerate hsym)
    have hΦ_surj : Function.Surjective Φ := by
      have hfin : Module.finrank ℂ (ComplexSym ι) =
          Module.finrank ℂ (Module.Dual ℂ (ComplexSym ι)) :=
        (Subspace.dual_finrank_eq (K := ℂ) (V := ComplexSym ι)).symm
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hΦ_inj
    -- Since `z•1 - A_C` is not injective, it is not surjective, so its range is a proper subspace
    let TA : ComplexSym ι →ₗ[ℂ] ComplexSym ι :=
      (z • (1 : ComplexSym ι →L[ℂ] ComplexSym ι) - complexifySymOp A).toLinearMap
    let TB : ComplexSym ι →ₗ[ℂ] ComplexSym ι :=
      (z • (1 : ComplexSym ι →L[ℂ] ComplexSym ι) - complexifySymOp B).toLinearMap
    have hnot_surj : ¬ Function.Surjective TA := fun hs ↦
      hz ((LinearMap.injective_iff_surjective (f := TA)).mpr hs)
    have hne_top : LinearMap.range TA ≠ ⊤ := by
      intro htop
      exact hnot_surj (LinearMap.range_eq_top.mp htop)
    obtain ⟨φ, hφ_ne, hφ_ker⟩ :=
      (LinearMap.range TA).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne_top)
    obtain ⟨N, hN⟩ := hΦ_surj φ
    have hN_ne : N ≠ 0 := by
      intro h0
      apply hφ_ne
      rw [← hN, h0, map_zero]
    have hTB_N : TB N = 0 := by
      have hpair : ∀ M : ComplexSym ι, complexSymTracePairing M (TB N) = 0 := by
        intro M
        have hadj_z : complexSymTracePairing (TA M) N = complexSymTracePairing M (TB N) := by
          have hb := complexSymTracePairing_bilinear (ι := ι)
          have hsub_l : ∀ U V W : ComplexSym ι, complexSymTracePairing (U - V) W =
              complexSymTracePairing U W - complexSymTracePairing V W := by
            intro U V W
            have := hb.1 (U - V) V W
            simp only [sub_add_cancel] at this
            linear_combination -this
          have hsub_r : ∀ U V W : ComplexSym ι, complexSymTracePairing U (V - W) =
              complexSymTracePairing U V - complexSymTracePairing U W := by
            intro U V W
            have := hb.2.2.1 U (V - W) W
            simp only [sub_add_cancel] at this
            linear_combination -this
          change complexSymTracePairing (z • M - complexifySymOp A M) N =
            complexSymTracePairing M (z • N - complexifySymOp B N)
          rw [hsub_l, hsub_r, hb.2.1, hb.2.2.2, complexSymTracePairing_adjoint hAB]
        rw [← hadj_z]
        have hmem : TA M ∈ LinearMap.range TA := ⟨M, rfl⟩
        have hker := hφ_ker hmem
        rw [LinearMap.mem_ker, ← hN] at hker
        exact hker
      have hcomm : ∀ M, complexSymTracePairing (TB N) M = 0 := by
        intro M
        have hc : complexSymTracePairing (TB N) M = complexSymTracePairing M (TB N) := by
          simp only [complexSymTracePairing]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _; ring
        rw [hc]
        exact hpair M
      exact complexSymTracePairing_nondegenerate hcomm
    intro hB_inj
    exact hN_ne (hB_inj (by simpa [TB] using hTB_N))
  refine Set.Subset.antisymm (hsub hadj) (hsub fun Q X ↦ ?_)
  have h1 := hadj X Q
  rw [Matrix.trace_mul_comm (S X).val Q.val, Matrix.trace_mul_comm X.val (Sadj Q).val] at h1
  exact h1.symm

end FrobeniusAdjointSpectrum

section SteinOperatorAndMatrixSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Complexification of a real square matrix as a continuous linear operator on
`EuclideanSpace ℂ ι`. -/
noncomputable def matrixComplexCLM (A : Matrix ι ι ℝ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A.map Complex.ofReal)

/-- The spectrum of `matrixComplexCLM A` coincides with the spectrum of the
complex matrix `A.map Complex.ofReal`. -/
theorem spectrum_matrixComplexCLM (A : Matrix ι ι ℝ) :
    spectrum ℂ (matrixComplexCLM A) = spectrum ℂ (A.map Complex.ofReal) := by
  exact AlgEquiv.spectrum_eq
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv (A.map Complex.ofReal)

@[simp]
lemma matrixComplexCLM_one : matrixComplexCLM (1 : Matrix ι ι ℝ) = 1 := by
  have h : ((1 : Matrix ι ι ℝ).map Complex.ofReal) = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  simp [matrixComplexCLM, h]

@[simp]
lemma matrixComplexCLM_add (A B : Matrix ι ι ℝ) :
    matrixComplexCLM (A + B) = matrixComplexCLM A + matrixComplexCLM B := by
  have h : (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by
    ext i j; simp
  simp [matrixComplexCLM, h]

@[simp]
lemma matrixComplexCLM_smul (γ : ℝ) (A : Matrix ι ι ℝ) :
    matrixComplexCLM (γ • A) = (γ : ℂ) • matrixComplexCLM A := by
  have h : (γ • A).map Complex.ofReal = (γ : ℂ) • A.map Complex.ofReal := by
    ext i j; simp
  rw [matrixComplexCLM, h, map_smul]
  rfl

@[simp]
lemma matrixComplexCLM_mul (A B : Matrix ι ι ℝ) :
    matrixComplexCLM (A * B) = matrixComplexCLM A * matrixComplexCLM B := by
  have h : (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply]
  simp [matrixComplexCLM, h]

@[simp]
lemma matrixComplexCLM_pow (A : Matrix ι ι ℝ) (k : ℕ) :
    matrixComplexCLM (A ^ k) = (matrixComplexCLM A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, matrixComplexCLM_mul, ih]

/-- For a real matrix `A`, its real spectral norm equals the norm of its
complexification `matrixComplexCLM A` up to a universal factor of `2` (in fact
they are equal, and the two-sided bound suffices for Gelfand radii). -/
lemma spectralNorm_le_norm_matrixComplexCLM (A : Matrix ι ι ℝ) :
    spectralNorm A ≤ ‖matrixComplexCLM A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let xc : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ (x.ofLp i : ℂ))
  have hnorm_x : ‖xc‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [xc]
  have hnorm_Ax :
      ‖matrixComplexCLM A xc‖ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hmul : (matrixComplexCLM A xc).ofLp i =
        ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A x).ofLp i : ℂ) := by
      simp [matrixComplexCLM, xc, Matrix.mulVec, dotProduct]
    rw [hmul, Complex.norm_real]
  rw [← hnorm_Ax, ← hnorm_x]
  exact (matrixComplexCLM A).le_opNorm xc

lemma norm_matrixComplexCLM_le_two_mul_spectralNorm (A : Matrix ι ι ℝ) :
    ‖matrixComplexCLM A‖ ≤ 2 * spectralNorm A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (spectralNorm_nonneg A))
    fun z ↦ ?_
  let xr : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (z.ofLp i).re)
  let xi : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (z.ofLp i).im)
  have hxr : ‖xr‖ ≤ ‖z‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hre : |(z.ofLp i).re| ≤ ‖z.ofLp i‖ := Complex.abs_re_le_norm _
    have h1 : ‖xr.ofLp i‖ = |(z.ofLp i).re| := by simp [xr]
    rw [h1]
    nlinarith [abs_nonneg (z.ofLp i).re, norm_nonneg (z.ofLp i)]
  have hxi : ‖xi‖ ≤ ‖z‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have him : |(z.ofLp i).im| ≤ ‖z.ofLp i‖ := Complex.abs_im_le_norm _
    have h1 : ‖xi.ofLp i‖ = |(z.ofLp i).im| := by simp [xi]
    rw [h1]
    nlinarith [abs_nonneg (z.ofLp i).im, norm_nonneg (z.ofLp i)]
  have hsplit : ‖matrixComplexCLM A z‖ ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A xr‖ +
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A xi‖ := by
    have hsq :
        ‖matrixComplexCLM A z‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A xr‖ ^ 2 +
            ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A xi‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hre_i : ((matrixComplexCLM A z).ofLp i).re =
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A xr).ofLp i := by
        simp [matrixComplexCLM, xr, Matrix.mulVec, dotProduct]
      have him_i : ((matrixComplexCLM A z).ofLp i).im =
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A xi).ofLp i := by
        simp [matrixComplexCLM, xi, Matrix.mulVec, dotProduct]
      rw [Complex.sq_norm, Complex.normSq_apply, hre_i, him_i]
      simp only [Real.norm_eq_abs, pow_two, abs_mul_abs_self]
    nlinarith [norm_nonneg (matrixComplexCLM A z),
      norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A xr),
      norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A xi)]
  calc
    ‖matrixComplexCLM A z‖
        ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A xr‖ +
            ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A xi‖ := hsplit
    _ ≤ spectralNorm A * ‖xr‖ + spectralNorm A * ‖xi‖ :=
        add_le_add ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A).le_opNorm xr)
          ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A).le_opNorm xi)
    _ ≤ spectralNorm A * ‖z‖ + spectralNorm A * ‖z‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hxr (spectralNorm_nonneg A))
          (mul_le_mul_of_nonneg_left hxi (spectralNorm_nonneg A))
    _ = 2 * spectralNorm A * ‖z‖ := by ring

/-- The C*-identity `‖Fᵀ F‖_op = ‖F‖_op²` for `spectralNorm`. -/
lemma spectralNorm_transpose_mul_self (F : Matrix ι ι ℝ) :
    spectralNorm (F.transpose * F) = spectralNorm F * spectralNorm F := by
  let _ := Matrix.instL2OpNormedAddCommGroup (m := ι) (n := ι) (𝕜 := ℝ)
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (m := ι) (n := ι) (𝕜 := ℝ) F
  simpa [spectralNorm, Matrix.l2_opNorm_toEuclideanCLM, ← map_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Discrete Stein congruence operator `ℒ_F(P) = Fᵀ P F` on `SymMatrix ι`. -/
def steinStepOp (F : Matrix ι ι ℝ) : SymMatrix ι →ₗ[ℝ] SymMatrix ι where
  toFun X :=
    ⟨F.transpose * X.val * F, by
      rw [isHermitian_iff_transpose_eq]
      have hX := (isHermitian_iff_transpose_eq X.val).mp X.isHermitian
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX,
        Matrix.mul_assoc]⟩
  map_add' X Y := by ext i j; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by ext i j; simp

@[simp]
lemma steinStepOp_val (F : Matrix ι ι ℝ) (X : SymMatrix ι) :
    (steinStepOp F X).val = F.transpose * X.val * F := rfl

lemma steinStepOp_isPos (F : Matrix ι ι ℝ) : IsPosSymOp (steinStepOp F) := by
  intro X hX
  rw [SymMatrix.nonneg_iff, ← isPSD_iff_posSemidef] at hX ⊢
  exact isPSD_conjTranspose_mul_self hX

lemma steinStepOp_pow_val (F : Matrix ι ι ℝ) (k : ℕ) (X : SymMatrix ι) :
    ((steinStepOp F ^ k) X).val = F.transpose ^ k * X.val * F ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, steinStepOp_val, ih, pow_succ', pow_succ]
    simp only [Matrix.mul_assoc]

/-- The Stein operator `ℒ_F(P) = Fᵀ P F` has spectral radius `< 1` iff
`r(F) < 1`. -/
theorem spectralRadius_steinStepOp_lt_one_iff (F : Matrix ι ι ℝ) :
    spectralRadius ℂ (complexifySymOp (steinStepOp F)) < 1 ↔
      spectralRadius ℂ (matrixComplexCLM F) < 1 := by
  rw [(steinStepOp_isPos F).spectralRadius_lt_one_iff_tendsto_one,
    spectralRadius_lt_one_iff_gelfandRadius_lt_one,
    gelfandRadius_lt_one_iff_tendsto_pow_zero,
    tendsto_zero_iff_norm_tendsto_zero (f := fun k : ℕ ↦ (steinStepOp F ^ k) SymMatrix.one),
    tendsto_zero_iff_norm_tendsto_zero (f := fun k : ℕ ↦ (matrixComplexCLM F) ^ k)]
  have hFk_val : ∀ k : ℕ, ((steinStepOp F ^ k) SymMatrix.one).val = (F ^ k).transpose * F ^ k := by
    intro k
    rw [steinStepOp_pow_val, SymMatrix.one_val, Matrix.mul_one]
    have htr : F.transpose ^ k = (F ^ k).transpose := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ', Matrix.transpose_mul, ih]
    rw [htr]
  have hFk_psd : ∀ k : ℕ, ((F ^ k).transpose * F ^ k).PosSemidef := fun k ↦ by
    rw [← hFk_val k]
    exact (SymMatrix.nonneg_iff _).mp
      (((steinStepOp_isPos F).pow k) SymMatrix.one
        ((SymMatrix.nonneg_iff _).mpr Matrix.PosSemidef.one))
  have hnorm_sq_le : ∀ k : ℕ,
      spectralNorm (F ^ k) ^ 2 ≤ ‖(steinStepOp F ^ k) SymMatrix.one‖ := by
    intro k
    have h1 : spectralNorm ((F ^ k).transpose * F ^ k) ≤
        ((F ^ k).transpose * F ^ k).trace :=
      spectralNorm_le_trace_of_posSemidef (hFk_psd k)
    rw [spectralNorm_transpose_mul_self, ← pow_two] at h1
    have h2 : ‖(steinStepOp F ^ k) SymMatrix.one‖ = ((F ^ k).transpose * F ^ k).trace := by
      rw [← hFk_val k]
      exact traceNorm_eq_trace_of_posSemidef (by rw [hFk_val k]; exact hFk_psd k)
    linarith
  have hnorm_le_card_sq : ∀ k : ℕ,
      ‖(steinStepOp F ^ k) SymMatrix.one‖ ≤ (Fintype.card ι : ℝ) * spectralNorm (F ^ k) ^ 2 := by
    intro k
    have h1 := trace_le_card_mul_spectralNorm_of_posSemidef (hFk_psd k)
    rw [spectralNorm_transpose_mul_self, ← pow_two] at h1
    have h2 : ‖(steinStepOp F ^ k) SymMatrix.one‖ = ((F ^ k).transpose * F ^ k).trace := by
      rw [← hFk_val k]
      exact traceNorm_eq_trace_of_posSemidef (by rw [hFk_val k]; exact hFk_psd k)
    linarith
  constructor
  · intro h
    have hsq : Tendsto (fun k : ℕ ↦ ‖(matrixComplexCLM F) ^ k‖ ^ 2) atTop (𝓝 0) := by
      have hupper : Tendsto (fun k : ℕ ↦ 4 * ‖(steinStepOp F ^ k) SymMatrix.one‖)
          atTop (𝓝 0) := by
        simpa using h.const_mul 4
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun k ↦ ?_)
      have h2 := norm_matrixComplexCLM_le_two_mul_spectralNorm (F ^ k)
      rw [matrixComplexCLM_pow] at h2
      have h3 : ‖(matrixComplexCLM F) ^ k‖ ^ 2 ≤ 4 * spectralNorm (F ^ k) ^ 2 := by
        nlinarith [norm_nonneg ((matrixComplexCLM F) ^ k), spectralNorm_nonneg (F ^ k)]
      exact h3.trans (mul_le_mul_of_nonneg_left (hnorm_sq_le k) (by norm_num))
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k ↦ ?_
    exact Real.sqrt_sq (norm_nonneg _)
  · intro h
    have hsq : Tendsto (fun k : ℕ ↦ (Fintype.card ι : ℝ) * ‖(matrixComplexCLM F) ^ k‖ ^ 2)
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun k : ℕ ↦ ‖(matrixComplexCLM F) ^ k‖ ^ 2) atTop (𝓝 0) := by
        simpa [pow_two] using h.mul h
      simpa using h2.const_mul (Fintype.card ι : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun k ↦ ?_)
    have h1 := spectralNorm_le_norm_matrixComplexCLM (F ^ k)
    rw [matrixComplexCLM_pow] at h1
    have h2 : spectralNorm (F ^ k) ^ 2 ≤ ‖(matrixComplexCLM F) ^ k‖ ^ 2 := by
      nlinarith [spectralNorm_nonneg (F ^ k), norm_nonneg ((matrixComplexCLM F) ^ k)]
    exact (hnorm_le_card_sq k).trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

/-- Matrix spectrum Hilger-disc characterization: for `γ > 0`,
`spec(A) ⊆ ℋ_γ ↔ r(I + γ A) < 1`. -/
theorem spectrum_matrix_subset_hilgerDisc_iff_spectralRadius_lt_one
    (A : Matrix ι ι ℝ) {γ : ℝ} (hγ : 0 < γ) :
    spectrum ℂ (A.map Complex.ofReal) ⊆ hilgerDisc γ ↔
      spectralRadius ℂ (matrixComplexCLM (1 + γ • A)) < 1 := by
  rw [← spectrum_matrixComplexCLM A,
    spectrum_subset_hilgerDisc_iff_spectralRadius_lt_one (matrixComplexCLM A) hγ,
    matrixComplexCLM_add, matrixComplexCLM_one, matrixComplexCLM_smul]

/-- When `r(F) < 1`, the Stein series `∑' j, (Fᵀ)^j X F^j` converges for EVERY
matrix `X : Matrix ι ι ℝ`. -/
theorem summable_steinSeries_of_spectralRadius_lt_one
    (F X : Matrix ι ι ℝ) (hF : spectralRadius ℂ (matrixComplexCLM F) < 1) :
    Summable fun j : ℕ ↦ F.transpose ^ j * X * F ^ j := by
  obtain ⟨C, r, hC, hr0, hr1, hb⟩ :=
    (gelfandRadius_lt_one_iff_exists_geom_bound (matrixComplexCLM F)).mp
      ((spectralRadius_lt_one_iff_gelfandRadius_lt_one _).mp hF)
  change Summable fun j : ℕ ↦ fun i k ↦ (F.transpose ^ j * X * F ^ j) i k
  rw [Pi.summable]
  intro i
  rw [Pi.summable]
  intro k
  refine Summable.of_norm_bounded (g := fun j : ℕ ↦ (C * C * spectralNorm X) * (r * r) ^ j) ?_ ?_
  · exact (summable_geometric_of_lt_one (mul_nonneg hr0.le hr0.le) (by nlinarith)).mul_left _
  · intro j
    have htr : F.transpose ^ j = (F ^ j).transpose := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, pow_succ', Matrix.transpose_mul, ih]
    have hFj : spectralNorm (F ^ j) ≤ C * r ^ j := by
      have h1 := spectralNorm_le_norm_matrixComplexCLM (F ^ j)
      rw [matrixComplexCLM_pow] at h1
      exact h1.trans (hb j)
    have hnorm : spectralNorm (F.transpose ^ j * X * F ^ j) ≤
        (C * C * spectralNorm X) * (r * r) ^ j := by
      calc
        spectralNorm (F.transpose ^ j * X * F ^ j)
            ≤ spectralNorm (F.transpose ^ j * X) * spectralNorm (F ^ j) :=
              spectralNorm_mul_le _ _
        _ ≤ (spectralNorm (F.transpose ^ j) * spectralNorm X) * spectralNorm (F ^ j) :=
              mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) (spectralNorm_nonneg _)
        _ = spectralNorm (F ^ j) * spectralNorm X * spectralNorm (F ^ j) := by
              rw [htr, spectralNorm_transpose]
        _ ≤ (C * r ^ j) * spectralNorm X * (C * r ^ j) := by
              have h1 := mul_le_mul_of_nonneg_right hFj (spectralNorm_nonneg X)
              exact mul_le_mul h1 hFj (spectralNorm_nonneg _)
                (mul_nonneg (mul_nonneg hC (pow_nonneg hr0.le j)) (spectralNorm_nonneg X))
        _ = (C * C * spectralNorm X) * (r * r) ^ j := by rw [mul_pow]; ring
    simpa [Real.norm_eq_abs] using
      (abs_entry_le_spectralNorm (F.transpose ^ j * X * F ^ j) i k).trans hnorm

/-- The Neumann series of `steinStepOp F` agrees entrywise with `steinSeries F`. -/
theorem neumannSymOp_steinStepOp_val (F : Matrix ι ι ℝ)
    (hF : spectralRadius ℂ (complexifySymOp (steinStepOp F)) < 1) (X : SymMatrix ι) :
    (neumannSymOp (steinStepOp F) hF X).val = steinSeries F X.val := by
  have hsum := summable_pow_apply_of_spectralRadius_lt_one (steinStepOp F) hF X
  have hval : HasSum (fun j : ℕ ↦ ((steinStepOp F ^ j) X).val)
      (neumannSymOp (steinStepOp F) hF X).val := by
    have hcomp := (SymMatrix.continuous_val.tendsto _).comp
      (by simpa only [HasSum, SummationFilter.unconditional_filter] using hsum.hasSum)
    have hfin : ∀ s : Finset ℕ,
        (∑ j ∈ s, (steinStepOp F ^ j) X).val = ∑ j ∈ s, ((steinStepOp F ^ j) X).val := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    simpa only [HasSum, SummationFilter.unconditional_filter, Function.comp_def, hfin,
      neumannSymOp_apply] using hcomp
  have heq : (fun j : ℕ ↦ ((steinStepOp F ^ j) X).val) =
      fun j : ℕ ↦ F.transpose ^ j * X.val * F ^ j := by
    funext j; exact steinStepOp_pow_val F j X
  rw [heq] at hval
  exact hval.tsum_eq.symm

end SteinOperatorAndMatrixSpectrum

end StochTimeScale
