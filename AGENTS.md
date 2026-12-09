# Repository Guide for `stochastic-timescales-lean`

This repository formalizes *Stability and Control on Stochastic Time Scales* (Poulsen, Ph.D. dissertation, Baylor University, 2015) in Lean 4 (`v4.36.0`) on top of `timescales-lean/TimeScales` (`v0.2.0`) and Mathlib.

## Key Files
- `README.md` — High-level status of Chapters 2, 3, and 5 and known errata corrections.
- `notes/ch3_targets.md` — Exact mathematical statements, errata fixes, and proof outlines for remaining Chapter 3 results. **Read `notes/ch3_targets.md` instead of trying to parse `POULSEN-DISSERTATION-2015.pdf` directly.**
- `StochTimeScale/Chapter3.lean` — Scalar stochastic time scales, SLLN, Theorem 3.1, Lemma 3.1, Corollaries 3.1–3.3, Lyapunov operators (`stochasticLyapunovOperator`, `stochasticAdjointLyapunovOperator`).
- `StochTimeScale/Chapter3Matrix.lean` — Matrix expectations (`expectedMatrix`, `expectedVec`, `crossCovarianceMatrix`), `matrixEvolution`, `expectedQuadraticEnergy`, Corollary 3.4, and Lyapunov stability reductions.
- `StochTimeScale/Chapter2.lean` & `StochTimeScale/Chapter5.lean` — Stability definitions (`IsAlmostSurelyExponentiallyStable`, `IsMeanSquareExponentiallyStable`, `meanSquareSize`) and Hilger discs (`hilgerDisc`, `mem_hilgerDisc_iff`, `quadratic_eq`).

## Conventions & Soundness Rules
1. **Never weaken locked theorem statements** or add `sorry`, `admit`, custom `axiom`, `implemented_by`, or `unsafe`.
2. **Watch Mathlib conventions already established in this repo:**
   - `Real.log 0 = 0` in Mathlib (not `-∞`), so logarithmic stability statements require explicit a.e. nonvanishing hypotheses when needed (see `stochasticStabilityRegion_const_eq_hilgerDisc_diff`).
   - `meanSquareSize` on `ι → ℝ` uses the inherited sup norm (`Pi.norm_def`), not the Euclidean norm — convert explicitly with dimension constants when bridging quadratic forms `xᵀ P x` to `meanSquareSize`.
   - Include explicit `Integrable` hypotheses rather than relying on Mathlib's zero-integral convention for non-integrable functions.
3. **Use `lean-lsp` MCP tools** (`tools.mcp_lean_lsp.lean_goal`, `lean_diagnostic_messages`, `lean_local_search`, `lean_loogle`, `lean_leansearch`, `lean_multi_attempt`) via `run_typescript` for fast iteration.
4. **Always finish with verification:** Run `lake build` and confirm zero errors, zero `sorry`s, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
