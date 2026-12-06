# `stochastic-timescales-lean`

Lean 4 formalization of *Stability and Control on Stochastic Time Scales* (Ph.D. dissertation, Baylor University, 2015), building on [`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales) (`v0.2.0`).

## Structure

* `StochTimeScale/Chapter2.lean` — §2.2.2 stability notions, the trace identity for second-moment matrices (Lemma 2.2), and the Kushner drift hypotheses (Theorems 2.8–2.9). The probabilistic maximal and almost-sure convergence conclusions, and the full expectation-level equivalence in Lemma 2.2, remain follow-up work. Proved: mean-square exponential stability implies mean-square stability and asymptotic stability.
* `StochTimeScale/Chapter3.lean` — the i.i.d. graininess model, Theorem 3.1's expected log-growth quantity and isolated strong-law reduction, Definition 3.1's stability region, and the stochastic Lyapunov operators from Theorem 3.2. The deterministic one-step region is proved equal to the Hilger disc, and the scalar quadratic expansion and geometric-decay lemmas are proved. The strong law itself, its product/time-scale stability bridge, and the full matrix stability equivalences of Theorem 3.2 remain follow-up work.
* `StochTimeScale/Chapter5.lean` — Formalization of §5.1 (*Uniform Exponential Stability*), including Hilger discs and circles, average graininess, exponential-stability regions, quadratic estimates, and mean-stationarity.
