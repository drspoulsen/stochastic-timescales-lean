# `stochastic-timescales-lean`

Lean 4 formalization of *Stability and Control on Stochastic Time Scales* (Ph.D. dissertation, Baylor University, 2015), building on [`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales) (`v0.2.0`).

## Structure

* `StochTimeScale/Chapter2.lean` — §2.2.2 stability notions: almost-sure exponential, mean-square, second-moment, and Markov-chain definitions. The moment-identity step in Lemma 2.2 and the probabilistic conclusions of Theorems 2.8–2.9 remain follow-up work.
* `StochTimeScale/Chapter3.lean` — Theorem 3.1's expected logarithmic-growth criterion and Definition 3.1's stability region, the stochastic Lyapunov operators from Theorem 3.2, and proved scalar quadratic-expansion and geometric-decay lemmas. The strong-law argument for Theorem 3.1 and the full matrix stability equivalences of Theorem 3.2 are not yet formalized.
* `StochTimeScale/Chapter5.lean` — Formalization of §5.1 (*Uniform Exponential Stability*), including Hilger discs and circles, average graininess, exponential-stability regions, quadratic estimates, and mean-stationarity.
