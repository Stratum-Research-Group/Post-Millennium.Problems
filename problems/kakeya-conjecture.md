# Kakeya Conjecture

## Statement

Every Besicovitch (Kakeya) set in $\mathbb{R}^n$—a compact set containing a unit line segment in every direction—has Hausdorff dimension $n$.

## Why It Matters

Solved in $\mathbb{R}^2$ (Davies) and solved in $\mathbb{R}^3$ by Hong Wang and Joshua Zahl (February 2025); open for $n \ge 4$.

## Current State

**Planar case ($n = 2$) formalised (Davies 1971):** [`KakeyaDimH.lean`](../PostMillenniumProblems/Analysis/KakeyaDimH.lean) proves `kakeya_conjecture_two : KakeyaConjecture 2` ($\dim_H K = 2$ for planar Kakeya sets, `sorry`-free) as a formalisation of Davies's 1971 theorem, not new mathematics. Unlike the classical $\delta \to 0$ thickening-limit route, the proof uses a single-cover fixed-$\varepsilon$ Córdoba-style $L^2$ tube argument: assuming $\dim_H K < 2$, it fixes $s = (\dim_H K + 2)/2 \in (1, 2)$, $\rho = 2^{-(2-s)/2}$, $S_{\mathrm{geom}} = \sum_{k \ge 0} (k + 4)\rho^k$, $C_s = 600\, S_{\mathrm{geom}}$, and $\varepsilon = 1/(4 C_s^2)$ before any cover is chosen, then takes a single finite ball cover at scale $< 1/4$ with $s$-cost $< \varepsilon$; the logarithmic factor $\sqrt{1 + 144 \log(8\pi / \delta_k)}$ from `sum_volume_inter_tube_le` is absorbed into $C_s$ rather than a $\delta \to 0$ limit.

**Statement and $n = 1$ / Minkowski infrastructure:** `IsKakeyaSet` and `KakeyaConjecture` are formalised using Mathlib's `dimH` from `Mathlib.Topology.MetricSpace.HausdorffDimension`, plus `kakeya_one_contains_unit_interval`, `kakeya_conjecture_one`, `dimH_kakeya_le`, `one_le_dimH_kakeya`, and `kakeya_dimH_bounds` ($1 \le \dim_H K \le n$ for $n \ge 1$), `sorry`-free. In [`MinkowskiKakeya.lean`](../PostMillenniumProblems/Analysis/MinkowskiKakeya.lean), `lowerMinkowskiDim` is defined via bounded ball exhaustion and `lowerMinkowskiDim_le_two`, `lowerMinkowskiDim_ge_two_of_log_bound`, and `lowerMinkowskiDim_eq_two_of_log_bound` are proved (`sorry`-free), reducing $\dim_M K = 2$ for planar Kakeya sets to the logarithmic thickening bound `volume (Metric.thickening δ K) ≥ c / log (1 / δ)`. Note that this is a box-counting (Minkowski) dimension statement rather than a Hausdorff dimension statement: since $\dim_H \le \dim_M$ (and a compact set with $\dim_H = 0$ can satisfy the log thickening bound), $\dim_M K = 2$ does not imply `KakeyaConjecture 2`. In [`CordobaTube.lean`](../PostMillenniumProblems/Analysis/CordobaTube.lean), Córdoba's planar $L^2$ tube argument is formalised (`volume_two_slab_eq`, `volume_tube_ge`, `volume_tube_le`, `integral_sq_sum_indicators`, `l2_tube_bound_of_hypotheses`, `gridDir_unit`, `gridDir_det_ne_zero`, `gridDir_ang_sum`, `kakeya_thickening_log_bound`, and `kakeya_lowerMinkowskiDim_eq_two`, `sorry`-free), proving $\dim_M K = 2$ for planar Kakeya sets. Besicovitch's measure-zero construction remains to be formalised.

## What Would Have to Be True to Finish

Formalisation of Besicovitch's measure-zero construction, Wang–Zahl ($n = 3$), and a refereed proof for $n \ge 4$.

## Lean File

[`PostMillenniumProblems/Analysis/Kakeya.lean`](../PostMillenniumProblems/Analysis/Kakeya.lean)
