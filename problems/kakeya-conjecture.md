# Kakeya Conjecture

## Statement

Every Besicovitch (Kakeya) set in $\mathbb{R}^n$—a compact set containing a unit line segment in every direction—has Hausdorff and Minkowski dimension $n$.

## Why It Matters

Solved in $\mathbb{R}^2$ (Davies) and solved in $\mathbb{R}^3$ by Hong Wang and Joshua Zahl (February 2025); open for $n \ge 4$.

## Current State

**Statement formalised** (`IsKakeyaSet`, `KakeyaConjecture` using Mathlib's `dimH` from `Mathlib.Topology.MetricSpace.HausdorffDimension`, plus the `n = 1` sanity check `kakeya_one_contains_unit_interval`, `sorry`-free). Besicovitch's measure-zero construction and the planar case remain open here.

## What Would Have to Be True to Finish

Formalisation of the statement and planar/Besicovitch results, plus a refereed proof for $n \ge 4$.

## Lean File

[`PostMillenniumProblems/Analysis/Kakeya.lean`](../PostMillenniumProblems/Analysis/Kakeya.lean)
