# Lonely Runner Conjecture

## Statement

For $k$ runners on a unit-length circular track starting at the same point with distinct constant speeds (one of whom is at rest, equivalently $k - 1$ moving runners), each runner is at some time at distance at least $1/k$ along the circle from every other runner.

## Why It Matters

Connects Diophantine approximation, view-obstruction problems, and chromatic numbers of distance graphs; proven up to $k = 8$ runners (Rosenfeld, October 2025) via a finite check under an explicit velocity bound.

## Current State

**Statement formalised** (`LonelyRunnerConjecture`, plus `lonelyRunner_one`, `lonelyRunner_two`, `exists_rat_of_exists_real` and `exists_rat_bounded`, all `sorry`-free). The last shows a real witness yields one whose denominator divides `(k+1) * v i` for some `i`, so a finite check for a given `k` needs only finitely many candidate denominators. Rosenfeld's $k = 7$ moving-runner check under an explicit velocity bound is not yet formalised.

## What Would Have to Be True to Finish

A formalisation of the statement and finite-case velocity-bound reductions, plus a refereed, human-readable proof for all $k$.

## Lean File

[`PostMillenniumProblems/Combinatorics/LonelyRunner.lean`](../PostMillenniumProblems/Combinatorics/LonelyRunner.lean)
