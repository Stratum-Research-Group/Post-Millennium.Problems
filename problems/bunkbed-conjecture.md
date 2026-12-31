# Bunkbed Conjecture

## Statement

For a finite graph $G$, let $G \square K_2$ be its bunkbed graph with layers $G_0, G_1$ and vertical edges $\{v_0, v_1\}$. Under independent bond percolation, the conjecture claimed $\mathbb{P}(u_0 \leftrightarrow v_0) \ge \mathbb{P}(u_0 \leftrightarrow v_1)$ for all $u, v \in V(G)$.

## Why It Matters

**Refuted** (Gladkov, Pak, Zimin, *PNAS* 2025) by an explicit finite counterexample graph.

## Current State

**Statement shape formalised** (`bunkbedGraph` via `SimpleGraph.fromRel` and `BunkbedConjecture` parameterized by an unconstrained `connProb` function since Mathlib lacks bond percolation, `sorry`-free). The finite counterexample remains to be formalised.

## What Would Have to Be True to Finish

Formalisation of the bunkbed percolation model and verification of the finite counterexample.

## Lean File

[`PostMillenniumProblems/Combinatorics/BunkbedConjecture.lean`](../PostMillenniumProblems/Combinatorics/BunkbedConjecture.lean)
