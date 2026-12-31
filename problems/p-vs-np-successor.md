# Which Computational Universe Do We Live In?

## Statement

John Baez's 7th Post-Millennium Problem asks which of Impagliazzo's five computational worlds (Algorithmica, Heuristica, Pessiland, Minicrypt, Cryptomania) we inhabit.

As a separate `NP ⊈ P/poly` placeholder, [`PvsNPSuccessor.lean`](../PostMillenniumProblems/Complexity/PvsNPSuccessor.lean) formalizes circuit complexity (`NPNotInPPoly`, `PNeNP`, Shannon's counting lower bound `exists_hard_boolean_function`, `shannon_circuit_lower_bound`, `shannon_depth_lower_bound`, and `np_not_in_ppoly_implies_p_ne_np`). Nothing in it formalizes a classification among the five worlds.

## Why It Matters

Successor to the P vs NP problem.

## Current State

**Statement shape formalised** (`ImpagliazzoModel`, `Algorithmica`, `Heuristica`, `Pessiland`, `Minicrypt`, `Cryptomania`, `impagliazzo_five_worlds_exhaustive`, and `impagliazzo_five_worlds_pairwise_disjoint` proved `sorry`-free in `PvsNPSuccessor.lean`; `NPNotInPPoly`, `PNeNP`, `exists_hard_boolean_function`, `shannon_circuit_lower_bound`, `shannon_depth_lower_bound`, and `np_not_in_ppoly_implies_p_ne_np` are also proved `sorry`-free). The implication chain `hasPKE → hasOWF → ¬ hasAvgCaseNP → PNeNP` is carried as fields of `ImpagliazzoModel` (assumed in the model rather than derived from Turing-machine reductions).

## What Would Have to Be True to Finish

Formalisation of Impagliazzo's five-worlds classification, followed by a refereed, human-readable proof accepted by experts (per Baez's rules) and any Lean 4 formalization.

## Lean File

[`PostMillenniumProblems/Complexity/PvsNPSuccessor.lean`](../PostMillenniumProblems/Complexity/PvsNPSuccessor.lean)
