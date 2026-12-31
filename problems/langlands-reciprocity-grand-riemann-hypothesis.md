# Langlands Reciprocity and the Grand Riemann Hypothesis

Source: <https://johncarlosbaez.wordpress.com/2026/12/25/post-millennium-problem-1/>

## Statement

Prove Langlands reciprocity for irreducible motives in cohomology with algebraic coefficients (matching their $L$-functions to $L$-functions of automorphic representations), together with the Grand Riemann Hypothesis for automorphic $L$-functions.

## Why It Matters

Successor to the Riemann Hypothesis, unifying analytic number theory, representation theory, and arithmetic geometry.

## Current State

**Statement formalised for the GRH half** (`LanglandsModel`, `LanglandsReciprocity`, `GrandRiemannHypothesis`, with `riemannZetaModel` instantiating the model over Mathlib's `riemannZeta`; `grh_riemannZetaModel_iff` reduces GRH for that model to the classical statement on the critical strip, and `grh_riemannZetaModel_iff_riemannHypothesis` ties it to Mathlib's `RiemannHypothesis`, `sorry`-free). The reciprocity half is not instantiated: the model carries a single motive and a single automorphic representation, both with `L`-function `riemannZeta`, so reciprocity holds trivially.

## What Would Have to Be True to Finish

A refereed, human-readable proof accepted by experts (per Baez's rules), together with any Lean 4 formalization.

## Lean File

[`PostMillenniumProblems/NumberTheory/LanglandsGRH.lean`](../PostMillenniumProblems/NumberTheory/LanglandsGRH.lean)
