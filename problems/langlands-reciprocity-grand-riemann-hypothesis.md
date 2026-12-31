# Langlands Reciprocity and the Grand Riemann Hypothesis

Source: <https://johncarlosbaez.wordpress.com/2026/12/25/post-millennium-problem-1/>

## Statement

Prove Langlands reciprocity for irreducible motives in cohomology with algebraic coefficients (matching their $L$-functions to $L$-functions of automorphic representations), together with the Grand Riemann Hypothesis for automorphic $L$-functions.

## Why It Matters

Successor to the Riemann Hypothesis, unifying analytic number theory, representation theory, and arithmetic geometry.

## Current State

**Statement formalised for the GRH half** (`LanglandsModel`, `LanglandsReciprocity`, `GrandRiemannHypothesis`, with `riemannZetaModel` instantiating the model over Mathlib's `riemannZeta`; `grh_riemannZetaModel_iff` reduces GRH for that model to the classical statement on the critical strip, and `grh_riemannZetaModel_iff_riemannHypothesis` ties it to Mathlib's `RiemannHypothesis`, `sorry`-free). For the reciprocity half, `dirichletCharModel` carries two genuinely different constructions — the Dirichlet `L`-series on the motive side and the Euler product over primes on the automorphic side — and `dirichletCharModel_reciprocity` proves their equality on the half-plane of convergence `1 < Re s` rather than holding by `rfl`; the global `LanglandsReciprocity dirichletCharModel` statement over all `s : ℂ` is still open in the formalisation.

## What Would Have to Be True to Finish

A refereed, human-readable proof accepted by experts (per Baez's rules), together with any Lean 4 formalization.

## Lean File

[`PostMillenniumProblems/NumberTheory/LanglandsGRH.lean`](../PostMillenniumProblems/NumberTheory/LanglandsGRH.lean)
