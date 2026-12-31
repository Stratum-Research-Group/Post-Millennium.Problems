# Hadwiger-Nelson Problem

## Statement

Determine the chromatic number $\chi(\mathbb{R}^2, 1)$ of the unit-distance graph of the Euclidean plane: the minimum number of colors needed to color $\mathbb{R}^2$ so that no two points at Euclidean distance $1$ share the same color.

## Why It Matters

Currently $5 \le \chi(\mathbb{R}^2, 1) \le 7$; de Grey's 2018 construction of a finite 5-chromatic unit-distance graph raised the lower bound from $4$ to $5$.

## Current State

**Statement formalised with $4 \le \chi(\mathbb{R}^2, 1) \le 7$ proved** (`not_two_colorable`, `not_three_colorable` via the Moser spindle, `seven_colorable` via a 7-coloring of the hexagonal lattice, `four_le_of_HadwigerNelsonChromaticNumber` and `le_seven_of_HadwigerNelsonChromaticNumber`, plus `five_le_of_finite_non_four_colorable`, which reduces the lower bound of 5 to exhibiting a finite configuration with no proper 4-coloring, and the soundness-proved RUP/DRAT clausal unsatisfiability checkers `checkRUP` / `checkRUP_unsat` and `checkDRAT` / `checkDRAT_unsat`, all `sorry`-free). Supplying that configuration (e.g. Parts's 449-vertex 5-chromatic graph or de Grey's 1581-vertex graph), its unit-distance edge verification, and its RUP/DRAT proof certificate remains open.

## What Would Have to Be True to Finish

A formalisation of the unit-distance chromatic number and de Grey's 5-chromatic graph lower bound, plus a refereed, human-readable proof pinning $\chi(\mathbb{R}^2, 1)$.

## Lean File

[`PostMillenniumProblems/Combinatorics/HadwigerNelson.lean`](../PostMillenniumProblems/Combinatorics/HadwigerNelson.lean)
