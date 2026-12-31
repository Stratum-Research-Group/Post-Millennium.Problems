# Matrix Multiplication Exponent ($\omega = 2$)

## Statement

For every $\varepsilon > 0$, $n \times n$ matrix multiplication can be performed in $O(n^{2 + \varepsilon})$ arithmetic operations (i.e. $\omega = 2$).

## Why It Matters

Fundamental open problem in algebraic complexity; the best known upper bound is just under $2.372$. Strassen's rank-7 decomposition of the $2 \times 2$ matrix multiplication tensor is the foundational finite identity.

## Current State

**Statement formalised** (`MatMulRank`, `matrixMulExponent`, and `MatrixMultiplicationConjecture`, plus Strassen's 7-product identity `strassenMul_eq_mul` over any `Ring R`, all `sorry`-free; Winograd's 1971 lower bound that 6 products do not suffice and the asymptotic $\omega = 2$ conjecture remain open).

## What Would Have to Be True to Finish

Formalisation of the statement and Strassen's rank-7 identity, plus a refereed, human-readable proof of $\omega = 2$ (or a lower bound).

## Lean File

[`PostMillenniumProblems/Complexity/MatrixMultiplication.lean`](../PostMillenniumProblems/Complexity/MatrixMultiplication.lean)
