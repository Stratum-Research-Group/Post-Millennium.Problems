# Weil Divisor Class Group of the Quadric Cone

## Statement

Let $R = \mathbb{Q}[x, y, z] / (xz - y^2) \cong \mathbb{Q}[u^2, uv, v^2] \subset \mathbb{Q}[u, v]$ be the coordinate ring of the quadric cone over $\mathbb{Q}$. Prove that $R$ is regular in codimension one (`IsRegularInCodimensionOne QuadricCone`) and that its Weil divisor class group is nontrivial (`Nontrivial (WeilDivisorClassGroup QuadricCone)`), witnessed by the ruling prime $\mathfrak{p} = (x, z)$ satisfying $2[\mathfrak{p}] = 0$ and $[\mathfrak{p}] \neq 0$.

## Why It Matters

The quadric cone is normal (hence regular in codimension one) but not a UFD. It witnesses that regularity in codimension one alone does not force a trivial Weil divisor class group, making the UFD hypothesis in `weilDivisorClassGroup_subsingleton_of_ufd` load-bearing.

## Current State

**Partial proof** in [`PostMillenniumProblems/AlgebraicGeometry/QuadricCone.lean`](../PostMillenniumProblems/AlgebraicGeometry/QuadricCone.lean):

- **Proved (`sorry`-free):** `mem_quadricCone_iff_fixed`, `IsIntegrallyClosed QuadricCone`, `IsRegularInCodimensionOne QuadricCone`, `coneP_isPrime`, `coneP_not_isPrincipal`, `coneP_height_eq_one`, and `two_smul_coneP_eq_zero`.
- **Open (`sorry`):** `regularPrincipalDivisor_eq_zero_imp_const` and `nontrivial_weilDivisorClassGroup_quadricCone`.

## What Remains to Finish

1. Close `regularPrincipalDivisor_eq_zero_imp_const`: show that if `regularPrincipalDivisor g = 0` for $g = p/q$ coprime in $\mathbb{Q}[u, v]$, then $p^2, q^2 \in \mathrm{QuadricCone}$ cannot have a prime factor $h$ (which would yield a height-1 prime $Q_h = (h) \cap \mathrm{QuadricCone}$ with nonzero order), so $p, q \in \mathbb{Q}[u, v]^\times = \mathbb{Q}^\times$.
2. Close `nontrivial_weilDivisorClassGroup_quadricCone`: deduce from `regularPrincipalDivisor f = [coneP]` and `two_smul_coneP_eq_zero` that $(f/u)^2 = c \in \mathbb{Q}^\times$ in $\mathrm{Frac}(\mathbb{Q}[u, v])$, contradicting anti-invariance under $(u, v) \mapsto (-u, -v)$.

## Lean File

- [`PostMillenniumProblems/AlgebraicGeometry/QuadricCone.lean`](../PostMillenniumProblems/AlgebraicGeometry/QuadricCone.lean)
