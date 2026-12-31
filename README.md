# Post-Millennium Problems

Formalization of Post-Millennium Problems in Lean 4. The repository begins with the quadric cone Weil divisor class group problem.

## Post-Millennium Problems

1. **Weil Divisor Class Group of the Quadric Cone** — [`problems/weil-divisor-class-group-quadric-cone.md`](problems/weil-divisor-class-group-quadric-cone.md) (*partial proof*)
2. **Additional problems** — to be added as formalizations are prepared.

## Contents

- `PostMillenniumProblems/AlgebraicGeometry/DedekindDivisor.lean` — Codimension-one cycles and principal divisors on Dedekind domains (vendored from `3453-315h/mathlib4` branch `feat/codim-one-regular`, commit `3d2909052`).
- `PostMillenniumProblems/AlgebraicGeometry/RegularInCodimOne.lean` — Regularity in codimension one (`IsRegularInCodimensionOne`) and `WeilDivisorClassGroup` (vendored from `3453-315h/mathlib4` branch `feat/codim-one-regular`, commit `3d2909052`).
- `PostMillenniumProblems/AlgebraicGeometry/QuadricCone.lean` — The quadric cone $xz = y^2$ over $\mathbb{Q}$, realised as the subring of $\mathbb{Q}[u, v]$ fixed by the sign involution $(u, v) \mapsto (-u, -v)$, together with its Weil divisor class group.
- `problems/weil-divisor-class-group-quadric-cone.md` — Problem statement, status, and remaining obligations for the quadric cone.

## Status

In `PostMillenniumProblems/AlgebraicGeometry/QuadricCone.lean`:

- **Proved (`sorry`-free):**
  - `mem_quadricCone_iff_fixed`: membership in `QuadricCone` is equivalence to invariance under `coneSignInv` ($(u, v) \mapsto (-u, -v)$).
  - `IsIntegrallyClosed QuadricCone` and `IsRegularInCodimensionOne QuadricCone`.
  - `coneP_isPrime`, `mem_coneP_iff`, `coneP_not_isPrincipal`, `coneP_height_eq_one`.
  - `two_smul_coneP_eq_zero`: $2 \cdot [\mathrm{coneP}] = 0$ in `WeilDivisorClassGroup QuadricCone`.
- **Open (`sorry`):**
  - `regularPrincipalDivisor_eq_zero_imp_const`: a rational function on `QuadricCone` with trivial principal divisor is a nonzero constant in $\mathbb{Q}^\times$.
  - `nontrivial_weilDivisorClassGroup_quadricCone`: `Nontrivial (WeilDivisorClassGroup QuadricCone)`.

## Building

```bash
lake exe cache get
lake build
```

## Attribution

The Lean 4 formalization in this repository was developed with AI assistance and reviewed by the author.
