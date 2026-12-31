# Post-Millennium Problems

Formalization of Post-Millennium Problems in Lean 4.

## Contents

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

*Note: `QuadricCone.lean` imports `Mathlib.AlgebraicGeometry.AlgebraicCycle.RegularInCodimOne` from the stacked development branch.*

## Attribution

The Lean 4 formalization in this repository was developed with AI assistance and reviewed by the author.
