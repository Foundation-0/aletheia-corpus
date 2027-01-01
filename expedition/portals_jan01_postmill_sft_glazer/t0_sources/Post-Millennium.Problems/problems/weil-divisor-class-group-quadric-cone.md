# Weil Divisor Class Group of the Quadric Cone

## Statement

Let $R = \mathbb{Q}[x, y, z] / (xz - y^2) \cong \mathbb{Q}[u^2, uv, v^2] \subset \mathbb{Q}[u, v]$ be the coordinate ring of the quadric cone over $\mathbb{Q}$. Prove that $R$ is regular in codimension one (`IsRegularInCodimensionOne QuadricCone`) and that its Weil divisor class group is nontrivial (`Nontrivial (WeilDivisorClassGroup QuadricCone)`), witnessed by the ruling prime $\mathfrak{p} = (x, z)$ satisfying $2[\mathfrak{p}] = 0$ and $[\mathfrak{p}] \neq 0$.

## Why It Matters

The quadric cone is normal (hence regular in codimension one) but not a UFD. It witnesses that regularity in codimension one alone does not force a trivial Weil divisor class group, making the UFD hypothesis in `weilDivisorClassGroup_subsingleton_of_ufd` load-bearing.

## Current State

**Proved (`sorry`-free)** in [`PostMillenniumProblems/AlgebraicGeometry/QuadricCone.lean`](../PostMillenniumProblems/AlgebraicGeometry/QuadricCone.lean):

- `mem_quadricCone_iff_fixed`, `IsIntegrallyClosed QuadricCone`, `IsRegularInCodimensionOne QuadricCone`, `coneP_isPrime`, `coneP_not_isPrincipal`, `coneP_height_eq_one`, `regularPrincipalDivisor_coneX`, `two_smul_coneP_eq_zero`, `regularPrincipalDivisor_eq_zero_imp_const`, and `nontrivial_weilDivisorClassGroup_quadricCone`.

## What Remains to Finish

Nothing; all declarations in `QuadricCone.lean` are proved without `sorry`.

## Lean File

- [`PostMillenniumProblems/AlgebraicGeometry/QuadricCone.lean`](../PostMillenniumProblems/AlgebraicGeometry/QuadricCone.lean)
