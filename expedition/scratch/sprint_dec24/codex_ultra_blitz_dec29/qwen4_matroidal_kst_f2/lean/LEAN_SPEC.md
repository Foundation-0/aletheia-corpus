# Lean 4.37.1 pure-Init formalization spec: BinaryMatroidalKst

You are formalizing a verified mathematical result in Lean. Work in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/qwen4_matroidal_kst_f2/lean/`

## Hard constraints
- Lean 4.37.1 (`leanprover/lean4:v4.37.1`). `lake` and `lean` are at `~/.local/bin/`.
- `import Init` ONLY. Zero Std, zero Mathlib, zero external dependencies.
- ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial` anywhere in the final files. Kernel `decide` is allowed and encouraged (keep each `decide` small; total `leanchecker --fresh` must stay under 30s).
- Package layout (exactly these files at package root):
  - `lean-toolchain` containing `leanprover/lean4:v4.37.1`
  - `lakefile.toml`:
    ```toml
    name = "binary_matroidal_kst"
    version = "0.1.0"
    defaultTargets = ["BinaryMatroidalKst"]

    [[lean_lib]]
    name = "BinaryMatroidalKst"
    globs = ["BinaryMatroidalKst", "BinaryMatroidalKst.*"]
    ```
  - `BinaryMatroidalKst.lean` (the whole formalization, `import Init` only)
  - optionally `Audit.lean` (NOT in the lib globs) with `#print axioms` commands for every major theorem; run it with `lake env lean Audit.lean` and confirm only standard axioms (ideally none; `propext`/`Quot.sound`/`Classical.choice` are acceptable but aim for zero).
- Do NOT take any flock locks (`~/.cache/aletheia-pools/lean.lock`); the parent agent runs the official locked verification afterwards. Plain `lake build` for iteration is fine (the package is tiny).
- Delete this spec file (`LEAN_SPEC.md`) when you are done.
- Iterate with `lake build` until RC=0. Then run `lake env leanchecker --fresh BinaryMatroidalKst` (from the package dir; binary at `~/.local/bin/leanchecker`) and confirm RC=0 and total time under 30s. Then `lake env lean Audit.lean` and confirm axioms.
- Report back: theorem count, leanchecker RC and wall time, axioms output, and any deviations from this spec.

## Mathematical background (all already verified in Python; you are formalizing)

Construction: `A_m = {(x, y, x^3 + x y^2 + y^3) : x,y in F_{2^m}} subset F_2^{3m}`,
`|A_m| = 2^{2m} = 2^{2n/3}` with `n = 3m`. For `gcd(m,6)=1` it contains no linear
copy of `Vec_2[K_{3,5}]` (faithful = vertex labels F_2-linearly independent).

Derivative: `D_{(a,b)} f(x,y) = f(x+a,y+b) + f(x,y) = a x^2 + (a+b) y^2 + (a^2+b^2) x + b^2 y + f(a,b)`.
The projective conic `D_{(a,b)}f = gamma` is singular iff `a^5 + a^4 b + b^5 = 0`,
iff (for `b != 0`) `t = a/b` satisfies `t^5 + t^4 + 1 = 0`.
Factorization over F_2: `t^5 + t^4 + 1 = (t^2 + t + 1)(t^3 + t + 1)`.
Roots of `t^2+t+1` lie in `F_{2^m}` iff `2|m`; roots of `t^3+t+1` iff `3|m`.
Hence `gcd(m,6)=1` implies no degenerate direction, all conics irreducible,
and two distinct shifts share `<= 4` solutions (Bezout) — the K_{3,5}-freeness.

## Representation conventions (use exactly these; they keep `decide` fast)

F_2 polynomials as Nat bitmasks: bit i of n = coefficient of t^i.
- `t^5+t^4+1` = 0b110001 = 49; `t^2+t+1` = 7; `t^3+t+1` = 11; `t` = 2; `t+1` = 3.
- carry-less multiply `clMul`, carry-less remainder `clRem` (straightforward
  structural/well-founded recursion on Nat, mirroring:
  `clMul a b = if b==0 then 0 else (if b&1==1 then a else 0) ^ clMul (a<<1) (b>>1)`;
  `clRem` repeatedly xors shifted divisor while degree allows).

Multivariate polynomials over F_2 in 4 variables as `List Nat` of packed monomials,
kept sorted ascending and duplicate-free after every operation:
- pack exponents (e0,e1,e2,e3) as `e0 + 16*e1 + 256*e2 + 4096*e3` (base 16; all
  exponent sums in this formalization stay below 16 so plain Nat addition of packed
  codes never carries across digits — verify this invariant holds for every term you build).
- `mvAdd`: merge-xor of two sorted lists (duplicates cancel, char 2).
- `mvMul`: all pairwise packed-code sums, then sort + dedup-xor. Write your own
  mergeSort on `List Nat` (structural recursion) — do not rely on Std/Mathlib sort.
- `mvPow p n` by repeated `mvMul`. Variables: `mvVar i`. One: `[0]`. Zero: `[]`.
- Equality of normal forms is decidable (`List Nat` has DecidableEq), so polynomial
  identities are provable by `decide`.

GF(2^m) elements as Nat bitmasks with modulus from:
`IRRED = {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101}` (all irreducible; you may
also prove irreducibility by `decide` via `clRem` divisor enumeration).
`gfMul a b poly m`: shift-xor reduce mod poly (mirror the Python `gf_mul_raw`).
`f x y = x^3 + x*y^2 + y^3`, `D x y a b = f (x^a) (y^b) ^ f x y` (all ops in the field).
Vectors in F_2^{3m} as Nat bitmasks: `vec u v w = u | (v << m) | (w << (2*m))`.
`rankF2 : List Nat -> Nat` by basis insertion (mirror Python `rank_f2`:
for each v, reduce by current basis keeping min(cur, cur^b), insert if nonzero).

## Required theorems

### Module A: F_2 polynomial factorization, irreducibility, Frobenius obstruction
- A1 `factorization`: `clMul 7 11 = 49` (i.e. (t^2+t+1)(t^3+t+1) = t^5+t^4+1). `by decide`.
- A2 irreducibility over F_2: for p in {7, 11}, no monic divisor of degree 1..deg(p)-1
  divides p. Enumerate explicitly: divisors of 7 to exclude: 2, 3 (degree 1);
  divisors of 11 to exclude: 2, 3 (degree 1), 4, 5, 6, 7 (monic degree 2).
  State as e.g. `theorem irred_7 : clRem 7 2 != 0 ∧ clRem 7 3 != 0 := by decide` and
  `theorem irred_11 : clRem 11 2 != 0 ∧ ... ∧ clRem 11 7 != 0 := by decide`.
  (No root in F_2 + degree <= 3 implies irreducible; state that reasoning in comments.)
- A3 Frobenius orbit sequences (the "root-field obstruction", stated over F_2-polynomials
  / Frobenius orders as permitted):
  - `s7 : Nat -> Nat`, `s7 0 = 2`, `s7 (k+1) = clRem (clMul (s7 k) (s7 k)) 7`.
    Theorem `s7_eq`: `∀ k, s7 k = if k % 2 = 0 then 2 else 3`.
    Proof by induction on k; each step is a concrete `decide`
    (`clRem (clMul 2 2) 7 = 3`, `clRem (clMul 3 3) 7 = 2` — verify these hold first!).
  - `s11 : Nat -> Nat`, `s11 0 = 2`, `s11 (k+1) = clRem (clMul (s11 k) (s11 k)) 11`.
    Theorem `s11_eq`: `∀ k, s11 k = if k % 3 = 0 then 2 else (if k % 3 = 1 then 4 else 6)`.
    Concrete steps to verify first: `clRem (clMul 2 2) 11 = 4`,
    `clRem (clMul 4 4) 11 = 6`, `clRem (clMul 6 6) 11 = 2` (period 3:
    t -> t^2 -> t^2+t -> t since t^7 = 1 mod (t^3+t+1)).
  - Obstruction theorem: `∀ m, m % 2 = 1 -> m % 3 != 0 -> s7 m != 2 ∧ s11 m != 2`
    (neither factor has a root in F_{2^m} when gcd(m,6)=1; document the interpretation
    in comments: s_p(m) = t means t^{2^m} = t mod p, i.e. p has a root in F_{2^m}).
  - Optional bridge (only if cheap): for concrete `m <= 8`, `by decide` that
    `clRem ((1 <<< (2^m)) ||| 2) 7 = s7 m` and same for 11 — connecting the orbit to
    actual divisibility of `t^{2^m} + t`. Skip if it threatens the 30s budget.

### Module B: char-2 algebraic identities (symbolic, valid in every char-2 ring)
Variables order: a=0, b=1, x=2, y=3 (module B1); t=0, b=1, x=2, y=3 (module B2).
- B1 derivative identity: with `f X Y = X^3 + X*Y^2 + Y^3`,
  `f (x+a) (y+b) + f x y = a*x^2 + (a+b)*y^2 + (a^2+b^2)*x + b^2*y + f a b`.
  Prove by `decide` on normal forms. (All exponents <= 3, packing safe.)
- B2 line-splitting identity: with
  `Q = t*b*x^2 + (t+1)*b*y^2 + (t^2*b^2 + b^2)*x + b^2*y`  (this is Q_{(a,b)} for a := t*b)
  and `B = (t+1)^2*x + y`,
  prove `Q + b*(t+1)*B^2 + b^2*B = b*x^2*(t^5+t^4+1)` by `decide`.
  Document the consequence in comments: when `t^5+t^4+1 = 0`,
  `Q = B*(b*(t+1)*B + b^2)` — the derivative conic splits into two parallel lines
  `B = const`, which is exactly the degeneracy mechanism; when `t^5+t^4+1 != 0`
  the conic is smooth (singularity criterion `a^5+a^4*b+b^5 = b^5*(t^5+t^4+1)` for a = t*b).
  (Watch packing: t-exponents reach 5; base-16 packing is safe.)

### Module C: finite-field computational witnesses (kernel `decide`)
Use m in {2,3,4,5} with the IRRED moduli above. Keep every `decide` small; if the
total leanchecker time exceeds ~25s, trim the exhaustive checks (keep the witnesses).
- C1 (m=2, exhaustive): over all unordered pairs of distinct nonzero directions
  (a2,b2) != (a3,b3) in F_4^2 and all gamma2,gamma3 in F_4: the number of points
  (x,y) with `D x y a2 b2 = gamma2 ∧ D x y a3 b3 = gamma3` is `<= 4`; and there exists
  a pair/gamma achieving exactly 4. Also max faithful t = 4 (rankF2 of the 6 vertex
  vectors = 6 for the witness below). All by `decide` over finite enumerations
  (write the enumeration as decidable boolean functions over `List (Fin q)` or
  bounded Nat loops — your choice, keep it kernel-fast).
  m=2 witness: shifts (a2,b2,g2)=(1,2,0), (a3,b3,g3)=(2,3,0),
  base points [(0,3),(1,0),(2,2),(3,1)], t=4.
- C2 (m=3): (i) exhaustive degenerate-direction classification: exactly 21 directions
  (a,b) != (0,0) in F_8^2 satisfy `sing a b = a^5+a^4*b+b^5 = 0`, cross-checked against
  the t-root formulation (b != 0 and (a/b)^5+(a/b)^4+1 = 0) — both by `decide`;
  (ii) faithful K_{3,4} witness verification by `decide`: shifts (0,1,7),(1,0,5),
  base points [(0,2),(2,6),(4,4),(6,0)]: every base point satisfies both derivative
  equations, every edge a_i + b_j lies in A (i.e. `f (x^a) (y^b) = f x y ^ g`),
  and `rankF2` of the 6 vertex vectors `vec a b g` / `vec x y (f x y)` equals 6;
  (iii) negative control by `decide`: the tampered witness with base point
  (6,0) replaced by (6,1) FAILS the same checks.
- C3 (m=4): (i) exactly 30 degenerate directions in F_16^2 by `decide`;
  (ii) faithful K_{3,9} witness by `decide`: shifts (1,6,1),(2,12,5), base points
  [(0,4),(1,3),(2,10),(3,13),(4,11),(5,12),(6,5),(7,2),(8,9),(9,14),(10,7),(11,0),
  (12,6),(13,1),(14,8),(15,15)]: equations hold, edges in A,
  `rankF2` of the 18 vertex vectors = 11 (so faithful t = 9 >= 5: the construction
  FAILS at m=4, an honest sharpness counter-witness).
- C4 (m=5): (i) ZERO degenerate directions in F_32^2 (exhaustive `decide` over all
  1024 directions via the sing criterion — if too slow for the kernel, restrict to
  a comment-documented sample and keep the witness); (ii) faithful K_{3,4} witness by
  `decide`: shifts (0,1,7),(3,2,7), base points [(0,2),(15,20),(18,5),(29,19)]:
  equations, edges, `rankF2` of the 6 vectors = 6.
- C5 negative control: tampered `f' = f + 1` breaks the derivative identity for m=2
  (exhibit a concrete counterexample by `decide`).

## Verification commands (run from the package dir)
```
lake build                                   # must be RC=0
lake env leanchecker --fresh BinaryMatroidalKst   # must be RC=0, < 30s total
lake env lean Audit.lean                     # #print axioms: standard only
```
Also grep the final .lean files to confirm zero forbidden tokens:
`grep -nE 'sorry|admit|axiom|native_decide|unsafe|implemented_by|partial' *.lean` must be empty.

## Notes
- All witness data above was extracted from the exhaustive Python verifier
  (`../verify_matroidal_kst_f2.py`, run it if you need to re-derive anything;
  field elements are Nat bitmasks with the IRRED moduli above, same convention).
- If a `decide` is too slow, prefer restructuring the enumeration (precompute tables
  as defs, then decide on lookups) over dropping the theorem; only trim as last resort
  and document any trim in your report.
- Keep the file organized with section comments; theorem names descriptive.
