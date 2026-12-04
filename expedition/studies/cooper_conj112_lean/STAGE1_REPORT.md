# Stage 1 Verification Report: Cooper `arXiv:2302.00757v2` Conjecture 11.2 (Pure-`Init` Lean `4.36.0`)

- **Study ID:** `cooper_conj112_lean`
- **Target:** Shaun Cooper (arXiv:2302.00757v2), Conjecture 11.2 (T_11 = OEIS A284756)
- **Mode:** `live_lean`
- **All Kill Gates Pass:** `True`
- **Payload SHA-256:** `ebf870b2e8a423f9db148f104147d0a1ff630d0a42b3c8b7e9e3d568a89f8866`

## 1. Exact Sturm Bounds & Truncation Margins

| Form | Space | Weight `k` | Level `N` | `psi(N)` | Sturm `B(k,N)` | Lean Cert Order | Python Oracle Order |
|---|---|---:|---:|---:|---:|---:|---:|
| `G_{3,base}` | `M_2(Gamma_0(11))` | 2 | 11 | 12 | 2 | `q^30` (mod 3) | `q^60` (exact Z) |
| `G_3` | `M_30(Gamma_0(33))` | 30 | 33 | 48 | 120 | `q^130` (mod 9) | `q^240` (mod 9) |
| `G_{5,luc}` | `M_10(Gamma_0(55))` | 10 | 55 | 72 | 60 | `q^80` (mod 5) | `q^120` (mod 5) |
| `G_5` | `M_66(Gamma_0(55))` | 66 | 55 | 72 | 396 | `q^405` (mod 25) | `q^800` (mod 25) |

## 2. Independent Exact Python Oracle (`0` Floats, `0` Bare Asserts)

- `T_11(0..600)` computed via exact four-term recurrence; `T_11(0..24)` matches Lean `cooperT11_first25_exact`.
- Direct congruence check: Part (1) mod 9 verified for `0 <= n <= 200`; Part (2) mod 25 iff verified for `0 <= n <= 120` (25 multiples of 5, 96 non-multiples).
- Cooper Thm 3.1 parametrization `U_1(q) = sum T_11(n) X_1(q)^n` verified over exact `Z` through `q^30`.
- Scaling edge-case verified at `N = 4621`: heuristic `floor(sqrt(N+1)) + 3 = 70` misses `(j, k) = (71, -12)` (`|j| = 71 > 70`), whereas exact integer ellipsoid bounds give `|j| <= 71` and `|k| <= 40`.

## 3. Pure-`Init` Lean `4.36.0` Verification

- **Toolchain:** `leanprover/lean4:v4.36.0` (`lake-manifest.json` `packages = []`, zero Mathlib).
- **Public Theorems:** `274` across `8` `.lean` files.
- **Axiom Footprint (`VerifyAxioms.lean`):** `274/274` checked (`78` `[]`, `23` `[propext]`, `173` `[propext, Quot.sound]`; `Classical.choice = 0`, `sorryAx = 0`, `ofReduceBool = 0`).
- **`FullEnvAudit` (`Lean.collectAxioms` across all compiled constants):** `total=2040` (`pub=1215`, `priv=825`, `zero=656`, `propext=24`, `quot=1360`, `choice_leaks=0`, `bad_other=0`).
- **Kernel Checkers:** `lake build RC=0`, `-DwarningAsError=true RC=0`, `leanchecker --fresh CooperConj112 RC=0`, `leanchecker --fresh VerifyAxioms RC=0`.

## 4. R5 Negative Controls & Scope Honesty (Law 4)

- **R5 Negative Controls:** `12/12` tampered cases caught with exact semantic guard codes.
- **Explicit Scope Boundary:** Zero Lean `axiom` declarations are used. All Sturm bounds, prime-power Sturm lifting (`mod p => mod p^e`), Kronecker `q`-series vanishing certificates (`q^30`, `q^130`, `q^80`, `q^405`), and the full formal-power-series algebraic deduction of Cooper Conjecture 11.2 are 100% kernel-proved in Pure-`Init` Lean `4.36.0`. The two classical analytic inputs (Cooper Thm 3.1 modular parametrization and mod-`p` Sturm on `M_2(Gamma_0(11))`, `M_30(Gamma_0(33))`, `M_10(Gamma_0(55))`, `M_66(Gamma_0(55))`) are isolated cleanly as explicit hypothesis fields of `CooperModularBridgeHyp`.
