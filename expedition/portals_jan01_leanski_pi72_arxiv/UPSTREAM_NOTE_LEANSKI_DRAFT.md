# Offline Research Note for sigilante/lean-ski and paper-ski-in-ski

Status: AWAITING_PI_SIGN_OFF (offline file only; not posted to any external repository).

Three exact combinatory results extend the mechanized theorems in `Ski/SFBasis.lean`, `Ski/WeakBases.lean`, `Ski/CubeInterior.lean`, and `bckw_census.py`. All three are checked in pure-`Init` Lean 4.37.1 (`SkiBasisQgkLerayDopdCore.lean`) and in a standalone zero-float Python verifier (`verify_ski_basis_qgk_leray_dopd.py`).

## 1. Complete 16-term classification of size-3 `{S, F}` single-combinator bases

`Ski/SFBasis.lean` proves that `S F` is the unique single-combinator basis of size at most 2 and gives one size-3 witness `F (F S)`. Across all 16 size-3 terms in `{S, F}`, exactly 6 are complete single-combinator bases and 10 are not:

| Term | Status | Exact certificate or blocking invariant |
|---|---|---|
| `F (F S)` | Basis (known `X3`) | `S` in 4 copies (3 steps), `F` in 5 copies (6 steps) |
| `F (S F)` | Basis | `S` in 7 copies (6 steps), `F` in 4 copies (3 steps) |
| `F S F` | Basis | `X X -> F` in 1 step, then `F` factors `X = (F S) F` to reach `S` in 9 steps (12 copies) |
| `S S F` | Basis | `S` in 6 copies (22 steps), `F` in 5 copies (32 steps) |
| `S F S` | Basis | `S` in 10 copies (22 steps), `F` in 9 copies (18 steps) |
| `S F F` | Basis | `S` in 6 copies (9 steps), `F` in 4 copies (5 steps) |
| `S S S`, `S (S S)` | Non-basis (2) | `PureS_sf` closure (excludes `F`) |
| `F F F`, `F (F F)` | Non-basis (2) | `PureF_sf` closure (excludes `S`) |
| `F S S`, `F F S` | Non-basis (2) | `ConstS_SKI` closure (`X z -> S`, excludes `F`) |
| `F (S S)` | Non-basis (1) | `PairSS_SKI` closure (`X y z -> z S S`, excludes `F`) |
| `S (F S)`, `S (F F)` | Non-basis (2) | `InKISFa` closure (`X y z -> z`, excludes `F`) |
| `S (S F)` | Non-basis (1) | Mutual syntactic invariant `(SafeV, SafeP)` (excludes both `S` and `F`) |

`F S F` and `S (S F)` separate extensional heuristics from intensional factorization. Extensionally `F S F` behaves like constant `K F`, yet producing `F` lets it factor itself to recover `S`.

Conversely, `S (S F)` exposes live `F` (`X y z -> F (y z) (z (y z))`), yet every first argument of `F` keeps a non-atomic left child under `(SafeV, SafeP)`. Thus `F_atom` never fires and no bare atom escapes.

## 2. Exhaustive order-2 and order-3 magma obstruction for the 3-axis cube

`Ski/WeakBases.lean` and `Ski/CubeInterior.lean` separate four cube vertices using finite applicative magmas of order 2 or 3 (`M2`, `M3`, `M_SB`, `M_SBCWJ`), while `no_W_in_SBI` and `no_B_in_SCWTI` use syntactic invariants (`NoW_SBI` and `NoLinRightNest`).

Exhaustive enumeration over all 733 left-identity magmas of order 2 (4 magmas) and order 3 (729 magmas) shows that zero separate `{S, B, I}` from `W` and zero separate `{S, C, W, T, I}` from `B`. All 2 order-2 and all 8 order-3 models admitting `{S, B, I}` already contain `W` inside the generated submagma, so any finite magma separator needs order at least 4.

## 3. Exact `BCKW` phase transition by `W`-atom count (`#W`)

In `BCKW`, the rewrite rule `W x y -> x y y` changes the count of `W` atoms by `#W(y) - 1`, while `B`, `C`, `I` preserve `#W` and `K` does not increase it. This yields three regimes:

- `#W <= 1`: every term is strongly normalizing (`Acc` via lexicographic induction on `(wCount, bckwSize)`), because `BCK` strictly shrinks leaf size on every step and firing the single `W` drops `#W` permanently to 0.

- `#W = 2`: `#W(t) <= 2` is conserved along every reduction sequence, yet `#W = 2` already contains the 2-step cycle `(W I)(W I)` and computes every Church numeral `f^n x` from Scott numeral `n` via a 2-`W` ping-pong state cloner (`toChurchRun`) with `#W(H_ping) = 0`.

- `#W = 3`: `W I (Pair W W)` reduces in 2 steps to `(Pair W W)(Pair W W)` with `#W = 4`, breaking `#W` conservation.

This clarifies Claim 3 in `bckw_census.py`: the 7 contraction sites hold for independent per-component affine abstraction without sharing `W`, whereas in general `BCKW` the exact minimum `W`-atom threshold for unbounded iteration and self-interpretation is 2.
