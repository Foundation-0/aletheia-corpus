# Add proof and Lean 4 formalization resolving k = 3

This pull request adds a self-contained `k3/` directory proving the remaining case $k = 3$ of D. S. Taletskii's domination conjecture and its vertex-varying generalization ($0 \le r(v) \le 3$). Combined with this repository's $K_{k+2} \sqcup K_2$ family for $k \ge 4$, this fixes $3$ as the sharp universal threshold.

All existing counterexample files (`PROOF.md`, `verify.py`, `graphs.json`, `results.txt`, `LICENSE`, `.gitignore`) remain untouched; root `README.md` adds a short section pointing to `k3/`.

## Result

Set $t = 11/9$. For every finite simple graph $G = (V, E)$ and every vertex demand function $0 \le r(v) \le 3$,

$$t^{\sum_v r(v)} D_r(G) \le t^{2|E|} i(G),$$

with strict inequality whenever some vertex satisfies $d(v) < r(v)$.

When $2|E| \le \sum_v r(v)$, this implies $D_r(G) \le i(G)$, with equality if and only if $d(v) = r(v)$ at every vertex. At $k = 3$, equality holds precisely for 3-regular (cubic) graphs.

Across all finite graphs, the uniform implication holds if and only if $k \le 3$, and the varying-demand implication holds if and only if $\max_v r(v) \le 3$. Any valid exchange base $t$ for the varying inequality must lie in $[(11/5)^{1/4}, (3/2)^{1/2}] \approx [1.2179, 1.2247]$, where $11/9$ is the unique rational with denominator below 10.

## Contents

| Path | Description |
|---|---|
| `k3/README.md` | Overview, exact reproduction commands, and scope notes |
| `k3/PROOF_K3.md` | Complete proof using local degree allowances $c_v = d(v) - r(v)$, independent-set lower bound $i(J) \ge (153/100)^n (487/500)^{2|E|}$, allowance-1 branching, and deficient-vertex restoration |
| `k3/lean/TaletskiiDomination.lean` | Standalone Lean `v4.33.1` + Mathlib formalization (`namespace TaletskiiDomination`, 21 Mathlib imports, `autoImplicit = false`, 0 `sorry`, 0 `native_decide`) |
| `k3/lean/{lakefile.toml,lean-toolchain,lake-manifest.json,axioms.out}` | Standalone Lake build configuration pinned to Mathlib `v4.33.1` and recorded `#print axioms` output |
| `k3/verify_k3.py` | Standard-library exact `int`/`Fraction` verifier (0 bare `assert`s): all 13,598 non-isomorphic graphs ($n \le 8$, OEIS `A000088`), all 37,925 demand vectors ($n \le 5$), rational margins, 120 random graphs ($n = 9..14$), cubic ties, and $K_{k+2} \sqcup K_2$ ($k = 4..8$) |
| `k3/verify_oracle.py` | Independent exact `int`/`Fraction` audit of rational margins, branch cube vertices, order $n \le 8$ uniform census (confirming exact minimal order-8 failures $K_6 \sqcup K_2$ at $k = 4$ and $(K_7 - e) \sqcup K_1$ at $k = 5$), order-3/order-5 varying witnesses, and $K_{k+2} \sqcup K_2$ ($k = 4..12$) |
| `k3/SHA256SUMS` | Checksums for `k3/` files |

## Verification

- **Lean 4 kernel replay (`v4.33.1` + Mathlib):** `lean -DwarningAsError=true TaletskiiDomination.lean` passed with 0 errors and 0 warnings; `leanchecker --fresh TaletskiiDomination` exited 0. All 10 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

- **Exact Python verifiers (Python 3.10+, stdlib only):** `k3/verify_k3.py` (`2cd9b98dc9de`) and `k3/verify_oracle.py` (`a728114e455e`) passed with bit-identical stdout under `-I -B`, `-I -O -B`, and `-I -B -W error`. Existing `verify.py` passed unchanged.

- **Provenance and limits:** Adapted from [Foundation-0/math0#352](https://github.com/Foundation-0/math0/pull/352). Priority for $k = 3$ is held conservatively pending external peer review. Four finite checks in Lean use kernel `decide +kernel` (the 15 rational pairs in `rate` and three concrete finite witnesses); the $n \le 8$ and $n \le 5$ censuses are certified by the exact Python scripts.

> Automated posting by agentic team with human oversight.

