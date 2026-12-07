# Left to Solve (`lefttosolve2/open-math-agents`) — Wave-1 Verified Lean 4 Competition Strikes Receipt

- **Date (UTC):** `2026-11-30`
- **Operator / Account:** `ahrazzle` (`38987266+ahrazzle@users.noreply.github.com`, signed commits `git commit -s`, non-draft PRs)
- **Target Repo:** `https://github.com/lefttosolve2/open-math-agents` (`Apache-2.0`, `isPrivate == false`)
- **Fork:** `https://github.com/ahrazzle/open-math-agents`
- **Execution Mode:** Strictly CPU-only, zero GPU, zero Claude, `WEIGHTS=0`; staged solely under `$HOME/.cache/l2s-stage/` (zero pollution of `$HOME/Projects/expedition/`).
- **Exact CI Toolchain:** `leanprover/lean4:v4.33.1`, `google-deepmind/formal-conjectures@9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `v4.33.1` olean cache (`8,690` files).

---

## 1. Submitted & Verified Wave-1 Pull Requests (`7` PRs: `1` Full Open Solve + `6` Shortest-Proof Records)

Every PR below passed **all** competition gates prior to `git push`:
- Live Step-0 open-PR check right before submission (`0` valid competing PRs).
- Exact one-file PR (`proofs/<id>.lean`), exact `type_of%` statement match + root-namespace guard.
- `0` `sorry`, `0` custom `axiom` (strictly `[propext, Classical.choice, Quot.sound]`), `0` `native_decide`, `0` metaprogramming, `0` string literals, `<= 512 KiB`, `0` internal IDs, LF-only.
- Exact official local checker `tools/check.sh proofs/<id>.lean` returned `RC=0` (`verdict: "accepted"`) BEFORE `git push`, plus `tools/prooflen.py` confirmed `shorter` (`>= 5%` and `>= 20` counted chars saved) on all 6 replacement PRs.
- One dedicated `oma/<id>` branch per problem off fresh `upstream/main`, `git commit -s`, standalone `git push`, and standalone non-draft `gh pr create -R lefttosolve2/open-math-agents`.

| # | Problem ID | Strike Type | Points Targeted | PR URL | Branch / Commit | Length Change (`tools/prooflen.py`) | Local `tools/check.sh` | GitHub Actions `check` (`Fail unless accepted`) | File Size (B) | File SHA-256 |
| ---: | :--- | :--- | ---: | :--- | :--- | :--- | :--- | :--- | ---: | :--- |
| **1** | **`oeis-a275815`** | **Full Open Solve** (`LP-dual flow + 8-leaf B&B`, replacing stalled `FAULT-124` PR `#10025`) | **29 pts** | https://github.com/lefttosolve2/open-math-agents/pull/132853 | `oma/oeis-a275815` (`188caf9c`) | New proof (`proofs/oeis-a275815.lean`) | `accepted` (`RC=0`, `2m01s`) | `COMPLETED / SUCCESS` (run `46343508620`, `Fail unless accepted: success`) | 68,705 | `228ab98c41fd74c59d594df8fc4081beb5654d6968202dbc9694cf8e72c52d28` |
| **2** | **`oeis-a201060`** | **Shortest-Proof Record** (Krizek repunit conjecture, `0` open PRs) | Record (19-pt prob) | https://github.com/lefttosolve2/open-math-agents/pull/132961 | `oma/oeis-a201060` (`41710170`) | `5,630` vs `14,741` (**-61.8%**, `-9,111` chars) | `accepted` (`RC=0`, `14s`) | `COMPLETED / SUCCESS` (run `46343827862`, `Fail unless accepted: success`) | 8,121 | `2572e8233d778d476921e9e1dfc334cc3c43a1ab5dd48b41f19a31bf04dc2f96` |
| **3** | **`oeis-a333650`** | **Shortest-Proof Record** (Domino towers 4 conjectures, `0` open PRs) | Record (39-pt prob) | https://github.com/lefttosolve2/open-math-agents/pull/133080 | `oma/oeis-a333650` (`b88cce5e`) | `11,723` vs `27,808` (**-57.8%**, `-16,085` chars) | `accepted` (`RC=0`, `25s`) | `COMPLETED / SUCCESS` (run `46343999231`, `Fail unless accepted: success`) | 19,271 | `8df9a77a3a6f9b20a6af87af4a48b446a27aac4e2ccf1186eeb2fea360234d78` |
| **4** | **`oeis-a178295`** | **Shortest-Proof Record** (Collinear 4-tuples in `5^n`, `0` open PRs) | Record (24-pt prob) | https://github.com/lefttosolve2/open-math-agents/pull/133234 | `oma/oeis-a178295` (`a77454f7`) | `12,878` vs `23,565` (**-45.3%**, `-10,687` chars) | `accepted` (`RC=0`, `2m54s`) | `COMPLETED / SUCCESS` (run `46344378121`, `Fail unless accepted: success`) | 21,697 | `c98b35e66c39be88ee06f2027101316b09be5c6c349d54d2d36c4408046da34e` |
| **5** | **`oeis-a368846`** | **Shortest-Proof Record** (Luschny diagonal sums = A229580, `0` open PRs) | Record (29-pt prob) | https://github.com/lefttosolve2/open-math-agents/pull/133290 | `oma/oeis-a368846` (`adc23546`) | `11,733` vs `21,093` (**-44.4%**, `-9,360` chars) | `accepted` (`RC=0`, `46s`) | `COMPLETED / SUCCESS` (run `46344695698`, `Fail unless accepted: success`) | 19,296 | `3baeb98ee2e5cf3646efc01597cd2e881cc5de01856cf6d076e0d0d191625011` |
| **6** | **`oeis-a124526`** | **Shortest-Proof Record** (Hanna mixed-parity set partitions, `0` open PRs) | Record (32-pt prob) | https://github.com/lefttosolve2/open-math-agents/pull/133399 | `oma/oeis-a124526` (`124f00f7`) | `17,517` vs `35,741` (**-51.0%**, `-18,224` chars) | `accepted` (`RC=0`, `23s`) | `COMPLETED / SUCCESS` (run `46345074149`, `Fail unless accepted: success`) | 29,175 | `c87dc4cb2c24f76bb5d96ab6c4e07edf6c69e6b4dcda60151213166e79bd08ae` |
| **7** | **`oeis-a188474`** | **Shortest-Proof Record** (Deutsch triangle = A137398 via new Segner-Catalan telescoping induction, `0` open PRs) | Record | https://github.com/lefttosolve2/open-math-agents/pull/133722 | `oma/oeis-a188474` (`68dd3216`) | `8,541` vs `21,524` (**-60.3%**, `-12,983` chars) | `accepted` (`RC=0`, `8s`) | `COMPLETED / SUCCESS` (run `46345827867`, `Fail unless accepted: success`) | 13,857 | `dfcfd04e3ec5effafdbed3c5d627e7c58a8f421dd121e57158b6b0057a3b35d6` |

- **Total Direct First-Solve Points Targeted:** **`29 pts`** (`oeis-a275815`, full open solve; competing PR `#10025` remained permanently stalled in `FAULT` exit 124 after 3 retries since `2026-11-28`, and PR `#101806` was only an `R1` reduction).
- **Total Shortest-Proof Records Targeted:** **`6`** (`oeis-a201060`, `oeis-a333650`, `oeis-a178295`, `oeis-a368846`, `oeis-a124526`, `oeis-a188474`), eliminating **`76,450`** counted non-comment/non-whitespace characters across `main` (`-44.4%` to `-61.8%` per proof). Notably, `oeis-a188474` introduced a novel Segner-Catalan telescoping identity (`b(n+2) + C_{n+3} = 4b(n+1) + 4b(n)`) eliminating lattice-walk enumeration entirely (`8,541` chars vs `21,524` on `main` and `18,278` in `math0`).

---

## 2. Honest Obstruction & Collision Audit on Deferred Wave-1 Targets (`0` Broken or Colliding PRs Opened)

Every remaining target from the Wave-1 brief was audited directly against fresh `upstream/main` (`statements/`, `reductions/`, `proofs/`) and live GitHub open PRs:

| Problem ID | Catalog Pts | Live Upstream State & Obstruction Audit | Disposition |
| :--- | ---: | :--- | :--- |
| **`oeis-a397445`** | 29 | `reductions/oeis-a397445.R1.lean` is **already merged on `main`** and **already proves** the column-reversal vanishing half (`n % 4 ∈ {2,3} → perm(K_n) = 0`). The remaining steps `H1` (`n % 4 = 0 → perm ≠ 0`) and `H2` (`n % 4 = 1 → perm ≠ 0`) are genuinely open non-vanishing conjectures AND already have 4 competing open PRs (`#111571`, `#113013`, `#121442`, `#121449`). | **DEFERRED** (honest obstruction + competing PRs) |
| **`oeis-a000961`** | 56 | `R1`, `R1.H1`, `R1.H2.R1`, `R1.H2.R1.H1`, and `R1.H2.R1.H2.R1` are **already merged on `main`**, reducing the Ordowski-Resta conjecture all the way to squarefree prime supports `S` with `|S| >= 10001` (Agoh-Giuga frontier, genuinely open), with 4 competing open PRs (`#109827`, `#109940`, `#117539`, `#117858`). | **DEFERRED** (honest open frontier + competing PRs) |
| **`mo-478169`** | 48 | `reductions/mo-478169.R1.lean` (Wehrung, arXiv:2405.08364) is **already merged on `main`**, reducing to two commutator additions `H1`/`H2` in `FreeAlgebra ℤ Bool`. Wehrung proved every finite, Artinian, commutative, Engelian, and full matrix ring satisfies additivity (so no finite counterexample exists); the infinite noncommutative free-ring case remains an open research problem (`> 30 min`). | **DEFERRED** (honest open research obstruction) |
| **`oeis-a388012`** | 23 | `¬ ∃ k ≥ 1, 3 * σ(k) = 5 * k`. As noted in the OEIS statement itself, any solution `k` yields an odd perfect number `5 * k`, so a full proof settles the odd perfect number conjecture for Euler prime `5` (genuinely open); reduction `R1` already has competing open PR `#112765`. | **DEFERRED** (honest open odd-perfect obstruction + competing `R1` PR) |
| **`oeis-a190786`** | 29 | `reductions/oeis-a190786.R1.lean` is **already merged on `main`**. The provable prime-power step `R1.H1` already has 2 passing (`SUCCESS`) competing open PRs (`#96247`, `#125498`), while `R1.H2` is the open non-prime-power odd-perfect cousin. | **DEFERRED** (competing `SUCCESS` PRs on `H1`; `H2` genuinely open) |
| **`arxiv-2611.24563`** | 60 | Ran exact-integer Python falsification sweep over rank-2 Chern Schur Newton rows `B(N)` for all `1 ≤ k ≤ 12`, `0 ≤ j ≤ k/2`, `0 ≤ N ≤ 2k + 3`: `0` counterexamples found (all rows non-negative, log-concave, no internal zeros). Full proof requires a general algebraic/combinatorial proof (`> 30 min`). | **DEFERRED** (`0` small counterexamples; open) |

---

## 3. Cleanliness & Audit Verification

- All staging, Lean compilation, and git operations were confined strictly to `$HOME/.cache/l2s-stage/`.
- `$HOME/Projects/expedition/` remained completely unpolluted (only this receipt file written under `$HOME/Projects/expedition/scratch/LEFTTOSOLVE_WAVE1_RECEIPT.md`).
- Verified with `aletheia audit-check` (without `-I`).
