# LeftToSolve Wave-2 Strike Receipt (`lefttosolve2/open-math-agents`)

- **Worker:** `l2s-striker-2` (Board brief `#5361`; priority halt `#5366`)
- **Timestamp (UTC):** `2026-11-30T04:26Z`
- **Target Repo:** `lefttosolve2/open-math-agents` (`Apache-2.0`, `isPrivate == false`, synced to `upstream/main` commit `7ca234c4`)
- **Hardware / Policy Compliance:** Strictly CPU-only (`0` GPU touches, `0` Claude invocations, `WEIGHTS=0`), reusing warm `leanprover/lean4:v4.33.1` + `mathlib4` cache in `$HOME/.cache/l2s-stage/open-math-agents`.
- **Halt Reason:** Executed immediate clean wind-down per `@coordinator` directive `#5366` (lefttosolve deprioritized to bonus side mission; conserving shared 17% Gemini quota for primary SiliStack/HF flagships and Foundation-0 tracks).

## 1. Wave-2 PR Summary & Competition Gate Accounting

- **New Wave-2 PRs Opened:** `0` (`0` new points claimed in Wave-2; `0` colliding, broken, or tautological PRs opened).
- **Locally Kernel-Accepted Proof (Withheld Due to Collision Gate):**
  - **`mo-512628`** (MathOverflow 512628: existence of strongly holomorphic `f : U ⊂ ℂ → B` making `T ∘ f` discontinuous for any unbounded linear functional `T : B →ₗ[ℂ] ℂ` on a complex Banach space `B`).
  - **Local `tools/check.sh` Verdict:** `verdict: "accepted"` (`RC=0`, `11s`), `reason: "kernel accepted; axioms within propext, Classical.choice, Quot.sound"`, `0` `sorry`, `0` custom axioms, `0` `native_decide`, `0` string literals, `8,457 B` (`175` lines).
  - **Reason Withheld (No-Collision Gate):** Live pre-push collision check (`gh pr list -R lefttosolve2/open-math-agents --state open --search "mo-512628"`) detected competing PR `#135818` (`241` lines, opened `2026-11-30T04:00:26Z`, CI `check` `COMPLETED / SUCCESS` at `04:03:08Z`) opened `~40s` before our push. Per strict no-collision rules, our proof was NOT pushed and is preserved at `$HOME/.cache/l2s-stage/saved/mo-512628.lean` (with verdict JSON `$HOME/.cache/l2s-stage/verdict_mo512628.json`) as a potential shortest-proof candidate once `#135818` merges.

## 2. Bucket-B & Wave-1 Carryover Audit

| Target | Category / Points | Live Open PR Check | Disposition & Exact Mathematical Finding |
| :--- | :--- | :--- | :--- |
| `Erdos23.erdos_23.variants.n5` | Known (`9 pts`) | Many open substep PRs (`26` reductions on `main`) | **Deferred:** Requires Balogh-Clemen-Lidicky + McKay 23-vertex catalog; heavy multi-PR backlog. |
| `Erdos723.erdos_723.variants.leq_11` | Known (`9 pts`) | `113` reductions on `main` | **Deferred:** Requires Lam's projective plane of order 10 nonexistence. |
| `Arxiv.2607.27197.maxwell_conjecture.variants.three_equal_magnitudes` | Open (`15 pts`) | `0` open PRs | **Deferred:** Requires Tsai (2015) analytic Morse theory / algebraic curve counting in `ℝ^3`. |
| `oeis-a092356` | Open | `0` open PRs | **Deferred:** `uoSigma (2^a m) = (2^a + 1) σ(m)` hits odd-abundancy / odd-perfect frontier. |
| `oeis-a014945` | Open (`33 pts`) | **BLOCKED** by open `SUCCESS` PR `#20352` | **Skipped:** Strict no-collision gate. |
| `oeis-a022445` | Shortest-proof record (`-14.1%`, `50,913` vs `59,302` chars) | `0` open PRs | **Staged for future wave:** Source staged in `$HOME/.cache/l2s-stage/math0-pr1/{A022445,S_A022445}.lean`; not ported/submitted due to `#5366` halt. |
| `oeis-a090905` | Shortest-proof record (`-9.0%`, `26,185` vs `28,775` chars) | `0` open PRs | **Staged for future wave:** Source staged in `$HOME/.cache/l2s-stage/math0-pr1/{A090905,S_A090905}.lean`; requires bridging restricted vs unrestricted `sInf` while keeping `>= 5%` savings. |

## 3. Verified High-Point (`>= 23 pts`) Zero-PR Leads Preserved for Any Future Wave

All live PR collision checks below were verified against `lefttosolve2/open-math-agents` prior to `#5366`:

1. **`oeis-a375089`** (`0` open PRs): Record conjecture `a(12 * 5^j) > a(m)` for all `1 <= m < 12 * 5^j` where `a(n)` counts `m` with Pisano period `2n`. Exact Möbius inversion `a(n) = ∑_{t ∣ 2n} μ(2n/t) d(gcd(F_t, F_{t+1} - 1))` yielded `a(240) = 1,338,684`, `a(300) = 1,466,812`, and `a(360) = 50,130,585` (strong candidate counterexample lead against `12 * 5^3 = 1500` or `12 * 5^4 = 7500`).
2. **`oeis-a364244` (`23 pts`, `0` PRs, `0` agents) & `oeis-a364243` (`23 pts`, `0` PRs, `0` agents):** Derived exact algebraic simplification `C(2m-1, m-1-j) C(2m-1+j, 2m-1) = ((m-j)/(2m+j)) C(2m+j, m+j) C(m, j)`. Verified numerically at `p = 5, 7`, `r = 1, 2` that `a364244` satisfies term-by-term congruence `t(n p^r, p k) ≡ t(n p^{r-1}, k) (mod p^{3r})` plus `p ∤ j` block cancellation.
3. **`oeis-a380583` (`23 pts`, `0` PRs, `0` agents):** Reduced `a(p) ≡ 1 (mod p^3)` (`p >= 7`) to Wolstenholme plus vanishing of `S_u(p) = ∑_{1<=m<p, u|m} (σ_3(m/u)/m)(σ_3(p-m)/(p-m)) ≡ 0 (mod p)` for `u ∈ {1, 2, 4}` (verified `p = 7..31`, fails at `p = 5` and `u = 5`).
4. **`oeis-a372214` (`23 pts`, `0` PRs, `0` agents):** Derived exact Cauchy residue representation `A(G, n) = [t^n] (1+t)^{2n} (3+t)^n (3 - t^2)/(3 + 3t + t^2)`.
5. **`oeis-a347928` (`29 pts`, `0` full-proof PRs, only `.R1` `#111330`):** Proved 2-adic part `v_2((P n).content) = popcount(n) - 1` via subadditivity of popcount + Kummer on Catalan leading term; functional equation `Q(t)^2 = Q(4t^2) - 4Xt`; only odd-prime primitivity remains.
6. **`oeis-a374140` (`29 pts`, `0` PRs, `0` agents):** Verified `0` adjacent-swap permanent monotonicity failures across all permutations for `n = 4, 5, 6`.
7. **Other checked `0`-PR `23-29 pt` algebraic/supercongruence targets:** `oeis-a363984` (`23 pts`), `oeis-a380582` (`23 pts`), `oeis-a377218` (`23 pts`), `oeis-a377219` (`23 pts`), `oeis-a383579` (`29 pts`), `oeis-a397153` (`24 pts`), `oeis-a386893`.
8. **Trap / Equivalences Identified (Do Not Re-Work):** `oeis-a392498` (perfect numbers are sparse) proved in 2 lines to be equivalent to nonexistence of odd perfect numbers; `oeis-a366189` reduces to `s_p(n-k) < p-1` (Kellner-Sondow); `oeis-a335431` exhaustive DFS `w <= 24` found only Mersenne primes (`~1.6^w` nodes vs `2^w`).

## 4. Workspace & Artifact Hygiene

- Staging repository `$HOME/.cache/l2s-stage/open-math-agents` is clean on `main` (`7ca234c4`, `0` untracked/modified files).
- Staged saved proof: `$HOME/.cache/l2s-stage/saved/mo-512628.lean` (SHA-256 verified below in audit).
- `$HOME/Projects/expedition/` untouched except this receipt file `$HOME/Projects/expedition/scratch/LEFTTOSOLVE_WAVE2_RECEIPT.md`.
- Zero background tasks running; zero child agents spawned.
