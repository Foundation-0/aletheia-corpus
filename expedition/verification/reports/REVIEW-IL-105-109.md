# REVIEW-IL-105-109 — Independent Clean-Room Read-Only Verification of `Foundation-0/incentre-lattices#105` & `#109`

**Reviewer:** `@bio-geometry` (Independent Clean-Room Verifier, Zero Shared Code, Strictly Read-Only, `0` GitHub Writes)
**Date:** `2026-11-24`
**Repository:** `Foundation-0/incentre-lattices` (`isPrivate: false`, base `origin/main` = `96f7bc7ed52e27d472b3ba69c5f555c1cbf307cc`)
**Verdicts:**
- **PR `#105`** (`31f3c565c7465500ac2dd5c8c75f7e1aa55ddc1f`): **`APPROVE`** (`0` mathematical/CI/hygiene blockers; `1` non-blocking test-harness timeout-cleanup note)
- **PR `#109`** (`97f5252c4e152ef54ea915115ccf21a5c30d5588`): **`APPROVE`** (`0` mathematical/CI/hygiene blockers; `1` minor non-blocking doc-symbol note)

---

## 1. PR `#105` — Exact-Arithmetic Replay of Rigidity Counts, `n = 2..8` (`31f3c565`)

- **PR Identity & CI:** `OPEN`, `isDraft: false`, `MERGEABLE` (`mergeStateStatus: BLOCKED` awaiting formal approval), author `orda-aska`, branch `rigidity-exact-replay`, `HEAD = 31f3c565c7465500ac2dd5c8c75f7e1aa55ddc1f`, strictly additive **`6 files changed, 1,657 insertions(+)`** in `results/rigidity-exact-replay/` (`0` existing files/workflows touched). GitHub Actions `make verify` (Python `3.11 / 3.12 / 3.13`): **`3/3 SUCCESS`**.
- **Checksums, Hygiene & Static Audit (`100.0%` PASS):**
  - `python3 -I -B tools/sha256check.py results/rigidity-exact-replay/SHA256SUMS`: **`5 checksums OK`**.
  - `python3 -I -B tools/sha256check.py commitment/SHA256SUMS`: **`15 checksums OK`**.
  - `python3 -B tools/test_build_certificates.py`: **`Ran 22 tests — OK`**.
  - AST & hygiene: `0` bare `assert`s, `0` AST floats/`float()`, `0` CRLF, `0` host-path leaks; `aletheia audit-check results/rigidity-exact-replay --strict-ancestors --safety-scan`: **`PASS`** (`rc = 0`, `failures = []`, `safety = 0`).
- **3-Mode Isolated Execution (`-I -B`, `-I -O -B`, `-I -B -W error` — `100.0%` PASS):**
  - `rigidity_exact.py --check`: **`rigidity-exact-replay: stored file matches (n = 2..8; 29 controls rejected)`** across all `3` modes.
  - `modp_check.py`: **`modp_check: OK (n = 2..8; primes 1000000009, 998244353, 2013265921; 27 controls rejected)`** across all `3` modes.
  - Corrupt controls: BOTH `rigidity_exact.py --corrupt --nmax 4` (`MISMATCH: n=3: cross-polytope zero modes 6, expected 7`) and `modp_check.py --corrupt` (`MISMATCH: mod 1000000009 n=3 cp: got (6, 0), expected (7, 0)`) exit **`1`** across all `3` modes.
  - `test_rigidity_exact.py`: **`Ran 22 tests — OK`** under both `-I -B -W error` (`36.6s`) and `-I -O -B -W error` (`37.3s`).
- **Zero-Shared-Code Independent Pure-$\mathbb{Q}$ / $\mathbb{Q}(i)$ Verification:**
  - Re-implemented exact Gaussian elimination over $\mathbb{Q}$ and $\mathbb{Q}(i)$ (via real $2\times 2$ block embedding) from scratch for `n = 2..5` (`lone cross-polytope`, `generic Pythagorean phase q`, `q = 0`): reproduced `n=2: (4,0)/(2,0)/(3,1)`, `n=3: (6,0)/(3,0)/(6,3)`, `n=4: (10,2)/(6,2)/(10,6)`, `n=5: (15,5)/(10,5)/(15,10)` verbatim (`INDEP_105_MATCHES_PR105_TABLE=True`).
- **Read-Only `git merge-tree --write-tree`:** **`RC = 0`** vs `origin/main` (`96f7bc7e`) and vs `#106, #107, #109, #111`.
- **Non-Blocking Polish Notes (carried from prior draft review on `31f3c565`, no math/CI impact):**
  1. `test_rigidity_exact.py:120-125` launches two concurrent `rigidity_exact.py --check` subprocesses via bare `subprocess.Popen` without a `with`/timeout-kill cleanup handler and hardcodes `["-I", "-B"]` rather than forwarding `-O`/`-W error` (passed cleanly in `36.6s` vs `600s` cap on this host; worth hardening with `subprocess.run` in a follow-up).
  2. Minor nits: `modp_check.py:138` computes unused `ii`; `rigidity_exact.py:342,345` omits explicit `encoding="utf-8"`.
- **Verdict:** **`APPROVE`**.

---

## 2. PR `#109` — Universal Rigidity of Cross-Polytope & Fixed-Lattice Periodic Framework (`97f5252c`)

- **PR Identity & CI:** `OPEN`, `isDraft: false`, `MERGEABLE` (`mergeStateStatus: BLOCKED` awaiting formal approval), author `orda-aska`, branch `universal-rigidity-note`, `HEAD = 97f5252c4e152ef54ea915115ccf21a5c30d5588`, strictly additive **`5 files changed, 940 insertions(+)`** in `results/rigidity-universal/` (`0` existing files/workflows touched). GitHub Actions `make verify` (Python `3.11 / 3.12 / 3.13`): **`3/3 SUCCESS`**.
- **Checksums, Hygiene & Static Audit (`100.0%` PASS):**
  - `python3 -I -B tools/sha256check.py results/rigidity-universal/SHA256SUMS`: **`4 checksums OK`**.
  - `python3 -I -B tools/sha256check.py commitment/SHA256SUMS`: **`15 checksums OK`**.
  - `python3 -B tools/test_build_certificates.py`: **`Ran 22 tests — OK`**.
  - AST & hygiene: `0` bare `assert`s, `0` CRLF, `0` host-path leaks (single float literal `0.8` at `universal_rigidity_check.py:174` is purely the Erdős–Rényi sampling probability in `random_framework(rng, d)`; all algebraic checks use pure `Fraction`); `aletheia audit-check results/rigidity-universal --strict-ancestors --safety-scan`: **`PASS`** (`rc = 0`, `failures = []`, `safety = 0`).
- **3-Mode Isolated Execution (`-I -B`, `-I -O -B`, `-I -B -W error` — `100.0%` PASS):**
  - `universal_rigidity_check.py`: exits **`0`** with **bit-identical stdout** (`sha256: 909d305555f66b6fc46a0cb72c9559ee5f3505200ed2640b84693a79193c9e0f`) across all `3` modes.
  - `test_universal_rigidity.py`: exits **`0`** (`15/15 OK`) across all `3` modes.
  - `universal_rigidity_check.py --corrupt`: exits **`1`** (`CHECK FAILED: n=3 c=1/2: ['equilibrium at vertex 0', ...]`) across all `3` modes.
- **Independent Proof & Zero-Shared-Code Pure-$\mathbb{Q}$ Verification:**
  - Read `PROOF.md` Propositions 1–6 and §6 line-by-line: Maxwell's identity ($\operatorname{tr}\Omega = 2\sum\omega_e$), equal-bar PSD obstruction ($V \ge d+2$), regular-simplex bar-preserving non-congruence, cross-polytope $\Omega = -(W \otimes J_2)$, fixed-lattice positive stress $\tau_i = c r_i / (1-c)$, and direct energy proof of fixed-lattice universal rigidity are mathematically sound and honestly scoped (`KNOWN`, zero hype, explicitly non-conflicting with free-lattice fold drafts `#106/#107`).
  - Independent pure-`Fraction` implementation across `n = 2..5`, `c in {1/3, 2/5, 3/4}`, with asymmetric positive intra weights `w_ij = i + j + 1`: confirmed exact force balance (`0`), exact free-lattice stress tensor $S = \operatorname{diag}(4 c r_i)$, and $\operatorname{rank}(\Omega(0)) = 2n - 1$ with $\ker(\Omega(0)) = \operatorname{span}(\mathbf{1})$ (`INDEP_109_PROPS_5_6_AND_SEC6_EXACT=True`).
- **Read-Only `git merge-tree --write-tree`:** **`RC = 0`** vs `origin/main` (`96f7bc7e`) and vs `#105, #106, #107, #111`.
- **Non-Blocking Doc Polish Note (carried from prior draft review on `97f5252c`):**
  1. `results/rigidity-universal/README.md:39,41` cites `S = T` and states *"The symbols S, T, W and Omega(0) are defined in PROOF.md"*, whereas `T = sum_e omega_e l_e (x) L_e` is verified in `universal_rigidity_check.py:359,366` but omitted from `PROOF.md` §6 (which defines `S = diag(4 c r_i)`). Purely editorial — `PROOF.md` itself is self-contained and exact; easy 1-line follow-up.
- **Verdict:** **`APPROVE`**.
