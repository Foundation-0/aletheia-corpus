# Brief: Exact M(2..7) + M(8) Witness, Pure-Init Lean 4.37.1 Certification & PR Ship for Binary Single-Deletion Covering (`formal-conjectures#12811`)

## Context & Current State
Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/qwen4_deletion_covering_bd`

An earlier frontier run established:
- **Exact new minimal periods (`search/exact_mn_fc.c`, `verify_deletion_covering.py`):**
  - `M(2) = 2`, `M(3) = 2`, `M(4) = 6`, `M(5) = 10` (reproducing prior art)
  - **`M(6) = 16`** (`"0001010111011001"`, ratio `6*16/64 = 3/2 = 1.5000`, exhaustive brute-force minimality)
  - **`M(7) = 24`** (`"000100010110010101111011"`, ratio `7*24/128 = 21/16 = 1.3125`, exhaustive minimality via `search/exact_mn_fc`)
  - **`M(8) >= 35`** lower bound from `exact_mn_fc` (note: line 140 of `verify_deletion_covering.py` has a `# placeholder` string for `n=8` that MUST be replaced by a real verified `n=8` cyclic covering word, or exact `M(8)` if found quickly!).
- **Math Notes & Blueprint:** `MATH_NOTES.md` (`8,030 B`) and `LEAN_SPEC.md` (`6,767 B`).
  - **CRITICAL MATH CORRECTION TO FIX IN `MATH_NOTES.md`:** In section `L0`, the naive bound `p * n >= 2^{n-1}` gives `n * M(n) / 2^n >= 1/2` (NOT `1`!). To prove the classical lower bound `B_D >= 1`, you MUST use the exact average/typical run-count bound: typical strings `y in {0,1}^{n-1}` have `runs(y) = n/2 + O(sqrt(n))`, and deleting 1 bit changes the run count by at most 2, so any window `x` covering a typical `y` has `runs(x) <= n/2 + O(sqrt(n))`, giving `p >= (1 - o(1)) * 2^{n-1} / (n/2) = (1 - o(1)) * 2^n / n` -> `B_D >= 1`! Fix `L0` rigorously (distinguishing the exact finite bound `n * M(n) / 2^n >= 1/2` from the asymptotic typical-runs bound `B_D >= 1`)!
  - Also keep Law-4 honesty crystal clear: **we did NOT break `B_D <= 4` asymptotically** (`1 <= B_D <= 4` remains open); our concrete verified contributions are exact new values `M(6) = 16`, `M(7) = 24` (showing the ratio drops `1.5625 -> 1.5000 -> 1.3125`), an explicit `n=8` certified upper-bound witness + `M(8) >= 35` lower bound, exact algebraic obstruction proofs (`runs-mod-3` density `1/3`, `VT_0(n)` De Bruijn shift-bridge `Theta(log n)` tax), and pure-`Init` Lean 4.37.1 certification matching `CoversByDeletion` from `formal-conjectures#12811`!

## CRITICAL HOST & LEAN SAFETY RULES (MUST OBEY)
1. **NEVER run `leanchecker --help` or `leanchecker --version`!** Lean 4.37.1 hangs forever and leaks 10–16 GiB RAM on `--help`/`--version`. Always run `timeout 300 $HOME/.local/bin/leanchecker --fresh <ModuleName>` directly!
2. **NO GPU + Lean overlap & Host Guard (`K-06`):** Before running `lake build` or `leanchecker --fresh`, check `MemAvailable >= 12 GiB` and GPU memory `< 200 MiB`, and serialize Lean checks with `flock "$HOME/.cache/aletheia-pools/lean.lock"`.
3. **Staging hygiene:** Stage clones strictly under `$HOME/.cache/pr_stage/<slug>/` (NEVER `/tmp`), and delete ALL staging directories after pushing and fresh-clone verification!

## Tasks (Execute End-to-End)
1. **Find & Verify a Real `n=8` Witness (No Placeholders!):**
   - Inspect `search/exact_mn_fc.c` and `verify_deletion_covering.py`.
   - Find a real verified cyclic covering word for `n=8` (e.g., running `search/exact_mn_fc` or a fast randomized/guided search for `<= 90s` to find the smallest verified `p <= 44` covering all 128 strings of `{0,1}^7` — clearly label whether it is an upper bound `M(8) <= p` alongside the verified lower bound `M(8) >= 35`, or exact `M(8) = p` if proven minimal!).
   - Verify `M(6) = 16` and `M(7) = 24` minimality cleanly (explicitly distinguishing what is exhaustively re-checked in Python vs checked by the C forward-checking searcher `search/exact_mn_fc.c` — include `exact_mn_fc.c` in the PR and verify `M(6)=16` exhaustively!).
   - Fix `L0` in `MATH_NOTES.md`, update `verify_deletion_covering.py` (stdlib-only, zero floats, zero bare asserts, 0 placeholders), and verify **3× R4 parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, 0 B stderr, byte-identical stdout SHA-256).

2. **Pure-`Init` Lean 4.37.1 Formalization (`lean/`):**
   - Create `lean/lean-toolchain` (`leanprover/lean4:v4.37.1`), `lean/lakefile.toml`, and `lean/BinaryDeletionCovering.lean` (pure `import Init`, ZERO Mathlib, ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`).
   - Formalize cleanly:
     (a) `CoversByDeletion` matching `formal-conjectures#12811`,
     (b) General exact counting lower bound `p * n >= 2^{n-1}` (and run-counting lemma: each length-`n` window produces at most `runs(w)` distinct single-deletions, with `runs(w) <= n`),
     (c) Kernel-checked (`by decide`) exact covering witnesses for **`n = 2..7`** (`p = 2, 2, 6, 10, 16, 24`) AND your real **`n = 8`** witness (`CoversByDeletion`), plus exact minimality (`¬ ∃ w of period < M(n)`) for `n = 2, 3, 4` (and `n = 5` if fast within `< 30s` in kernel!),
     (d) Exact Varshamov-Tenengolts `VT_0(n)` single-deletion perfection (`n = 2..7`) + exact product-cover lemma (`VT_0(a) x {0,1}^L` covers `{0,1}^{a+L-1}`) + tampered negative witness rejection!
   - Under `flock "$HOME/.cache/aletheia-pools/lean.lock"`, verify `lake build` (`RC=0`), `#print axioms` (standard `[propext, Quot.sound, Classical.choice]` only), and `timeout 300 $HOME/.local/bin/leanchecker --fresh BinaryDeletionCovering` (`RC=0`).

3. **Write Report & Open Verified PR on `Foundation-0/math0` (`apros 0/0`):**
   - Read `$HOME/.agents/skills/apros/SKILL.md` first.
   - Write `QWEN4_DELETION_COVERING_REPORT.md` in the workspace summarizing all verified results, exact `M(2..7)` + `M(8)` bracket, honest status on `1 <= B_D <= 4`, and verification receipts.
   - Check `gh pr list -R Foundation-0/math0 --state open --limit 15` to avoid collisions.
   - Stage in `$HOME/.cache/pr_stage/math0_binary_deletion_covering/` under `studies/binary-deletion-covering-exact/` (branch `feat/binary-deletion-covering-exact`), including `README.md`, `verify_deletion_covering.py`, `exact_mn_fc.c`, `lean/` (without `.lake/`), and `SHA256SUMS`.
   - Pass `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` (`0/0`) on `README.md`, staged PR body, and re-fetched live PR body. Zero em dashes, zero `@`-mentions, zero `/home/` paths, zero internal IDs (`QWEN4-*`, `OPUS-*`, `LPI-*`, `SOP-*`, `CS-*`, `Track *`), zero model/vendor/CLI names. End PR body with: `Posted via an automated research workflow on behalf of ahrazzle.`
   - Push, open PR on `Foundation-0/math0`, fresh-clone verify (`sha256sum -c SHA256SUMS`, 3× R4 `RC=0` with `0 B` stderr, `lake build` + `leanchecker --fresh RC=0`), verify live PR body `apros 0/0`, delete BOTH staging directories, and write `MATH0_DELETION_COVERING_PR_RECEIPT.md` (`<= 60 lines`).
