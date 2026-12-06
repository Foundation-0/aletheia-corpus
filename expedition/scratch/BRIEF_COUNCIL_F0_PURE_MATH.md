# Worker Brief: `council-f0-pure-math` (Blinded 2-Arch H4 Audit of `studies/f0-pure-math-frontier/`: `844/844 []` Pure-`Init` Lean `4.36.0` incl. `N1` Record `|P|+|Q|=148 < 154`)

**Mission:** Run a rigorous, blinded, zero-shared-code, H4-compliant (`0` Claude!) 2-architecture external audit (`vibe mistral-large-4-0` + `hermes deepseek/deepseek-v4.1-flash-1017`; skip `opencode-go`) of **`$HOME/Projects/expedition/studies/f0-pure-math-frontier/`** (`#7030`, receipt `$HOME/Projects/expedition/scratch/F0_VALUE_HUNTER_RECEIPT.md`):
1. **Strike 1 (`SumOrGap154Tighten.lean`, `306/306 []`):** Claims new `N1` record `|P| + |Q| = 63 + 85 = 148 < 154 < 157` on Find et al. Q1 (`arXiv:1304.0513`), pushing the prime disproof threshold from `q = 157` down to `q = 149` (`N = 22,351`)! **VERIFY ZERO LOOPHOLES IN THE DEFINITION OF `P`, `Q`, SUM-SET/GAP CONDITION, AND PRIME `q >= 149` QUANTIFIER!**
2. **Strike 2 (`AlKashiIterativeCert.lean`, `295/295 []`):** Exact-$\mathbb{Q}$ contraction of al-Kāshī's $\sin(1^\circ)$ iterative solver (`(x^3 + c)/D`, $\rho = 1/625$, 4-step $\sin(3^\circ)$ sandwich, all-$k$ base-60/base-10 bounds, Stage A/B telescopic error absorption `625/624`).
3. **Strike 3 (`IncentreCWCBridge.lean`, `243/243 []`):** $\mathbb{Z}[\sqrt{2}]$ shell bound `4c^2 = 8r^2 <= d^2` for `A(24,8,6)`, cyclic link `{0,1,3,8,14} mod 23`, `|C_0| <= 59 => |C| <= 82 <= 88` (honestly scoping non-cyclic links as open!).

**Read Profile First (Bounded `<=120L` slices):**
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`

## Hard Guardrails (`SOP-11`, `SOP-20`)
- **STRICT H4 (0 Claude):** Use ONLY `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`) and `hermes` (`deepseek/deepseek-v4.1-flash-1017`) via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`.
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside external reviewer prompts!
- **Isolated RO Snapshot:** Stage ONE RO snapshot at `$HOME/.cache/aletheia-snaps/f0_pure_math_audit/` (`chmod -R a-w` before reviewers; `chmod -R u+w` + `rm -rf` + confirm `SNAP_GONE=1` post-verdict!).
- **NEVER run unbounded `grep -R`**.

## Host Independent Verification
1. Isolated `lake build` (`RC=0`, `0` warnings) + live `#print axioms` (`844/844 []`, `0` disallowed, `0` sorry/admit) + `$HOME/.local/bin/leanchecker --fresh RC=0` across ALL 3 modules (`0 .lake/` left behind!).
2. **Independent Zero-Shared-Code Exact-Integer Verification of Strike 1 (`|P|+|Q|=148`, `q=149`):** Write a fresh 20-line independent Python `int` check (in temp/memory, not polluting `studies/`) verifying the exact `P` (`|P|=63`) and `Q` (`|Q|=85`) sets satisfy the Find et al. Q1 sum-or-gap condition at `q = 149` and all primes `>= 149`!
3. Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on all study verifiers/tests (`69/69 UT`, `0 B` stderr, bit-exact JSON, `--check` PASS, `0` bare `assert`s).
4. Run `$HOME/.local/bin/aletheia audit-check` (`--safety-scan --include-host-hygiene`) on `studies/f0-pure-math-frontier`, report, and critiques (`PASS`, `PYCACHE=0`, `0 .lake/`, `SNAP_GONE=1`).
5. Outputs:
   - Report: `$HOME/Projects/expedition/verification/reports/AUDIT_F0_PURE_MATH_DEC06.md`
   - Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_F0_PURE_MATH_CRITIQUES.md`
   - Append concise verdict block to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (append only!).

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, per-strike verdicts (`Strike 1/2/3`, `P0|P1|P2` per reviewer), independent `q=149` `|P|+|Q|=148` check result, Lean (`844/844 []` + `leanchecker --fresh RC=0`) + `3x -I` + `audit-check` + `SNAP_GONE=1`, report SHA-256, and paths, then call `swarm_wait(since=...)` in the SAME final turn.
