# Vibe Flash Lean Compiler (`--pool lean`) & PR Shipper Brief: Compile `HigherRankShtukaComparison.lean` (140 Pure-`Init` Theorems) and Ship Door 50 to `Foundation-0/math0`

**Model:** `vibe mistral-5-0-flash`. **Zero Gemini tokens.** Follow `apros` (`~/.agents/skills/apros/SKILL.md`, `verify_apros_gate.py --dupes --strict` MUST exit `0` with `0` failures and `0` warnings on PR title, staged PR body, live re-fetched PR body, `README.md`, and `REPORT.md`!).

## Source Directory
Source dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door50_higher_rank_shtuka_functoriality`
Contains: `HigherRankShtukaComparison.lean` (140 theorem declarations, `import Init` only), `lakefile.toml`, `lean-toolchain` (`leanprover/lean4:v4.37.1`), `DOOR50_HIGHER_RANK_SHTUKA_REPORT.md`, `verify_door50_exact.py`, `certificates.json`, `R4.txt`, `SHA256SUMS`.

## Step 1 — Guarded Lean Compilation & `leanchecker --fresh` (K-06 `--pool lean` MANDATORY!)
1. Clone `Foundation-0/math0` into **`$HOME/.cache/pr_stage/math0-door50`** (NEVER `/tmp`!).
2. Stage clean study into `studies/higher-rank-shtuka-integral-functoriality/` (renaming `DOOR50_HIGHER_RANK_SHTUKA_REPORT.md` -> `REPORT.md`, `verify_door50_exact.py` -> `verify_higher_rank_shtuka.py`, adding a clean `README.md`, excluding `astra_ultra_door50.log`, `vibe_*.log`, `__pycache__`).
3. Verify `HigherRankShtukaComparison.lean` has ONLY `import Init` and ZERO `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `partial`.
4. Compile `HigherRankShtukaComparison.lean` **strictly wrapped with `host_resource_guard.py --exec --pool lean`** (NEVER run raw `lake build` unguarded!):
   ```bash
   python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 11 --wait-seconds 600 --timeout-seconds 900 -- bash -lc 'cd "$HOME/.cache/pr_stage/math0-door50/studies/higher-rank-shtuka-integral-functoriality" && lake build && "$HOME/.local/bin/leanchecker" --fresh HigherRankShtukaComparison'
   ```
   - If any minor Lean `v4.37.1` pure-`Init` syntax/elaboration adjustment is needed, fix it cleanly WITHOUT adding `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`/`partial`, re-run the guarded `lake build && leanchecker --fresh HigherRankShtukaComparison` until exit `0` with `0` warnings, and record the exact count of repairs in the receipt!
   - Also run an axiom audit (via a small temp Lean `#print axioms` check deleted before commit) to verify ZERO custom axioms (only standard Lean core axioms `propext`, `Classical.choice`, `Quot.sound`).
   - Update the status note in `HigherRankShtukaComparison.lean` and `REPORT.md` from `uncompiled_source` to `compiled_verified` (`leanprover/lean4:v4.37.1`, `lake build` + `leanchecker --fresh` exit `0`), and make sure `.lake/` build directory is NOT committed (add `.gitignore` ignoring `.lake/` and `__pycache__/`!).

## Step 2 — Full R4 Verification & Cleanliness INSIDE the Final Staged Git Clone
1. Run `python3 -I -B verify_higher_rank_shtuka.py`, `python3 -I -O -B verify_higher_rank_shtuka.py`, and `python3 -I -B -W error verify_higher_rank_shtuka.py` — confirm ALL 3 exit `0` with byte-identical stdout! Save output to `R4.txt`.
2. Regenerate `SHA256SUMS` covering all committed files (excluding `.lake/` and `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` exits `0` (`100% OK`).
3. Scrub ANY occurrence of `Door 50`, `door50`, `Door 34`, `door34`, `LPI-`, `SOP-`, `CS-[0-9]`, `Track S`, `KG-`, `[REDACTED_SECRET:unix_home_path]`, or model/vendor/CLI names across `README.md`, `REPORT.md`, `HigherRankShtukaComparison.lean` comments, `verify_higher_rank_shtuka.py` comments, and `PR_BODY.md` (reference public `Foundation-0/math0#456` instead of `Door 34`!).
4. Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on PR title, staged PR body, `README.md`, and `REPORT.md` — MUST exit `0` with **`0` failures, `0` warnings**!
   - Key verified findings to summarize crisply (zero em dashes, zero `@`-mentions, Raz voice):
     - **140 pure-`Init` Lean `v4.37.1` theorems** (`lake build` + `leanchecker --fresh` exit `0`, zero custom axioms, zero `sorry`/`native_decide`).
     - Exact integral comparison between symmetric powers $\mathrm{Sym}^m$ and divided powers $\Gamma^m$ over $\mathbb{Z}, \mathbb{Z}_\ell, \mathbb{Z}/\ell^n$: exact integer pseudo-inverse $P = \mathrm{diag}(L/\binom{m}{j})$ with $L = \operatorname{lcm}(1, \dots, m+1)/(m+1)$ ($DP = PD = LI$), tightening the raw $v_\ell(m!)$ bound to $v_\ell(L)$ (showing invertibility persists at primes below $m!$).
     - Full adjoint rank-$r$ ($r \ge 3$, dimension $d = r^2 - 1$) order index $r^{d-1}$ and trace-Gram $2(d-1)$ factors of $r$, plus integral order identification across integrally isogenous realizations of the same functorial lift.
     - Explicit finite-scale flag comparison inequalities and positive-mass Frobenius uniqueness, alongside sharp impossibility proofs ruling out a universal cutoff $U_0(r, \theta, \Delta)$ across all filter indices under the stated axioms.

## Step 3 — Open PR & Cleanup
1. Branch: `feat/higher-rank-shtuka-integral-functoriality` (base `main`).
2. Push branch and open PR on `Foundation-0/math0` via `gh pr create`.
3. Re-fetch live PR title & body via `gh pr view <num> --json title,body` and re-run `verify_apros_gate.py --dupes --strict` on the live body -> `0/0`!
4. Delete `$HOME/.cache/pr_stage/math0-door50` cleanly after live verification.
5. Write `MATH0_DOOR50_SHTUKA_PR_RECEIPT.md` in the current working directory (`door50_higher_rank_shtuka_functoriality/`) with PR URL, branch, commit SHA, exact Lean build + `leanchecker --fresh` + axiom audit + repair count, R4 3-mode verification, `sha256sum -c`, `apros 0/0`, and staging cleanup confirmation.
