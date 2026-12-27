# Task: Fix All 4 M1 Max (`orda-aska`) Audit Findings on `Moissanite-Labs/holosphere#31` (R2 Patch + `apros 0/0` Reply)

You are a systems & ML verification engineer (`gpt-6.3-astra`, CPU-only `CUDA_VISIBLE_DEVICES=""`). Fix ALL FOUR findings reported by `orda-aska` in `Moissanite-Labs/holosphere#31#issuecomment-8106133887` cleanly, honestly, and rigorously (Law 2/3/4/5, `R4` `3x -I`, `SOP-24` `apros 0/0`).

## Input Context
- Read `$HOME/Projects/expedition/scratch/sprint_dec24/wave8_orda_response/holosphere_31_orda_comment.md` verbatim.
- Also check `$HOME/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/stage3_v3_2/SOP27_WHY_PEEL_STAGE3_V3_2.md` (for the exact `N* = 35,575` roofline derivation if referenced there).
- Inspect PR `#31` on `Moissanite-Labs/holosphere` (`gh pr view 31 --repo Moissanite-Labs/holosphere --json headRefName,headRefOid,baseRefName,files`).
- Clone or create a fresh git worktree from `$HOME/Projects/holosphere` checked out onto PR `#31`'s head branch under `$HOME/Projects/expedition/scratch/sprint_dec24/wave8_orda_response/wt_holosphere31` (DO NOT disturb any dirty files in `$HOME/Projects/holosphere`).

## Exact Fixes Required (All 4 Findings)
1. **Finding 3 — FP16 `CBNorm64` Silent-Zero Overflow (`||u||_2 = 436` & SPEC ceiling `16`):**
   - Implement **separate `gate` and `up` max-abs prescaling** in `CBNorm64` FP16 path (scale `gate` by `max(|gate|)` and `up` by `max(|up|)` before forming `x_b = gate * up` and squaring/rsqrt, then restore scale safely in FP32/FP16 without intermediate overflow!).
   - Verify in `verify_cdqi_v4.py`:
     - **Negative control:** naive FP16 `CBNorm64` under `||u||_2 = 436` fails (`256/256` silent-zero/NaN overflow), proving the bug is genuinely reproduced;
     - **Fix proof:** separate `gate`/`up` prescaling achieves **`0/256` failures** at `||u||_2 = 436` AND **`0` overflows** across all checkpoints at SPEC ceiling `16` (report exact max relative/abs error!).
2. **Finding 2 — Key-ID Clustering Confound & Key-ID-Free PCA Split:**
   - Replace/upgrade the default KV clustering screen to **key-ID-free recursive PCA splitting** (maximum leaf size `<= 5`, strictly zero access to key IDs or overwrite labels!).
   - Keep **honest matched controls** in `verify_cdqi_v4.py` and print BOTH **cluster-skip fraction** AND **actual KV-entry skip fraction** for:
     - (a) time-order blocks (`16`/cluster),
     - (b) legacy key-ID clustering (plus shuffled-ID null with same group sizes),
     - (c) **key-ID-free PCA splitting** (`<= 5` entries/leaf) — verifying `0` bound violations across all screens and proving key-ID-free PCA beats key-ID grouping on actual KV-entry skip rate across `8` seeds!
3. **Finding 1 — Cross-Platform ARM64 / x86-64 `verify_cdqi_v4.py` Robustness:**
   - Diagnose why unmodified `verify_cdqi_v4.py` exited `1` on ARM64 (`16x_512` `49.38% < 50%`, `512` recall `95.83% = 69/72` on a single training seed sensitive to `1e-7` BLAS rounding).
   - Keep deterministic fixed-seed reproducibility on the current platform AND make the gating criterion scientifically sound & architecture-independent (e.g., verify key-ID-free PCA entry-skip & 0 bound violations across `8` fixed seeds with a clear margin above `50%`, verify exact `Q15.16` integer dot-product bounds on all `612/612` rows, and document cross-ISA FP32 BLAS rounding sensitivity honestly without faking identical cross-ISA SHA hashes).
   - Confirm `verify_cdqi_v4.py` exits `0` cleanly in ALL THREE `R4` modes (`~/.venvs/aletheia-gpu/bin/python -I -B`, `-I -O -B`, `-I -B -W error`) with identical stdout SHA-256 and zero bare `assert`s!
4. **Finding 4 — Honest `W4` vs `W4-H64` Scope & Exact `N* = 35,575` Derivation:**
   - Update `README.md` and `WHY_PEEL.md` to explicitly state the honest negative/null result that plain `W4` matches `W4-H64` on the 46K-param checkpoints (`32-1,024` tokens) — `H64` Hadamard rotation is NOT needed at this small width/norm (`||u|| ~ 11.8`), and becomes relevant only when outlier spikes exceed FP16/INT4 headroom.
   - Add the **exact closed-form derivation** of `N* = 35,575` (exact rational formula + verification check inside `verify_cdqi_v4.py` showing the exact algebraic crossover between dense attention FLOPs and routing/pruning overhead at the exact parameter values!) so every number in `WHY_PEEL.md` is derived and code-verified!

## Verification, Hygiene & Shipping (`SOP-11b`, `SOP-24`)
- Recompute and verify `sha256sum -c SHA256SUMS` inside the study folder.
- Scan every touched/added file for zero `/home/` paths, zero secrets, zero internal IDs (`Track S*`/`SOP-*`/`LPI-*`/`EXP-*`/`CS-*`/`KG-*`), zero model/vendor names, zero `__pycache__`, zero weights committed (`WEIGHTS=0`).
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` on updated markdown (`README.md`, `WHY_PEEL.md`) and your PR `#31` reply comment (`0/0` PASS; include `> Automated posting by agentic team with human oversight.` ONCE at the bottom ONLY if this thread does not already have it — check existing comments on `holosphere#31` first!).
- Commit cleanly on PR `#31`'s branch, push to `origin`, post your concise technical reply on `Moissanite-Labs/holosphere#31`, and immediately fetch the live comment body via `gh api` and verify `verify_apros_gate.py --dupes --strict` (`0/0` PASS).
- Remove the temporary worktree `wt_holosphere31` after pushing.
- Write a compact `<=25L` receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/wave8_orda_response/HOLOSPHERE31_R2_RECEIPT.md` with: commit SHA, `3x R4` SHA-256, `SHA256SUMS` count, exact numerical proof for all 4 fixes, comment URL, and live `apros` status.
