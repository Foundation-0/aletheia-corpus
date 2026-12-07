# Brief: Blinded 2-Arch H4 Audit — `EXP-UZU-FEISTEL-TRELLIS-HAD163-SILIKERNELS` (`council-uzu-braid`)

## Mission
Run an independent **2-architecture blinded external-CLI audit** (`SOP-11`, strict **H4 0-Claude**, `$0.00` GPU spend, `<350 MiB` RAM) of our `BRAID_WIN` study `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/` (`BF16BitPack.lean` `47/47` Pure-`Init` Lean `4.36.0` + Python/C11 heavy-tail MoE & `EKA-1` benchmark, receipt `UZU_FEISTEL_BRAID_RECEIPT.md` `1a502639`) to certify whether it is **`BLINDED_PASS (0 P0 | 0 P1)`** for `SOP-14` promotion into `Moissanite-Labs/sili-vertical` (`EKA-1`) / `SiliQuant`.

## Protocol (SOP-11, SOP-20, Strict H4 0-Claude)
1. **Read-Only Clean Snapshot (`$HOME/.cache/aletheia-snaps/uzu_braid_audit/`):**
   - Copy ONLY source files (`.lean`, `.py`, `.c`, `lakefile.toml`, `lean-toolchain`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md` — ZERO `.lake`, ZERO `.pyc`, ZERO ELF binaries, ZERO host paths!) and `chmod -R a-w`.
   - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names in external reviewer prompts!
2. **2-Architecture Independent External-CLI Panel via `scripts/ext_worker_run.py`:**
   - Reviewer 1: **`vibe`** (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
   - Reviewer 2: **`hermes`** (`deepseek-v4.1-flash-1017`, or `commandcode`/`qwen` fallback if needed; `opencode-go` hit monthly 429 so skip `opencode-go`)
   - Have both reviewers adversarially audit:
     - `BF16BitPack.lean` for vacuity, tautologies, axiom smuggling (`sorryAx`/`Lean.ofReduceBool`/`Classical.choice`), misstated IEEE-754 BF16 `| 0x4300` (`x <= 128`) or FP16 `| 0x6400` (`x <= 1023`) bit-semantics, or Feistel `0xCFCCB83F` / `biased_weights <= 109` edge cases.
     - `stage1_feistel_had163_verify.py` & C11 micro-kernel for benchmark leakage, unfair bit-width matching, data-leakage in `ActGram-EF` calibration (`X_cal` vs `X_test`!), C11 UB/overflow/aliasing, R5 adversarial control rigor, and `STAGE1_VERDICT.json` <-> `STAGE1_REPORT.md` parity.
3. **Independent Local Verification (`$0` Spend):**
   - Run `leanchecker --fresh BF16BitPack` + `VerifyAxioms` live!
   - Run `3x python3 -I -B`, `-I -O -B`, `-I -B -W error` (0 bare `assert`s, bit-exact determinism, `0 B` stderr), compile C11 in `/tmp` with `-O2 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all`, run & delete temp ELF (`0` ELF left behind!), run `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene --strict-ancestors`.
4. **Teardown & Report:**
   - Delete `$HOME/.cache/aletheia-snaps/uzu_braid_audit/` cleanly (`SNAP_GONE=1`, `PYCACHE=0`).
   - Write report: `$HOME/Projects/expedition/verification/reports/AUDIT_UZU_FEISTEL_BRAID_DEC05.md`
   - Write raw critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_UZU_BRAID_CRITIQUES.md`
   - Tail-append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.

## Exit (SOP-17, SOP-20)
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, verdict `BLINDED_PASS` or `HOLD`, P0/P1/P2 counts, reviewer statuses, `leanchecker --fresh` + `3x -I` + ASan/UBSan confirm, report path + `sha256`, `SNAP_GONE=1`) + `swarm_wait(since=<head>, mentions_only=True)`.
