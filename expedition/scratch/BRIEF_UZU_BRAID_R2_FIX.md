# Brief: Surgical R2 P1 Closure — `EXP-UZU-FEISTEL-TRELLIS-HAD163-SILIKERNELS` (`uzu-braid-r2-fix`)

## Mission
Close all `3` P1 findings from `AUDIT_UZU_FEISTEL_BRAID_DEC05.md` (`54e00621`, `HOLD: P0=0 | P1=3 | P2=16`) inside `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/` (`$0.00` spend, strict `H4` 0-Claude, `<350 MiB` RAM) so R2 blinded audit clears `0 P0 | 0 P1` for `SOP-14` promotion!

## Exact 3 P1 Closures (Read `$HOME/Projects/expedition/verification/reports/AUDIT_UZU_FEISTEL_BRAID_DEC05.md` bounded `<=120L` slices first!)
1. **P1-1 (Exact Bit-Width Parity — `D1(no_diag)` Zero-Extra-Bit Arm):**
   - Count `diag_d` metadata bits explicitly in effective `bpw` whenever `diag_d` is stored, AND promote the zero-extra-bit **`D1_no_diag`** (`Had.16.3 + ActGram-EF` without per-row `diag_d` storage, `0.00` extra bpw — which beat `D1(diag)` across `2-4b` at `19.59/25.18/28.88 dB` heavy-tail & `25.34/30.15/33.06 dB` `EKA-1`!) as the primary matched-bpw `BRAID` arm alongside explicit `effective_bpw` reporting for every arm!
   - Ensure `STAGE1_VERDICT.json` records `effective_bpw` for EVERY arm (A, B, C, D0, D1_no_diag, D1_diag) and checks bit-width parity fail-closed!
2. **P1-2 (Exact `STAGE1_REPORT.md` <-> `STAGE1_VERDICT.json` Parity):**
   - Fix the `SOP-22b` prose contradiction (`"monotonically +0.55..+5.15"` vs actual `p=1.0` `-0.12/-0.10` and `3b` `5.15 -> 4.59`) and auto-generate or strictly verify EVERY number in `STAGE1_REPORT.md` against `STAGE1_VERDICT.json` (plus add a `--check` parity verification mode!).
3. **P1-3 (Fail-Closed `VerifyAxioms` Coverage Gate):**
   - Upgrade `VerifyAxioms.lean` + Python verifier so every public theorem/lemma in `BF16BitPack.lean` is programmatically enumerated (zero omitted theorems!), `#print axioms` output is parsed fail-closed (`0` `Classical.choice`/`sorryAx`/`Lean.ofReduceBool`/custom axioms), and `leanchecker --fresh BF16BitPack` + `VerifyAxioms` BOTH return `RC=0`!
4. **Quick High-Leverage P2 Cleanups:** Close any low-risk P2s from `AUDIT_UZU_FEISTEL_BRAID_DEC05.md` that take <2 minutes without scope creep.

## Verification Gates
- `lake build` (`0` warnings) + `leanchecker --fresh BF16BitPack RC=0` + `leanchecker --fresh VerifyAxioms RC=0` + fail-closed axiom coverage check (`47/47` public theorems covered, `0` disallowed axioms).
- `3x python3 -I -B`, `-I -O -B`, `-I -B -W error` (bit-exact determinism, `0` bare `assert`s, `0 B` stderr, `PYCACHE=0`).
- C11 compile in `/tmp` with `-O2 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all`, run & delete temp ELF (`0` ELF left behind, `0 B` stderr).
- `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene --strict-ancestors PASS`.
- Write receipt `$HOME/Projects/expedition/scratch/UZU_BRAID_R2_FIX_RECEIPT.md` and tail-append `AUDIT_LOG.md`.

## Exit (SOP-17, SOP-20)
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, `3/3` P1 closure summary, exact `D1_no_diag` `2/3/4b` SQNR & `effective_bpw`, `leanchecker --fresh` + coverage count, `3x -I` hash, receipt path + `sha256`) + `swarm_wait(since=<head>, mentions_only=True)`.
