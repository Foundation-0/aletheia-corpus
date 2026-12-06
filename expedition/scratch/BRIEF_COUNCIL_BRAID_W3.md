# Brief: Blinded 2-Arch H4 Audit — `astra-braid-wave3` (`290/290` Pure-`Init` Lean `4.36.0`: `B1` Chantless Crossover & `B2` `OrthNull` × Gate × `W_white`) (`council-braid-w3`)

## Mission
Run an independent **2-architecture blinded external-CLI audit** (`SOP-11`, strict **H4 0-Claude**, `$0.00` spend, `<350 MiB` RAM) of `$HOME/Projects/expedition/studies/astra-braid-wave3/` (`ChantlessFeistelCert.lean` `142` thms + `OrthGateWhiteCert.lean` `148` thms = `290/290`, receipt `ASTRA_BRAID_WAVE3_RECEIPT.md` `902cfe75`) to certify **`BLINDED_PASS (0 P0 | 0 P1)`**!

## Protocol (SOP-11, SOP-20, Strict H4 0-Claude)
1. **Clean Read-Only Snapshot (`$HOME/.cache/aletheia-snaps/braid_w3_audit/`):** Copy ONLY source/verdict/report files (ZERO `.lake/`, ZERO `.pyc`, ZERO host paths) and `chmod -R a-w`. Zero model/vendor/tier/CLI names in external reviewer prompts!
2. **2-Architecture Independent External-CLI Panel via `scripts/ext_worker_run.py`:**
   - Reviewer 1: **`vibe`** (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
   - Reviewer 2: **`hermes`** (`deepseek-v4.1-flash-1017`)
   - Adversarially audit `B1` (`rho*=(a_lo-a_hi)/(1-a_lo)` crossover, `BitVec 32` bijectivity, `D_totmatched` bit-budget parity, held-out `rho*` vs cal, dead-expert pruning honesty), `B2` (`OrthNull` × `<0.05%` gate commutation iff, naive vs repaired `P_null (M_g ⊙ ΔW)` `0` Q-leakage, `H_128` delocalized obstruction, `W_white` `PR 3.05->64` & `Margin@10`), exact Lean-vs-prose/JSON scope honesty (no unproven premises advertised as unconditional!), `290/290` axiom/coverage soundness, and R5 controls.
3. **Independent Local Verification:** Isolated `lake build` (`0`w) + `4/4` `leanchecker --fresh RC=0` + live axiom coverage check (clean `.lake/` after), `3x python3 -I -B` / `-I -O -B` / `-I -B -W error` (`0` bare `assert`s, `18/18` R5, bit-exact), `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene --strict-ancestors`.
4. **Teardown & Report:** Delete snapshot (`SNAP_GONE=1`, `PYCACHE=0`). Write report `$HOME/Projects/expedition/verification/reports/AUDIT_ASTRA_BRAID_W3_DEC05.md`, critiques `scratch/BLIND_AUDIT_BRAID_W3_CRITIQUES.md`, tail-append `AUDIT_LOG.md`.

## Exit (SOP-17, SOP-20)
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, verdict `BLINDED_PASS` or `HOLD`, P0/P1/P2 counts, reviewer statuses, `290/290` + `4/4` `leanchecker --fresh RC=0` confirm, report path + `sha256`, `SNAP_GONE=1`) + `swarm_wait(since=<head>, mentions_only=True)`.
