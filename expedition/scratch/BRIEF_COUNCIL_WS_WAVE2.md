# Brief: Blinded 2-Arch H4 Audit — `astra-ws-wave2` (`431/431 []` Pure-`Init` Lean `4.36.0`: `W4/W5/W6`) (`council-ws-wave2`)

## Mission
Run an independent **2-architecture blinded external-CLI audit** (`SOP-11`, strict **H4 0-Claude**, `$0.00` spend, `<350 MiB` RAM) of `$HOME/Projects/expedition/studies/astra-ws-wave2/` (`CWCSiliQuantCert.lean` `162/162 []`, `F4OctonionCert.lean` `168/168 []`, `SSMLambda0Cert.lean` `101/101 []`, `STAGE1_VERDICT.json` `2257ce92`, receipt `ASTRA_WS_WAVE2_RECEIPT.md` `0d8e32b4`) to certify **`BLINDED_PASS (0 P0 | 0 P1)`** for `SOP-14` promotion!

## Protocol (SOP-11, SOP-20, Strict H4 0-Claude)
1. **Clean Read-Only Snapshot (`$HOME/.cache/aletheia-snaps/ws_wave2_audit/`):**
   - Copy ONLY source/verdict/report files (ZERO `.lake/`, ZERO `.pyc`, ZERO host paths) and `chmod -R a-w`.
   - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names in external reviewer prompts!
2. **2-Architecture Independent External-CLI Panel via `scripts/ext_worker_run.py`:**
   - Reviewer 1: **`vibe`** (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
   - Reviewer 2: **`hermes`** (`deepseek-v4.1-flash-1017`)
   - Adversarially check ONLY real P0/P1/P2 defects across:
     - `W4` (`CWCSiliQuantCert.lean`): `M=76`, `2,432` even (`d_E^2=8`) vs `4,864` full (`d_E^2=4`), `M<=88`, 6-sparse vs Gauss/Paley `H_24` honest bounds.
     - `W5` (`F4OctonionCert.lean`): `W(F_4)` `1,152` dims `[0,1,0,1,0,2,0,3]` `deg<6` rank=0 vs `J_6`, `W(B_4)` deg 4, `J_3(O)_0` deg 3 `det X`, `J_4=-1/2 e_6`, clean-room `lic=null` integrity.
     - `W6` (`SSMLambda0Cert.lean`): `λ=0` zero-cross-talk + BM25 invariance + honest 2-hop inter-doc reset obstruction & summary bridge recovery.
     - Axiom/coverage soundness (`431/431 []` literal empty axioms, `0` disallowed axioms, `0` bare `assert`s, R5 controls, report <-> JSON parity).
3. **Independent Local Verification:**
   - Isolated `lake build` (`0`w) + `6/6` `leanchecker --fresh RC=0` + live axiom coverage check (clean `.lake/` after).
   - `3x python3 -I -B`, `-I -O -B`, `-I -B -W error` (bit-exact, `0` bare `assert`s, `0 B` stderr, `84/84` UT, `18/18` R5).
   - `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene --strict-ancestors`.
4. **Teardown & Report:**
   - Delete `$HOME/.cache/aletheia-snaps/ws_wave2_audit/` (`SNAP_GONE=1`, `PYCACHE=0`).
   - Report: `$HOME/Projects/expedition/verification/reports/AUDIT_ASTRA_WS_WAVE2_DEC05.md`
   - Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_WS_WAVE2_CRITIQUES.md`
   - Tail-append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.

## Exit (SOP-17, SOP-20)
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, verdict `BLINDED_PASS` or `HOLD`, P0/P1/P2 counts, reviewer statuses, `431/431 []` + `6/6` `leanchecker --fresh RC=0` confirm, report path + `sha256`, `SNAP_GONE=1`) + `swarm_wait(since=<head>, mentions_only=True)`.
