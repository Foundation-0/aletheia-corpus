# P1 Closure Receipt: `SPRINT-P1-1` (`W1`) & `W4R2-P1-1` (`W4`)

- **Date (UTC):** `2026-12-06T04:45Z`
- **Worker:** `w1-w4-p1-closer` (`#6998`, closing the two confirmed `P1` items from `$HOME/Projects/expedition/verification/reports/AUDIT_ASTRA_W123_W4R2_DEC05.md`)
- **Compliance:** Pure-`Init` Lean `4.36.0` (`0` Mathlib, `0` external deps, `0` `sorry`/`admit`, `0` warnings), CPU-only offline (`$0.00`), `0` unbounded `grep -R`, `0` `.lake/` directories in `studies/`, `PYCACHE=0`, `0` `/home/` path literals.

---

## 1. `SPRINT-P1-1` (`W1` `CSR.WellFormed` Initialization, Preservation & Splice Closure)

- **Targets Updated:**
  - `$HOME/Projects/expedition/studies/astra_weight_space_dec05/WSCompilerCert.lean` (`57,713 B`, `sha256:bdef8877f6f7698b3c9559215f96c0aabe5962c7094891ea6242006660db3a9a`)
  - `$HOME/Projects/expedition/studies/astra_weight_space_dec05/VerifyAxioms.lean` (`4,180 B`, `sha256:f94fe1ed3e835607bed55dcdf85cc25526234ddcd63784411a758818b3865696`)
  - `$HOME/Projects/expedition/scratch/ASTRA_WEIGHT_SPACE_SPRINT_RECEIPT.md` (`16,667 B`, `sha256:1753a06ecdbcd427a1e20c83d16d1597e453efca6104ae84b245b1cdf9f27674`)
- **Formal Closure (Unconditional Pure-`Init` Proofs):**
  - Added `13` zero-axiom theorems (`106 -> 119`) in `WSCompilerCert.lean`:
    - `csrFromRules_wellFormed` (supported by `list_replicate_length`, `list_countP_go_succ`, `list_count_cons_bool`, `list_take_nil`, `list_take_count_mono`, `list_take_count_le`): proves `(csrFromRules rs).WellFormed` unconditionally for all `rs : List Bool`.
    - `csrUpdate_wellFormed` (supported by `csrUpdate_entries_length`): proves `(csrUpdate c e v).WellFormed` unconditionally for any `hc : c.WellFormed`, enabling arbitrary iterated splices.
    - `csrRow_update_eq`, `csrLookup_update_eq`: proves exact hit-row splice contents (`if v then [(0, 1)] else []`) and lookup value (`if v then 1 else 0`) under `c.WellFormed`.
    - `csrLookup_fromRules_update_ne`, `csrLookup_update_two_ne`: proves end-to-end single and two-step iterated non-target preservation from `csrFromRules` and `c.WellFormed`.
- **Lean `4.36.0` Verification:**
  - Isolated `lake build` (`LEAN_NUM_THREADS=1`): **`RC=0`**, `0` warnings.
  - `lake env lean VerifyAxioms.lean`: **`119/119`** declarations print literal `does not depend on any axioms` (`[]`, `missing=0`, `extra=0`, `order_match=True`, `0 B` stderr).
  - `lake env $HOME/.local/bin/leanchecker --fresh WSCompilerCert`: **`RC=0`**.
  - `lake env $HOME/.local/bin/leanchecker --fresh VerifyAxioms`: **`RC=0`**.
  - Study directory verified clean (`0` `.lake/`, `PYCACHE=0`, `15/15` manifest SHA-256s exact).

---

## 2. `W4R2-P1-1` (`W4` Pairwise Squared Euclidean Distance `d_E^2` Wording Closure)

- **Targets Updated:**
  - `$HOME/Projects/expedition/studies/astra-ws-wave2/STAGE1_REPORT.md` (`13,883 B`, `sha256:2c07e0fc2a46e44a2fb8fdc21a08c0269fc9f597fdb62e71ca757b9abec0132a`)
  - `$HOME/Projects/expedition/scratch/ASTRA_WS_WAVE2_RECEIPT.md` (`13,445 B`, `sha256:f310c1fddfc376fb409f9eee4324cf4269aa9ecdd48e498435934b10ac6dcf1b`)
- **Verified Unchanged (Already Accurate):**
  - `$HOME/Projects/expedition/studies/astra-ws-wave2/STAGE1_VERDICT.json` (`9,952 B`, `sha256:6bd022b3451f6f137ed2fb35eba02158fe12ad89f7aab463e031ece06af524f6`) already records `even_lift_min_d_euclid_sq: 8` and `full_lift_min_d_euclid_sq: 4`.
- **Closure Details:**
  - Replaced all false `"uniform d_E^2 = 8"` / `"at exact d_E^2 = 8"` / `"at d_E^2 = 8"` wording at `STAGE1_REPORT.md:25,30` and `ASTRA_WS_WAVE2_RECEIPT.md:24` with **minimum `d_E^2 = 8`** across all `2,432` even-parity lift directions (`same-support d_E^2 ∈ {8, 16, 24}`, `cross-support d_E^2 ∈ {8, 10, 12, 14, 16}`, total spectrum `{8, 10, 12, 14, 16, 24}`; vs `4,864` full-sign lift minimum `d_E^2 = 4` in `{4, 8, 10, 12, 14, 16, 20, 24}`), matching `CWCSiliQuantCert.lean` (`liftSameDist`, `liftCrossEight`) and `w4_cwc_siliquant.py`.
  - Updated `ASTRA_WS_WAVE2_RECEIPT.md` SHA-256 manifest (`29/29` files exact, `0` `.lake/`, `PYCACHE=0`).

---

## 3. Shared Verification Gates

- **`3x -I` Python Determinism (`-I -B`, `-I -O -B`, `-I -B -W error` in isolated temp copies):**
  - `W1` (`w1_ws_compiler.py --check` + `test_w1_ws_compiler.py`): **`3/3 RC=0`**, `0 B` stderr, bit-exact JSON (`sha256:645bed3c0a4094674b18dd799c889c34dc62000b71555ff07d674726dbcef774`), **`9/9 x 3 = 27/27 OK`** (including `8/8` R5 controls).
  - `W4` (`w4_cwc_siliquant.py --check` + `unittest discover` `test_w4_cwc_siliquant.py`): **`3/3 RC=0`**, `0 B` stderr, bit-exact JSON (`sha256:7af0dbc3721db44363505eb6b587d8b5972108462147a207059bc478dda6422b`), **`10/10 x 3 = 30/30 OK`** (including `6/6` R5 controls).
- **`aletheia audit-check` (`--safety-scan --include-host-hygiene --strict-ancestors`, plus `--lean-audit` on studies):**
  - `studies/astra_weight_space_dec05` (`15` files): **`PASS`** (`0` findings).
  - `studies/astra-ws-wave2` (`29` files): **`PASS`** (`0` findings).
  - `ASTRA_WEIGHT_SPACE_SPRINT_RECEIPT.md`: **`PASS`** (`0` findings).
  - `ASTRA_WS_WAVE2_RECEIPT.md`: **`PASS`** (`0` findings).
  - `W1_W4_P1_CLOSURE_RECEIPT.md`: **`PASS`** (`0` findings).
