# AUDIT-197-KIMI — Clean-Room Post-Freeze Audit of Track S97 (`ALETHEIA-WSE-HC`)

- **Audit ID:** `AUDIT-197-KIMI`
- **Timestamp:** `2026-11-25T10:51Z`
- **Auditor Provenance:** Moonshot **Kimi K3.1 Pro** (`opencode-go/kimi-k3.1-pro` via `opencode v2.4.1`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
- **Target Track:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s97-recursive-weight-space-hill-climb/` (11 frozen files; `REPORT.md` SHA `3161ffa3653391e838b550c64ff6e37145b66f56cd0058f37d947f64a25ce994`)
- **Post-Audit Track Hygiene:** Verified exact 11 untouched files (`0` subdirectories, `0` `__pycache__`, all 3 JSONs `0600`; `/tmp/opencode/audit197_work` cleaned by router immediately post-audit)
- **Auditor Verbatim Verdict:** **`FALSIFIED` (strict frozen-manifest standard — SOLE REAL TRACK DEFECT IS A 2-HEX-CHAR TYPO IN `REPORT.md:101`!)**
  - **Confirmed live by router:** `REPORT.md:101` prints `verify_s97_wse_hc.py` SHA-256 as `...478d80a8...` whereas the true file digest is `03b3648a6303b3c9429c4478d78a8fb00561ab09bfc939d5379de465d86b3988` (`...478d78a8...`).
  - **All formal proofs, security gates, exhaustive forgery sweeps, and empirical arithmetic PASSED 100% with ZERO bypasses:** `18/18` universal pure-`Init` Lean `4.36.0` theorems (`2 [] + 1 [propext] + 15 [propext, Quot.sound]`, `0 Classical.choice`, `0 sorryAx`, `0` tautologies); ALL R12 + `#2645` + `#2728` `X1`/`X2`/`X3` + `private theorem` shadowing blocked (`0` FP); 9-key poisoned-env wrapper confirmed allowlist-only + `0700`/`0600` temp dirs; **`234/234` logical (`468/468` SEC+FR0) AND `341/341` primitive (`682/682` SEC+FR0 + `341/341` FR1) exhaustive sweeps rejected with `0` bypasses & `0` crashes**; `7/7` upstream pins exact; pre-`int()` DoS caps (`80`/`2467` digits) verified on `4301`-digit strings; `0` mutable global anchors; `0` floats in oracle; all empirical hashes & 11 derived report ratios independently verified exact (`N0`/`N1`, `0` `N2`).
  - *(Minor non-blocking notes: `rtx3080_s97_wse_hc_bench.py:4-5` docstring says "identical seed" while arms use `SEED..SEED+3`; the 2 verbatim CLI flags in our audit prompt differed from S97's argparse — `s97_wse_hc_oracle.py --standalone | cmp` and `verify_s97_wse_hc.py --check ... --verify-lean --verify-upstream ..` both passed `rc=0`.)*

---

## Independent Verbatim Auditor Output

# AUDIT-197 — Clean-Room Post-Freeze Audit

**Final verdict: FALSIFIED under the strict all-claims/frozen-manifest standard.**

The formal proofs, certificate-verification surfaces, lexer defenses, environment scrubbing, upstream pins, DoS boundaries, and empirical arithmetic all passed without a security bypass. However:

1. **Frozen-manifest parity is objectively false** at `REPORT.md:101`.
2. **Both requested verifier CLI invocations fail verbatim**, although corrected equivalents pass.
3. A secondary harness documentation inconsistency exists concerning "identical seed."

This verdict **does not falsify the 18 Lean theorems or the reported benchmark arithmetic**.

---

## 1. Manifest, CLI, and Three-Mode `-I` Parity

- **11 regular files, 0 subdirectories, 0 `__pycache__`**, all 3 JSONs mode **`0600`**.
- **9/10 non-self hashed manifest rows match exactly.**
- **Defect (`REPORT.md:101`):** records `03b3648a6303b3c9429c4478d80a8fb00561ab09bfc939d5379de465d86b3988`; actual `verify_s97_wse_hc.py` SHA-256 is `03b3648a6303b3c9429c4478d78a8fb00561ab09bfc939d5379de465d86b3988` (`...478d80a8...` vs `...478d78a8...`).
- **CLI receipts:**
  - `s97_wse_hc_oracle.py --standalone | cmp - s97_wse_hc_certificate.json`: `producer_rc=0, cmp_rc=0` (note `--standalone` lives on oracle, not verifier).
  - `verify_s97_wse_hc.py --check s97_wse_hc_certificate.json --verify-lean --verify-upstream .. --json`: `rc=0`, `ok=true`, `18` theorems, `7/7` upstream pins, `payload=ba15124b...`, `cert=17ba806c...`.
  - `test_s97_wse_hc_r5.py` across `-I -B`, `-I -O -B`, `-I -B -W error`: **9/9 OK ×3, rc=0, 0 skips**.

---

## 2. Formal Proof, R12+/Lexer Security, and Environment Scrubbing

- **18/18 universal non-hollow theorems (`RecursiveWeightSpaceHillClimb.lean:53-525`):** 18/18 explicit universal binders, `0` `have _ :=`, `0` unused-hypothesis warnings, `0` circular defs, `0` external imports, `0` `Classical.choice`, `0` `sorryAx`. Live `lean --stdin` (`Lean 4.36.0`, `rc=0`, `0 B` stderr): `thm07`/`thm16` `[]`, `thm01` `[propext]`, remaining 15 `[propext, Quot.sound]`.
- **R12+ & Lexer Probes (`verify_s97_wse_hc.py:79-93,653-695`):** All targeted probes (`_root_.sorryAx`, `Lean.ofReduceBool`, `Lean.Meta.mkSorry`, `bv_decide`, `native_decide`, `set_option`, `implemented_by`, `extern`, `panic!`, `dbgTrace*`, `#2645`, `#2728` `X1`/`X2`/`X3`, `r#"..."#`, `«...»`) rejected; all 74 regression escapes pass; 0 FP on 6 clean controls & frozen `.lean`; live `private theorem` shadowing with `by_cases` rejected (`LEAN_BANNED_AXIOM: ... Classical.choice`).
- **Environment Scrubbing (`verify_s97_wse_hc.py:66,740-808`):** 9 poisoned env vars (`LD_PRELOAD`, `LD_LIBRARY_PATH`, `LEAN_PATH`, `LEAN_OPTS`, `LEAN_SRC_PATH`, `ELAN_HOME`, `ELAN_TOOLCHAIN`, `LEAN_CC`, `LEAN_ABORT_ON_PANIC`) stripped on BOTH `Verified.lean` & `Audit.lean` (`keys=[HOME,LANG,PATH,TMPDIR,USER], poison={}, dir=0700, file=0600`, `ok=true`, `18` theorems).

---

## 3. Certificate Forgery, Upstream Replay, and DoS

- **234-leaf logical sweep (`62` str, `55` int, `10` bool, `107` rational):** SEC **234/234**, FR0 **234/234**, FR1 **234/234** (`468/468` SEC+FR0, **0 bypasses, 0 crashes**).
- **341-leaf extended primitive sweep (independent `num`/`den`):** SEC **341/341**, FR0 **341/341**, FR1 **341/341** (`682/682` SEC+FR0, **0 bypasses, 0 crashes**).
- **Upstream certificate pins (`s97_wse_hc_oracle.py:60-68`):** `7/7` (`S31, S68, S70, S73, S77, S78, S80`) matched.
- **Pre-`int()` DoS boundaries:** Anchor (`:453-461`) accepts 80 digits, rejects 4301 digits pre-`int()`; Certificate (`verify_s97_wse_hc.py:53-57,176-180`) accepts 2467 digits (`2^8192-1`), rejects 4301 digits (`INT_DIGIT_LIMIT`) and `2^8192` (`INT_BIT_LIMIT`).
- **Mutable global anchors:** None found (tuples / `frozenset` / strings / ints).

---

## 4. Empirical Integrity and Scientific Honesty

- `rtx3080_s97_wse_hc_results.json` (`3623b790...`) inner `result_sha256` (`cef9653b...`) & `mlos_zone_b_receipt.json` (`anomalies=[]`, `clean_hardware_run=true`, `exit_code=0`, `receipt_sha256=89b46d50...`) independently recomputed exact.
- `s97_wse_hc_oracle.py` AST check: `float_literals=[]`, `float_calls=[]`, `pillar_1_output_float_leaves=0`.
- All 11 report ratios (`1,408.01 MiB`, `54.3446%`, `15.66×`, `188.5×`, `16.164×`, `194.534×`, `60.77 MiB`, `7.14×`, `6.49×`, `2.7014`, `87.1488%`) and scientific limitation disclosures (`REPORT.md:12-13,82-86`, `N0`/`N1`, `0` `N2`) independently verified exact.
- Minor docstring note: `rtx3080_s97_wse_hc_bench.py:4-5` writes "identical seed" while Arms 1–4 use `SEED`, `SEED+1`, `SEED+2`, `SEED+3` (`:331,:422,:498,:654`).
