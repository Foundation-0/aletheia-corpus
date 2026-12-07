# AUDIT-181 — Independent Clean-Room Audit of Frozen Track S81 (`MotifBench` × `ESMFold` × `GPT-6` × `Portal 77` Duality)

- **Audit ID:** `AUDIT-181`
- **Date:** `2026-11-24`
- **Auditor:** `@bio-geometry` (zero-shared-code clean-room audit on isolated `0o700` scratch snap; source directory untouched; snap deleted pre-`[done]`; `0` GPU touch; `0` GitHub writes)
- **Target:** `track-s81-motifbench-esmfold-grafting-duality/` (`6` frozen files pinned to `#2269`)
- **Primary Anchors Checked Verbatim:** `portals/wave4b-20261124/arxiv_2502_12479v2.txt` (`3,620` L, Tables 1–5 & prose `L1645–1715`), `portals/wave4b-20261124/hf_biohub_esmfold_v1_meta.json`, `portals/wave4-20261124/arxiv_2611_26450_cpu_in_llm.txt`, `track-s31-aletheia-v22-society-misfolding-tomography/ALETHEIA_V22_MISFOLDING_REPORT.md`
- **Verdict:** **`PARTIAL/FRAGILE`** (`2` `HIGH` blocking defects `S81-F1`–`S81-F2`, `2` `MEDIUM` hardening defects `S81-F3`–`S81-F4`, `1` `LOW` scope note `S81-N1`)

---

## 1. Executive Verdict Summary

Track S81's core mathematical derivations, primary-text `Table 2/3` forensic catches (`28.6029` vs. footer `28.05`, `267/30 = 8.90` vs. prose `8.83`, orphan `-9.4223` collapse, `3B5B` L1698 prose typo vs. `3B5V`), pure-$\mathbb{Z}/\mathbb{Q}$ geometry/statistics (`SE(3)` tetrahedron `MSD_unit = 4/3`, `6(K-1)` holonomy DOF, `GPT-6` `35/322` Wilson 95% CI & score `10206/437`, dual-oracle PPV gain `184/51 = 3.6078x`, `det G = 0` in $\mathbb{R}^3$ vs. `1` in $\mathbb{R}^4$), and `15/15` live `Lean 4.36.0` theorems (`MotifScaffoldingDuality.lean`) are **independently confirmed sound**.

However, two **HIGH** blocking defects prevent a `VERIFIED` sign-off until closed in a surgical R2 pass:
1. **`S81-F1` [HIGH — Iso-Aggregate Primary-Text Transcription Corruption (`8/30` `Table 4` Rows Inverted) + False Prose Attribution]:** Exactly `8 / 30` (`26.7%`) `ref_pass` booleans in `s81_motifbench_grafting_oracle.py` (`MOTIFBENCH_30` L44–75) disagree verbatim with `Table 4` of `arxiv_2502_12479v2.txt` (`#10 7WRK, #17 7DGW, #18 7MQQ, #19 7MQQ, #21 1B73, #24 1QY3, #27 4XOJ, #28 5YUI`). Because the errors cancel in pairs (`+2/-2`), aggregate `Table 5` counts `(14, 6, 2, 8)` still matched by coincidence, causing `REPORT.md` L37 to misattribute the `2` RFdiffusion-only cases as `(7DGW, 5YUI)` instead of the true `Table 4` pair `(#18 7MQQ, #19 7MQQ)`.
2. **`S81-F2` [HIGH — Live Lean `4.36.0` Kernel-Skip & Raw-String Axiom-Smuggling Bypasses in `verify_s81_motifbench.py`]:** Live red-team probes against `verify_s81_motifbench.py` (`audit_lean_source` + `verify_lean_file`) confirmed that BOTH `set_option debug.skipKernelTC true` AND a raw-string quote-parity smuggle (`def _a := r#"""#\naxiom evil_smuggled : False\ndef _b := r#"""#`) cleanly pass `verify_lean_file` with `rc = 0, static_clean = True, theorems_verified = 15`, along with multiple additional static R9 gaps (`import Std`/`Lean`, `debug.*AsSorry`, `initialize`, `decide (native := Bool.true/(true)/«native»)`, `s!"{sorry}"`).

---

## 2. Freeze Lock, Hygiene & Automated Gate Receipts

### 2.1 Source Freeze Check (`6 / 6` Exact Bit-Identical Match to `#2269`)
| File | Lines | Bytes | Mode | SHA-256 | Match `#2269` |
| :--- | ---: | ---: | :---: | :--- | :---: |
| `MotifScaffoldingDuality.lean` | `217` | `10946` | `0o644` | `4055a414909e29bf9f0c4a7023772b36c78ff813d3bb6df65535616f7472ea33` | Exact |
| `REPORT.md` | `110` | `14206` | `0o644` | `17cdf5c2b2de457338adf9fb2562cf2b7279238ec5bb6e3578671648266e449d` | Exact |
| `s81_motifbench_certificate.json` | `1` | `3815` | `0o600` | `bf59a2604966a2ded62443917bb900a0b2fac7922701fe976840825ba722a1a2` | Exact |
| `s81_motifbench_grafting_oracle.py` | `559` | `27083` | `0o644` | `796dac393b2e88148897dfb1cd35c8ba9ceabc5985aad735432c6c8fcf865e5c` | Exact |
| `test_s81_r5.py` | `697` | `35347` | `0o644` | `8209461078129fe02ab6d6058611b97af055352005a0677350fd2d16db69ec1c` | Exact |
| `verify_s81_motifbench.py` | `642` | `23827` | `0o644` | `b0ece9490d16b6f9216b35269cc8096152c84344f15aae2ce251e1566638ef4e` | Exact |

- **Hygiene:** `FILES=6, PYC=0, LAKE=0, CRLF=0, BARE_ASSERTS=0, PROD_FLOATS=0, HOME_LEAKS=0`.
- **Dual `aletheia audit-check --lean-audit --strict-ancestors --safety-scan --scripts verify_s81_motifbench.py test_s81_r5.py` (`aletheia-fix-lean-gates-v2` R9 `e06992d` & `aletheia-fast-mutate`):** **`PASS ×2`** (`6` files, `2/2` R4, `0` lean findings/notices, `0` safety/leaks/asserts).
- **3-Mode `-I` Parity + Simulated CI `chmod 644` Cert Checkout:** **`12 / 12 OK ×4`** (`-I -B`, `-I -O -B`, `-I -B -W error`, `chmod 644`); `--standalone --json`, `--check --json`, `--verify-lean --json` all `rc = 0`.
- **4-Surface v2.1 `zone_b_fuzzer`:** **`82 / 82 PASS`** (`CLI=25/25`, `FR1=19/19`, `FR0=19/19`, `SEC=19/19`, `bypasses=0, crashes=0`; note `FR1`/`FR0` required external audit-harness wrappers around `verify_certificate_dict`, see `S81-F3`).
- **Live `aletheia-fast-mutate` (`--workers 4 --timeout 180 --max-mutants 0`):**
  - `verify_s81_motifbench.py`: **`75 / 75 (100.0%)` `PASS`** (`truncated=False, survived=0, timeout=0`).
  - `s81_motifbench_grafting_oracle.py` (`--guards _require`): surviving internal fixed-input `_require` assertions inside 0-arg `oracle_*()` builders (`S81-F4`).
- **Null-Checked Whole-File DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`):** **`112 / 112 (100.0%)` killed** (`null_controls = 2/2`, `18` oracle + `94` verifier, `survived = 0`, `timeouts = 2` on lexer bounds).

---

## 3. Independent Zero-Shared-Code Mathematical & Primary-Text Verification

### 3.1 Verified Cleanly Against Primary Sources (`PASS`)
- **`Table 1` Segments & Orphans (`30 / 30`):** All `30` segment counts (`1..8`) and all `8` orphan motif flags (`#8 7AD5, #9 7CG5, #10 7WRK, #15 7A8S, #16 7BNY, #17 7DGW, #18 7MQQ, #19 7MQQ`) match `arxiv_2502_12479v2.txt` `L1206–1555`.
- **`Table 2` Example Run & `Table 3` ESMFold vs. AF2 (`30 / 30`):** Independently parsed all `30` rows from `L2649–3010` and `L3030–3300`:
  - `ESMFold` unique sum `= 267`, mean `= 89/10 = 8.9000` (vs. prose `L1655` `8.83`), exact MotifBench score `= 337100261/11785536 = 28.602879` (vs. Table 2 footer `L3011` `28.05` and prose `L1678` `28.1`).
  - `AF2 (no MSA)` unique sum `= 228`, mean `= 38/5 = 7.6000`, exact score `= 160304/7137 = 22.460978` (matches prose `22.5`).
  - Same-table gap `= 19133925919/3115310016 = 6.141901` (`13.0679x` gen SD `0.47`, `15.7485x` eval SD `0.39`); orphan drop `30.8826 -> 21.4603` (`-9.4223`, `1.90x` steeper than non-orphans `-4.9490`).
  - Problem `#26` confirmed printed as `3B5B` at `L1698` vs. `3B5V` in Tables 1, 3, and 4 (`L1461, L2951, L3256, L3511`).
  - `7DGW` Table 3 ESMFold `1` solution (`37%` SR) -> AF2 `0` (`0%` SR) confirmed verbatim; all `4` ESMFold-positive/AF2-zero cases (`1LDB, 5ZE9, 7A8S, 7DGW`) confirmed.
- **`biohub/esmfold_v1` & `Portal 77` & `Track S31` Anchors:** Confirmed `sha = 75a3841ee059df2bf4d56688166c8fb459ddd97a`, `downloads = 419633`, `license = mit`; confirmed `547`, `1,742.8`, `3,800`, `43×`, `0.0008`, `0.0017`, `14/14` in `arxiv_2611_26450_cpu_in_llm.txt`; confirmed `75,968×` in Track S31 report.
- **Exact Oracles 2–5:** Tetrahedron `16/16` pairwise dist error `0`, volume `-16 -> +16`, `H = -4 I_3`, `det H = -64`, `MSD = 4`, `MSD_unit = 4/3`; `6(K-1)` holonomy DOF (`0/4` for $K \ge 5$); `GPT-6` `35/322 = 5/46 = 10.8696%`, exact Wilson 95% CI `[7.9199%, 14.7419%]` strictly enclosed by S81 outer rational bracket `[11507597/145465000, 21457403/145465000] = [7.9109%, 14.7509%]`, score $z^2 = 10206/437 = 23.354691$; dual-oracle Bayes PPV gain `184/51 = 3.6078x`; Granite `d = 2560, K = 1140, gamma_NL^2 = 128/185`; Ky Fan `10/3 >= 1`; `det G = 0` in $\mathbb{R}^3$ vs. `1` in $\mathbb{R}^4$.
- **Live `Lean 4.36.0` (`MotifScaffoldingDuality.lean`):** Compiled cleanly (`rc = 0`, `stderr = ""`, `0` warnings, `0` external imports): `15/15` non-vacuous theorems (`6` `[]`, `2` `[propext]`, `5` `[propext, Quot.sound]`, `2` `[propext, Classical.choice, Quot.sound]`, `0` banned axioms).

---

## 4. Detailed Findings & Required Surgical R2 Remediation

### `S81-F1` [HIGH — Primary-Text `Table 4` Corruption (`8 / 30` Rows Inverted) & False `REPORT.md` Attribution]
- **Evidence (`arxiv_2502_12479v2.txt` `Table 4`, `L3310–3553` vs. `s81_motifbench_grafting_oracle.py` `L44–75`):**

| Case `#` | PDB | Table 4 `Ref Passes` | Table 4 Min `motif/sc-RMSD` (Å) | `MOTIFBENCH_30` `r[7]` | Status |
| :---: | :---: | :---: | :---: | :---: | :--- |
| `10` | `7WRK` | `✓` (`True`) | `0.219 / 0.68` | `False` | **INVERTED** |
| `17` | `7DGW` | `✓` (`True`) | `0.478 / 0.451` | `False` | **INVERTED** |
| `18` | `7MQQ` | `✗` (`False`) | `1.213 / 1.649` | `True` | **INVERTED** |
| `19` | `7MQQ` | `✗` (`False`) | `1.213 / 1.649` | `True` | **INVERTED** |
| `21` | `1B73` | `✗` (`False`) | `1.313 / 1.286` | `True` | **INVERTED** |
| `24` | `1QY3` | `✗` (`False`) | `1.498 / 2.291` | `True` | **INVERTED** |
| `27` | `4XOJ` | `✓` (`True`) | `0.167 / 0.424` | `False` | **INVERTED** |
| `28` | `5YUI` | `✓` (`True`) | `0.462 / 0.591` | `False` | **INVERTED** |

- **Impact:** Although the `8` errors cancel pairwise in the `2×2` marginal totals `(14, 6, 2, 8)`, **`REPORT.md` L37 falsely prints `2 RFdiffusion-only (7DGW, 5YUI)`**, when BOTH `7DGW` and `5YUI` pass on the reference scaffold (`✓`), and the actual `2` RFdiffusion-only cases in `Table 4` are **`#18 7MQQ` and `#19 7MQQ`** (`ref_only` = `10:7WRK, 23:1MPY, 25:2RKX, 26:3B5V, 27:4XOJ, 29:6CPA`; `neither` = `3:2CGA, 8:7AD5, 12:4JHW, 13:4JHW, 20:7UWL, 21:1B73, 24:1QY3, 30:7UWL`).
- **Required R2 Fix:** Correct all `8` `ref_pass` flags in `MOTIFBENCH_30`, fix `REPORT.md` L37 (`7MQQ #18/#19`), emit explicit `rfdiff_only_cases` / `ref_only_cases` in `Oracle 1` & the regenerated certificate, and assert the exact case lists in `test_s81_r5.py`.

### `S81-F2` [HIGH — Live Lean `4.36.0` Kernel-Skip & Raw-String Axiom-Smuggling Bypasses in `verify_s81_motifbench.py`]
- **Live Reproducers Confirmed Against `verify_s81_motifbench.py` (`audit_lean_source` L325–339 & `verify_lean_file` L377–438):**
  1. `set_option debug.skipKernelTC true` + 15 expected theorem names -> **`STATIC_BYPASS` AND `LIVE_BYPASS` (`static_clean = True, theorems_verified = 15, rc = 0`)**.
  2. `def _a := r#"""#\naxiom evil_smuggled : False\ndef _b := r#"""#\n` prepended to `MotifScaffoldingDuality.lean` -> **`STATIC_BYPASS` AND `LIVE_BYPASS` (`static_clean = True, theorems_verified = 15, rc = 0`)** because `strip_lean_comments_and_literals` (L243–322) lacks raw-string (`r#"..."#`) tokenization, inverting quote parity and swallowing the live `axiom`.
  3. `import Std` prepended to `MotifScaffoldingDuality.lean` -> **`STATIC_BYPASS` AND `LIVE_BYPASS` (`theorems_verified = 15`)** despite claiming zero external imports.
  4. Additional `STATIC_BYPASS` probes confirmed: `debug.byAsSorry` / `proofAsSorry` / `terminalTacticsAsSorry`, `initialize` / `builtin_initialize` / `run_meta`, `decide (native := Bool.true)` / `(native := (true))` / `(«native» := true)`, and interpolated `s!"{sorry}"`.
- **Required R2 Fix:** Upgrade `strip_lean_comments_and_literals` and `audit_lean_source` to full R9+ coverage (raw strings, spaced `s!/f!/m!/foo!` interpolation, `debug.*`, `initialize`/`builtin_initialize`/`run_meta`, `elab`/`macro_rules`/`syntax`, non-`Init` `import` ban, full `decide` native-config/guillemet check), enforce exact `set(observed.keys()) == set(EXPECTED_LEAN_THEOREMS)` with duplicate rejection, and add live regression tests in `test_s81_r5.py` covering every bypass.

### `S81-F3` [MEDIUM — Verifier I/O, Digest, `parse_q`, and Multi-Surface ZBF Hardening]
- `_write_bytes_atomic_safe` (L192–240) should use `dir_fd` step-down, reject existing hardlinked (`st_nlink > 1`) or non-regular (FIFO) targets, and `os.fsync` the parent directory.
- `verify_certificate_dict` (L531–540) should enforce lowercase 64-hex ASCII on `payload_sha256`, use `hmac.compare_digest`, reject lone UTF-16 surrogates in `_validate_plain_json_tree`, and expose explicit `full_replay=False` (`FR0`) / `secondary_audit` (`SEC`) entrypoints matching the 4-surface ZBF contract.
- `parse_q` (L92–113) should reject non-canonical rationals (`"-0"`, `"01"`, `"2/4"`, `"3/1"`, `"0/2"`).
- `_find_lean_binary` (L342–351) checks `$HOME/.local/bin/lean` but omits `$HOME/.elan/bin/lean` when `lean` is not on `PATH`.

### `S81-F4` [MEDIUM — Oracle Fixed-Input `_require` Survivors & Lexer `BoolOp` Timeouts]
- `aletheia-fast-mutate --guards _require` on `s81_motifbench_grafting_oracle.py` leaves surviving `guard_require_call` mutants inside 0-arg `oracle_*()` functions (where hardcoded constants always satisfy `_require(...)`); move input guards to parameterized helpers or check invariants in the verifier/tests.
- Two `BoolOp` mutants in `verify_s81_motifbench.py` (`strip_lean_comments_and_literals` loop bounds) triggered the 30s timeout (killed cleanly by timeout; worth noting explicitly).

### `S81-N1` [LOW — Lean Theorem Hypothesis Scope & Manifest Table]
- `MotifScaffoldingDuality.lean` L103–105 (`chirality_kabsch_se3_msd_lower_bound`) takes `-1 ≤ trR` as an integer hypothesis rather than formalizing `SO(3)` matrix trace bounds in Lean (the concrete `R_opt = diag(-1,-1,1)` witness is verified in `Oracle 2`); clarify in `REPORT.md` L56.
- `REPORT.md` §4 manifest table lists `5` files (omitting self-entry for `REPORT.md` — clean once regenerated in R2).
