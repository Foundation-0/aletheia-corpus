# External, Hardened, & Deterministic Delta-2 Audit — `Track S165` (`EXP-Q47b`, `#4316`)

- **Timestamp (UTC):** `2026-11-27T03:49:48Z`
- **Target Directory:** `track-s165-hadwiger-john-siliquant/` (`12` regular files; `0` `.lake/`, `0` `__pycache__/`, `0` symlinks; `WEIGHTS=0`; `UNCONTROLLED_LAPTOP_NOT_CLAIMED`)
- **Prior Audit:** [AUDIT-S165-EXP-Q47B.md](AUDIT-S165-EXP-Q47B.md) (`NEEDS-FIX` — `HIGH: 2 · MED: 7 · LOW: 7`; Round-1 external CLI `claude` `2.1.332`)
- **Disjoint External Non-Gemini Delta-2 Audits (Strictly Read-Only Snapshot `/dev/shm/cr_s165_d2`, `chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, vendor-blind prompt, cleaned post-audit):**
  1. `muse` (`1.4.25` / `muse-wonder-full-1.0`, `--workspace /dev/shm/cr_s165_d2 --disable-write --disable-shell --disable-web-tools --disable-request-user-input --no-session-log --approval-mode never`, `MUSE_RC=0`): **`VERDICT: PASS | HIGH: 0 | MED: 0 | LOW: 6`**
  2. `vibe` (`3.1.4` / `mistral-large-4-0`, `--workdir /dev/shm/cr_s165_d2 --enabled-tools read_file`, initial `--time-limit 480` hit `VIBE_RC=3` after reading all files and starting output, resumed via `--continue` `VIBE_CONT_RC=0`): **`VERDICT: PASS | HIGH: 0 | MED: 0 | LOW: 3`**
- **Combined External + Live-Verified Verdict (`#4100` Threat Model):** **`PASS`** (**`HIGH: 0 · MED: 0 · LOW: 6`**; all Round-1 `HIGH-1..2`, `MED-1..7`, and `LOW-1..7` verified closed with zero new `HIGH` or `MED` regressions)

---

## 1. Independent Verification & Deterministic Gate Matrix

| Gate | Result | Observed Evidence |
|---|---|---|
| Artifact SHAs (`12/12`) & Residue | **PASS** | All `12` delivered files + `PREREG_W22_HADWIGER_SILIQUANT_JOHN.json` (`c57b8a40d33d2f8822b58c87141cbf69ff3d64a292058faaf21e993db619f74b`) verified; `payload_sha256` independently recomputed (`267418a9070db8c3b1ef9ea789eaf4086b4d70d86067f319bd28aa8e082dff1a`); `0` `.lake/`, `0` `__pycache__/`, `0` symlinks. |
| `3× -I` Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`) | **PASS** | `s165_john_siliquant_oracle.py --json` (`78a8d4fa7d91d4aab2e894d06233a50c4fc57ea0690a4ce532aabd78be9ed551` ×3), `verify_s165_john_siliquant.py --check --json` (`78a8d4fa...` ×3), `test_s165_john_siliquant_r5.py` (`7/7 OK ×3`, `0` skips). |
| RW & RO (`chmod -R a-w`) `--live-lean` (`Lean 4.36.0`) | **PASS** | Both `RC=0`, bit-identical stdout SHA-256 `78a8d4fa7d91d4aab2e894d06233a50c4fc57ea0690a4ce532aabd78be9ed551`, `0` `.lake/` residue; standalone `lean JohnQuantOperators.lean` confirmed exact `7` zero-axiom `[]` + `17` `[propext]`-only theorems (`24/24` pure-`Init`) matching `REPORT.md:52-75`. |
| `aletheia audit-check` (`aletheia-context-lifecycle`) | **PASS** | `--lean-audit --strict-ancestors --safety-scan --strict-unseeded --scripts ...`: `12` files scanned (`4` `.py`, `4` `.json`, `1` `.lean`), `3/3` R4 scripts bit-identical (`08e400f1...`, `e3b0c442...`), `ancestor_permissions.passed=True` (`6` dirs), `safety_scan.clean=True` (`0` leaks, `0` findings, `0` notices). |
| Uncapped Dual `aletheia mutate --max-mutants 0` + `BoolOp` | **PASS** | `--workers 16`: **`510/510` (`100.0%`, `0` survivors, `null_mutant=passed`, `truncated=False`)** — `s165_john_siliquant_oracle.py` `236/236` (default) & `236/236` (`--guards require_ok`), `verify_s165_john_siliquant.py` `274/274` (default) & `274/274` (`--guards require`); AST `BoolOp` **`30/30` (`100.0%`, `0` survivors)**. |
| `52`-Row `Decimal` & `REPORT.md` Cross-Check | **PASS** | `s165_empirical_results.json` SHA-256 (`b2427df1...`) matches `receipt` & `cert`; `52/52` arm rows reconcile with `0` mismatches against `s165_empirical_receipt.json` across `bpw`, `ball_bound`, `hMSE`, `p999`, `wp999`, `WikiPPL`/`KL`, `PyPPL`/`KL`, `Syn/OOB/NBD`, `extra_runtime_bytes`, `lattice`, `max_abs_err`; `51/52` rows match `REPORT.md` §§4.1–4.2 verbatim (`1` 1-ULP IEEE-754 float display rounding artifact on `1.5B B1c_b30` PyPPL logged as `LOW-4`). |
| Live Zone-B, Tamper, & Bypass Probes | **PASS** | `--write <link_dir>/victim.json` -> `RC=2` (`ORA_PARENT_OPEN`, `victim_intact=True`); `--write <hardlink>` -> `RC=2` (`ORA_WRITE_HARDLINK`, `victim_intact=True`); raw `s165_empirical_results.json` tamper -> `RC=2` (`PIN_EMP_RAW` / `ORA_PIN_EMP`); mocked `lean` non-UTF-8 output -> `RC=2` (`LIVE_LEAN_UTF8`); CLI `--check ..`, `--json=1`, `--ch`, `--live` -> `RC=2` single-line JSON; `8/8` Lean static bypasses (`variable+include`, `stop`, `_root_.sorryAx`, `decide +native`, `@[default_instance]`, `run_cmd`, `!s!"..."`, `s!"..."`) -> `LEAN_FORBIDDEN`. |

### Delivered Artifact SHA-256 Manifest (`12/12` Verified)

- `JohnQuantOperators.lean`: `d447fc897f4c60f118a94784638fe428f573ea062d89f45d35f8bc50bd33a39e`
- `lakefile.toml`: `2b2a9028814ee830a46fdde241f71d3ec8d943225a80b0c4a575ef9390fc55ab`
- `lake-manifest.json`: `c453fb1b592b20c2fa9c3cb5875f3cbad98ad4923f6a05e54029f2a80396f2c7`
- `lean-toolchain`: `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `REPORT.md`: `6487194ad0fe1459946aae06dea6ce6d54f0b5514d4d7b9d60b66d99feef72d1`
- `s165_empirical_receipt.json`: `a430f75e6d9711c42d7054a5642118e6e7991018165b2464b527d239f4f08d4f`
- `s165_empirical_results.json`: `b2427df13fbf73f186107384451c3c48e28ddacbaf586fd4410436679950712b`
- `s165_john_siliquant_bench.py`: `936ba0089067caec20e361ecc2e97b05c37aaac156be29164a473a31515843c8`
- `s165_john_siliquant_certificate.json`: `78a8d4fa7d91d4aab2e894d06233a50c4fc57ea0690a4ce532aabd78be9ed551`
- `s165_john_siliquant_oracle.py`: `a8061416dd266a0d1311d1591fce8acec201995777ba3f8fa05c82ce85894076`
- `test_s165_john_siliquant_r5.py`: `ddf81b00f313ccbdd5888f4ac5a2b3a1e453ce7e1a77f214a6ffe91e8b622268`
- `verify_s165_john_siliquant.py`: `5ff4661b2380878fc56adafc2131d5d242ec3735287ba266483e7f93efac8c04`

---

## 2. Round-1 Closure Verification (`16/16` Closed)

| Round-1 ID | Status | Verified Closure Evidence |
|---|---|---|
| `HIGH-1` | **CLOSED** | `s165_john_siliquant_oracle.py:859-877, 940-970` & `verify_s165_john_siliquant.py:995-1012, 1069-1098` count all `8` `A_16` prongs (incl. `1.5B` `b1b_vs_a2_ppl_gate_pass: true` from `14429903 - 14379538 = 50365 >= 10000`), derive `kg1_john_b1_verdict = "PARTIAL"` (`1/8`) programmatically, report `B1c vs A3` (`0/4`) & `B1d vs A1` (`E_8`) transparently, and sync with `REPORT.md:16,31`. |
| `HIGH-2` | **CLOSED** | `s165_john_siliquant_oracle.py:120-219` walks `/` parents with `O_NOFOLLOW | O_DIRECTORY`, `lstat`s destination (`S_ISREG`, `not S_ISLNK`, `st_nlink == 1`) before temp creation & replace, writes via `O_CREAT | O_EXCL | O_NOFOLLOW`, full-write loop, `fsync`, and `os.replace(..., src_dir_fd=dfd, dst_dir_fd=dfd)`. Live probes confirm `--write <link_dir>/victim.json` (`RC=2`, `ORA_PARENT_OPEN`) and `--write <hardlink>` (`RC=2`, `ORA_WRITE_HARDLINK`) preserve `victim.json` (`KEEP_INTACT\n`). |
| `MED-1` | **CLOSED** | `JohnQuantOperators.lean:491-501`, `oracle.py:428`, `verify.py:515`, `certificate.json:19-22`, `REPORT.md:60` all enforce $12 + 8\sqrt{3} > 24 \iff 48 > 36$ (`192 > 144`, `6*6 < 4*4*3`, `12*12 < 8*8*3`). |
| `MED-2` | **CLOSED** | All `24` Lean theorems inspected line-by-line: Thm 1 (`:379-405`) proves Wallis/spherical-abs recurrence & growth; Thms 7–8 (`:476-489`) check entrywise $\pm 1$, $\|\cdot\|_2^2$, $\|\cdot\|_1$ facet, & exact integer `checkIntGram`; Thm 17 (`:827-894`) proves Lagrange, CS, collinear global optimality, & strict non-collinear gap; Thm 18 (`:949-1005`) proves uniqueness; Thm 21 (`:1118-1148`) derives zero-OOB, `s_bulk < s_safe`, & bulk variance inflation; Thms 22–23 (`:1159-1206`) derive crossover & `B_map` conservation constructively. |
| `MED-3` | **CLOSED** | `oracle.py:879-898` & `verify.py:1014-1028` include WikiPPL degradation without `>= 15% p999` (`0` passes, `4` falsify hits across `0.5B B2a/B2b` and `1.5B B2b/B2a_45`, `FALSIFIED`) matching `PREREG:31` & `REPORT.md:17,38`. |
| `MED-4` | **CLOSED** | `oracle.py:711-777` & `verify.py:850-915` compute non-circular `CS-08` budgets from dynamic theta bounds + raw counts (`B3b` `2.997526/2.997514` payload vs `3.005338/3.005326` with `1b`/group selector map -> `false`; `B3a` `3.007656/3.001939` with `16b` `row_ptr` -> `false`); `bench.py:1135-1156` emits `effective_bpw_with_metadata`. |
| `MED-5` | **CLOSED** | `bench.py:1084-1086` uses `torch.where(cap_mask, sparse_rec, wq)`; recorded additive run disclosed in `certificate.json:165` (`recorded_run_b3_csr_mode`) & `REPORT.md:42`. |
| `MED-6` | **CLOSED** | `bench.py:108-123, 859` deploys `_tokenize_balanced_python_chunks` across all `6` stdlib files; recorded `4,096`-token `fractions.py`-only & single-seed CI scope disclosed in `certificate.json:166` & `REPORT.md:18,82,154`. |
| `MED-7` | **CLOSED** | `oracle.py:628-708, 1009-1026` & `verify.py:768-847, 1139-1145` read `s165_empirical_results.json` via Zone-B, pin raw SHA-256 (`b2427df1...`), verify `receipt["empirical_results_sha256"] == emp_sha`, and cross-verify all `52` rows + per-layer win counts (`0/24`, `0/28`) in exact `Decimal`. Live tamper fails `RC=2` (`PIN_EMP_RAW`/`ORA_PIN_EMP`). |
| `LOW-1` | **CLOSED** | `validate_cli_path`, `allow_abbrev=False`, single-line JSON error parsers (`oracle:1077`, `verify:1205`), and binary subprocess decoding `_decode_proc_bytes` (`verify:335-367`, live `LIVE_LEAN_UTF8 RC=2`) verified. |
| `LOW-2` | **CLOSED** | `_FORBIDDEN_LEAN_RE` (`verify:95-109`) bans `variable`, `include`, `stop`, `run_cmd/elab/meta/tac`, `instance`, `@[default_instance]`, `+ native`, `sorryAx`, quotes `"`, & guillemets `«»`; `8/8` bypass probes rejected `LEAN_FORBIDDEN`. `verify_lean_bundle:426-428` enforces `7` zero-axiom / `17` `[propext]` split (`test_05` verifies `LIVE_AX_SPLIT_ZERO`/`PROP`). |
| `LOW-3` | **CLOSED** | Dynamic Karatsuba (`oracle:548-625`) & Kronecker/Jacobi (`verify:629-734`) theta series compute `A_16` `3b`/`4.5b` (`547, 577, 651; 4385, 4629, 5213`) and `E_8` (`420, 3380`), wired into non-circular `CS-08` validation. |
| `LOW-4` | **CLOSED** | `bench.py:178-205` implements exact 2,048-codeword ML `_a16_closest` with reconstructed `rec_int` syndrome; `:323-350` rescales `out_m` via `hi/s_lo`, rounds FP16 up, updates `scales_best[out_m] = s_adj`, and logs `fallback_rescaled_groups`. |
| `LOW-5` | **CLOSED** | `bench.py:1157-1166` charges `extra_runtime_bytes` for unpooled `o_proj` (`hess_s73`) & all matrices (`john_hess_permat`); `REPORT.md:32` discloses recorded `0`-byte assumption & GQA/`[0.125,8.0]` clamp. |
| `LOW-6` | **CLOSED** | `REPORT.md:15,16,18,30,32,81,154` fixes `213 MiB`, `20.47% / 32.63%`, BF16 rounding drift (`KL 0.001201 / 0.001118`, `98.43% / 98.04%` top-1), wording, & non-promotion of `B3b` at `3.0 bpw`. |
| `LOW-7` | **CLOSED** *(partial note -> `LOW-1`)* | `JohnQuantOperators.lean:6` states `(standard propext only)`, Thms 7–8 verify exact `checkIntGram`, Thm 18 proves uniqueness, and Pillar 2/3 run distinct witnesses (`5` vs `6` ch, `(-11,5)` vs `(-7,13)`, etc.). |

---

## 3. Non-Blocking Observations (`LOW: 6`; `HIGH: 0 · MED: 0`)

1. **`LOW-1` (Pillar-2/3 Discarded Extra Witness Return Values — Residual `LOW-7`):** `s165_john_siliquant_oracle.py:463-469, 485, 501, 507` and `verify_s165_john_siliquant.py:552-559, 585, 595` call `check_folded_dot_invariance` / `verify_folded_channels` and extra Pillar-3 helpers on independent inputs without comparing `folded_dot` against the unfolded inner product `sum(w * g * x)` or asserting the return values (algebraic invariance is still proved in Lean Thms 12–14 and measured on live weights).
2. **`LOW-2` (`bench.py` Untested in R5 & `B3b` Dual `ball_bound` Tolerance):** `s165_john_siliquant_bench.py` passes `audit-check` static hygiene (`0` syntax/assert/safety findings), while `oracle.py`, `verify.py`, and `test_s165_john_siliquant_r5.py:30-31` do not import, hash, or unit-test `bench.py` (`oracle:988-989` `patched_in_bench` fields are fixed strings). Separately, `oracle:764` & `verify:902` accept `B3b` `ball_bound in (577, 651)` due to the pre-patch recorded run (`REPORT.md:41`).
3. **`LOW-3` (Secondary Receipt Fields Unchecked & No Receipt Builder):** `oracle:684-707` & `verify:823-846` omit cross-checks on `receipt` fields `extra_runtime_bytes`, `lattice` (against `receipt` — `raw_arm["lattice"]` is checked in CS-08), `max_abs_err_nano`, and `geometry_telemetry`/`reference_bf16`/`top1_match_pct`, though off-line reconciliation shows `0` mismatches and both JSONs are SHA-pinned; no script in the bundle regenerates `s165_empirical_receipt.json` from raw results.
4. **`LOW-4` (`REPORT.md:127` 1-ULP Float Formatting Slip on `1.5B B1c_b30` PyPPL):** Raw `s165_empirical_results.json` records `4.26495` (`python_ppl_micro = 4264950` in `receipt`). `REPORT.md:127` prints `4.2649` (from IEEE-754 binary64 `f"{4.26495:.4f}"`), whereas exact `Decimal("4.26495")` (`ROUND_HALF_UP` or `ROUND_HALF_EVEN`) rounds to `4.2650`.
5. **`LOW-5` (Live Axiom Split Checked by Aggregate Count & Single-Line Header Regex):** `verify_s165_john_siliquant.py:314-332, 426-428` validates `zero_axiom == 7` and `propext_only == 17` across `24` `#print axioms` lines without mapping each theorem name to `[]` vs `[propext]` (`REPORT.md:52-75` verified separately via live `lean JohnQuantOperators.lean`), and `_PUB_THM_RE` (`:110`) assumes single-line `theorem <name>` declarations (mitigated by `PIN_LEAN` SHA-256 pinning and `ALLOWED_AXIOMS = {"propext"}`).
6. **`LOW-6` (Verdict-Invariant Edge Behaviors):** `KG2` computes `b2a_py_degraded` (`oracle:887`, `verify:1021`) without counting it in `kg2_falsify_hits` (`4` hits vs `5` — verdict `FALSIFIED` unchanged); `oracle:206-209` swallows `OSError` on `os.fsync(dfd)`; `oracle:131` / `verify:167` fail closed if any host ancestor directory above the track is a symlink; `JohnQuantOperators.lean:141` retains unused helper `checkGramDiagSigns` (benign dead code).
