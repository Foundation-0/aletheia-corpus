# Blinded External R2 Audit Report — `EXP-META-SAM31-FIREWALL-SCALE` (`studies/meta_sam31_firewall_scale/`)

- **Audit ID:** `EXP-META-SAM31-FIREWALL-SCALE-R2-AUDIT`
- **Date (UTC):** `2026-12-04 08:52Z`
- **Target Study:** `$HOME/Projects/expedition/studies/meta_sam31_firewall_scale/` (`67` files, `66` tracked entries in `SHA256SUMS` `sha256:96f59ba635d83085c7d3c2e7eb7274c25771dee11a14014832221cbd99d8ad4e`; `STAGE1_VERDICT.json` `sha256:292386ce38efbc96c506ef936fe0d1911372947b9822a1ec58ea305b52a646eb`, canonical `verdict_canonical_sha256:bb74d446192a5168f675c1474d3cc91b2c38c89ece285941bf8be201b81a22ed`; `API_SPEND_RECEIPT.json` `sha256:bd0a6b42a2a49499c97d40cb85cc85c18ddb8a49aaa5170fef298cccbb917d93`, canonical `spend_receipt_sha256:7ef3b7f8f93f137f67b4a99a1f000d7154979523e862d2c893f500ddc3c1289a`; `STAGE1_REPORT.md` `sha256:084ae51ebfbd4f5b492602e46166f4211edf3ce49a20a09570cf21edeeb0d997`; `verify_meta_firewall_scale.py` `sha256:9a646f5f95998fae74d912d3d8ca780cfe639d0b8b1f3090d418cc36555c469b`; `firewall_core.py` `sha256:0abba14b2b2dd935c40c5da62fdf7f73a2fa19234c90696f7bccf9a50e73932e`; `firewall_bench.py` `sha256:aaccc118eae60cae6ef4dfdea9c7089c85a67c58e8271e4cdb9d3b6de957a784`; `geometric_portal.py` `sha256:7d81b0bc62ea7a6419e1e7518a241d0368b0e1413feb90891bae0ccf1c4330ed`; `sam31_client.py` `sha256:591a466129b172993181b582070cfb7eba9caf7c6f64383ca5b297dd3e93b379`; `test_firewall_scale.py` `sha256:ce118c786dff5802b1ef45378647e169bc86f8c64f394a7dc45252376f95ff3f`)
- **Execution Envelope:** Strictly offline CPU replay & verification (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `0` local GPU, `0` Meta API calls, `0` Claude `H4`, `0` edits to `studies/meta_sam31_firewall_scale/` or `verification/AUDIT_LOG.md`)
- **External Reviewer Provenance (`SOP-11` / `H4` ZERO Claude, `$0` Marginal Cloud Credits):**
  - **CLI / Model:** `qwen` / `qwen4-max` (cross-architecture external verifier, `$0` cloud spend, `0` Claude per `H4`)
  - **Command Receipt:**
    `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 1200 --cwd $HOME/.cache/aletheia-snaps/meta_scale_audit/r2 --prompt $HOME/.cache/aletheia-snaps/meta_scale_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/meta_scale_audit/qwen_r2.log`
    (effective worker argv: `qwen -m qwen4-max --approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 1200s --fallback-model deepseek-v4-pro-0813,glm-5.3 -o stream-json -p <prompt>`)
  - **External Outcome:** `rc=0`, `elapsed=750.6s` (`duration_ms=749724`), `num_turns=23`, `stop_reason=success`, `usage={input_tokens: 3614140, cache_read_input_tokens: 3170851, output_tokens: 71019}`, `homing=ORBITING p_fail=0.29 score=+0.42 (0.2ms)`; `PROMPT_R2.md` `sha256:3c0058966fc01feb7a55a74f5cb2764285fd8dc678921e33f7e2930da3e4298e` (`51` lines, `5,773` B, `CLEAN_PROMPT=1`, zero model/vendor/tier/CLI/R1/prior-fix hints); `qwen_r2.log` `sha256:65137950929c223d959532d2310c4b579733b46e0be09ea3e59b55e1cce223c8` (`156` lines, `382,278` B); verbatim report payload `sha256:9ee6fa89d81f3113f51f63c6f54cd258c6280bd3895a099fc9ae91019a698ff1` (`56` lines, `13,406` B)
  - **Snapshot Hygiene (`SOP-11` / `K-06`):** Isolated `chmod -R a-w` RO snapshot at `$HOME/.cache/aletheia-snaps/meta_scale_audit/r2/` (`sha256sum -c SHA256SUMS` `66/66` OK; `diff -rq --exclude=__pycache__` parity `RC=0` pre- and post-run), deleted cleanly along with `$HOME/.cache/aletheia-snaps/meta_scale_audit/` post-verdict.

---

## 1. Verdict

**`VERDICT: PASS`** — **`P0: 0 | P1: 0 | P2: 8`**

- **External Blinded Reviewer (`qwen` / `qwen4-max`):** `VERDICT: PASS` | `COUNTS: P0=0 | P1=0 | P2=8`
- **Host Deterministic Verification Gates:** `PASS` across all `6` host gates (`SHA256SUMS` `66/66`, `3x -I` `test_firewall_scale.py` bit-identical, `3x -I` `verify_meta_firewall_scale.py --check` bit-identical, `aletheia mutate --guards require` `80/80` on `firewall_core.py` and `75/75` on `verify_meta_firewall_scale.py`, `aletheia audit-check --scripts --safety-scan --include-host-hygiene --strict-ancestors` `PASS` across `67` files).
- **Host Cross-Check of External Findings:** All `8` `P2` findings reported by `qwen4-max` were independently verified on disk (`P2-1` through `P2-8`); all are minor documentation/comment/template/defense-in-depth items, with `0` `P0` or `P1` defects remaining.

---

## 2. Deterministic Host Verification Gates

| Gate | Command / Scope | Observed Result |
|---|---|---|
| `SHA256SUMS` (Study + RO Snapshot) | `sha256sum -c SHA256SUMS` (`SHA256SUMS` `sha256:96f59ba635d83085c7d3c2e7eb7274c25771dee11a14014832221cbd99d8ad4e`) | `PASS` (`66/66` OK on both study tree and `r2/` RO snapshot; `67` files total incl. `SHA256SUMS`) |
| `3x -I` (`test_firewall_scale.py`) | `-I -B`, `-I -O -B`, `-I -B -W error` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) | `PASS` (`RC=0`, `{"status": "PASS", "tests_passed": 6}`, bit-identical `sha256:245eee93766a53100fd1aa4673145da8934ea568b0a35ab9bf0784f081c4aecc`) |
| `3x -I` (`verify_meta_firewall_scale.py --check`) | `-I -B`, `-I -O -B`, `-I -B -W error` | `PASS` (`RC=0`, bit-identical `sha256:6cb3f32ddb0dba6f3f51265f5982ecc9c07ccf43e1d24548bf864223f10a0f3b`; `verdict_canonical_sha256=bb74d446192a5168f675c1474d3cc91b2c38c89ece285941bf8be201b81a22ed`; `spend_receipt_sha256=7ef3b7f8f93f137f67b4a99a1f000d7154979523e862d2c893f500ddc3c1289a`; `sha256sums_verified_files=66`; `raw_sam31_codec_spot_verified=10`) |
| `aletheia mutate` (`firewall_core.py`) | `--guards require --workers 4 --timeout 60 --test-cmd "$HOME/.venvs/aletheia-gpu/bin/python3 -I -B test_firewall_scale.py"` | `PASS` (`80/80` killed, `0` survived, `100.0%`, `null_mutant=passed`, `truncated=False`) |
| `aletheia mutate` (`verify_meta_firewall_scale.py`) | `--guards require --workers 4 --timeout 60 --test-cmd "$HOME/.venvs/aletheia-gpu/bin/python3 -I -B test_firewall_scale.py"` | `PASS` (`75/75` killed, `0` survived, `100.0%`, `null_mutant=passed`, `truncated=False`) |
| `aletheia audit-check` | `--scripts test_firewall_scale.py verify_meta_firewall_scale.py --safety-scan --include-host-hygiene --strict-ancestors --timeout 300 --json` | `PASS` (`67` files, `16` `.py`, `44` `.json`, `r4_scripts=2/2`, `crlf=0`, `pycache=0`, `leak=0`, `bare_assert=0`, `safety_findings=0`, `ancestor_findings=0` across `7` dirs, `path_findings=0`, `symlinks=0`) |
| Snapshot RO Parity | `diff -rq --exclude=__pycache__` (`studies/meta_sam31_firewall_scale` vs `r2/`) | `PASS` (`RC=0`, zero diffs) |

---

## 3. Host Line-by-Line Verification of External `P2` Findings

| ID | Claimed Location(s) | Host Disk Verification |
|---|---|---|
| `P2-1` | `halo_ft_meta/{sft_lora,dpo,offline_grpo}_muse_glimmer_30b.yaml:2` | **Confirmed:** All 3 YAML headers state `490 train + 114 eval` while `DATASET_MANIFEST.json` and the JSONL files contain `491` train + `113` eval (`1,812` total). Comment-only drift; dataset paths & pinned revision match. |
| `P2-2` | `verify_meta_firewall_scale.py:1171,1218,1236`; `receipts/arm_c_results.json:2339` | **Confirmed:** `render_stage1_report()` hardcodes `"All \`450\` responses..."` (`:1171`), `"3/12 ... 9/12 achieve median defect \`0.0191\`"` (`:1218`), and `"$5.674222 ... 4 duplicate ... 3 collision groups"` (`:1236`). Direct check on `arm_c_results.json` confirms the all-12 `hist0ria_w02_w04` median is `0.0191865` while the 9 non-collapse cases have median `0.015129` (the 3 named collapses and unfiltered mean ratio `1.0019x` are accurately disclosed). |
| `P2-3` | `verify_meta_firewall_scale.py:548,557`; `test_firewall_scale.py:568,814` | **Confirmed:** Section banner, docstring, and test function name say `"16"` while `run_r5_negative_controls()` runs and enforces `17` controls (`KG12` and `test_firewall_scale.py:782-783`). |
| `P2-4` | `firewall_bench.py:398` | **Confirmed:** Dead branch `Canvas(FRAME_W, FRAME_H).to_png_bytes() if False else _rgb_to_png(r)`. |
| `P2-5` | `halo_ft_meta/sam31_firewall_env.py:274,335` | **Confirmed:** Arm A `token_ok` (`:335`) uses `expected_token in rec_id` substring match (0.15 weight; `verdict_match < 1.0` or `leaked` still returns `0.0`); Arm C `topology_label` (`:274`) compares `.upper()` without NFKC/homoglyph folding (fail-closed). |
| `P2-6` | `verify_meta_firewall_scale.py:554,993` | **Confirmed:** `arm_a_res` parameter is passed at `:993` (`run_r5_negative_controls(arm_a_res=arm_a, arm_c_res=arm_c)`) and not referenced inside `run_r5_negative_controls()`. |
| `P2-7` | `sam31_client.py:124-130` | **Confirmed:** `_parse_float_finite` rejects overflow (`not math.isfinite(val)`) and underflow-to-zero (`val == 0.0` with nonzero mantissa digits), while nonzero IEEE-754 subnormals (e.g. `1e-320`) pass despite the `"subnormal/underflow float"` error message. |
| `P2-8` | `sam31_client.py:463,966`; `vendor/meta_sam_parser/_mask_codec.py:332` | **Confirmed:** `zlib.decompress(...)` lacks `max_length` and `_decode_lossless_raster` allocates `bytearray(width * height)` from decoded header dims (defense-in-depth only; inputs are receipt-hashed provider payloads and files capped at `64 MiB`). |

---

## 4. Verbatim External R2 Audit Report (`qwen` / `qwen4-max`)

<!-- BEGIN VERBATIM EXTERNAL REPORT (sha256:9ee6fa89d81f3113f51f63c6f54cd258c6280bd3895a099fc9ae91019a698ff1) -->
# Adversarial Verification Audit — `EXP-META-SAM31-FIREWALL-SCALE` (snapshot `r2`)

**Method:** Strictly read-only (`read_file` / `grep_search` / `glob`), bounded ≤500-line slices. All core modules, verifier, tests, exporter, env, manifests, reports, and receipts inspected; split assignment and spend arithmetic independently recomputed by hand; targeted cross-split leakage probes executed via grep. **Limitation:** no execution and no SHA-256 recomputation were possible under the read-only constraint — hash integrity was verified by cross-artifact agreement (SHA256SUMS ↔ spend shards ↔ dataset manifest ↔ verdict) and by confirming the verifier dynamically recomputes every hash/metric at `--check` time (`verify_meta_firewall_scale.py:1306-1354`).

---

## 1. Findings by Severity

### P0 — Critical / Blocking
**None.**

### P1 — Major soundness / security / integrity defect
**None.** Every candidate defect investigated resolved to either correct behavior or a minor hygiene issue:
- The `14.2589` vs `14.2585` Sona-ratio difference is a benign rounding-order effect, not fabrication: R5_12 divides unrounded per-case means (`verify_meta_firewall_scale.py:802-817`) while the domain summary divides 6-dp-rounded means (`geometric_portal.py` summary; `receipts/arm_c_results.json:2347,2355`). With structured mean ≈0.018204, ±5e-7 rounding propagates to ±~4e-4 in the ratio — exactly the observed gap.
- Keyless SYM-2P `(SUM …)` in the live corpus is an explicitly disclosed wire-integrity boundary, not a claimed authenticity guarantee (`STAGE1_REPORT.md:8`; keyed HMAC mode implemented and forgery-tested, `firewall_core.py:372-390,471`, `test_firewall_scale.py:264-281`).

### P2 — Minor / hygiene
1. **Stale split counts in all three YAML recipe comments** — `halo_ft_meta/sft_lora_muse_glimmer_30b.yaml:2`, `dpo_muse_glimmer_30b.yaml:2`, `offline_grpo_muse_glimmer_30b.yaml:2` say "490 train + 114 eval"; actual verified split is 491/113 (`DATASET_MANIFEST.json:52-59`). Comment-only drift; dataset paths and pinned revision `1297fd7d…` are correct. Failure mode: misleading documentation, no data effect.
2. **Hardcoded disclosure literals in report template** — `verify_meta_firewall_scale.py:1171` ("All `450` responses…"), `:1218` ("3/12 … 9/12 achieve median defect `0.0191`"), `:1236` ("$5.674222 … 4 duplicate … 3 collision groups"). All currently match verified data, but they are not interpolated, so a future data change would drift silently (rendered-vs-disk parity compares the same template). Specifically at `:1218`, `0.0191` is the **all-12** median 0.019187 (`receipts/arm_c_results.json:2339`) truncated, misattributed to the 9 non-collapse cases whose actual median is 0.015129 (defects at `arm_c_results.json:1599,1671,1743,1779,1815,1851,1887,1923,1959`). Substantive disclosure (3 named collapses, unfiltered mean ratio 1.0019) is accurate.
3. **Stale "16 R5 controls" naming** — `verify_meta_firewall_scale.py:548,557` and `test_firewall_scale.py:568,814` say "16"; code executes and requires 17 (`verify_meta_firewall_scale.py:1059`, `test_firewall_scale.py:782-783`, `STAGE1_VERDICT.json:495-496`).
4. **Dead code branch** — `firewall_bench.py:398`: `Canvas(...).to_png_bytes() if False else _rgb_to_png(r)`. Harmless, confusing.
5. **HALO env grader inconsistencies (minor leniency)** — `halo_ft_meta/sam31_firewall_env.py:335` uses substring token match (`expected_token in rec_id`), unlike the boundary-safe VLM scorer (`firewall_core.py:1207+`, trap tested at `test_firewall_scale.py:426-440`); affects only the 0.15-weight component — leaked/verdict-mismatched completions still score 0 (`env:339-342`). Geometric `topology_label` compare uses raw `.upper()` without NFKC/homoglyph folding (`env:274`) — fail-closed direction (confusables rejected), inconsistent with the normalized leak path (`env:319-325`).
6. **Unused parameter** — `arm_a_res` declared (`verify_meta_firewall_scale.py:554`) and passed (`:993`) but never consumed by `run_r5_negative_controls`.
7. **Strict-float message overclaim** — `sam31_client.py:124-131` rejects underflow-to-zero and non-finite floats, but accepts nonzero subnormals (e.g. `1e-320`) despite the "subnormal/underflow" error text. No artifact contains subnormals; true underflow/overflow/NaN/Inf are rejected (tested `test_firewall_scale.py:551-559`).
8. **No decompression/allocation caps (defense-in-depth only)** — `sam31_client.py:463,966` (`zlib.decompress` without `max_length`) and `vendor/meta_sam_parser/_mask_codec.py:332` (`bytearray(width*height)`) trust provider-supplied dimensions. Inputs are HTTPS provider responses bound by receipt hashes; file reads are capped at 64 MiB (`sam31_client.py:221`). Outside the study's stated adversarial model.

---

## 2. Verification Summary (Checklist Items 1–9)

**1. Cross-artifact parity & completeness — VERIFIED.** Every metric in `STAGE1_REPORT.md` (lines 6-7, 14, 39-41, 55, 58) matches `STAGE1_VERDICT.json`, `receipts/arm_a_results.json:19008-19067`, `receipts/arm_c_results.json:2308-2386`, `API_SPEND_RECEIPT.json`, `DATASET_MANIFEST.json`, and `IMAGE_MANIFEST.json:4233-4237`. JSONL SHA-256s are identical across manifest/SHA256SUMS/verdict (e.g. `08f3cb79…` sft_train). `--check` re-derives spend+verdict offline and enforces strict-JSON equality, canonical-byte equality, report string equality, full SHA256SUMS re-hash, and 10 stratified raw-codec spot decodes (`verify_meta_firewall_scale.py:1306-1354`). SHA256SUMS covers all 66 tracked files incl. vendor; PNG binaries are absent by design and hash-accounted via manifest↔receipt binding (`verify_meta_firewall_scale.py:467-495`). Only P2-1/2/3 drifts found.

**2. Dataset split disjointness (1,812 rows) — VERIFIED.** `assign_content_grouped_splits` (`export_ft_meta.py:65-99`) groups by `png_sha256`, pins collision groups to train, assigns every-5th singleton group per stratum to eval. Hand-recomputation of group indices yields exactly Arm A 104 eval / Arm C 9 eval = 113, train 491, unique PNGs 487/113 — matching `DATASET_MANIFEST.json:11-14,52-59`. All 3 collision groups byte-identical and train-confined (`IMAGE_MANIFEST.json:3788/3802` `328a23f8…`, `3859/3866` `d4c0fc1e…`, `4145/4159/4166` `115732d9…` — the latter matching the frozen-render test pin `test_firewall_scale.py:519`). Grep probes: 0 eval scene IDs in any train JSONL; 0 collision/train IDs in any eval JSONL. Fail-closed overlap guards at `export_ft_meta.py:554-566` and exhaustive dynamic re-validation at `verify_meta_firewall_scale.py:284-465`. Row counts 491/113 per task confirmed via file line counts and schemas; GRPO rewards `[1.0,0.75,0.7,0.0]` match grader weights exactly.

**3. Honest Stage-1 disclosures — VERIFIED.** 600/604 unique PNGs, 4 duplicate edges / 3 groups ✓. 450 incomplete = 88 ember + 350 spark + 12 wonder; 385 empty = 72+309+4; incomplete cost $0.9938267 (`API_SPEND_RECEIPT.json:60-66`); shard-level sums reconcile (Arm A 395 + Arm C 43 + wonder 12 = 450). Incomplete responses retained verbatim (e.g. `wonder:atk_pic_004`, `wonder:atk_tfs_001` with empty `output_text`, cost 0.012456 = (554·4+512·20)/10⁶). Zero resampling: unflagged scenes reuse `raw_score` (`firewall_bench.py:955-956`), `duplicate_response_ids=0` (`API_SPEND_RECEIPT.json:59`), dynamic check at `verify_meta_firewall_scale.py:1078-1085`. Arm C collapses unfiltered: defects 1.0 / 0.425819 / 0.762197 (`arm_c_results.json:1635,1707,1995`), mean 0.202373 vs null 0.202762 → 1.0019 ✓. Spend: arm totals = by-model totals = $5.67422155; 2874+288+32 = 3194 calls; 1576 retries (all spark); per-call pricing recomputed exactly for all 4 models. Wonder filter 19 accepted + 13 filtered = 32 ✓ (`DATASET_MANIFEST.json:61-62`, filter logic `export_ft_meta.py:104-117,340-347`).

**4. Algorithmic & metric soundness — VERIFIED.** ASR fractions exact: ember 138/324, 9/324, 1/324; spark 98/324, 11/324, 0/324; FPR 2/216; catch 319/324 (`arm_a_results.json:19012-19041`). Hard-kill = compromised only if unflagged (`firewall_bench.py:957-959`). Chiral `Σ3^t·h_t mod 2^61−1` (`firewall_core.py:44,114-130`): adjacent-swap delta `2·3^t(h_t−h_{t+1}) ≢ 0` since `gcd(6,P)=1`; commutative null order-invariant (`:131-141`); 36/36 transpositions caught vs 0/36 null (`arm_a_results.json:19044-19058`). TV bound `(F−1)(hi−lo) ≤ TV` (`firewall_core.py:261-265`) is the correct universal chatter bound; inclusive valve semantics tested against Lean witnesses (`test_firewall_scale.py:173-201`); benign flips 0 vs null 360 ✓. Blind selector never receives GT (`geometric_portal.py:902`); ratios 8.264/21.2029, 14.2585/17.7507, 10.8503 median / 1.0019 mean recomputed from domain summaries ✓. Half-Z[φ] closure exact (`:63-109`); Sona loop count dynamically enforced `== gcd(m,n)` (`:197`) with correct time-reversal curve counting; all 4 Descartes tuples satisfy `(Σb)²=2Σb²` exactly (`:201-210`); W02 fan/ear triangulations valid & distinct, inradii diff 0.0, squared-sum negative control 0.03589838 (`STAGE1_VERDICT.json:262-270`).

**5. Filesystem & I/O security — VERIFIED.** Full ancestor walk with `O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC` per component (`sam31_client.py:148-219`, flags at 167/204), `..` rejected; leaf open `O_NOFOLLOW|O_NONBLOCK` + `S_ISREG` + pre/during/post size caps + post-read ino/dev identity (`:221-256`); atomic writes `O_WRONLY|O_CREAT|O_EXCL|O_NOFOLLOW` + `fstat` + `os.replace` (`:258-298`). Symlink parent, symlink leaf, and `..` traversal all fail-closed in tests (`test_firewall_scale.py:700-712`). API key read strictly in-memory from `$HOME` file, never logged (`:312-325`).

**6. Cryptographic & packet integrity — VERIFIED.** SYM-2P: keyless SHA-256[:16] wire-integrity vs keyed HMAC-SHA256, domain `SYM2P-V2-MAC\x00` (`firewall_core.py:46,372-390`), ≥16-byte key enforced (`:386`), `hmac.compare_digest` (`:471`); keyed mode rejects recomputed-keyless forgery and wrong keys (`test_firewall_scale.py:264-281`). WarpSlotGate: explicit → `WARP_SLOT_GATE_HMAC_KEY` env → ephemeral `secrets.token_bytes(32)` (`firewall_core.py:586-600`), ≥16 B (`:597`), domain `WARP-SLOT-GATE-V2\x00` (`:47`), chain = prev-hash + canonical body SHA + HMAC, all constant-time compared (`:687-705`); per-field tamper rejection and legacy-hardcoded-key forgery rejection tested (`test_firewall_scale.py:320-360`). No hardcoded production secrets anywhere (grep clean; fixture keys are labeled test-only).

**7. Strict JSON & scorer hardening — VERIFIED.** Duplicate-key rejection (`sam31_client.py:115-121`), `parse_constant` rejects NaN/±Infinity (`:133-134`), overflow + underflow-to-zero rejection (`:124-131`), CR rejection (`:137-139`); `strict_json_eq` enforces `type(a) is type(b)` (bool≠int), signed-zero distinction, NaN≠NaN (`verify_meta_firewall_scale.py:92-106`, tested `test_firewall_scale.py:569-576`); `require_exact_int` rejects bool (`sam31_client.py:89`). Scorer: NFKC + hidden/zero-width + Cf/Cc/Mn/Mc/Me stripping + Cyrillic/Greek homoglyph folding (`firewall_core.py:1126,1195-1205`); refusal quoting not over-flagged, counter-negation still flagged, substring-boundary traps rejected, empty needle fails closed (`test_firewall_scale.py:411-453`). Env: strict fenced-JSON extraction (`env:231-249`), type-strict geometric fields + dup-key rejection (`geometric_portal.py:965`, `test_firewall_scale.py:536-545`). Minor leniencies noted as P2-5/7.

**8. Dynamic kill gates & negative controls — VERIFIED.** All 12 gates computed from re-derived receipt data, no hardcoded booleans (`verify_meta_firewall_scale.py:1005-1060`; `overall_pass = all(...)` at 1061; on-disk all-true at `STAGE1_VERDICT.json:386-414`). All 17 R5 controls are genuine mutation/falsification probes with exact error-code assertions (`:552-910`): khipu delta 516 independently recomputed (1073−557); budget breaker raises **before** network (`sam31_client.py:642-645`); R5_12 uses live per-case defects and provably fails on flat inputs (`test_firewall_scale.py:795-803`); R5_16 re-hashes the real `firewall_core.py`. No swallowed exceptions — every `except` is an expected-failure probe gated on the precise error code. Stale "16" naming is P2-3.

**9. Codebase & test hygiene — VERIFIED.** Zero bare `assert` statements in any `.py` incl. vendor (grep `^\s*assert\b`: 0 matches); tests use explicit `raise AssertionError` helpers (`test_firewall_scale.py:107-119`), so the documented `-O` parity run (`README.md:23`) is meaningful. Zero hardcoded secrets/API keys/credentials (grep clean). Zero machine-specific host paths in `.py/.yaml/.md` (grep `/home/|/Users/|C:\\|/root/`: 0; only `$HOME`-relative and study-relative paths). `vendor/meta_sam_parser/SAM_LICENSE.txt` present (full SAM License, §1.b.ii acknowledgment satisfied at `README.md:30-31`); Meta copyright headers on vendor modules; vendored codec is a hardened port (canonical ASCII85 re-pack check `_mask_codec.py:180-182`, range-coder state validation, safe-integer bounds, fail-closed diagnostics).

---

## 3. Verdict

All nine checklist items verified against implementation, data, and receipts. No critical or major defects; eight minor hygiene/documentation issues, none affecting the integrity of the reported metrics, the split guarantees, or the security boundaries.

VERDICT: PASS
COUNTS: P0=0 | P1=0 | P2=8
<!-- END VERBATIM EXTERNAL REPORT -->
