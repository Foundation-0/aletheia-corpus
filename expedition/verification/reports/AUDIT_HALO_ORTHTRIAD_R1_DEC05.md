# Pre-Spend Blinded 2-Arch Non-Claude Audit (`SOP-11` / `SOP-11b` / `SOP-20`): HALO `OrthTriad` (`wc-spec` + `wc-opti` + Launch Plan)

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-halo-triad-r1` (`#6496`) per `SOP-11` / `SOP-11b` / `SOP-20` (**`H4` STRICT ZERO CLAUDE**, `0` Gemini external auditors, `$0.00` CPU-only local verification, `0` `chabi/*` secrets read/printed, `wc-showcase#1` untouched, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/halo_orthtriad_r1_audit/` deleted + `rmdir`'d post-verdict `SNAP_GONE=1`).
- **Final Pre-Spend Verdict:** **`FAIL` (`BLOCK_LIVE_SPEND`)** — **`P0: 1 | P1: 9 | P2: 16`**
  - **Bottom Line:** **DO NOT AUTHORIZE LIVE META DEC-9 OR HALO DEC-13 SPEND** until `P0-1` and `P1-1..P1-9` are closed and re-verified (`R2`).
  - **What Passed Cleanly:**
    1. **Formal Lean `4.36.0` Safety Kernel (`38/38` literal `[]` axioms):** Unanimously verified sound by `qwen4-max`, `mistral-large-4-0`, and independent host `lake build` (`13` jobs, `0` warnings) + `leanchecker --fresh RC=0` across all `4` modules + `38/38` literal `[]` axioms (`0` non-empty axioms, `0` escape hatches).
    2. **Exact-`Q` Budget & Cap Arithmetic:** All planned spend math is exact and within caps (`$21.50 <= $28.00` Meta pre-Dec-8 IC cap / `$93.37` balance; `$60.88 <= $212.00` Modal; `$345.00 <= $500.00` HALO API; `40/3 = 13.33x` & `160/3 = 53.33x` stretch multipliers).
    3. **Credential Hygiene:** `meta.txt` (`0600`, `52 B`) and `halo.txt` (`0600`, `39 B`) are inspected strictly via `os.lstat` metadata only (`0` opens/reads/prints, `0` leaks).
  - **Why Live Spend Is Blocked:** Live-reproduced `P0` silent bypass of Zone-B active-PDF screening (`P0-1`), Lean↔Python `hillSat` factor-of-2 & witness provenance mismatch (`P1-1`), anti-conservative `df/(df-2)` Student-$t$ tail inflation across all `df` (`P1-2`), static `open ... in axiom` Oracle-Lock bypass (`P1-3`), fail-open HALO stager when sibling Lean bundle is missing (`P1-4`), `wc_opti/__init__.py` eager `torch` import breaking pure-stdlib isolation (`P1-5`), `H4` `\b` regex bypass (`claude_3_5_sonnet`, `P1-6`), empty `inline_policies=({},)` bypass (`P1-7`), broken/unwired live launch commands in `HALO_ORTHTRIAD_LAUNCH_PLAN.md` (`P1-8`), and stale pre-P440 counts/SHAs in launch plan §1 (`P1-9`).
- **Audited Targets (Exact Commits & Digests):**
  1. **`Foundation-0/wc-spec`** (`isPrivate=true`, untouched): branch `feat/orthtriad-oracle-lock-38thm` @ `9e7342ab14724078deb6aa88b00fb9c52078aee0`
  2. **`Foundation-0/wc-opti`** (`isPrivate=true`, untouched): branch `feat/orthtriad-qsi-gate-p441` @ `14613ef6574743e36b280aa606d07cff10d5bd4a`
  3. **Launch Card:** `$HOME/Projects/expedition/scratch/HALO_ORTHTRIAD_LAUNCH_PLAN.md` (`sha256:f21f2c28042d8cfca0c7f45b6b6d81b2337cbd93547ac47274922591c1a77963`)

---

## 1. External Cross-Family Auditor Panel (`H4` Zero-Claude Enforced)

| Reviewer CLI | Model | Isolation & Flags | Runtime / Calls | Raw Verdict | Cross-Checked Disposition |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `qwen` | `qwen4-max` | `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 1200` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 1200s -o stream-json`; Attempt 1 `--timeout 900` hit `RC=55` at 38 sequential turns; Attempt 2 parallel-batched completed cleanly) | `633.0s`, `rc=0`, `26` turns, `56` tool calls (`36` `read_file`, `15` `grep_search`, `5` `glob`) | **`FAIL`** (`1\|8\|15`) | **100% of `P0-1` and `8/8` `P1`s independently reproduced live** on target repos (including `/usr/bin/python3 -I -B` `No module named 'torch'` crash confirming eager GPU import `P1-5` beyond snapshot isolation); all `15/15` `P2`s verified accurate. |
| `vibe` | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`) | `108.6s`, `rc=0`, `8` assistant turns, `36` `read_file` effects (`0` bash/write) | **`PASS`** (`0\|0\|4`) | Independently confirmed Lean `38/38` constructive proofs & exact-`Q` cost math; independently surfaced `4/4` real defects (`HALO_ORTHTRIAD_LAUNCH_PLAN.md` §1 stale counts, `verify_orthtriad_oracle_lock.py:5` "16 R5" docstring, `_strict_parse_float` `-0.0`, ancestor `O_NOFOLLOW` + `%PDF-` header gating). Missed `P1-1..P1-4/6..8` (all live-reproduced by Council). |
| Council Cross-Check | Host deterministic, `scipy` quantile proof, & live launch-script wiring audit | Locked RO snapshot (`chmod -R a-w`, `0` `chabi/*`), independent `lake build` + `leanchecker --fresh` + `VerifyAxioms`, `3x -I` across all 4 scripts, `4/4` & `11/11` pytest, `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene --strict-ancestors`, live Python counterexample harness, & launch-card cross-check vs `firewall_bench.py`, `halo_ft_meta/*.yaml`, `halo_client.py`, `modal_round5_h200.py` | Local CPU `$0.00` | **`FAIL`** (`1\|9\|16`) | Reproduced `P0-1` + all `8/8` `qwen4-max` `P1`s live; added **`P1-8`** (broken/unwired live launch commands in `HALO_ORTHTRIAD_LAUNCH_PLAN.md`), **`P2-4`** (final-checkpoint `early_stops_safe` miscount), and **`P2-7`** (`evaluate_rollout` `live_network=True` pre-raise state mutation & unreduced stretch string). |

Full verbatim blinded external critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_ORTHTRIAD_R1_CRITIQUES.md` (`aletheia audit-check PASS`).

---

## 2. Independent Deterministic Verification Matrix (`$0.00` CPU / Lean `4.36.0`)

| Target | Check | Result / Verified Digest |
| :--- | :--- | :--- |
| **`wc-spec`** | Independent isolated `lake build` (`leanprover/lean4:v4.36.0`) | **PASS** (`13` jobs, `0` warnings) |
| **`wc-spec`** | Independent `lake env leanchecker --fresh` (`QuorumQuenchingSafety`, `MultiChannelQSIContraction`, `CausalEndocrineGate`, `VerifyAxioms`) | **PASS** (`4/4` modules `RC=0`) |
| **`wc-spec`** | Independent `lake env lean -DwarningAsError=true VerifyAxioms.lean` | **PASS** (`38/38` literal `does not depend on any axioms`, `0` non-empty) |
| **`wc-spec`** | `experiments/dec05_orthtriad_oracle_lock/SHA256SUMS` (`sha256sum -c`) | **PASS** (`10/10 OK`) |
| **`wc-spec`** | `verify_orthtriad_oracle_lock.py --check` (`3x -I`: `-I -B`, `-I -O -B`, `-I -B -W error`) | **Bit-exact** `2f57343d954912674754100a8b956ec977bf04abb17f8ee393d4544c77aaf99c` == `STAGE1_VERDICT.json` (`payload_sha256`: `e96328879ea2eb0dc7a80fb283793d9f1e8fda3f1ec06ce5496e5c1e4e5c1f14`; `G1..G6 PASS`, `17/17 R5`) |
| **`wc-spec`** | `verify_orthtriad_oracle_lock.py --static-only` (`3x -I`) | **Bit-exact** `df95586c5535f1fd7ca68ba14c502ebd80d473988f1ffd7943b8543bcbbe4258` (`payload_sha256`: `177abb63a5e6a2c814d5fd34b9b6d6c9ffa7b316bbf95a9992a9b5df84e7c503`; note launch card §1 cites stale `0ce86bf1...`, tracked in `P1-9`) |
| **`wc-spec`** | `scripts/stage_meta_dec9_dryrun.py --dry-run` (`3x -I`) | **Bit-exact** `6e96ee36f19c36f691b9e8309fb28c9fe48a43e38196895a8b45ef1e3689623f` == `results/STAGE_DRYRUN_META_DEC9.json` |
| **`wc-spec`** | `pytest -p no:cacheprovider tests/test_orthtriad_oracle_lock.py` | **PASS** (`4/4` in `0.16s`) |
| **`wc-spec`** | `aletheia audit-check dec05_orthtriad_oracle_lock --lean-audit --allow-project-import ... --safety-scan --include-host-hygiene --strict-ancestors` | **PASS** (`11` files, `4` Lean files, `0` findings, `0` leaks, `0` asserts, `pycache=0`) |
| **`wc-opti`** | `experiments/dec05_orthtriad_qsi_runtime/SHA256SUMS` (`sha256sum -c`) | **PASS** (`3/3 OK`) |
| **`wc-opti`** | `verify_orthtriad_runtime.py` (`3x -I` via venv) | **Bit-exact** `240fad6f6c3addb054c2a26a6a1e77f97ba9328eb5b7ac6b09d84318302571da` == `STAGE1_VERDICT.json` (`payload_sha256`: `867aca522d24cc9259acb2b18d65711f019f3c22e761a830963de55d71e7d642`; `9/9` suites, `25/25` R5) |
| **`wc-opti`** | `scripts/stage_halo_dec13_dryrun.py --dry-run` (`3x -I` via venv) | **Bit-exact** `45fc99bc0c521c07d1cc6d0584ca9602c072b490779ca40cf1388ff06e6cb89a` == `results/STAGE_DRYRUN_HALO_DEC13.json` |
| **`wc-opti`** | `pytest -p no:cacheprovider tests/test_orthtriad_qsi_gate.py` | **PASS** (`11/11` in `6.00s`) |
| **`wc-opti`** | Pure-stdlib isolation test (`/usr/bin/python3 -I -B -c 'import wc_opti.orthtriad_qsi_gate'`) | **FAIL (`P1-5`)**: `ModuleNotFoundError: No module named 'torch'` triggered by eager `wc_opti/__init__.py:9-81` |
| **`wc-opti`** | Exact-`Q` AST scan across `10` P440 symbols (`orthtriad_qsi_gate.py`) | **PASS** (`0` floats, `0` `ast.Div`, `0` `AugAssign`/`/=`, `0` bare asserts across all audited Python files; `3` float checks at `:127` and `3` Fraction `ast.Div` at `:658,718,719` outside the 10 P440 symbols) |
| **Both + Card** | `aletheia audit-check <file> --safety-scan --include-host-hygiene --strict-ancestors` | **PASS** (`14/14` targets, `0` leaks, `0` secrets, `pycache=0`, `.lake=0`, clean `git status`) |
| **Credentials** | `stat -c '%a %s'` ONLY on `$HOME/Documents/aletheia/setup/chabi/{meta,halo}.txt` | **`meta.txt`: `0600` (`52 B`), `halo.txt`: `0600` (`39 B`)** (`0` secrets opened/read/printed) |
| **Budget Math** | Exact-`Q` independent recomputation (Run 1 Meta + Run 2 Modal + Run 2 HALO) | **EXACT:** Meta `3/1 + 3/5 + 36/5 + 26/5 + 11/2 = 43/2 = $21.50 <= $28.00` (headroom `$6.50`, bal `$71.87`); Modal `227/50 + 908/25 + 681/50 + 32/5 = 1522/25 = $60.88 <= $212.00` (res `$151.12`); HALO `45 + 200 + 100 = $345.00 <= $500.00` (res `$155.00`); stretch `40/3 = 13.33x` (`$4,600`), stacked `160/3 = 53.33x` (`$18,400`) |

---

## 3. Blocking Findings (`P0 = 1`, `P1 = 9`) — Must Close Before Live Spend

### `P0` — Critical / Blocking

1. **`P0-1` — Silent Zone-B Active-PDF Airlock Bypass** *(Consensus: `qwen4-max` P0-1 + `mistral-large-4-0` P2-4 + Council live repro)*
   - **Location:** `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:76-86,532-553` (`ZoneAirlockGate._scan_raw_pdf_threats`, `inspect_bytes`)
   - **Defect & Live Repro:** Active PDF payload screening executes ONLY when `raw.startswith(b"%PDF-")` and matches literal byte substrings (`b"/JavaScript"`, `b"/OpenAction"`, etc.). ISO 32000-1 PDF readers accept `%PDF-` anywhere within the first 1,024 bytes and decode `#XX` hex-escaped PDF names. Live reproduction verified BOTH bypasses return `cleared=True`:
     - `ZoneAirlockGate().inspect_bytes("x.pdf", b"\n%PDF-1.7\n<< /OpenAction << /S /JavaScript >> >>")` → **`cleared=True`** (leading `\n` defeats `startswith`; ASCII body passes UTF-8 + hidden-Unicode scan unscreened).
     - `ZoneAirlockGate().inspect_bytes("y.pdf", b"%PDF-1.7\n<< /Open#41ction << /S /J#61vaScript >> >>")` → **`cleared=True`** (`#XX` name obfuscation defeats literal substring scan).
     - Additionally, line `547` (`if not raw_b.startswith(b"%PDF-"):`) skips `_scan_text_hidden_unicode` for `%PDF-` inputs.
   - **Fix:** Detect `b"%PDF-"` anywhere in `raw[:1024]`, normalize PDF `#XX` name escapes (and whitespace/case) before active-token screening, screen active tokens regardless of header offset, reject uninspected compressed streams (`/FlateDecode` / `/ASCIIHexDecode` / `/ObjStm`) fail-closed unless decoded & scanned, and add R5 negative controls for leading-preamble and `#XX`-obfuscated active PDFs.

### `P1` — High / Blocking

1. **`P1-1` — Lean ↔ Runtime `hillSat` Factor-of-2 Mismatch & False `T4_concrete_d4_witnesses` Provenance** *(`qwen4-max` P1-1 + Council live repro)*
   - **Location:** `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:171-183,231-240` vs `wc-spec/experiments/dec05_orthtriad_oracle_lock/MultiChannelQSIContraction.lean:386-420,1158-1205`
   - **Defect & Live Repro:** Lean proves `hillSat K a = divFloor (2 * K * a * a) (K * K + a * a)` with `hillSat_self : hillSat K K = K` and `hillSat_ge_of_ge`. Python implements `exact_hill_sat(x, k_half) = exact_div_floor(x*x*k_half, x*x + k_half*k_half)` — missing the factor of `2`: live repro `exact_hill_sat(1000, 1000) == 500 != 1000`. Moreover, `MultiChannelQSIConfig:231-240` cites `MultiChannelQSIContraction.T4_concrete_d4_witnesses` for `row sums <= 16, delta=8, k_q=20, D=28, slack=12`, whereas the actual Lean `T4_concrete_d4_witnesses` uses `W=⟨⟨6,1,0,1⟩,⟨1,6,0,1⟩,⟨0,0,4,0⟩,⟨1,1,0,6⟩⟩`, `delta=4, k=10, D=14, rowSum<=8, slack=6` (and `verify_orthtriad_runtime.py:164-169` silently compensates for the missing factor of `2` by choosing `W_22=16 = 2*delta_2`).
   - **Fix:** Align `exact_hill_sat` to `exact_div_floor(2 * k_i * x2, x2 + k2)` (so `hillSat(K, K) == K` matches Lean `hillSat_le_id` / `hillSat_self` / `hillSat_ge_of_ge`), reconcile `MultiChannelQSIConfig` witness provenance (and/or add the `(16, 8, 20)` witness to Lean), and add a Lean↔Python parity test.

2. **`P1-2` — `DyadicTwoWayStoppingGate` `df / max(df - 2, 1)` Is NOT a Conservative Student-$t$ Tail Bound** *(`qwen4-max` P1-2 + Council `scipy.stats.t.isf` proof & live repro)*
   - **Location:** `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:954,1119-1122`
   - **Defect & Live Repro:** `t_mult_sq_q = z_sq_q * Fraction(df, max(df - 2, 1))` substitutes the Student-$t$ *variance* ratio for a quantile upper bound. Exact `scipy.stats.t.isf` comparison proves `code_t_sq < true_t_sq` for **every** tested `n in {2, 3, 4, 8, 12, 16}` across all 3 geometric alpha tails (`1/80, 1/160, 1/320`):
     - Default `n=8` (`df=7`): `7.0335 / 8.7340 / 10.4675` vs true $t_7^2$ `8.0727 / 11.1242 / 14.8628` (`0.871x` / `0.785x` / `0.704x`).
     - Small `n=2` (`df=1`, explicitly accepted by `validate()` `:954` `n_k >= 2`): `df_adj = max(1-2, 1) = 1` → multiplier **`1/1`** (`t_mult_sq = z_sq = 5.0239` vs true Cauchy $t_{1,0.9875}^2 = 647.79$, **129x** too small; at `alpha=1/320`, **1,388x** too small!), and live repro `DyadicTwoWayStoppingGate(DyadicTwoWayConfig(checkpoints=(2,), n_boot=40)).evaluate_window([[1,1],[1,1]])` returns **`stop_safe=True`** on just 4 cells!
     - `n=3` (`df=2`): `10.0478` vs true $t_2^2 = 38.5063$ (`0.261x`).
     - On default `(8, 12, 16)`, empirical false-safe (`11/600 = 1.83%`) is masked by the `boot_lo > tau` AND-gate, but the claimed conservative analytic bound is mathematically invalid.
   - **Fix:** Replace `z_sq * df / max(df - 2, 1)` with an exact-`Q` conservative Student-$t^2$ quantile table / proven tail upper bound `>= t_{df, 1-alpha_tail}^2` for all permitted `(df, alpha_tail)`, raise minimum checkpoint size (e.g., `n_k >= 4` / `df >= 3`), and add R5 small-`df` controls.

3. **`P1-3` — Oracle-Lock Static `axiom`/`opaque`/`partial` Regex Bypassed by `open ... in`** *(`qwen4-max` P1-3 + Council live repro)*
   - **Location:** `wc-spec/src/wc_spec/eval/oracle_lock_p435_p438.py:99-102,116-118,713-723`
   - **Defect & Live Repro:** `axiom_decl`, `opaque_decl`, `partial_kw` (and `attribute`/`export`/`include`) require line-start `(?m)^\s*`. Live repro: `audit_lean4_oracle_lock_source("open Nat in axiom evil : False\ntheorem t : True := trivial")` returns **`{'pass': True, ...}`** (also bypassed by `noncomputable opaque` or `;`-chained declarations). Live Lean `#print axioms` catches real axiom usage, but `--static-only` and `audit_lean4_oracle_lock_source` silently pass.
   - **Fix:** Drop strict `^`-only anchoring (match Lean keywords `\b(?:axiom|opaque|partial)\b` anywhere as tokens in lexed `cleaned_src`, plus `open ... in` scoping), and add an `open Nat in axiom` R5 negative control.

4. **`P1-4` — `stage_halo_dec13_dryrun.py` Fails OPEN When Sibling 38/38 Lean Bundle Is Missing** *(`qwen4-max` P1-4 + Council code inspection)*
   - **Location:** `wc-opti/scripts/stage_halo_dec13_dryrun.py:154-159,194,225`
   - **Defect:** `if SIBLING_ORACLE_DIR.is_dir():` skips all `EXPECTED_LEAN_SHAS` verification when the sibling `wc-spec` directory is absent or moved, recording `"lean_38thm_bundle_verified": False` while still emitting **`"overall_pass": True`** and exiting `0`.
   - **Fix:** Enforce `require_ok(SIBLING_ORACLE_DIR.is_dir(), "ERR_LEAN_BUNDLE_MISSING", ...)` fail-closed and require `lean_38thm_bundle_verified is True` before setting `overall_pass = True`.

5. **`P1-5` — `wc_opti/__init__.py` Eager `torch`/GPU Imports Break "Pure Stdlib / 0 GPU Deps" Isolation** *(`qwen4-max` P1-6 + Council live `/usr/bin/python3` repro)*
   - **Location:** `wc-opti/src/wc_opti/__init__.py:9-81`, `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:4`, `wc-opti/scripts/stage_halo_dec13_dryrun.py:15`
   - **Defect & Live Repro:** Importing `wc_opti.orthtriad_qsi_gate` triggers eager imports in `wc_opti/__init__.py` (`glu_combine`, `frozen_bank_k128`, `grpo_tree_plan`, `tiled_attnres`, `nvml_harness`, etc.). Live repro on system `/usr/bin/python3 -I -B -c 'import wc_opti.orthtriad_qsi_gate'` (pure stdlib, 0 GPU deps) crashes immediately with **`ModuleNotFoundError: No module named 'torch'`**, directly violating the documented `0 GPU deps` / `Pure stdlib` contract and breaking standalone/container verification without PyTorch.
   - **Fix:** Use PEP 562 lazy `__getattr__` in `wc_opti/__init__.py` (or guard PyTorch submodules) so `wc_opti.orthtriad_qsi_gate`, `verify_orthtriad_runtime.py`, and `stage_halo_dec13_dryrun.py` execute cleanly on pure stdlib `/usr/bin/python3 -I -B`.

6. **`P1-6` — `H4` Zero-Claude Regex `\b` Word-Boundary Bypass Across All 3 Enforcement Sites** *(`qwen4-max` P1-7 + Council live repro)*
   - **Location:** `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:87,696-700`, `wc-spec/scripts/stage_meta_dec9_dryrun.py:53,132,152`, `wc-opti/scripts/stage_halo_dec13_dryrun.py:61,150`
   - **Defect & Live Repro:** `_CLAUDE_FORBIDDEN_RE = re.compile(r"(?i)\b(?:claude|anthropic)\b")` treats `_` and digits as word chars (`\w`), so underscore/digit-joined model IDs evade H4 completely. Live repro: `P441CascadeConfig(model_id="claude_3_5_sonnet").validate()` **passes**; `"anthropic_v1"`, `"claude3"`, `"myclaude"` also pass across all 3 files.
   - **Fix:** Normalize with `unicodedata.normalize("NFKC", ...)` and match case-insensitive substring `r"(?i)(?:claude|anthropic)"` (also after stripping non-alphanumerics) across all 3 files; add R5 controls for `"claude_3_5_sonnet"` and `"anthropic_v1"`.

7. **`P1-7` — Mandatory `inline_policies` Guard Bypassed by Empty Dict / `None`** *(`qwen4-max` P1-8 + Council live repro)*
   - **Location:** `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:702-708`
   - **Defect & Live Repro:** `has_inline = len(self.inline_policies) > 0` checks sequence length only. Live repro: `P441CascadeConfig(policy_ids=(), inline_policies=({},)).validate()` **passes** (as does `inline_policies=(None,)`), defeating `ERR_HALO_UNLINKED_POLICIES`. Also `has_policy_ids = any(...)` accepts mixed blank IDs like `("", "pol_1")`.
   - **Fix:** Validate that every item in `policy_ids` is a non-empty stripped `str` and every item in `inline_policies` is a non-empty `Mapping` with required schema keys; add R5 controls for `inline_policies=({},)` and `inline_policies=(None,)`.

8. **`P1-8` — Broken & Unwired Live Launch Commands in `HALO_ORTHTRIAD_LAUNCH_PLAN.md`** *(Council live cross-check vs executable targets)*
   - **Location:** `scratch/HALO_ORTHTRIAD_LAUNCH_PLAN.md:50-54,86-93` vs `wc-spec/experiments/meta_sam31_firewall_scale/firewall_bench.py:1116-1126`, `wc-spec/experiments/meta_sam31_firewall_scale/halo_ft_meta/*.yaml`, `expedition/tools/halo_client.py:926-939`, `wc-spec/experiments/round_05_stage4_cispo_bbp/modal_round5_h200.py:3434-3558`
   - **Defect & Empirical Verification:** All live launch commands in the PI approval card either fail argument parsing or invoke an unwired legacy runner:
     - **Run 1 (`L51`):** `firewall_bench.py --live --hard-cap-usd 28.00` — `--hard-cap-usd` does NOT exist in `firewall_bench.py:1121` (real flag is `--max-budget-usd 28.0`).
     - **Run 1 (`L52-54`):** `halo train --config halo_ft_meta/*.yaml` — `halo` binary is absent on local `$PATH` (requires container execution), and all 3 YAMLs reference `studies/meta_sam31_firewall_scale/halo_ft_meta/*.jsonl` whereas `wc-spec` contains `experiments/` and NO `studies/` directory (undocumented mount/remapping).
     - **Run 2 (`L87`):** `tools/halo_client.py probe-readonly` — `probe-readonly` is not a valid subcommand (`halo_client.py:939` defines **`probe`**).
     - **Run 2 (`L89-92`):** Instructs `"enable HALO_OPT_ORTHTRIAD_QSI=1 ... modal run .../modal_round5_h200.py"`, yet `modal_round5_h200.py` contains **zero** references to `HALO_OPT_ORTHTRIAD_QSI`, `OrthTriad`, `wc_opti`, `PacedWhiteCircleGate`, `DyadicTwoWayStoppingGate`, or White Circle `policy_ids` — running it executes the prior Round-05 CISPO+BBP Lean benchmark, NOT the audited `OrthTriad + P441 + P440` stack!
   - **Fix:** Correct every CLI flag/subcommand (`--max-budget-usd 28.0`, `halo_client.py probe`), fix/document `studies/` vs `experiments/` YAML paths & remote `halo` container execution, and wire/verify the actual Modal H200 runner executing `OrthTriadSafetyEngine` + `P441` + `P440` + `HaloClient` before authorizing live spend.

9. **`P1-9` — Stale & Contradictory Pre-P440 Counts and SHA-256 Digests in `HALO_ORTHTRIAD_LAUNCH_PLAN.md` §1** *(Consensus: `qwen4-max` P1-5 + `mistral-large-4-0` P2-1 + Council verification)*
   - **Location:** `scratch/HALO_ORTHTRIAD_LAUNCH_PLAN.md:16,17,19` vs `:115-117`, `wc-opti/experiments/dec05_orthtriad_qsi_runtime/SHA256SUMS`
   - **Defect:** Section 1 summary table still lists pre-P440 `wc-opti` counts (`8/8 suites + 16/16 R5`, `6/6 pytest`) and superseded SHAs (`a5c9e0ab...`, `a3518066...`), contradicting Section 5 (`9/9 suites + 25/25 R5`, `11/11 pytest`, `240fad6f...`, `45fc99bc...`) and disk receipts; line `16` also cites stale `--static-only` SHA `0ce86bf1...` (verified actual `--static-only` stdout SHA is `df95586c...`, `payload_sha256` is `177abb63...`).
   - **Fix:** Update Section 1 table to match current verified counts and SHA-256 receipts (after R2 remediation).

---

## 4. Non-Blocking Hardening & Doc Drift Findings (`P2 = 16`)

1. **`P2-1` (`verify_orthtriad_oracle_lock.py:5` — Consensus `qwen4-max` + `mistral-large-4-0`):** Docstring says `16 R5 negative controls` vs actual `17`.
2. **`P2-2` (`orthtriad_qsi_gate.py:26`, `verify_orthtriad_runtime.py:14` — `qwen4-max`):** Docstring cites `43.3% -> 2.0%` / `43% -> 2%` vs exact verified `11/600 = 1.83%` (bound `<= 2.5%`).
3. **`P2-3` (`oracle_lock_p435_p438.py:171` — Consensus `qwen4-max` + `mistral-large-4-0` + Council repro):** `_strict_parse_float` accepts `-0.0` (`strict_json_loads("-0.0")` yields `-0.0`, inconsistent with `require_finite_float`), and rejects benign `"0.00"`/`"0.0E0"`.
4. **`P2-4` (`orthtriad_qsi_gate.py:1244,1257-1260` — Council live repro):** `evaluate_sequential_episode` increments `early_stops_safe` whenever `stop_ck_idx is not None` even when stopping only at the final checkpoint (`stopped_early=False`, `stats_early_stops=1`, `full_evals=0`).
5. **`P2-5` (`orthtriad_qsi_gate.py:1100` — `qwen4-max` + Council):** `_pigeonhole_boot_bounds_q` floors `hi_idx` instead of ceiling (anti-conservative `boot_hi_q`/`ci_hi_q`; does not affect `stop_safe`); at default `n_boot=180` and `alpha_tail=1/320`, `lo_idx=0` (minimum of 180 draws).
6. **`P2-6` (`orthtriad_qsi_gate.py:632,651,658-666,1300-1305` — `qwen4-max` + Council repro):** `ExactTokenBucketLimiter` enforces sustained-average `<= 5 ev/s` (token bucket `capacity=rate=5` allows up to ~10 events across a 1.0s rolling window boundary, direct constructor allows `capacity<=50` instant burst), `rate_per_sec < 1` breaks `acquire(1)` (`ERR_HALO_EXCEEDS_CAPACITY`), and early-wakeup `_sleep_fn` is not re-checked in a loop.
7. **`P2-7` (`orthtriad_qsi_gate.py:1346,1389-1433` — Council live repro):** `PacedWhiteCircleGate.evaluate_rollout` mutates limiter & `stage3_api_dispatched` before raising `ERR_LIVE_NETWORK_DISABLED_IN_GATE` when `live_network=True`, omits validation on `d3_phasic_triggered` / `low_uncertainty_bps` / `high_uncertainty_bps`, and emits unreduced `effective_stretch_q` (`f"{total}/{api}"`).
8. **`P2-8` (`orthtriad_qsi_gate.py:711-712` — `qwen4-max`):** `promo_budget_usd` is validated `> 0` in `P441CascadeConfig` but never tracked or enforced against cumulative spend at runtime.
9. **`P2-9` (`orthtriad_qsi_gate.py:1531-1532,1551-1565` — `qwen4-max`):** `step_qsi_bus(..., enforce_quench=False)` zeroes `k_eff` (expanding regime) while `audit_summary()` still reports `contraction_certified: True` without recording unquenched/ablation steps.
10. **`P2-10` (`orthtriad_qsi_gate.py:597-615`, `oracle_lock_p435_p438.py:902-908` — `qwen4-max` + Council):** `ZoneAirlockGate.assert_zone_a_ingress` validates only a public self-consistent SHA-256 (forgeable without invoking `inspect_bytes`), and `AirlockClearedToken` accepts any 64-hex string without registry/MAC verification.
11. **`P2-11` (`orthtriad_qsi_gate.py:88-89,520-530` — `qwen4-max` + Council repro):** Hidden-Unicode scan omits `NFKC` normalization and invisible `Lo` Hangul fillers (`U+115F`, `U+1160`, `U+3164`, `U+FFA0`); `"benign\u3164ignore"` clears.
12. **`P2-12` (`orthtriad_qsi_gate.py:572-595`, `oracle_lock_p435_p438.py:202-225`, `stage_meta_dec9_dryrun.py:98-115,131,164-169`, `stage_halo_dec13_dryrun.py:81-115` — Consensus `qwen4-max` + `mistral-large-4-0` + Council):** Leaf-only `O_NOFOLLOW`/`lstat` without ancestor `O_DIRECTORY | O_NOFOLLOW` or `chabi/` dir perm checks; `stage_meta_dec9_dryrun.py:131` has TOCTOU `fpath.read_text()` after `O_NOFOLLOW` hash, hardcodes `orthtriad_airlock_wiring` strings without instantiating an engine, and checks `VerifyAxioms.lean` presence only (no digest); error paths (`:103`, `:86`) can echo raw host path in `{exc}`.
13. **`P2-13` (`oracle_lock_p435_p438.py:839-847,859-861` — `qwen4-max` + Council repro):** `compute_detreduce_qsafe` clamps `q_raw` to `-60` and `check_g5` skips the int64 overflow check when `q_safe < 0` (`compute_detreduce_qsafe(2^80, 2^80) == -60`, overflowing `2^62` undetected).
14. **`P2-14` (`oracle_lock_p435_p438.py:706-711,814-836` — `qwen4-max`):** `check_g4_spec_jail` does not reject path-traversal `rel_name` keys (`../`), and `check_g3` does not enforce that `VerifyAxioms.lean` imports every bundle module (actual artifact cleanly imports all 3).
15. **`P2-15` (`MultiChannelQSIContraction.lean:988-995` — `qwen4-max`):** `gershgorin_row_geom` carries a vestigial tautological hypothesis `(hD : D ≤ D)` / `have _ := hD` (unused by `qsiLinStep_geom_one`).
16. **`P2-16` (`verify_orthtriad_runtime.py:146-162`, `HALO_ORTHTRIAD_LAUNCH_PLAN.md:17` — `qwen4-max`):** Suite 3 claims `"16 permutations x 5 Split-K"` (implying 80 runs), whereas lines `154-157` run `16` iterations cycling `sk = (1,2,4,8,16)[perm_idx % 5]` (`16` runs, not `80`).

---

## 5. Recommended Pre-Spend R2 Remediation Order

1. **Runtime & Airlock Security (`wc-opti`):** Fix `P0-1` (offset-independent + `#XX`-decoded PDF screening + fail-closed compressed stream handling), `P1-1` (`hillSat` `2*K*x^2` parity + Lean witness alignment), `P1-2` (conservative exact-`Q` Student-$t^2$ quantile table + `n_k >= 4`), `P1-4` (fail-closed sibling Lean bundle check in `stage_halo_dec13_dryrun.py`), `P1-5` (lazy PEP 562 `wc_opti/__init__.py` passing pure `/usr/bin/python3 -I -B`), `P1-6` (substring/NFKC H4 zero-Claude guard), `P1-7` (non-empty validated `inline_policies` & `policy_ids`), plus quick `P2` cleanups (`P2-2,4,5,6,7,9,10,11,12,16`).
2. **Oracle-Lock & Meta Stager (`wc-spec`):** Fix `P1-3` (unanchored `axiom`/`opaque`/`partial` keyword check + `open ... in axiom` R5 control), `P1-6` (`stage_meta_dec9_dryrun.py` H4 regex), plus quick `P2` cleanups (`P2-1,3,12,13,14,15`), regenerate `STAGE1_VERDICT.json` & `SHA256SUMS`.
3. **Launch Contract & Live Wiring (`HALO_ORTHTRIAD_LAUNCH_PLAN.md` + Modal/Meta targets):** Fix `P1-8` (`--max-budget-usd 28.0`, `halo_client.py probe`, YAML `studies/` vs `experiments/` container invocation, and actual Modal H200 wiring of `OrthTriadSafetyEngine` + `P441` + `P440` + `HaloClient`) and `P1-9` (reconcile §1 counts/SHAs), then run blinded R2 re-audit before spending `$0.01`.
