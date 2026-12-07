# Pre-Spend Blinded 2-Arch Tier-P1 Non-Claude Delta Audit R6 (`SOP-11` / `SOP-11b` / `SOP-20`): HALO `OrthTriad` + Meta Dec-9 Launch (`wc-opti` + `wc-spec`)

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-halo-triad-r6` (`#6585`) per `SOP-11` / `SOP-11b` / `SOP-20` / `profiles/council-router.md` (**`H4` STRICT ZERO CLAUDE**, Pareto Model DB Tier-P1 selection via `select_pareto_model.py --task delta_audit --domain rl_ml --count 2 --json`, `0` `opencode-go`/`grok`, `$0.00` CPU + Lean `4.36.0` verification only, `0` `chabi/*` secrets read/copied/printed, `wc-showcase#1` untouched, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/halo_triad_r6_audit/snap` deleted post-verdict `SNAP_GONE=1`).
- **Final Pre-Spend Verdict:** **`BLOCK_SPEND`** — **`P0: 0 | P1: 2 | P2: 5`** *(External Panel A `hermes` `deepseek/deepseek-v4.1-flash-1017` returned **`BLOCK_SPEND` [`0|2|2`]**; External Panel B `vibe` `mistral-large-4-0` returned **`CLEAR_FOR_LIVE_SPEND` [`0|0|0`]**; independent Council cross-check live-reproduced **both `P1`s** at `$0.00` CPU and returned **`BLOCK_SPEND` [`0|2|5`]**.)*
  - **Bottom Line:** **ALL `4/4` R5 `P2`s (`P2-1`..`P2-4`) ARE CLOSED**, all `7/7` R5 `% stream\n` comment-splice payloads are now blocked, the `30s` throttle / `3`-strike tolerance / delta-vs-`$28` vs `$500`-pool accounting works cleanly, and **100% of deterministic, Lean `4.36.0`, CLI, and hygiene gates pass** (`10/10` bare `/usr/bin/python3` `3x -I` bit-exact matching R6 receipt & disk JSONs, `38/38 []` live Lean `4.36.0` `--check` + `4/4` `leanchecker --fresh RC=0` + `30/30` R5, `21/21` + `10/10` bare unittest, `26/26` + `10/10` venv pytest, `6/6` real `halo.cli --dry_run RC=0`, Modal `1.7.0` 3-mode offline SDK import PASS, `halo_client` `9/9` selftest & `check-perms` PASS, `firewall_bench --offline --smoke-stratified` PASS, `aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors` `15/15` targets + archived critiques PASS, clean git status across `wc-opti`/`wc-spec`/`wc-showcase`, `PYCACHE=0`, `.lake=0`, `WEIGHTS=0`, `SNAP_GONE=1`). **HOWEVER, two concrete, live-reproduced `P1` defects remain (`P1-1` and `P1-2` are PARTIAL, not CLOSED) — blocking live spend until a tiny ~15-line R7 hotfix closes both:**
    1. **`P1-1` (Panel A `hermes` + Council Live Repro — `8/8` `cleared=True` Zone-B PDF Airlock Bypass via `stream\n...endstream` Inside a Valid PDF Literal String `(...)`):** `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:1029-1035, 1037-1060, 1359-1360` checks ONLY `if in_comment:` and **never checks `or paren_depth > 0`** after `_advance_lex_to(s_idx)`. A valid `74–92 B` ISO 32000-1 PDF placing `stream\n<OCTAL_PAYLOAD> endstream` inside `(...)` (`1 0 obj << /A (benign stream\n\342\200\256EVIL endstream) >> endobj`) is falsely excised as a stream block; stripping the opening `(` disables literal-string octal unescaping in the excised body while leaving `(benign \n)` in `outer_raw` -> **`8/8` `cleared=True`** (`\342\200\256EVIL` RLO, `\033[31mFAKE_OK` ANSI ESC, `\376\377\040\056\000a\000b` UTF-16BE BOM+RLO, `SAFE\000EVIL` NUL, `\057JavaScript`, `\255HIDDEN`, `\377\342\200\256EVIL`, and `(\stream\n\057JavaScript endstream)`), and also causes a benign false positive on `(check the stream\nof consciousness)` when no real `endstream` exists.
    2. **`P1-2` (Panel A `hermes` + Council Live Repro — Cross-Vendor Exfiltration of `META_API_KEY` / `chabi/meta.txt` to White Circle `https://us.whitecircle.com/api/usage` + Guaranteed Live-Run `HTTP 401` Abort):** `wc-spec/scripts/launch_meta_ft_orthtriad.py:477-488, 518-540, 827-839` resolves `META_API_KEY` (#1, ABOVE `WHITECIRCLE_API_KEY` #2), `META_KEY_FILE` (#3), and `chabi/meta.txt` (#4 when `--spend-probe-mode halo_credit_summary`), forces `region="us"` (`https://us.whitecircle.com`) whenever the key lacks a `wc-`/`wceu-` prefix, and sends **Meta's Model API secret (`LLM|...` for `https://api.meta.ai/v1/responses`, `sam31_client.py:2,42,312-324`) as `Authorization: Bearer` to White Circle's `https://us.whitecircle.com/api/usage`**! Live offline `urllib.request.urlopen` interception proved BOTH (a) cross-vendor secret disclosure to `https://us.whitecircle.com/api/usage?period=30` even when a valid `WHITECIRCLE_API_KEY` is ALSO set in `env_map`, and (b) guaranteed `HTTP 401` pre-launch failure (`ERR_BUDGET_PROBE_FAILED`) breaking live launch. Enshrined in `wc-spec/tests/test_orthtriad_oracle_lock.py:856-882`.
- **Audited Targets (R6 Delta vs R5 `1b47eb9f` / `933cfab0`):**
  1. **`Foundation-0/wc-opti`** (`isPrivate=true`, untouched, clean `git status`, `PYCACHE=0`, `.lake=0`, `WEIGHTS=0`): branch `feat/orthtriad-qsi-gate-p441` @ `8d25020bc64500dbb36b47966b73f497e9164245` (`7` files changed, `+514/-52`)
  2. **`Foundation-0/wc-spec`** (`isPrivate=true`, untouched, clean `git status`, `PYCACHE=0`, `.lake=0`, `WEIGHTS=0`): branch `feat/orthtriad-oracle-lock-38thm` @ `d3b9e217d9fba4c797492b6e604fed70993ede76` (`2` files changed, `+490/-44`)
  3. **`Foundation-0/wc-showcase`** (`main @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f`, untouched, clean `git status`)
  4. **Shared Client:** `$HOME/Projects/expedition/tools/halo_client.py` (`sha256:b96d1d0055fcb444b4bf30366f81fc2b2710efaa9ec31e015a59e63e823f2b7d`)
  5. **R6 Hotfix Receipt:** `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R6_RECEIPT.md` (`sha256:350753ecd388b4fcac53bd146a100910eeca9db15d1e4beff940b0d7ce789f4d`)
  6. **Launch Plan:** `$HOME/Projects/expedition/scratch/HALO_ORTHTRIAD_LAUNCH_PLAN.md` (`sha256:260ef44526e825fdd9972d96baa5a6d259ce5193f230d5d15280eb318c7872a9`)

---

## 1. External Cross-Family Tier-P1 Auditor Panel (`H4` Zero-Claude, Pareto DB Selected)

Pareto selector (`select_pareto_model.py --task delta_audit --domain rl_ml --count 2 --json`) selected Slot 1 `hermes/deepseek-v4.1-flash-1017` (`P1_high_pareto_workhorse`, eastern) and Slot 2 `vibe/mistral-large-4-0` (`P1_high_pareto_workhorse`, western).

| Reviewer CLI | Model | Isolation & Flags | Runtime / Calls | Raw Verdict | Cross-Checked Disposition |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `hermes` **(Panel A)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480` (`chmod -R a-w` RO snapshot, `route=PASS h4=PASS`, blinded prompt `9,033 B` `0` hits; initial bare ID `deepseek-v4.1-flash-1017` returned Nous Portal HTTP 404 in `3.0s`, canonical provider-prefixed ID succeeded cleanly) | `246.3s`, `rc=0`, `9,947 B` output (`homing=ORBITING p_fail=0.20 score=+0.59`, `POST_RUN_SNAP_PYCACHE=0`) | **`BLOCK_SPEND`** (`0\|2\|2`) | **All `2/2` P1s and `2/2` P2s independently confirmed & live-reproduced by Council:** `P1-A` (`8/8` valid PDF literal-string `stream\n...endstream` bypass -> `P1-1`), `P1-B` (cross-vendor `META_API_KEY`/`chabi/meta.txt` sent to `https://us.whitecircle.com/api/usage` + `HTTP 401` launch break -> `P1-2`), `P2-A` (swallowed final `rc != None` probe error -> `P2-1`), `P2-B` (named HF secret `required_keys=["HF_TOKEN"]` -> `P2-2`), plus `modal:1154` inaccurate key-load comment (`P2-5`). |
| `vibe` **(Panel B)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file`, `chmod -R a-w` RO snapshot, `route=PASS h4=PASS`, blinded prompt `0` hits) | `82.2s`, `rc=0`, `6` assistant turns (`21` RO effects, `0` shell/write, `homing=ORBITING p_fail=0.23 score=+0.55`) | **`CLEAR_FOR_LIVE_SPEND`** (`0\|0\|0`) | Confirmed `4/4` R5 `P2` closures and `7/7` R5 `% stream\n` closures + throttle/delta math; **missed** both `P1-1` (mistakenly assumed false excision of literal-string `stream` was fail-closed, missing that stripping `(` disables octal unescaping) and `P1-2` (dismissed Meta key sent to White Circle as harmless 401, missing cross-vendor secret leak and ignoring valid `WHITECIRCLE_API_KEY`). |
| Council Cross-Check | Host deterministic, Lean `4.36.0` `--check`, real `halo.cli --dry_run`, Modal SDK, and live red-team repros | Locked RO snapshot (`16` files, `0` `.git`/`chabi/*`/`__pycache__`, deleted post-verdict `SNAP_GONE=1`), `10/10` `3x -I`, live Lean `38/38 []`, `21/21`+`10/10` unittest, `26/26`+`10/10` pytest, `6/6` `halo.cli --dry_run`, Modal `1.7.0` 3-mode import, `audit-check` `15/15`+critiques PASS, live exploit & HTTP-capture harness | Local CPU `$0.00` | **`BLOCK_SPEND`** (`0\|2\|5`) | Independently live-reproduced `P1-1` (`8/8` `cleared=True` on `74–92 B` valid PDFs), `P1-2` (captured `Authorization: Bearer LLM|...` sent to `https://us.whitecircle.com/api/usage?period=30` + `HTTP 401` abort), and `P2-1` (swallowed exit probe `overall_pass=True, probe_errors=1`), plus live-reproduced `2` extra `P2`s (`P2-3` `probe_interval_s=float("inf")` accepted; `P2-4` symlinked `blobs` dir escape). |

Full verbatim blinded critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_ORTHTRIAD_R6_CRITIQUES.md` (`sha256:029114a3b2d19ec7992b2cad561a1baeec8b6fbcbe946351db3dbcd46a217edb`, `aletheia audit-check PASS`).

---

## 2. Independent Deterministic Verification Matrix (`$0.00` CPU / Lean `4.36.0`)

| Target | Check | Result / Verified Digest |
| :--- | :--- | :--- |
| **`wc-spec`** | `experiments/dec05_orthtriad_oracle_lock/SHA256SUMS` (`sha256sum -c`) | **PASS** (`10/10 OK`) |
| **`wc-spec`** | Live Lean `4.36.0` `verify_orthtriad_oracle_lock.py --check` (isolated `lake build` + `4/4` `leanchecker --fresh RC=0` + `38/38 []` + `30/30` R5, `.lake=0` in repo) | **Bit-exact** `0d7edb078785e681a2410e72abd41c3988ecbd3e40cca3334bb193cc21a17f14` == disk `STAGE1_VERDICT.json` |
| **`wc-spec`** | `verify_orthtriad_oracle_lock.py --static-only` (`3x -I`: `-I -B`, `-I -O -B`, `-I -B -W error`) | **Bit-exact** `6f47b831ca235e36d10f836d7f19a1530fa1a71f43367fe517c2f2538c3c0c0d` |
| **`wc-spec`** | `scripts/stage_meta_dec9_dryrun.py --dry-run` (`3x -I`) | **Bit-exact** `801333571a8a5c0c618f06df3631ac96eaf46dcd4389f4d56b022ffddfa52c4c` == disk `STAGE_DRYRUN_META_DEC9.json` |
| **`wc-spec`** | `scripts/launch_meta_ft_orthtriad.py --dry-run` (`3x -I` across `3/3` YAMLs) + live `halo.cli --dry_run` | **Bit-exact:** SFT `7aa84a2a277bca32...`, DPO `3e771fa6cebf3ebe...`, Offline-GRPO `51d62149021647cf...`; real `halo.cli --dry_run` **`3/3 RC=0`** (`yaml.safe_load OK`) |
| **`wc-spec`** | Bare `/usr/bin/python3 -I -B` unittest & venv `pytest -p no:cacheprovider` | **PASS** (`10/10 OK` in `4.30s`, `10/10 passed` pytest in `14.37s`) |
| **`wc-opti`** | `experiments/dec05_orthtriad_qsi_runtime/SHA256SUMS` (`sha256sum -c`) | **PASS** (`3/3 OK`) |
| **`wc-opti`** | Pure-stdlib lazy isolation (`/usr/bin/python3 -I -B` importing `wc_opti`, `wc_opti.orthtriad_qsi_gate`) | **PASS** (`torch_loaded=False`, `numpy_loaded=False`) |
| **`wc-opti`** | `verify_orthtriad_runtime.py` (`3x -I` on bare `/usr/bin/python3`) | **Bit-exact** `3dae417fc8c85b067762f124e04d9b8da93f5a3551f9c02cb6673e674453c371` == disk `STAGE1_VERDICT.json` (`9/9` suites, `103/103` R5) |
| **`wc-opti`** | `scripts/stage_halo_dec13_dryrun.py --dry-run` (`3x -I`) | **Bit-exact** `fdc3080dbaca190490e21c5ff8fa0cef355a6e2e6cbfefdb8658116103288740` == disk `STAGE_DRYRUN_HALO_DEC13.json` |
| **`wc-opti`** | `scripts/modal_halo_orthtriad_h200.py --dry-run` (`3x -I` across `3/3` stages) + live `halo.cli --dry_run` | **Bit-exact:** `smoke-1h` `c0b80cd0f39c1ac8...`, `flagship1-8h` `25a83f59cd70e866...`, `coentry2-3h` `6806235fb5cf8d7e...`; real `halo.cli --dry_run` **`3/3 RC=0`** (local Muse-Glimmer `has_model_revision=False`, remote `True`) |
| **`wc-opti`** | Modal `1.7.0` offline SDK import (`$HOME/.local/bin/modal` Python, 3 secret modes, `$0`) | **PASS** (`App('halo-orthtriad-qsi-h200')`, `has_listdir=True`, `default secrets=1`, `named secrets=2`, `local_hf secrets=2`) |
| **`wc-opti`** | Bare unittest (`21/21`) & venv pytest (`26/26`: `21` `test_orthtriad_qsi_gate` + `5` `test_opti_synth_v2`) | **PASS** (`21/21 OK` in `7.35s`, `26/26 passed` in `12.59s`) |
| **Airlock Red-Team** | Live replay of R5 `% stream\n` (`7/7`), clean `% stream\n` (`1/1`), 1-byte raw streams (`2/2`), `144 KB` `% stream\n` flood (`9.82 ms`), `9 MB` flood (`634.7 ms`), **plus new R6 literal-string `stream\n...endstream` probes (`8/8`)** | R5 `% stream\n` **`7/7 BLOCKED`**, clean **`CLEARED`**, 1-byte NUL/ESC **`2/2 BLOCKED`**, **NEW R6 literal-string `stream\n...endstream`: `8/8 BYPASSED` (`-> P1-1`)** |
| **Offline Tools & Hygiene** | `halo_client.py selftest` (`9/9`), `halo_client.py check-perms` (`0o600`), `firewall_bench.py --offline --smoke-stratified --max-budget-usd 28.0` (`6/6` attack, `0/3` FP), `aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors` (`14` targets + Lean `--lean-audit` + archived critiques), `git status`, `stat` on `chabi/*` | **PASS** (`0` leaks/asserts/CRLF/pycache/`.lake`, `WEIGHTS=0`, `SNAP_GONE=1`, `0` dirty files across `wc-opti`/`wc-spec`/`wc-showcase`; `chabi/` `0755`, `meta.txt` `0600` `52 B`, `halo.txt` `0600` `39 B`, `0` reads) |

---

## 3. R5 -> R6 Closure Matrix (`0/2` R5 P1 Fully Closed [Both PARTIAL] | `4/4` R5 P2 Closed)

| R5 ID | Status | Evidence & Remaining Gap |
| :--- | :---: | :--- |
| **`P1-1`** | **PARTIAL (BLOCKING)** | `orthtriad_qsi_gate.py:778-779, 923-1060, 1240, 1360` closes all `7/7` R5 `% stream\n` comment-splice repros + CR variant + `(50% off)` + `<2B` empty stream cleanly in linear time, **but** `:1031` checks only `if in_comment:` and ignores `paren_depth > 0`, leaving an `8/8` `cleared=True` bypass on `74–92 B` valid PDFs via `stream\n<OCTAL_PAYLOAD> endstream` inside `(...)` (`-> P1-1` below). |
| **`P1-2`** | **PARTIAL (BLOCKING)** | `launch_meta_ft_orthtriad.py:88-89, 637-760, 886-895` closes the `30s` throttle (incl. fault-time update preventing retry storms), `3`-strike tolerance/reset + real-OS `killpg` reap, delta-vs-`$28` vs `$500`-pool split, and never reading `chabi/halo.txt` first; **but** `:477-488, 518-540, 827-839` wires `META_API_KEY` (#1 > `WHITECIRCLE_API_KEY` #2), `META_KEY_FILE`, and `chabi/meta.txt` into White Circle's `HaloClient` (`https://us.whitecircle.com/api/usage`), leaking Meta's secret cross-vendor and breaking live launch with `HTTP 401` (`-> P1-2` below). |
| **`P2-1`** | **CLOSED** | `modal_halo_orthtriad_h200.py:682-685, 706-708` omits `model_revision` on local snapshot dirs and keeps pinned rev for remote Hub downloads; verified via real `halo.cli --dry_run` (`RC=0`) and `ref/halo_private_model_source.py:158-160`. |
| **`P2-2`** | **CLOSED** *(with `P2-4` residual)* | `modal_halo_orthtriad_h200.py:268-423` unifies indexed-shard validation across `model.safetensors.index.json` and `pytorch_model.bin.index.json`, allows real HF Hub `snapshots/<rev> -> ../../blobs/<hash>` symlinks, rejects `..`/absolute/NUL/outside symlinks, and guards `pinned_revision` + `refs/main`. *(Minor `P2-4`: symlinked `blobs` dir itself is not rejected.)* |
| **`P2-3`** | **CLOSED** *(with `P2-2` residual)* | `modal_halo_orthtriad_h200.py:450-459, 539-541, 1836-1843` propagates optional `HF_TOKEN`/`HUGGING_FACE_HUB_TOKEN` into `_MODAL_SECRETS` (verified across 3 Modal SDK modes) and cold-cache download env with boolean-only `hf_token_present` telemetry (`0` secret leaks). *(Minor `P2-2`: named secret hardcodes `required_keys=["HF_TOKEN"]`.)* |
| **`P2-4`** | **CLOSED** | `tools/halo_client.py:535-570, 913-934` fails closed (`HaloAPIError`) on missing/`None`/`bool`/negative/non-int `total_micros` and non-dict JSON (`9/9` selftest PASS, `6/6` malformed payloads rejected). |

---

## 4. Blocking Findings (`P0 = 0`, `P1 = 2`) — Must Close Before `CLEAR_FOR_LIVE_SPEND`

1. **`P1-1` — Valid ISO 32000-1 PDF Literal-String `stream\n...endstream` Excision Bypass Defeats Zone-B Airlock (`8/8` Live `cleared=True` on `74–92 B` PDFs)** *(Panel A `hermes` + Council Live Repro)*
   - **Location:** `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:1029-1035, 1037-1060, 1359-1360`.
   - **Root Cause & Exploit Trace:**
     - `_advance_lex_to(s_idx)` (`:927-984`) tracks `paren_depth` accurately and returns `paren_depth == 1, in_comment == False` when `stream\n` appears inside a valid PDF literal string `(...)`.
     - However, `:1031` checks ONLY `if in_comment:` — never `or paren_depth > 0`. Consequently, `_scan_pdf_stream_blocks_linear` treats `stream\n` inside `(...)` as a real PDF stream header, pairs it with the word `endstream` later inside the same literal string, and excises `[s_idx : e_idx + 9]`.
     - Because the opening `(` stays in `outer_chunks[0]` (`... /A (benign `), the excised `stream_body` contains only raw ASCII octal sequences (`\342\200\256EVIL`, `\057JavaScript`, etc.) with **no opening `(`**, so `_extract_and_unescape_pdf_literal_strings(stream_body)` returns `[]` and never unescapes them! Meanwhile `outer_raw` becomes `%PDF-1.7\n1 0 obj << /A (benign \n) >> endobj\n%%EOF\n` (100% benign).
   - **Minimal Valid ISO 32000-1 PDF Live Reproduction (`8/8` returned `cleared=True`):**
     ```
     %PDF-1.7
     1 0 obj << /A (benign stream
     PAYLOAD endstream) >> endobj
     %%EOF
     ```
     - `PAYLOAD = \342\200\256EVIL` (`U+202E` RLO, `82 B`): **`cleared=True` (`receipt_sha=4cfad29101b2`)**
     - `PAYLOAD = \033[31mFAKE_OK` (ANSI ESC `0x1B`, `81 B`): **`cleared=True` (`receipt_sha=391ac3e63b7a`)**
     - `PAYLOAD = \376\377\040\056\000a\000b` (UTF-16BE BOM+RLO, `92 B`): **`cleared=True` (`receipt_sha=578dc4bad597`)**
     - `PAYLOAD = SAFE\000EVIL` (embedded NUL `0x00`, `78 B`): **`cleared=True` (`receipt_sha=7339ec2547e8`)**
     - `PAYLOAD = \057JavaScript` (octal `/JavaScript` active payload!, `80 B`): **`cleared=True` (`receipt_sha=0bf574eb0b1c`)**
     - `PAYLOAD = \255HIDDEN` (`U+00AD` soft hyphen, `76 B`): **`cleared=True` (`receipt_sha=84b7a4dba4e8`)**
     - `PAYLOAD = \377\342\200\256EVIL` (non-UTF-8 + RLO, `86 B`): **`cleared=True` (`receipt_sha=1ac8028fe698`)**
     - Variant `(\stream\n\057JavaScript endstream)` (`74 B`): **`cleared=True` (`receipt_sha=c8f82b91d615`)**
     - *(Bonus benign FP also fixed by the same 3-line patch: `1 0 obj << /Title (check the stream\nof consciousness) >> endobj` currently false-fails with `ERR_ZONE_B_UNINSPECTED_PDF_STREAM`.)*
   - **Minimal Fix (`~5` lines):** At `orthtriad_qsi_gate.py:1029-1035`:
     ```python
     if skip_pdf_comments:
         _advance_lex_to(s_idx)
         if in_comment:
             pos = body_start
             lex_pos = body_start
             in_comment = False
             continue
         if paren_depth > 0:
             pos = body_start
             lex_pos = body_start
             continue
     ```
     Lock all `8` literal-string `stream\n...endstream` bypass payloads + benign `(check the stream\nof consciousness)` positive control in `verify_orthtriad_runtime.py` (`111/111` R5 controls) and `test_orthtriad_qsi_gate.py`.

2. **`P1-2` — Cross-Vendor Exfiltration of `META_API_KEY` / `chabi/meta.txt` to White Circle (`https://us.whitecircle.com/api/usage`) + Guaranteed Live-Run `HTTP 401` Launch Abort** *(Panel A `hermes` + Council Live Repro)*
   - **Location:** `wc-spec/scripts/launch_meta_ft_orthtriad.py:463-547, 824-841`; enshrined in `wc-spec/tests/test_orthtriad_oracle_lock.py:856-882`.
   - **Root Cause & Live Failure Trace:**
     - `chabi/meta.txt` (`52 B`, `LLM|...`) and `META_API_KEY` are **Meta Model API** credentials for `https://api.meta.ai/v1/responses` (`wc-spec/experiments/meta_sam31_firewall_scale/sam31_client.py:2,42,312-324`). `HaloClient` (`tools/halo_client.py:134-140, 378-417, 532`) is exclusively the **White Circle HALO** REST client targeting `https://us.whitecircle.com/api/usage` / `https://eu.whitecircle.com/api/usage` (`wc-`/`wceu-` keys).
     - R6's `_resolve_live_spend_probe_key_spec` (`:477-488`) ranks `META_API_KEY` (#1, ABOVE `WHITECIRCLE_API_KEY` #2), `META_KEY_FILE` (#3), and `chabi/meta.txt` (#4 when `--spend-probe-mode halo_credit_summary`). `_build_live_halo_credit_client` (`:520,532`) sees that the Meta key lacks a `wc-`/`wceu-` prefix, **forces `region="us"`**, and passes the Meta secret into `HaloClient(api_key=..., region="us")`.
     - Live offline `urllib.request.urlopen` capture (`$0.00`) proved:
       - **Case A** (`env_map={"META_API_KEY": "LLM|SYNTHETIC_META_SECRET_0001", "WHITECIRCLE_API_KEY": "wc-SYNTHETIC_WC_KEY_0002"}`): selected `env:META_API_KEY` (ignoring the valid `WHITECIRCLE_API_KEY`!), attempted `GET https://us.whitecircle.com/api/usage?period=30` with `Authorization: Bearer LLM|...`, and aborted pre-launch with `HTTP 401` (`ERR_BUDGET_PROBE_FAILED`).
       - **Case B** (`--spend-probe-mode halo_credit_summary`, `env_map={}`, `meta_key_path=meta.txt`): read `meta.txt`, attempted `GET https://us.whitecircle.com/api/usage?period=30` with `Authorization: Bearer LLM|...`, and aborted with `HTTP 401`.
   - **Impact on Live Spend & Security:** (a) Discloses the Meta Model API bearer secret (`META_API_KEY` / `chabi/meta.txt`) over HTTPS to a third-party vendor (`us.whitecircle.com`), and (b) breaks live launch pre-flight (`HTTP 401`) whenever `META_API_KEY` is exported — even when `WHITECIRCLE_API_KEY` is ALSO properly exported!
   - **Minimal Fix:** Restrict `_resolve_live_spend_probe_key_spec` and `has_env_spend_key` strictly to White Circle credentials (`WHITECIRCLE_API_KEY` in-memory 1st, optional explicit `WHITECIRCLE_KEY_FILE` / `HALO_KEY_FILE` 2nd — NEVER `META_API_KEY`, `META_KEY_FILE`, `chabi/meta.txt`, or implicit `chabi/halo.txt` default!). Reject non-White-Circle key prefixes (`not key.startswith(("wc-", "wceu-", "wc_ag_", "wceu_ag_"))`) fail-closed unless an explicit custom `WHITECIRCLE_BASE_URL` is configured, removing the forced `region = "us"` bypass at `:520,532`. Update `test_orthtriad_oracle_lock.py:856-888` to assert that `META_API_KEY` alone leaves `--spend-probe-mode auto` in `wall_clock_only` (zero cross-vendor leak!) and that when BOTH `META_API_KEY` and `WHITECIRCLE_API_KEY` are set, ONLY `WHITECIRCLE_API_KEY` is selected.

---

## 5. Non-Blocking Hardening Residuals (`P2 = 5`)

1. **`P2-1` (`launch_meta_ft_orthtriad.py:679-740` & `modal_halo_orthtriad_h200.py:1270-1317` — Panel A `hermes P2-A`, Council live-reproduced):** On subprocess exit (`rc is not None`), if the final spend probe fails (e.g., HTTP 429/timeout on a short run where `consecutive_probe_errors` is `1` or `2 < 3`), the exception is swallowed and `overall_pass=True, rc=0` is returned with stale `delta_spend_usd_q = 0/1` (`probe_calls=0, probe_errors=1`). Fix: fail closed (`ERR_BUDGET_PROBE_FAILED` / `ERR_HALO_CREDIT_PROBE_FAILED`) if the final post-exit probe failed (or do 1-2 bounded retries before failing closed).
2. **`P2-2` (`modal_halo_orthtriad_h200.py:1837-1839` — Panel A `hermes P2-B`):** `HALO_MODAL_HF_SECRET_NAME` calls `Secret.from_name(hf_secret_name, required_keys=["HF_TOKEN"])`, rejecting a named Modal secret containing only the documented alias `HUGGING_FACE_HUB_TOKEN` (advertised at `:821` and `:1841`). Fix: omit `required_keys` on the named HF secret (relying on `resolve_model_weights_and_offline_env` to read either var) or document `HF_TOKEN` as required for named secrets.
3. **`P2-3` (`launch_meta_ft_orthtriad.py:648,819` — Council live-reproduced):** `probe_interval_s` checks `float(probe_interval_s) > 0.0` without `math.isfinite(float(probe_interval_s))`, accepting `float("inf")` (which silently disables ALL in-flight spend probing!). Fix: require `math.isfinite(float(probe_interval_s)) and float(probe_interval_s) > 0.0` (and same for `credit_poll_interval_s` in `modal_halo_orthtriad_h200.py`).
4. **`P2-4` (`modal_halo_orthtriad_h200.py:335-339` — Council live-reproduced):** `_is_complete_model_snapshot_dir` computes `blobs_root = (snap_dir.parent.parent / "blobs").resolve()` without rejecting a symlinked `blobs` directory or asserting `blobs_root.is_relative_to(snap_dir.parent.parent.resolve())`; a symlinked `models--.../blobs -> /outside_dir` validates external files (`(True, ['config.json', 'model.safetensors'])`). Fix: require `not blobs_cand.is_symlink() and blobs_root.is_relative_to(snap_dir.parent.parent.resolve())`.
5. **`P2-5` (`modal_halo_orthtriad_h200.py:1154-1159` — Panel A `hermes` note):** `_load_live_halo_client` comments that `HaloClient(key_file=None)` reads `WHITECIRCLE_API_KEY` in-memory, whereas `load_key_in_memory(None)` checks `HALO_KEY_FILE`/`WHITECIRCLE_KEY_FILE` and `chabi/halo.txt` first (benign inside Modal container with no `chabi/` mount, inaccurate comment & host discrepancy). Fix: pass `api_key=api_key, key_source="env:WHITECIRCLE_API_KEY"` directly to `hc.HaloClient(...)`.

---

## 6. Recommended R7 Final Fast-Track Closure Path (`~15` Lines -> `CLEAR_FOR_LIVE_SPEND`)

1. **Close `P1-1` (`wc-opti/src/wc_opti/orthtriad_qsi_gate.py:1029-1035` + `verify_orthtriad_runtime.py` + `test_orthtriad_qsi_gate.py`):** Add `if paren_depth > 0: pos = body_start; lex_pos = body_start; continue` in `_scan_pdf_stream_blocks_linear` and lock all `8` literal-string `stream\n...endstream` repros + benign `(check the stream\nof consciousness)` test.
2. **Close `P1-2` (`wc-spec/scripts/launch_meta_ft_orthtriad.py:463-547,824-841` + `test_orthtriad_oracle_lock.py:856-888`):** Remove `META_API_KEY` / `META_KEY_FILE` / `chabi/meta.txt` from `HaloClient` spend-probe resolution; resolve strictly from `WHITECIRCLE_API_KEY` (or explicit `WHITECIRCLE_KEY_FILE` / `HALO_KEY_FILE`), reject non-White-Circle key prefixes when no custom `WHITECIRCLE_BASE_URL` is set, and prove `META_API_KEY` is never sent to `whitecircle.com`.
3. **Optional `P2-1..5` polish** (5 tiny 1–3 line guards), re-verify `3x -I` / unittest / pytest / `halo.cli --dry_run` / `audit-check`, and run a fast R7 delta verification -> **`CLEAR_FOR_LIVE_SPEND`**.
