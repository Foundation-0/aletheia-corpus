# HALO `OrthTriad` Hotfix R3 Receipt (`CLEAR_FOR_LIVE_SPEND` Candidate)

- **Date (UTC):** `2026-12-05`
- **Worker:** `halo-triad-hotfix-r3` (`#6514`)
- **Input Audit:** `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_ORTHTRIAD_R2_DEC05.md` (`P0: 0 | P1: 2 | P2: 7`)
- **Hygiene & Scope (`Law 4`, `H4`, `SOP-11b`, `SOP-20`):** `$0.00` live spend (`0` paid API calls, `0` Modal containers launched, CPU + Lean `4.36.0` only), **`H4` STRICT ZERO CLAUDE**, `0` `chabi/*` reads/opens/prints, `wc-showcase#1` untouched (`git status` clean), `WEIGHTS=0`, `PYCACHE=0`, `.lake=0`, `0` bare asserts, `0` host-path leaks.

## 1. Pushed Commits (Private Team Repos)

| Repo (`isPrivate=true`) | Branch | Previous R2 SHA | New R3 Commit SHA |
| :--- | :--- | :--- | :--- |
| **`Foundation-0/wc-opti`** | `feat/orthtriad-qsi-gate-p441` | `ea47ba15439fcd0bccf029617ef66e4ce532055d` | **`d18c3e7193ff130e21d2d0cc279f700c7f75b543`** |
| **`Foundation-0/wc-spec`** | `feat/orthtriad-oracle-lock-38thm` | `0b9d790f97299eee3c55d80b008c1c51f23ff5eb` | **`1cc83218478bf1d1881efdcb612b6b1977aeefa0`** |

## 2. R2 -> R3 Closure Matrix (`2/2` P1 CLOSED | `7/7` P2 CLOSED)

| R2 ID | Status | Target Files | Verification & Closure Summary |
| :--- | :---: | :--- | :--- |
| **`P1-1`** | **CLOSED** | `wc-opti/scripts/modal_halo_orthtriad_h200.py`, `wc-opti/src/wc_opti/orthtriad_qsi_gate.py`, `wc-spec/scripts/launch_meta_ft_orthtriad.py` | Replaced no-op Modal stub with real Modal `Image` (`public.ecr.aws/whitecircle/halo:hopper-1.3.0`) + mounts (`wc_opti`, `stage_halo_dec13_dryrun.py`, `halo_client.py`, `oracle_lock` 7-file Lean bundle) + `wc-spec-scale-cache` RO / `wc-opti-cache` RW volumes + `whitecircle-halo-api` Modal `Secret` (`required_keys=["WHITECIRCLE_API_KEY"]`) + stage-matched `@app.function` timeouts (`3600s` / `10800s` / `28800s`) + live `HaloClient.probe_readonly` & `check_event` adapter (`live_network=True`, `<=5 ev/s`, spend cap) + real `halo launch grpo/offline` RLVR execution; wired `launch_meta_ft_orthtriad.py --live --confirm-live-spend` to invoke verified HALO v1.3.0 `halo launch <method> <config>` (`sft` / `preference/dpo` / `grpo/offline`, exact `--max-budget-usd 28.00` cap); verified via mocked `HaloClient` + mocked `subprocess.run` pytest & Modal 1.7.0 offline SDK import (`$0.00`). |
| **`P1-2`** | **CLOSED** | `wc-opti/src/wc_opti/orthtriad_qsi_gate.py`, `wc-opti/experiments/dec05_orthtriad_qsi_runtime/verify_orthtriad_runtime.py` | Extended `_PDF_ACTIVE_TOKEN_RE` with `/EmbeddedFiles`, `/EmbeddedFile`, `/EF`, `/Filespec`, `/RichMedia`, `/XFA`, `/AcroForm`, `/ObjStm`; scanned `%PDF-` polyglots and `_PDF_COMPRESSED_STREAM_RE` (`/F`, `/Fl`, `/FlateDecode`, `/AHx`, `/A85`, `/LZW`, `/RL`, `/DCT`, `/JPXDecode`, `/CCITTFaxDecode`, `/Crypt`, `/ObjStm`, `/XRef`) across all 4 raw/hex/NUL-stripped views; rejected `\x00` and PDF `#00` before & after `#XX` hex decode (`ERR_ZONE_B_NUL_BYTE`); bounded-inflated every `stream...endstream` with `1 MiB` zlib `max_length` zip-bomb cap (`ERR_ZONE_B_PDF_STREAM_BOMB`) + recursive full-airlock re-scan (failing closed on decode error). All R2 bypass payloads + zip-bomb hard-blocked in R5 & pytest. |
| **`P2-1`** | **CLOSED** | `wc-opti/src/wc_opti/orthtriad_qsi_gate.py` | Added UTF-16BE/LE BOM detection & decoding in PDF literal and `<FEFF...>` hex strings + strict UTF-8 decoding (0 `errors="replace"`) on non-stream PDF bytes (`\xfe\xff\x20\x2e\x00a\x00b` -> `ERR_ZONE_B_HIDDEN_UNICODE`). |
| **`P2-2`** | **CLOSED** | `wc-opti/src/wc_opti/orthtriad_qsi_gate.py` | Blocked all Unicode `Cc` control characters except `\t`, `\n`, `\r` (`safe\x1b[31mFAKE_OK\x1b[0m` -> `ERR_ZONE_B_HIDDEN_UNICODE`). |
| **`P2-3`** | **CLOSED** | `wc-opti/src/wc_opti/orthtriad_qsi_gate.py`, `wc-opti/scripts/stage_halo_dec13_dryrun.py`, `wc-spec/scripts/stage_meta_dec9_dryrun.py` | Added NFKD diacritic strip + Cyrillic/Greek/Latin-extended confusable skeleton fold to `_contains_forbidden_claude()` + printable ASCII `model_id` guard (`"cl\u0430ude"` -> `ERR_H4_CLAUDE_FORBIDDEN`). |
| **`P2-4`** | **CLOSED** | `wc-spec/scripts/stage_meta_dec9_dryrun.py`, `wc-spec/scripts/launch_meta_ft_orthtriad.py` | Added `resolve_repo_experiment_dataset()` enforcing relative `experiments/...` containment + `resolve().is_relative_to(REPO_ROOT / "experiments")` (`/etc/hosts` -> `ERR_YAML_DATASET_PATH_ESCAPE`). |
| **`P2-5`** | **CLOSED** | `wc-spec/src/wc_spec/eval/oracle_lock_p435_p438.py` | Keyed `trusted_receipts` by `(source_id, receipt_sha256)` pairs (or `Mapping[source_id, receipt_sha256]`) with `hmac.compare_digest`, rejecting unbound string sets (`ERR_P435_G6_UNBOUND_REGISTRY`) and `doc_EVIL` replay (`ERR_P435_G6_FORGED_AIRLOCK_TOKEN`). |
| **`P2-6`** | **CLOSED** | `wc-spec/src/wc_spec/eval/oracle_lock_p435_p438.py` | Added `example|axiom|opaque|instance` (and `unsafe|partial` modifiers) to `_DECL_START_RE` (`VerifyAxioms.lean` zero-local-decl & mid-file import enforcement). |
| **`P2-7`** | **CLOSED** | `wc-opti/src/wc_opti/orthtriad_qsi_gate.py` | Added recursive `_is_substantive_policy_value()` rejecting whitespace-only strings (`"   "`) and whitespace-only containers in `P441CascadeConfig.inline_policies` (`ERR_HALO_INVALID_INLINE_POLICY`). |

## 3. Re-Verification Matrix (`$0.00` CPU / Lean `4.36.0`)

- **`wc-opti` Bare `/usr/bin/python3` `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `verify_orthtriad_runtime.py`: bit-exact `82a2a14b1d8abb673144631fdcfa2d9d9f7d1f938ba9fba8b9622f63159aeff3` == disk `STAGE1_VERDICT.json` (`payload_sha256: e5f58a78cae2279b122a3a4054506dca97b300a24d199a7a36406a4bc10c4379`, **`9/9` suites**, **`57/57` R5 controls `>= 50`**, `0` floats/`ast.Div` across `13` exact-`Q` symbols, `SHA256SUMS` `3/3 OK`).
  - `stage_halo_dec13_dryrun.py --dry-run`: bit-exact `261896bb06c0542f0ee495fd7b4769a9cd2046483937c916c032d0266e704408` == disk `STAGE_DRYRUN_HALO_DEC13.json` (`payload_sha256: 39cd0f04108548a72e2c0572e57ead396d2717ae816d02fa8b02e7f0c403a156`).
  - `modal_halo_orthtriad_h200.py --dry-run` (`3/3` stages bit-exact): `smoke-1h` `a310cc60c9757eff2be8ff92a42314ad2e8631f4eee54a59102ca68ef4d77023`, `flagship1-8h` `a28bc6cd1564bb3cdd5f6566a844d4b8201be3d02b4e7942bd357d3c72e1f1d6`, `coentry2-3h` `21031429504b81ba47ffc1f4ad00d22f1a962d013d49c93a7ff82674bc0e2279`.
  - Pure-stdlib isolation (`torch_loaded=False`), Modal `1.7.0` offline SDK import `PASS` (`3/3` remote fns registered), bare unittest `15/15 OK`, venv pytest `20/20 passed` (`15/15` `test_orthtriad_qsi_gate.py` + `5/5` `test_opti_synth_v2.py`).
- **`wc-spec` Bare `/usr/bin/python3` & Live Lean `4.36.0`:**
  - `verify_orthtriad_oracle_lock.py --check` (isolated Lean `4.36.0` `lake build` + `4/4` `leanchecker --fresh RC=0` + `38/38 []` + **`30/30` R5**): disk `STAGE1_VERDICT.json` `0d7edb078785e681a2410e72abd41c3988ecbd3e40cca3334bb193cc21a17f14` (`payload_sha256: 8ac3ce4f51d680530f8295a553ed0cf865821cdacdb7b63d24849fedf33d4d96`, `SHA256SUMS` `10/10 OK`).
  - `verify_orthtriad_oracle_lock.py --static-only` `3x -I`: bit-exact `6f47b831ca235e36d10f836d7f19a1530fa1a71f43367fe517c2f2538c3c0c0d` (`payload_sha256: 0c8ca8f26f2a32a6a7abe70cbb2af8ff13ecfa1a982eefa894b8e8c1738a35ac`).
  - `stage_meta_dec9_dryrun.py --dry-run` `3x -I`: bit-exact `801333571a8a5c0c618f06df3631ac96eaf46dcd4389f4d56b022ffddfa52c4c` == disk `STAGE_DRYRUN_META_DEC9.json` (`payload_sha256: 516b216e9c21fdaa2a761ac28837255e558f0be0ee7a350a27f16d7a351cb0bc`).
  - `launch_meta_ft_orthtriad.py --dry-run` (`3/3` YAMLs `3x -I` bit-exact): SFT `c81161ff93daf129...`, DPO `fb9595e4cd2487ce...`, Offline-GRPO `ae23c05a4c8f2094...`; bare unittest `7/7 OK`, venv pytest `7/7 passed`.
- **Dry-Run Launchers & Hygiene:** `firewall_bench.py --offline --smoke-stratified --max-budget-usd 28.0 RC=0`, `halo_client.py selftest RC=0`, `halo_client.py check-perms RC=0`, `aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors` **`PASS`** across all `wc-opti` (`6/6`), `wc-spec` (`6/6` incl. `--lean-audit`), launch plan, receipt, and `AUDIT_LOG.md`.
