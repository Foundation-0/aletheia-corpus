# Blinded Adversarial Audit Report — `Moissanite-Labs/siliquant#173` (`VIBE-E19`)

- **Target PR:** [`Moissanite-Labs/siliquant#173`](https://github.com/Moissanite-Labs/siliquant/pull/173) (`feat/siliqwen4-v3-online-fwht-publish`, `studies/siliqwen4-v3-online-fwht-publish/`)
- **Audited Commit:** `454e3ab64b1723873d1b80fd84075d83eafdd863` (`state=OPEN`, `11` added files, `0` deletions)
- **Companion HF Release:** [`ahrazzle/SiliQwen-4-35B-A3B-v3-OnlineFWHT-4bit`](https://huggingface.co/ahrazzle/SiliQwen-4-35B-A3B-v3-OnlineFWHT-4bit) (`6b07447a844f7125a6f3acfce74d6caea8e29dcb`, `apache-2.0`, base `Qwen/Qwen4-35B-A3B@c93e56b88723044caa5fb44d752795e41f7a0cc8`)
- **Audit Date (UTC):** `2026-12-13`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --max-turns 35 --time-limit 360 --output text`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, 0 bash, 100% blinded prompt with 0 model/vendor/tier/CLI/internal-ID hints; `rc=0`, `51s`, `11/11` files read)
- **Snapshot Lifecycle:** Extracted exact `454e3ab64b1723873d1b80fd84075d83eafdd863` tree + `PR_173.diff` into `$HOME/.cache/aletheia-snaps/sq173_audit/` (`chmod -R a-w`); deleted (`chmod -R u+w`, `rm -rf`, `rmdir`) post-verdict.
- **Live GitHub CI (`gh pr checks 173 --repo Moissanite-Labs/siliquant`):** **12/12 PASS** (`0` failing, `0` pending, `0` cancelled, `0` skipped) — including `Verify SiliQwen-4 v3 Onl...` (`7s`), `CodeQL/Analyze (actions, c-cpp, python)` + `CodeQL`, `CI/cpu-parity-and-hygiene` (`3` jobs), `site hub check/hub-check` (`12s`), and sibling study verifiers.

---

## 1. Verdict & Blockers

- **VERDICT:** **`PASS_WITH_NITS`** (`0` blockers; all headline v3 quantitative claims in `STUDY.md`, `14/14` overlapping sections between `cold_verify_result.json` and `evaluation_receipt.json`, `30/30` live Hub `SHA256SUMS` + `8/8` study `SHA256SUMS`, `10/10` fail-closed mutant kills across 3 isolated Python modes, `0` bare `assert`s, `WEIGHTS=0`, and leak hygiene verified; `2` minor prose/lineage arithmetic nits + `3` informational verifier-coverage observations).
- **BLOCKERS:** `None`

---

## 2. Independent Mechanical Reproduction (Offline CPU + Live Manifest Check)

Executed on a clean writable copy with `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1` (`local RAM <200 MiB`):
- **Study `SHA256SUMS` (`check.sh` `[1/4]`):** `8/8` files `OK` (`STUDY.md`, `check.sh`, `python/test_mutants.py`, `python/verify_siliqwen4_v3_receipts.py`, and `4` receipt JSONs; `.gitignore` and `SHA256SUMS` excluded).
- **Live Hub `30/30` `SHA256SUMS`:** Fetched `SHA256SUMS` from commit `6b07447a844f7125a6f3acfce74d6caea8e29dcb` (`sha256=6132e666a429b52a6ebb11c0d0cec00312a26edac98fc45dd7be2f05c56f5a7e`, matching `hub_publish_receipt.json:11`): `30/30` entries (`29` files in `export_manifest.json` + `README.md` `961298f7...`) match bit-for-bit, including all `11/11` `.safetensors` shards.
- **3-Mode Isolated Verifier & Mutant Parity (`[2/4]`–`[4/4]`):** `verify_siliqwen4_v3_receipts.py` (`status=PASS`) and `test_mutants.py` (`10/10` mutants caught, `100%`) produced byte-identical outputs across `-I -B`, `-I -O -B`, and `-I -B -W error`.
- **AST & Hygiene Scan (`11/11` PR files):** `0` bare `assert` statements in `verify_siliqwen4_v3_receipts.py` and `test_mutants.py`; `WEIGHTS=0` (`.gitignore` excludes `*.safetensors`, `*.bin`, `*.pt`); `0` internal IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`, `#45xx`), `0` AI/vendor/model/CLI names, `0` `WC_PRIV` or credential leaks; `0` `/home/` or `/Users/` leaks outside the two exempted Python files (`verify_siliqwen4_v3_receipts.py:36` regex pattern and `test_mutants.py:100` mutant test literal).
- **Cross-Receipt Parity (`cold_verify_result.json` vs `evaluation_receipt.json`):** `14/14` overlapping blocks (`cold_load_secs`, `resident_vram_gib`, `peak_vram_torch_gib`, `structure`, `wt2_disjoint_test`, `throughput_triton_w4a16`, `throughput_pytorch_fallback`, `triton_vs_pytorch_parity`, `nvml_decode_window`, `nvml_cold_verify_full`, `vision_guard_verify`, `exact_prompts_12.correct`, `highres_ocr_12.correct`, `load_and_infer_smoke.returncode`) are identical.

---

## 3. Findings & Nits (Blinded Reviewer + Independent Cross-Check)

| Severity | Source | Location | Finding & Exact Evidence |
| :---: | :---: | :--- | :--- |
| **minor** | Blinded + Mech | `STUDY.md:15` | **Historical v1 component sum mismatch:** v1 lineage row reports `14.67 GiB` (`7.16 GiB` VRAM + `7.80 GiB` mmap), whereas `7.16 + 7.80 = 14.96 GiB` (`+0.29 GiB` discrepancy in an external v1 summary row). |
| **minor** | Blinded + Mech | `STUDY.md:31`, `evaluation_receipt.json:8` | **Underivable `+0.0299` baseline in prose/verdict string:** Rejected `arm_a` reports `KLD = 0.124338, +0.0299 regression`. `STUDY.md:31` matches `evaluation_receipt.json:8` verbatim, but the implied prior `g128` BF16-attn/vis reference (`0.124338 - 0.0299 = 0.094438`) is not stored as a numeric field in the JSON receipts. |
| **info** | Blinded + Mech | `verify_siliqwen4_v3_receipts.py:110-124, 144-178` | **Verifier range checks vs exact figure pinning:** Script checks `cold_ppl < bf16_ppl`, `cold_kld <= 0.075`, Triton speedup `>= 2.0`, NVML `> 0` + `unknown_bits == "0x0"`, and cross-checks only `wt2_kld_mean` between `cold_verify_result.json` and `evaluation_receipt.json`. `STUDY.md` text itself is hygiene-scanned, not parsed for numeric parity. |
| **info** | Blinded | `STUDY.md:7, 15-19` | **Unreceipted prose/lineage context:** `3e-8` Frobenius error, `3.83%` routing flips, `0.0226` KLD tax, `20.48B` PLE count, and lineage rows (`v1`, `v2`, `0.107644`, `0.096349`) are external historical/ablation citations outside the 4 JSON receipts (`arm_b` row `9.8151 / 0.078099 / 22.09 GiB` is receipt-backed at `evaluation_receipt.json:15-26`). |
| **info** | Blinded + Mech | `test_mutants.py:100` | Synthetic mutant payload `"built at [REDACTED_SECRET:unix_home_path]/work\n"` triggers raw repo grep for `/home/` if not excluding the test file (`check_text_hygiene` skips both `.py` files by design). |

---

## 4. Mutant Genuineness (`test_mutants.py`, `10/10` Killed)

1. `kld_above_target` (lines 52-56): mutates `wt2_kld_mean` to `0.081` in **both** `evaluation_receipt.json` and `cold_verify_result.json` so it genuinely tests the `<= 0.075` gate rather than tripping the cross-file equality check.
2. `cal_eval_overlap_nonzero` (59-60): sets `cal_eval_overlap=1` -> caught by `== 0` disjointness gate.
3. `quantized_router` (63-64): sets `routers_unquantized_bf16=39` -> caught by `== 40` gate.
4. `nvml_unknown_bits_nonzero` (67-68): sets `unknown_bits="0x4"` -> caught by `== "0x0"` gate.
5. `missing_nvml_disclaimer` (71-72): replaces NVML disclaimer with `"shortened"` -> caught by verbatim substring gate.
6. `vision_guard_fpr_nonzero` (75-76): sets `clean_ocr_fpr_latched=1` -> caught by `== 0` FPR gate.
7. `missing_pgd_caveat` (79-80): replaces caveat with `"100% secure"` -> caught by `"PGD"` + `"evade"` gate.
8. `tampered_shard_sha256` (83-89): zeroes first `verified_shard_sha256` entry -> caught by manifest bit-exact cross-check.
9. `parity_drift` (92-96): sets `delta_wt2_ppl=0.05` -> caught by `<= 2e-3` gate.
10. `host_path_leak` (99-100): writes `leaked_note.txt` with `[REDACTED_SECRET:unix_home_path]/work` -> caught by `FORBIDDEN_PATTERNS` hygiene scanner.

---

## 5. Digit-by-Digit Parity (`STUDY.md` vs Sealed Receipts)

| `STUDY.md` Line | Reported Value / Claim | Sealed Receipt Source & Exact Value | Status |
| :---: | :--- | :--- | :---: |
| `3` | Commit `6b07447a844f7125a6f3acfce74d6caea8e29dcb`, `Apache-2.0`, `Qwen/Qwen4-35B-A3B@c93e56b88723` | `hub_publish_receipt.json:4`, `evaluation_receipt.json:379-380,623` | **MATCH** |
| `9` | `36` MoE 4-bit layers (`9,216` experts), `4` INT8 layers `[16, 21, 23, 30]` (`1,024` experts), `40` BF16 routers, `5`-shard `float32`-scale PLE | `evaluation_receipt.json:53-64,693-752`, `cold_verify_result.json:224-241` (`36*256=9216`, `4*256=1024`) | **MATCH** |
| `15` | `v1`: `14.67 GiB` (`7.16 GiB` VRAM + `7.80 GiB` mmap) | `7.16 + 7.80 = 14.96 GiB` (external lineage row) | **NIT (sum)** |
| `17, 20-21` | BF16 `9.7696`, `12/12`, `11/12`; Pure 4b `22.09 GiB`, `9.8151`, `0.078099`, `12/12`, `12/12`; v3 `43.20 GiB` (`23.532 + 19.67`), `9.7502`, `0.068006`, `12/12`, `12/12` | `evaluation_receipt.json:15-26,383-400,404-409`, `cold_verify_result.json:351-365` (`23.532+19.67=43.202`) | **MATCH** |
| `23` | `cal_eval_overlap = 0`, `12` passages, `1,888` NLL tok, `768` KLD tok | `evaluation_receipt.json:608-615`, `cold_verify_result.json:356-358` | **MATCH** |
| `27` | `5.3 s` cold load (`5.49 s` parity), `23.532 GiB` GPU (`24.135 GiB` peak), `19.67 GiB` CPU PLE, `0` meta, `40/40` BF16 routers | `cold_verify_result.json:2,222-241`, `evaluation_receipt.json:512-514` (`load_and_infer_smoke` `5.46s`) | **MATCH** |
| `28` | `PPL=9.7502`, `KLD=0.068006` (`P95=0.309214`, `top-1=86.85%`, `Jaccard=0.8896`), `12/12` prompts, `12/12` OCR | `cold_verify_result.json:4-173,351-365` (`0.86849 -> 86.85%`, `exp(2.277286)=9.7502`) | **MATCH** |
| `29` | `delta_wt2_ppl=0.000000`, `delta_wt2_nll=0.000000`, `RC=0`, `30` Hub files (`11` shards) | `evaluation_receipt.json:523-533`, `hub_publish_receipt.json:9,15-27`, live `SHA256SUMS` (`30/30`) | **MATCH** |
| `30` | `6.86 tok/s` (`2.23x` vs `3.08 tok/s`), `layer0 max_abs=0.014038`, `top-1 match=True` | `cold_verify_result.json:242-308` (`6.86/3.08 = 2.2273 -> 2.23`) | **MATCH** |
| `31` | Rejected ablations: `arm_a` `310` linears (`KLD=0.124338`, `+0.0299`); `REM(0.15)` (`+0.004841`, `243.88->255.70`) | `evaluation_receipt.json:4-12,27-38` (`243.8788->255.6978`, string `+0.0299` matches verbatim) | **MATCH (w/ N2)** |
| `32` | `345 KB` guard, `12/12` OCR, `0/12` FPR, `3/3` static, `-93.75%` (`16->1`), PGD caveat (`STE+EoT`, `<=8/255`, `20` steps, `2` restarts) | `cold_verify_result.json:309-350` (`344932 B = 344.932 KB`, `(16-1)/16 = 93.75%`) | **MATCH** |
| `36` | NVML decode: `310` samples, `30.97 s`, `365` tok, `141.311 W` avg (`147.071 W` peak), `11.991839 J/tok`, `0.08339 tok/J`, `1.21584 Wh`, `41.0 °C`, `0x0`/`0x0` | `cold_verify_result.json:200-221`, `evaluation_receipt.json:669-690` (`4377.021/365=11.991838`, `/3600=1.21584`) | **MATCH** |
| `37` | NVML full: `2,531` samples, `254.03 s`, `10,443` tok, `144.388 W` avg (`149.370 W` peak), `3.512303 J/tok`, `0.284714 tok/J`, `10.1886 Wh`, `40.8/42.0 °C`, `0x0`/`0x0` | `cold_verify_result.json:178-199`, `evaluation_receipt.json:647-668` (`36678.976/10443=3.512303`, `/3600=10.188604`) | **MATCH** |
