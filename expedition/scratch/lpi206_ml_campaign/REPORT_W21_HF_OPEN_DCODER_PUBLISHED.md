# Wave 21 | open-dcoder-0.5B-pact-q4-mlabs | HF PUBLISHED

**Status: PUBLISHED AND LIVE. All gates PASS.**

## 1. Live URLs, commit and collection

| Item | Value |
|---|---|
| Live model URL | https://huggingface.co/ahrazzle/open-dcoder-0.5B-pact-q4-mlabs |
| Commit SHA | `11b3a65870ef834c873fca06fa409ffe4d885215` |
| Commit URL | https://huggingface.co/ahrazzle/open-dcoder-0.5B-pact-q4-mlabs/commit/11b3a65870ef834c873fca06fa409ffe4d885215 |
| Live collection URL | https://huggingface.co/collections/ahrazzle/diffusion-models-6b28ca47b00bd45ef8a7a49f |
| Collection title | Diffusion Models (public, `private: false`) |
| Collection item count | **2** (was 1 before this release) |
| Collection items | `ahrazzle/dssc-baremetal-diffusion-poc-mlabs` (position 0), `ahrazzle/open-dcoder-0.5B-pact-q4-mlabs` (position 1) |
| Collection note (130 chars, limit 150) | `Masked-diffusion 0.5B code LLM in 414 MB mixed INT4/INT8, PACT parallel decoding, AVX-512 CPU kernel, 2.50x faster than FP32 stock` |
| Repo visibility | `private: false` (public) |
| Live sibling count | 17 (16 uploaded files + `.gitattributes`) |
| Hub parsed config | present (`model_type=qwen2`, `architectures=['Qwen2ForCausalLM']`) |
| trackDownloads | `true` on live Hub page HTML (`&quot;trackDownloads&quot;:true`), 0 `Downloads are not tracked` banners |

## 2. apros gate and hygiene (local README and live-fetched README)

Command (run against both the staged file and the README re-fetched from the live Hub repo; both byte-identical per `diff`):

```
PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5B-pact-q4-mlabs/README.md
```

Exact output (local staged file):

```
PASS [REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5B-pact-q4-mlabs/README.md
summary: 0 failure(s), 0 warning(s)
```

Exit code: `0`. Live-fetched copy (`/tmp/live-verify/README.md`): identical output, `PASS`, `0 failure(s), 0 warning(s)`, rc=0.

Hygiene grep results on the live-fetched README (all zero):

| Check | Count |
|---|---|
| Em dashes (U+2014) | 0 |
| En dashes (U+2013) | 0 |
| Spaced double hyphens (` -- `) | 0 |
| `sili-` prefixes | 0 |
| Internal IDs (`LPI-`, `W21`, `W18-`, `W19-`, `KG-`, `SOP-`, `CS-<digit>`, `EXP-Q`, `AUDIT-`, `Track S*`, `Wave 1/2`, `#3xx/#4xx/#5xx`, `expedition`) | 0 |
| Host paths (`/home/`, `/Users/`) | 0 |

Collection note hygiene: 130 chars, 0 em/en dashes, 0 internal IDs, 0 host paths.

## 3. SHA256SUMS, file count and upload bytes

`SHA256SUMS` regenerated after the README was finalized (covers all 15 payload files, excludes itself). `sha256sum -c SHA256SUMS` result:

```
added_tokens.json: OK
BENCHMARK_RECEIPT.json: OK
build_kernel.sh: OK
config.json: OK
generation_config.json: OK
kernel.cpp: OK
merges.txt: OK
model_q4_pcwsc_vb.safetensors: OK
NOTICE_UPSTREAM_LICENSE.txt: OK
README.md: OK
run_open_dcoder.py: OK
special_tokens_map.json: OK
tokenizer_config.json: OK
tokenizer.json: OK
vocab.json: OK
```

15/15 OK, exit 0.

| Metric | Value |
|---|---|
| Payload files covered by SHA256SUMS | 15 |
| Files uploaded to Hub | 16 (15 payload + SHA256SUMS) |
| Payload bytes (15 files) | 429,984,816 B |
| SHA256SUMS size | 1,263 B |
| Total upload bytes | **429,986,079 B** (~430 MB, of which 414,046,648 B is the packed weights) |
| Weights SHA-256 (local and live re-download) | `25964c58f00ab93d49685d3bbc1683a54ec378f213f8173b9cea9a6df989155f` (match) |
| Live weights size (HTTP `x-linked-size`) | 414,046,648 B (match) |

Stage hygiene: no `__pycache__`, `.pyc`, `.tmp` or `kernel.so` build artifacts in the staging directory at upload time (kernel.so was built and tested locally, then removed before checksums). No weight files copied into `expedition/` (WEIGHTS=0 invariant held).

## 4. aletheia-hf-publish pre-publish audit and live verification

Dry run (`publish_hf_artifact.sh --dry-run`) before upload, all gates PASS:

```
GATE_ROOT_CONFIG=PASS (model_type='qwen2', architectures=['Qwen2ForCausalLM'])
GATE_LICENSE=PASS (license='apache-2.0', base_model=['fredzzp/open-dcoder-0.5B'])
GATE_README_FETCH=PASS (library_name='unspecified', custom_cuda=False)
GATE_NO_PYCACHE=PASS
GATE_LEAK_SCAN=PASS
GATE_INTERNAL_IDS=PASS (15 text/JSON/MD/script files scanned)
GATE_SHA256SUMS=PASS
GATE_SHA256SUMS_COMPLETE=PASS (15 entries covering config/weights/receipts/tokenizer)
HF_AUTH=user=ahrazzle orgs=M-Labs
DRY_RUN_COMPLETE=PASS repo=ahrazzle/open-dcoder-0.5B-pact-q4-mlabs type=model
```

Real publish run (same script, no `--dry-run`): all gates re-passed, repo created public, 16 files uploaded, collection item added with `--exists-ok`, then:

```
LIVE_CHECK: id=ahrazzle/open-dcoder-0.5B-pact-q4-mlabs private=False sha=11b3a65870ef834c873fca06fa409ffe4d885215 config=True config_json=True trackDownloads=True untracked_banner=False
PUBLISH_HF_ARTIFACT_COMPLETE=PASS
```

Independent post-upload verification (outside the publish script):

- `hf models info`: `private: False`, `sha: 11b3a65870ef834c873fca06fa409ffe4d885215`, parsed `config` non-empty, 17 siblings including `config.json`, `README.md`, `NOTICE_UPSTREAM_LICENSE.txt`, `SHA256SUMS`, `model_q4_pcwsc_vb.safetensors`.
- Live `README.md`, `SHA256SUMS`, `NOTICE_UPSTREAM_LICENSE.txt`, `config.json` re-downloaded and `diff`-identical to the staged files; NOTICE is 10,828 B and non-empty.
- Live weights re-downloaded (414,046,648 B); SHA-256 matches the staged digest exactly.
- Live README re-gated with `verify_apros_gate.py --dupes`: PASS, 0 failures, 0 warnings, rc=0.
- `hf collections info ahrazzle/diffusion-models-6b28ca47b00bd45ef8a7a49f`: 2 items, new item present with the 130-char note.
- Hub page HTML: `trackDownloads: true`, no untracked-downloads banner.

## 5. README command verification (all executed on the staged directory before upload)

| Command | Result |
|---|---|
| `bash build_kernel.sh` | builds `kernel.so` (native AVX-512 path), rc=0 |
| `python3 run_open_dcoder.py --prompt "def is_prime(n):"` (packed, PACT, 65 steps, seed 23600) | rc=0; deterministic output captured in README; run twice, identical |
| `PORTABLE=1 bash build_kernel.sh` + `--steps 8` | rc=0, portable OpenMP path runs |
| `python3 run_open_dcoder.py --prompt "def is_prime(n):" --expanded` | rc=0; output bit-identical to the packed run |
| `--sampler stock --steps 2 --expanded` | rc=0 |
| `run_open_dcoder.py --help` | flags confirmed: `--prompt`, `--sampler {pact,dssc,stock}`, `--steps`, `--tau`, `--seed`, `--packed`/`--expanded` |

## 6. Notes and deviations

- Peak RSS is reported in the README as 1.44 GB (packed, 1,407,320 KiB) against 3.86 GB (FP32, 3,768,380 KiB), a 62.65% reduction, using consistent decimal GB (1 GB = 10^9 B). The campaign brief quoted "3.77 GB" for FP32, which corresponds to KiB/10^6 and is inconsistent with the 1.44 GB figure's conversion; the receipt's raw KiB values are quoted alongside in the README table so both are checkable.
- The README states the on-disk ratio as 3.044x vs the upstream BF16 file and 2.39x vs the deduplicated unique-parameter payload, per `BENCHMARK_RECEIPT.json` (`tied_head_duplicated_on_disk: true`, 630,167,424 stored vs 494,032,768 unique parameters; this release stores one shared tied copy).
- The end-to-end speedup (2.497x) is labelled descriptive in the README because the packed run used 4 threads while saved stock/control results came from an earlier 8-thread session with varied host load, exactly as recorded in the receipt's `comparison` field.
- Energy section follows the mandatory provisional label with the verbatim disclaimer; all runs were CPU-only with NVML telemetry absent, marked as not recorded.
