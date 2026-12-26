# Muse Glimmer 1.5 H200 Run 2 and the OCR fix

**Run 2 passed the full reconstruction, raw size, exact reload and KL checks. It exited 1 while parsing OCR.** No OCR score or staged checkpoint was produced. The [fix on PR #1](https://github.com/Moissanite-Labs/siliglimmer/pull/1) is pushed at `55842ba06bf87fcb345e0ca02e32fec0476d14cb`. Run 3 was dry-run only.

## Live evidence

[Job ahrazzle/6b28150eb24e6835cb5c6c60](https://huggingface.co/jobs/ahrazzle/6b28150eb24e6835cb5c6c60) ran source `a7121089242950029d1d12249db992a13ec5e3e4` against `meta-models/Muse-Glimmer-1.5-30B` revision `4bc2b4050e6e7ea0d989131dbe55d7eb5b1a72aa` on one NVIDIA H200.

- The [raw log](glimmer_h200_run2.log) has **993 nonempty lines** under the campaign monitor's `splitlines()` convention, 987 LF records, 138 carriage returns and 218,809 bytes. An independent 2,000-line tail fetch was byte-identical. The [timestamped stream](glimmer_run2_r4/events.jsonl) has 988 events including the job-start banner. Rejoining the rest with LF exactly reconstructs the log. SHA-256 `413c7acf7162b749417afba88ef49b2ff0d2154746dc0468798a668b935bee4c`.
- The default inspect command emitted [TSV](glimmer_h200_run2_inspect.tsv). The [JSON inspection](glimmer_h200_run2_inspect.json) uses the same command with `--format json`. Created 2026-12-20 17:49:02.602 UTC, started 17:49:39.690, finished 18:02:49.248. Queue **37.088 s**, running **789.558 s** (13m 9.558s), creation through finish **826.646 s**. At the checked $5.00/h, estimated running cost **$1.0966083333333334** (about $1.10), excluding queue time. This is an estimate from timestamps, not a billing receipt.
- The [extraction](glimmer_run2_r4/mine.py) recomputed the complete aggregate with the model's shape and quality checks and matched every layer mean and nonzero percentage. [Full precision data](glimmer_run2_r4/live.json) contains all 312 projections, 52 layers, timings, gauge details and global metrics. Validation calibration and held-out test each had 16,384 tokens, with zero shared 32-token spans.

### Held reconstruction across 52 layers and 312 projections

Each tensor's score sums squared output error over output coordinates and divides by held rows. Means weight tensors equally. A win requires strictly lower dyadic error.

| Method | Total held error | Mean | Dyadic wins | Worst dyadic/control ratio | Worst projection |
|---|---:|---:|---:|---:|---|
| dyadic | 5365.22038669046 | 17.19621918811045 | — | — | — |
| pc | 6996.562108202372 | 22.42487855193068 | 312/312 (100%) | 0.941682409819184 | 5 mlp.down_proj |
| sq | 6872.633414402138 | 22.027671200006854 | 312/312 (100%) | 0.9913876354108303 | 0 mlp.up_proj |
| sq_search | 6419.394064188469 | 20.574980974963044 | 312/312 (100%) | 0.9906683974707927 | 0 mlp.up_proj |

**241,382 / 2,635,776 nonzero gauge slots (9.157910232128982%)**, 52/52 active layers, zero entirely identity layers. Of 312 matrices, 246 used a nonzero exponent and 66 were identity gauges. Layers 0–23, 25–38 and 40–41 had at least one identity projection. There were 2,971 identity-only groups out of 41,184. The minimums were 1% activity and six active layers. The total beat PC and searched SQ.

| Check | Live result |
|---|---|
| Parameters | 29,776,626,688, with 25,273,630,720 at 4 bits, 4,250,664,960 at 5 bits and 252,331,008 at 16 bits |
| Packed streams | 16,722,095,104 bytes, **4.492676831184243 bpw** ≤ 4.5. The 27,257,408-byte allowance for headers remained untested by the staging gate |
| Cold reload | **reload_exact=true** after deleting the original model and matching all reconstructed BF16 named-parameter SHA-256 values |
| Forward KL | **0.05376765214290248** over **16,384** held tokens, BF16 teacher to reloaded student, natural logs. Gate [−0.000001, 0.07] |
| Timing | Download/load 43.4484157349998 s, calibration capture 33.98371524399954 s, held capture 39.685485096000775 s, layer loop through 52/52 488.49452552899857 s |
| VRAM | Peak PyTorch allocated **80,365,867,520 bytes (74.84654664993286 GiB)**. Highest layer snapshot 56,909.599609375 MiB |
| NVML | **89,247 samples at 124.59371905596697 Hz**, average **425.66105445165493 W**, 700,000 mW limit, driver 595.112.13, peak 67 °C, throttle mask 4, unknown bits 0 |
| Energy | 304899.3701562765 J by zero-order hold, **84.69426948785458 Wh**, **18.609580698014923 J/token**, **0.05373576203716775 tokens/J** |

The NVML summary was emitted in the cleanup path. Its scope runs from capture through the OCR failure, normalized by 16,384 held tokens. It excludes setup and upload. The status is `UNCONTROLLED_H200_NOT_CLAIMED`. These measurements cannot establish steady-state decoding efficiency. No raw trace was staged.

## What failed at line 301

The KL event arrived at 18:01:54.998 UTC and power cleanup at 18:02:44.535, a **49.537 s** gap across an unknown number of images. The following is the exact end of the raw log, LF records 964–987.

```text
{"reload_exact": true}
{"held_tokens": 16384, "mean_forward_kl": 0.05376765214290248}
{"power": {"gpu": "NVIDIA H200", "driver": "595.112.13", "power_limit_mw": 700000, "joules_zoh": 304899.3701562765, "samples": 89247, "sample_hz": 124.59371905596697, "nvml_avg_power_w": 425.66105445165493, "energy_j_per_tok": 18.609580698014923, "energy_tok_per_j": 0.05373576203716775, "energy_wh_run": 84.69426948785458, "gpu_temp_c": 67, "throttle_mask": 4, "unknown_bits": 0, "energy_power_status": "UNCONTROLLED_H200_NOT_CLAIMED", "scope": "capture through cold reload, KL and OCR per held token", "peak_bytes": 80365867520}}
Traceback (most recent call last):
  File "/tmp/muse/scripts/evaluate_cathedral.py", line 324, in <module>
    run(Path(tmp) / "export", Path(tmp))
  File "/usr/local/lib/python3.12/dist-packages/torch/utils/_contextlib.py", line 124, in decorate_context
    return func(*args, **kwargs)
           ^^^^^^^^^^^^^^^^^^^^^
  File "/tmp/muse/scripts/evaluate_cathedral.py", line 301, in run
    receipt.update(ocr(model, processor, Image))
                   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "/tmp/muse/scripts/evaluate_cathedral.py", line 319, in ocr
    return vision.evaluate(answer)
           ^^^^^^^^^^^^^^^^^^^^^^^
  File "/tmp/muse/scripts/vision_smoke.py", line 72, in evaluate
    failed = [i for i, expected in enumerate(CASES) if answer(i) != expected]
                                                       ^^^^^^^^^
  File "/tmp/muse/scripts/evaluate_cathedral.py", line 317, in answer
    return vision.generated_text(processor.tokenizer.decode(ids, skip_special_tokens=False,
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "/tmp/muse/scripts/vision_smoke.py", line 67, in generated_text
    raise ValueError("incomplete Muse final turn")
ValueError: incomplete Muse final turn
```

**Proven cause.** The old parser's anchored full match failed on the newly generated suffix. It accepted zero or one self message followed by one nonempty user message ending in EOT. It raised before exact answer comparison for the failing case. A wrong but well-formed code alone would instead have produced an OCR failed-cases error. The old harness omitted the case, decoded text, token count and stop ID. Neither the raw stream nor inspection records these. It never ran BF16 OCR. No evidence identifies the exact offending bytes or whether the model hit the cap, used another stop, produced several intermediate messages or emitted malformed output. The 49.537 s interval cannot distinguish these. The separate truncated GGUF example in the repository is from another harness.

**Template and tokenizer evidence.** The checkout's template, generation config and tokenizer config matched the cached pinned upstream files byte for byte. [Processor round trips](glimmer_run2_r4/template.log) used the actual tokenizer and first image. The rendered generation prompt ends in `<|start|>assistant`. Effort low renders strength 8, default xhigh renders 512. Neither is a hard token budget. The template ignores `enable_thinking=False`. The processor also warned about that unused keyword. The old 512-token greedy cap was independent of effort. There are no thought/final tags. The template supports self and commentary messages, each followed by EOM and another assistant header, before a final user message. The normal direct and single-self wire strings round-trip exactly, including the leading space. A universal delimiter mismatch is ruled out.

| Control | Token ID |
|---|---:|
| BOS | 200000 |
| End of text | 200001 |
| EOM | 200007 |
| EOT | 200008 |
| Padding | 200018 |
| Start | 200022 |
| Message | 200023 |
| Image patch | 200092 |

**Change in Run 3.** Both phases prefill the template's final recipient header `<|start|>assistant to=user<|message|>` with no answer text. A Jinja expression preserves the leading space through whitespace trimming. The harness checks the actual tail IDs [200022, 140680, 328, 76976, 200023]. This bypasses selection of a self turn. It keeps low effort, greedy decoding, 512 new tokens and both configured stops (200001 and 200008). Only a complete template EOT and exact code pass. End of text alone, truncation, extra messages after the final, whitespace differences, omitted zeros and incorrect hyphens fail. The standalone parser also recognizes repeated complete self/commentary blocks in unprefilled transcripts. On mismatch or parse failure the job flushes phase, zero-based case, expected and parsed values, exact `repr(decoded)` of the continuation, length, final ID, cap and cap-hit flag. It reports all failed cases.

I chose the full **12/12 BF16 gate before capture and quantization**, followed by the identical 12/12 gate after reload. This changes the OCR prompt relative to Run 2. It avoids spending the quantization budget when the teacher itself fails. Real teacher and student accuracy remain unknown.

## Execution and staging audit

Line references below use the pushed commit. The original lines 301–324 covered OCR, synchronization, telemetry exit, the staging call, final output and temporary-directory lifetime.

| Path | What runs and what can fail |
|---|---|
| `evaluate_cathedral.py` 265–294 | Authenticated preflight, single H200, seeded model, pinned tokenizer/config/index hashes, local processor, token checks, disjoint panels and BF16 OCR before instrumentation. A bad baseline stops early with diagnostics |
| 295–307 | Capture, pack, retain 52 timing and quality records, fingerprint, delete and clear, local reload, compare every named parameter hash, KL and exact OCR. The receipt now stores parameter hashes, both scores and prompt mode |
| 308–312 and 54–97 | Synchronize CUDA, stop and join the sampler, shut down NVML, integrate power, emit the summary, reject sampling failures and write power.jsonl. Assign the completed summary after exiting the context. Only then stage and emit pass with the returned revision. Exceptions prevent pass |
| 315–349 | RGB images, identical template, token tail check, generated suffix slice, strict parser, diagnostics and exact gate. Temporary files are removed on exit, including failure. Logs survive through HF Jobs |
| `load_cathedral.py` 26–61 | Writer holds whole parameter components together, targets 1 GiB shards, rejects duplicate fields and records total bytes, safetensors index and codec spec |
| 64–130 | Validate format, group size, required keys, basename and same-shard components, exact physical keys, BF16 passthrough, finite shapes and total size. Static tables decode in 4,096-row slices. Construct from local config with empty parameters and local generation config/processor, restore, move to device and enter eval. Run 2 already passed this path |
| `stage_cathedral.py` 17–63 | Copy pinned config, generation and processor configs, tokenizer files, template, LICENSE and usage policy. Supply loader, codec, upstream notice and private README with full download and checksum instructions |
| 66–129 | Recheck layout, reload, held count and KL, both OCR scores, all matrix names and widths, activity and held-error thresholds. Require positive finite energy metrics, two or more samples, ≥95 Hz and valid masks |
| 130–164 | Match index and physical shards, raw and actual on-disk bytes including headers, ≤4.5 bpw, exact nonempty regular file set, model type and all 52 distinct layer IDs. Serialize finite JSON and compute checksums before creating anything remotely |
| 165–184 | Create `ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral-staging` with private=True and exist_ok=False. Check privacy and parent revision, upload once, check final privacy and returned revision, exact file inventory except Hub .gitattributes, byte sizes, LFS SHA-256 and regular Git blob IDs. Both metadata reads have 120 s timeouts |
| `h200.sh` and `hub_check.py` | Require full local HEAD and recognized mode. Submission alone exports the cached credential if needed and passes HF_TOKEN as a secret. Inspect confirms the Run 2 secret name. Preflight checks account, expiry when supplied, upstream access/revision, explicit read-only role and name vacancy. Price, archive bound and image pin remain. The job gets 90 minutes, one attempt, a 5,100 s inner limit and 15 s kill grace |

**Upload behavior.** Inspection of the installed pinned Hub 2.4.0 SDK showed that `upload_large_folder` is absent. `upload_folder` uses the Xet pipeline when available. The launcher pins hf-xet 1.8.2 as observed in Run 2. One folder call can produce multiple commits, with the parent constraint on the first. The job checks the last returned revision. The 120 s download setting does not bound uploads. The outer and inner deadlines still apply. Relative to Run 2's duration, about 4,310 s of the inner budget would remain before accounting for new work. Network, scoped write permission, Hub card validation, storage, timeouts and live OCR remain unverified. Failure after creation can leave a partial private repository and block another launch. There is no automatic overwrite or public fallback.

**Offline evidence after success.** Previously the full stage report was named only `verification.json`. The new `receipt.json` and compatible `verification.json` contain the same report, including all tensor scores, gauges, aggregate, parameter hashes, layer stats, source/base revisions, actual weight-file bpw and the completed power object. Its fields are also available at top level, including `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, temperature, masks, rate, status and scope. `layer_stats.json` preserves progress order with explicit layer IDs. `cathedral_manifest.json` records the codec, layout, index, bytes and shard hashes. Each receipt hashes the payload including manifest, layer stats and raw power trace. `SHA256SUMS` covers every exported file except itself, including both receipts. The local cold reload precedes upload. Remote digest verification checks file identity without a second 16.7 GB download.

## Verification and handoff

[Offline R4 logs](glimmer_run2_r4/out.log) used `$HOME/.venvs/aletheia-gpu/bin/python3`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1` and two OpenMP threads.

| Mode | Codec | Staging | Vision | Total |
|---|---:|---:|---:|---:|
| -I -B | 15 | 14 | 3 | 32/32 |
| -I -O -B | 15 | 14 | 3 | 32/32 |
| -I -B -W error | 15 | 14 | 3 | 32/32 |

**96/96 passed**. Three identical rotation probes, SHA-256 `12e560f20022ad1b1afc10fe6f8e551c556ea1c14fd39a9dcdd59bd386706cd8`.

- [CPU reload](glimmer_run2_r4/mini.log) matched 312 reduced matrices. [Tiny Muse](glimmer_run2_r4/muse.log) reloaded four shards with identical fingerprints in the separate Pillow-enabled offline environment. Real processor prompts matched across all 12 cases in both phases. Tiny-model generation exercised the new prompt. Synthetic answer tokens exercised the score path only.
- [SDK exercise](glimmer_run2_r4/sdk.log) used real cached upstream metadata, Run 2 held scores and power, 18 synthetic shards, fixture OCR verdicts and a mocked network boundary. The SDK selected all 38 files, the receipt reproduced the live aggregate and power, and sha256sum passed. No remote staging write was made.
- [Hygiene](glimmer_run2_r4/hygiene.log) found zero bare asserts, host paths, campaign IDs or secrets in 26 script and test files. WEIGHTS=0 across the checkout excluding Git internals. The [wider scan](glimmer_run2_r4/check.log) found 28 pre-existing assert statements in eight held-out sources, independent verification scripts and snapshots outside the launch and R4 paths. These evidence files were left intact.
- Bash syntax, Git whitespace and [hub_check.py](glimmer_run2_r4/hub.log) passed. The author and committer are Ahraz Arifuddin <ahraz.arifuddin@gmail.com>. Standalone fast-forward push to `origin feat/dyadic-pcwsc-schur-cathedral` succeeded. [Branch and PR #1 head](glimmer_run2_r4/remote.log) match `55842ba06bf87fcb345e0ca02e32fec0476d14cb`. Working tree clean.
- [Dry run](glimmer_run2_r4/dry.log) passed. All nine archived files matched the commit byte for byte. No submission was made.

Ready command from `siliglimmer_repo` at that HEAD

```bash
bash scripts/h200.sh 55842ba06bf87fcb345e0ca02e32fec0476d14cb --submit
```
