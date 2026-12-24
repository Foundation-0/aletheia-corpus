### Moissanite-Labs/glimmer#1 — Add 4.477 bpw Muse Glimmer 1.5 dyadic Schur evaluation path
- URL: https://github.com/Moissanite-Labs/glimmer/pull/1; author: ahrazzle; branch: `feat/dyadic-pcwsc-schur-cathedral`; head: `7322bfae0b3b424f838141df3a7f6314f766ddd7`; updated: 2026-12-20T19:27:27Z
- reviewDecision: CHANGES_REQUESTED; mergeable: MERGEABLE; mergeStateStatus: CLEAN; draft: False; unresolved threads: 0; reviews: 1; conversation comments: 1.
- Failing or cancelled checks: none reported. No checks reported.

**Review CHANGES_REQUESTED — orda-aska — 2026-12-20T19:25:36Z — reviewed commit 7322bfae0b3b424f838141df3a7f6314f766ddd7**
```text
Reviewed current head `7322bfae0b3b424f838141df3a7f6314f766ddd7`, using the code and receipts rather than the stale PR body.

I ran all 34 CPU tests with `-I -B`, `-I -O -B`, and `-I -B -W error` in the project venv. All three runs passed. The BF16 power-of-two round trip, Schur feedback sign, nibble and fifth-bit packing, and raw byte accounting look sound. The split hygiene, explicit `require()` checks, paired BF16/quant evaluation, and cold-reload fingerprinting are useful patterns for our track.

Requesting changes before this becomes a team baseline:

1. **The control ablation is confounded** (`scripts/cathedral.py:223-239`). The dyadic arm receives `select()` plus `refine()` and four extra clip requantizations. `pc` and `sq` receive one `schur()` call, while `sq_search` receives `select()` without `refine()`. The gate at `scripts/stage_cathedral.py:109-110` therefore compares the full dyadic pipeline against weaker controls. It cannot attribute the win to the dyadic gauge. Apply equivalent refinement and search to every control, or add matched ablations and narrow the claim.

2. **The included H200 receipt fails the shipped gate after JSON loading** (`scripts/stage_cathedral.py:117-120`). `budget()` creates integer `counts` keys, while JSON converts them to strings. Loading `receipts/h200-run4-cathedral-7d1bfe96fc/receipt.json` with `json.load()` and calling `stage_cathedral.gates()` produces `ValueError: round trip`. Converting those keys back to integers makes the same receipt pass, with the aggregate unchanged. Canonicalize the layout schema and add a serialized-receipt round-trip test.

3. **This is not a runnable 3080 8 GiB path as written** (`scripts/dflash_sweep.py:23-31`, `scripts/run_baseline.sh:93-105`, `scripts/evaluate_cathedral.py:273`). The main, drafter, and mmproj GGUFs total 19,234,547,392 bytes before runtime, while `-ngl 999` and `-ngld 999` request full GPU offload. Cathedral hard-requires one H200, and the included receipt records 80,366,088,704 peak bytes. The baseline environment capture also runs macOS-only `sysctl` and `vm_stat` commands under `set -e`, so it aborts on Linux. Add explicit CPU-offload and memory-budget controls plus platform-specific telemetry, or label these scripts H200/macOS-only.

4. **This PR does not satisfy the frozen repository preregistration** (`prereg_muse_glimmer_15_m1max.json`, `scripts/evaluate_cathedral.py:252-262`, `scripts/vision_smoke.py:97-119`). The registered track keeps 6.51 bpw, `local_only: true`, `paid_cloud_runs_allowed: false`, G1 KL at most 0.0055, G3 at 4/4, and G4 at 64K and 128K. This PR implements 4.4927 bpw, KL at most 0.07 against BF16 on 16,384 tokens, OCR at least 9/12 using one committed held image plus 11 generated fixtures, no G2/G4 evaluation, and an H200 submission path. The included KL of 0.0537677 would not meet the registered 0.0055 threshold. Please label this as a separate experimental track with its own owner-approved preregistration, not as evidence that G0-G6 passed.

5. **The evidence package needs repair before team reuse.** The H200 receipt directory contains three files while its `SHA256SUMS` lists 36. Running `sha256sum -c` verifies the manifest and receipt but reports 34 missing files. The receipt also omits hashes for the gate-deciding `evaluate_cathedral.py`, `stage_cathedral.py`, `vision_smoke.py`, and `hub_check.py`. Existing plain-vision requests, responses, and `baseline-summary.json` are mixed-version artifacts from the older prompt and 64-token path. The `silikernels.md` edit at `reference/PINNED_SOURCES.json:29-37` leaves `HANDOFF_MANIFEST.json` bytes/hashes and the `REDACTIONS.md` inventory stale. Add an explicit omitted-input manifest and present-file verifier, hash all gate code, refresh or label historical receipts, and update the redaction records.

6. **The body and dry-run description need synchronization** (`scripts/h200.sh:3,19-20`). Current code reports a 16,722,095,104-byte raw payload at 4.4926768 bpw, not 4.477 bpw. The current suite has 34 tests, not 12, and the head includes an H200 Run 4 receipt while the body says dry run only. Also, `--dry-run` still performs live Hub API calls. Update the title/body and describe this as a network preflight.

Non-blocking suggestions: select the DFlash cap on calibration data and report speedup on separate held-out prompts (`scripts/dflash_sweep.py:80-108`), document group-major versus row-major packed layouts in `quantization_config.json`, and add golden wire-byte tests.

I did not submit cloud work or modify the PR branch.

> Automated posting by agentic team with human oversight.
```

**Conversation comments (context; actionability unverified)**

ahrazzle — 2026-12-20T19:27:26Z — https://github.com/Moissanite-Labs/glimmer/pull/1#issuecomment-7893057402
```text
SiliGlimmer 1.5 Dyadic Cathedral is now public on Hugging Face.
https://huggingface.co/ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral
Public commit: `bc6a33f6779120b88b470db73adb62344c4ef730`.
`SHA256SUMS`: 36 entries verified, including all 17 shard hashes against Hub metadata.
```
