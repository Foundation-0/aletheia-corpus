# NANO_PUBLISH_PLAY1 Receipt

Both releases executed and verified live. All post-publish checks pass.

## Part 1: Hugging Face publish

- URL: https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4
- Parent commit (verified before upload): `926e5ce65608d505e322b2ad966ad6e0c1857f0d` (matched)
- New live commit: `38d42c50c71f0a4b56bd292f5ecb4bbe04f9fb3c` (differs from parent)
- Commit URL: https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4/commit/38d42c50c71f0a4b56bd292f5ecb4bbe04f9fb3c
- `private`: False
- Live `siblings` count: 63
- Required files present in live siblings: `config.json`, `README.md`, `SHA256SUMS`, `generate_v4_turbo.py`, `verification_receipt.json` (all True)
- Weight SHA-256 verified pre-upload: `58042494b1ed744d2aa2bf0e50cb095127e6d30e18afe3cb06068e13ecdfccee`
- Publisher gates: all PASS (root config, license, README fetch, no pycache, leak scan, internal IDs, SHA256SUMS + coverage 61 entries, weight SHA256)
- Publisher LIVE_CHECK: `private=False`, `config=True`, `config_json=True`, `trackDownloads=True`, `untracked_banner=False`; `PUBLISH_HF_ARTIFACT_COMPLETE=PASS`

### Collection membership

| Collection | Status |
| :--- | :--- |
| `ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008` | Present (position 22, 23 items) |
| `ahrazzle/siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768` | Added via `hf collections add-item --exists-ok`, now present (position 10, 11 items) |

### config.json / download tracking

- Live API config: `model_type="dory2"`, `architectures=["Dory2ForCausalLM"]` (valid)
- Live model page reports `trackDownloads: true`; "Downloads are not tracked" banner count: 0
- `downloads` counter: 0 (tracking started with this commit; Hub does not backfill)

## Part 2: GitHub PR in Moissanite-Labs/kernels

- PR: https://github.com/Moissanite-Labs/kernels/pull/78 (state OPEN, `isDraft: false`, ready for review)
- Branch: `feat/dory-v4-turbo-runtime` (pushed with `-u origin`)
- Commit: `0870bb1cdbc4f284d4e9d18016b77212db2bb2bf`
- Commit message: "Add Dory SphereMap v4-Turbo CUDA decode and suffix verification"
- Author = committer: `shahid arifuddin <shahid@askaconsult.com>` (both)
- `Co-Authored-By` trailers: 0
- Staged files: 19 (1539 insertions), `git diff --cached --check` clean
- `cmp SHA256SUMS evidence/github.SHA256SUMS`: match; `sha256sum -c SHA256SUMS`: all OK
- Weight files: 0; `__pycache__`/`.pyc`: 0
- Draft PR #76 untouched (still OPEN, isDraft=true)
- Temp clone `/tmp/kernels-dory-v4-amIoqf` removed

### Pre-flight gates

- `gate.sh`: apros gate PASS on all 4 docs (github_engine_pkg/README.md, FINDINGS.md, model README.md, PR_BODY.md), 0 failures, 0 warnings each
- `cpu.sh`: 6 tests OK in each of 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`), 18/18 passed

### Live PR body gate

- Live body fetched from PR #78 matches `PR_BODY.md` (only trailing newline differs)
- `verify_apros_gate.py --dupes --strict` on live body: 0 failures, 0 warnings

### CI + CodeQL summary (all settled)

- Total checks: 25, pass: 25, fail: 0, pending: 0
- CodeQL: `Analyze (actions)` pass, `Analyze (python)` pass, `CodeQL` pass
- `cpu-build-and-hygiene`: pass
- Matrix suites (each 3.11/3.12/3.13, all pass): `verify-exact16-freivalds-secded`, `verify-had16-avx512-rht`, `verify-holosphere-receipts-and-abi`, `verify-monarch2-fwht-head`, `verify-sm120-nvfp4-fwht-sass`, `verify-smem-canary-folded-fwht`, `verify-v720-packet-lut`
