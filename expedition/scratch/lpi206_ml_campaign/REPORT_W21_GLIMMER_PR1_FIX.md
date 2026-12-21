# Glimmer PR 1 review fixes

- PR: https://github.com/Moissanite-Labs/glimmer/pull/1
- Branch: `feat/dyadic-pcwsc-schur-cathedral`
- Old head: `7322bfae0b3b424f838141df3a7f6314f766ddd7`
- New head: `1366aa1656214b8eedf23aa03c134dd330d13299` (pushed and verified).
- Author and committer: Ahraz Arifuddin (requested email).
- Posted review response: https://github.com/Moissanite-Labs/glimmer/pull/1#issuecomment-7903678033

## Six changes

1. Added `pc_refined` and `sq_refined` with the same scale and clip refinement as dyadic. New staging gates use matched controls. Historical aggregates are descriptive and preserved. Full-model matched results are unmeasured.
2. Canonicalized layouts through JSON serialization. A test loads the actual Run 4 receipt, validates it and compares its aggregate exactly.
3. Linux/macOS telemetry branches and explicit main/draft GPU layer controls (default zero). Documented the 19,234,547,392-byte GGUF and 80,366,088,704-byte H200 memory limits. No 3080 hardware run.
4. Frozen M1 Max preregistration byte-identical. Added a retrospective H200 experimental specification (4.4926768 bpw, KL 0.0537677, fails frozen G0-G6). Documented packed layout axes and tested golden bytes.
5. Preserved original Hub inventory and receipt; added omitted-file manifest, present-file checks, original gate-script hashes and future staging hashes. Labelled historical 64-token vision artifacts. Updated handoff hashes, reference pins and redaction inventory.
6. Updated PR title/body to 16,722,095,104 raw bytes at 4.4926768 bpw, 38 active tests and archived Run 4. Documented dry run as a network preflight.

## CPU verification

CPU-only venv, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`. Active suite: `-m unittest discover -s tests`.

| Mode | Active tests | Exit |
| --- | --- | --- |
| `-I -B` | 38/38 | 0 |
| `-I -O -B` | 38/38 | 0 |
| `-I -B -W error` | 38/38 | 0 |

The two immutable historical exact-scaling snapshots were also run in temporary copies with restored pinned source and tokenizer inputs. Each mode passed 20/22 archived test scripts (20 exit 0, 2 exit 1). The r3 plan-integrity test requires the original runtime purelib path, and the current-worktree plan-integrity test has the known arm-script byte-count mismatch. Those archived snapshots were kept intact. Active verification scripts use explicit checks under optimization.

## Manifest, hashes and hygiene

- Archive verifier exit 0: 2 present Hub files, 34 omitted entries (17 shards and 17 support files), all 36 original hash entries accounted for, 4 historical gate scripts verified against the source commit.
- `sha256sum -c SHA256SUMS.repo` exit 0, zero missing files. External Hub bytes were not downloaded.
- Handoff inventory: 499 payload file size/hash checks and 27 reference pins passed.
- Frozen preregistration diff empty. Active production/verification AST scan: 0 bare asserts across 29 Python files. Historical snapshots retain original bytes.
- Tracked-file hygiene scan: 0 common credential/private-key pattern hits, 0 home paths, 0 internal identifier hits. WEIGHTS=0. No paid cloud or H200 jobs submitted.
- Shell syntax checks and git diff check passed. Working tree clean.
- `verify_apros_gate.py --dupes` passed for title, body and reply (all rc=0, 0 errors, 0 warnings, 0 em dashes). Published texts were fetched and rechecked with identical results.
