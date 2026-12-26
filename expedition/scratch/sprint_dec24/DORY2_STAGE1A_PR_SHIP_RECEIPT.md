# Dory 2.0 4B Stage 1A and sm_86 PR ship receipt

| Pull request | State | Head commit | SHA256SUMS |
| --- | --- | --- | --- |
| [kernels](https://github.com/Moissanite-Labs/kernels/pull/42) | Open | `c8edbf8b2dc5cc1345f6c3a4dfc88d4b435c1dce` | 16/16 OK |
| [quant](https://github.com/Moissanite-Labs/quant/pull/213) | Open | `2dc089bfafd2c106a60498d879ffc4ce27bec955` | 11/11 OK |

Both PRs target `main`. The GitHub head SHAs, changed-file lists, and PR bodies matched the local commits and reviewed drafts. Each PR body ends with the requested automated posting disclosure.

## Validation

- `verify_apros_gate.py --dupes` exited 0 with zero failures and zero warnings for each README and PR body, locally and after fetching from GitHub.
- Both packages passed `-I -B`, `-I -O -B`, and `-I -B -W error` on CPU. Each package produced matching reports across modes. The suffix C harness passed ASan and UBSan. Quant also passed BF16 shard header, tokenizer/template, and dynamic `auto_map` construction checks. Transformers logged a cache argument deprecation during generation.
- Both staged diffs had zero bare asserts, internal tracking IDs, and home-directory paths. Gitleaks found zero secrets in either staged diff or PR body. Both packages had `WEIGHTS=0` and `PYCACHE=0`. Each manifest covers every staged package file apart from itself.
- The kernel CPU checks use the bundled dimensions and dtypes. The quant GPU scripts require a local checkpoint and caller-supplied calibration/evaluation text. The PRs carry the recorded GPU measurements. No GPU tests were run during shipping.
- `gh api repos/Moissanite-Labs/kernels/code-scanning/default-setup --jq .state` returned `configured`. No CodeQL workflow was added.

## Devin default

Updated the launcher and read-only configuration under `~/.gemini/config/plugins/aletheia-research/`. Running `python3 -I -B ext_worker_run.py --help` against that launcher exited 0.

```diff
--- a/scripts/ext_worker_run.py
+++ b/scripts/ext_worker_run.py
@@ -69 +69 @@
-    "devin": "fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium",
+    "devin": "swe-2-1",
--- a/data/devin_ro_config.json
+++ b/data/devin_ro_config.json
@@ -4 +4 @@
-    "model": "fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium",
+    "model": "swe-2-1",
@@ -6 +6 @@
-      "fusion": "fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium"
+      "fusion": "swe-2-1"
```

Both staging clones were removed after the open-PR and checksum checks.
