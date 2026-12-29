# HF Publish Receipt — init-lean-437-sft-v2 (2026-12-28)

Live dataset: https://huggingface.co/datasets/ahrazzle/init-lean-437-sft-v2
Live commit SHA: 8453673fc204cde6eb048c38b84b7235f768700d
Visibility: private=False (verified via dataset_info files_metadata=True)
Remote siblings: 125 (124 staged files + auto .gitattributes); staged files untouched
Local staging before upload: sha256sum -c SHA256SUMS 123/123 OK; apros 0/0
Remote snapshot check: downloaded to hf_verify_tmp/, sha256sum -c 123/123 OK
Live README.md identical to local; verify_apros_gate --dupes --strict 0/0
hf_verify_tmp/ deleted completely after verification (confirmed absent)

Deliverable hygiene fixes (deliverable/ only; staging dir not edited):
1. miner/verify.py + tests/test_corpus.py: removed hardcoded guard paths;
   LEAN_GUARD_BIN env only, direct lake/lean when unset/missing (probed both).
2. miner/pins.json: all directory paths now snapshots/<root>; source_kind
   public_pr (repo/PR/ref/path) for 11, local_excluded_snapshot for 2; no
   codename paths or unicode escapes. Local replay via LEAN_SFT_SNAPSHOT_ROOT.
3. miner/seal.py: no hardcoded prose-gate paths (--prose-gate / PROSE_GATE_BIN,
   skipped when absent); scanner now covers .py/.sh/.md/.txt/.log plus decoded
   JSON recursive strings for home-path, vendor/model, and internal-id terms.
Upgraded leak scan across all deliverable files: 0 hits (27 files inc. SHA256SUMS)
bash miner/test.sh: 27/27 PASS (9/9 x modes -I -B, -I -O -B, -I -B -W error),
deterministic check hash 01a4f2c46b9ad1a8619b12bec26461cebe7043faed5762f7b3ac5eda29aea902,
zero __pycache__/.pyc. RUN.md updated for optional guard; apros README+RUN 0/0.
Re-sealed deliverable/SHA256SUMS: 26/26 OK, SHA-256 d884771eb23e8f3c62c2a5dd54074b489d8d2db36024cca2542e02e4cf5b2ba0
Post-publish staging recheck: sha256sum -c 123/123 OK (untouched).
