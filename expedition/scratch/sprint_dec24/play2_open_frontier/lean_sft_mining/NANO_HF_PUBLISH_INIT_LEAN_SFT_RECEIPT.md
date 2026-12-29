# NANO HF PUBLISH RECEIPT: init-lean-437-sft-v1

- Dataset: ahrazzle/init-lean-437-sft-v1, public Hugging Face dataset
- URL: https://huggingface.co/datasets/ahrazzle/init-lean-437-sft-v1
- Visibility: public (private=False via HfApi repo_info)
- HF revision SHA: 5f2ccdb97ab79d126e642d3e75a18f6ac0b9f848
- Publish method: publish_hf_artifact.sh --type dataset (dry-run + live, all gates PASS)
- Auth: hf auth whoami = user=ahrazzle orgs=M-Labs

## Files
- Local staged: 60 files incl. SHA256SUMS; SHA256SUMS has 59 entries (self excluded, LC_ALL=C sorted)
- Uploaded 60/60; live repo lists 61 files (60 + Hub-generated .gitattributes)
- Live byte-exact check: full snapshot_download of live repo, sha256sum -c SHA256SUMS = 59/59 OK
- README.md, SHA256SUMS, NOTICE_UPSTREAM_LICENSE.txt live sha256 == local (match=True)

## Data (offline load, CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1, aletheia-gpu venv)
- train 1307 / validation 597 / test 817 = 2721 rows; Parquet rows == JSONL lines per split; schema parity OK

## Gates
- apros gate (verify_apros_gate.py --dupes --strict): staged README.md 0 failures / 0 warnings (exit 0); live read-back README.md 0/0 (exit 0)
- YAML frontmatter: yaml.safe_load OK (license apache-2.0, language, task_categories, tags, configs/data_files)
- Leak scans over staged dir: 0 hits for /home/, shahid, hf_/ghp_/sk-/AIza, Track S/EXP-Q/KG-/SOP-/CS-/AUDIT-/LPI-/#45/PLAY1-3/OPUS/ASTRA/CLAUDE/CODEX in all text files; 0 .lake/, 0 __pycache__/, 0 *.pyc
- One benign case-insensitive 'cs-' byte hit inside ZSTD-compressed data/validation.parquet; identical JSONL text has 0 hits
- Publisher gates: GATE_LICENSE, GATE_NO_PYCACHE, GATE_LEAK_SCAN, GATE_INTERNAL_IDS (57 files), GATE_SHA256SUMS all PASS

## Provenance (Blinded-Audit Caveat 1 addressed)
- LubellRigidity: Foundation-0/math0#439, commit f8dc5e401f850b96ea20ad095d327e1253dafb0a (studies/lubell-forbidden-triple-rigidity/), README.md line 85
- Eim1Cert: Foundation-0/math0#442, commit 81d87427ad5e90657ff5e62c84e867b4bb136433 (studies/eim1-exact-certificates/), README.md line 87
- Sealed snapshot note retained: Eim1Cert source manifest SHA-256 5fc123daf70baf80a43c6b57326f6eb0f927df7dadb7d52c47a884abdcd52ace
- NOTICE_UPSTREAM_LICENSE.txt updated in step with README.md (its "no separate upstream revision" sentence was now false)
- Each PR ref, PR URL, commit hash and digest appears exactly once in README.md (--dupes clean)

## Scratch
- Live read-back downloaded to /tmp/init_lean_verify, gated, then deleted
