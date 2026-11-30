# Publish Flagship #3 Receipt: `ahrazzle/SiliQwen-3.0` (`Moissanite-Labs/siliqwen`)

- **Status:** `PASS` (`CPU-ONLY`, `ZERO GPU`, `ZERO Claude`)
- **Hugging Face Repo:** https://huggingface.co/ahrazzle/SiliQwen-3.0
- **HF Commit SHA:** `6a2b16fd4f7d20a7d4ec74c7d6ba26ee8573fffe`
- **HF Live API Parity:** `private=False`, `config=True`, `config_json=True`, `trackDownloads=True`, `untracked_banner=False`, `siblings=14` (`12` release files + `.gitattributes` + `SHA256SUMS`), `rope_theta=1000000.0`, `max_position_embeddings=32768` (`19/19` parity)
- **HF Staging Verification (`$HOME/hf-releases/staging-siliqwen-3.0/`):** `sha256sum -c SHA256SUMS` (`12/12 OK`), `run_siliqwen3_inference.py --verify PASS`, `publish_hf_artifact.sh --dry-run PASS`, live `PUBLISH_HF_ARTIFACT_COMPLETE=PASS`
- **HF Flagships Collection:** `ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008` (`ahrazzle/SiliQwen-3.0` added at position `6`, `item_type="model"`)
- **GitHub Companion PR (NON-DRAFT):** https://github.com/Moissanite-Labs/siliqwen/pull/4 (`OPEN`, `isDraft=false`, branch `siliqwen-3.0-release`, commit `6bcf56fc6581869919a5aced2ec328978bc8b9b2`)
- **GitHub CI & CodeQL Checks (`4/4 GREEN`):**
  - `CI / r4-parity-and-cpu-kernels`: `SUCCESS` (`https://github.com/Moissanite-Labs/siliqwen/actions/runs/46418685173/job/141847896590`)
  - `CodeQL / Analyze (actions)`: `SUCCESS` (`https://github.com/Moissanite-Labs/siliqwen/actions/runs/46418681078/job/141847889769`)
  - `CodeQL / Analyze (c-cpp)`: `SUCCESS` (`https://github.com/Moissanite-Labs/siliqwen/actions/runs/46418681078/job/141847890387`)
  - `CodeQL`: `SUCCESS` (`https://github.com/Moissanite-Labs/siliqwen/runs/141848143362`)
- **Local Verification Before Push:** `make test-cpu && make clean` (`PASS`), `3x -I` isolated parity (`tests/test_siliqwen_cpu.py` `6/6`, `tests/test_siliqwen_v2_cpu.py` `4/4`, `tests/test_siliqwen_v3_cpu.py` `4/4`), `aletheia audit-check --safety-scan --include-host-hygiene` (`PASS`, `files_scanned=42`, `leak_count=0`, `bare_assert_count=0`, `pycache_count=0`, `crlf_count=0`)
- **GitHub Issue Comments (`0` internal IDs, `0` laptop power/energy claims):**
  - Breakthrough Tracker `#1`: https://github.com/Moissanite-Labs/siliqwen/issues/1#issuecomment-7278477470
  - Review Follow-ups `#3`: https://github.com/Moissanite-Labs/siliqwen/issues/3#issuecomment-7278478282
- **Cleanup:** Temporary clone `$HOME/.cache/ship-siliqwen-3/` removed (`CACHE_CLEAN=OK`).
