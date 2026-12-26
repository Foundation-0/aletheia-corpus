# CrystalSpinor Triton kernels PR receipt

- PR https://github.com/Moissanite-Labs/kernels/pull/45
- Branch feat/crystalspinor-triton-sl2c-ewald-kernels against main.
- Commit cca0e2725a6383f63836f1a54b1eb2a9e25bd582
- Nine files in crystalspinor_triton/
  - triton_crystalspinor_kernels.py, crystalspinor_model_v1c.py, run_stage1c_rtx3080.py
  - test_crystalspinor_cpu.py, exact_rational.py, summarize_campaign.py
  - BENCHMARK_RESULTS.json, README.md, SHA256SUMS
- SHA256 manifest passed 8/8 payload files.
- -I -B, -I -O -B and -I -B -W error passed byte-identically with CUDA hidden and empty stderr.
- Each run passed 86 numerical comparisons, six replay checks, 444 pole cases with zero misses, six exact checks and six mutant kills.
- CPU stdout SHA256 13f1d1aa33dd4a90b73d353151134ae5fe3bc1440e3af71e0963733c1be361b4.
- README apros gate exit 0, 0 failures, 0 warnings.
- Pre-post and live PR body apros gates each exit 0, 0 failures, 0 warnings. Live body matched the posting file byte-for-byte.
- Full hygiene scan returned rg=1 (zero matches). AST scan found zero bare assertions. Git contains zero bytecode files or checkpoints.
- Local GPU calls 0. GPU results are archival. Corpus hashes and all 78 archived campaign cells reproduced on CPU.
- GitHub queued eight repository workflows despite the skip trailer. All eight were cancelled. Lean build steps had no start time.
