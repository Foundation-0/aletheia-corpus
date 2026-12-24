# W19-LPI234-CPP-AUDIT: SOP-12 Logging for LPI-234 + Roofline & Existing-Stack Audit for C++20 Acceleration of Our Diffusion Scan-Cycle & ML Stack

## Mission (Fast, Zero-Hype, Strictly Bounded)
1. **SOP-12 Ledger & Preregistration for `LPI-234`:**
   - Record **`LPI-234`** ("C++20 / Native Stack Rewrite Roofline Audit & Fused Synchronous Scan-Cycle Engine for Diffusion, PLC Interlocks, Relaminarization, and Quant/Inference Hot Paths") as `ALIVE` in:
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (append valid JSON line, verify all lines parse!)
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (strictly maintain `<= 25` open WIP rows by closing 1 stale completed row 1-for-1!)
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` (append SHA-256 preregistration with falsifiable speedup & parity kill gates: e.g., C++20 engine must match exact/reference numerical parity within tolerance AND beat Python eager baseline by >= 20x on our Stage-1 Laminar-PLC-Loop diffusion scan cycle!)
2. **Audit Existing C++/CUDA/Metal/Rust Infrastructure in Our Workspace (Read-Only, Strictly Bounded):**
   - Check local clones under `$HOME/Projects/` (maxdepth 2, e.g., `kernels`, `stack`, `quant`, `holosphere`, `ferrite`, `llama.cpp`, `track-s180c`) and check CPU SIMD flags (`lscpu | grep -i avx`) + `g++ --version` + `nvcc --version` (if present).
   - Map cleanly which workloads in our active pipeline actually get `10x-1000x` from C++20 vs `1.0x-1.2x` (already cuBLAS-bound dense GEMMs), and produce a clean 1-page architectural recommendation at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_CPP20_ROOFLINE_AUDIT.md` (zero em dashes!).
3. **Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_LPI234_CPP_AUDIT.md` (strictly `<= 16` lines: ledger SHAs, open WIP `<=25`, local CPU/GPU C++ capabilities, existing C++ repos/kernels found, top 4 `10x-1000x` targets vs `1x` non-targets, and file paths).

## Hard Constraints
- Zero em dashes (`\u2014`) in any generated file.
- Zero writes to `/tmp`.
- Never run unbounded `rg` on large/binary files (always `--max-filesize 2M` if searching).
- Keep your final stdout reply concise (`<= 10` lines).
