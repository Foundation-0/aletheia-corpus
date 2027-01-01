You are Scout 9A (Aletheia Research, Laws 1-5, SOP-19/26).
Task: Complete raw T0 forensic extraction & cross-verification of:
  (A) Hugging Face dataset `tristanbuckmaster/navier-stokes-certificate` (1.36 TB tar split across `alpha1.tar.part00..06`, 80,670 files) via bounded HTTP Range-streaming (`bytes=0-25165823`, 24 MiB — NEVER download the 1.36 TB archive!)
  (B) Paul Zimmermann's raw T0 paper `glibc244.pdf` (already downloaded at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/zimmermann_glibc244/glibc244.pdf`).

Working directory: [REDACTED_SECRET:unix_home_path]/Projects/expedition
Base directory: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/

EXECUTE THESE EXACT STEPS:
1. **HF Certificate Dataset Range-Stream (`0..24 MiB`) & Complete 80,670-File Topology Audit:**
   - Stream `bytes=0-25165823` (24 MiB) of `https://huggingface.co/datasets/tristanbuckmaster/navier-stokes-certificate/resolve/main/alpha1.tar.part00` via Python `urllib.request` with `Range: bytes=0-25165823`.
   - Extract ALL complete tar members from that 24 MiB prefix into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/hf_cert_sample/extracted_head24m/`, SPECIFICALLY including:
     * `alpha1/SHA256SUMS` (~7.6 MB — EVERY file path + SHA-256 of the entire 1.36 TB archive!)
     * `alpha1/count/block_options.json`
     * `alpha1/count/booking_rectangles.json`
     * `alpha1/count/cells.json`
     * Plus any subsequent files that fit inside the 24 MiB prefix (report their exact names, sizes, and binary/JSON schemas!).
   - Delete any temporary raw `.tar` prefix files (`alpha1_part00_head8m.tar` / 24m tar) AFTER extraction so disk stays clean.
   - Write a Python analysis script (`analyze_hf_cert_topology.py`) that parses `alpha1/SHA256SUMS` (all ~80,670 entries!), `block_options.json`, `booking_rectangles.json`, and `cells.json`, and outputs:
     * Exact total file count, top-level & second-level directory breakdown, file extension breakdown, exact correspondence to the 13 stages of `navier-stokes-certificate-julia` & `certificate/nsorbit/`.
     * Exact live numbers from `block_options.json`, `booking_rectangles.json`, and `cells.json` (total cell count, max matrix/front dimensions, booking rectangle counts, exact constants) — cross-checked against Strike 3 (`AuditGapClosure.lean` claims: `2,548` cells, `65,536` rows, `n_- = 48`, `c0 = 3/50`) and `navier-stokes-certificate-julia` (`328/866` conditions, Stage 13 `n_- = b`). Flag ANY discrepancy immediately!

2. **Paul Zimmermann `glibc244.pdf` Raw T0 Full Extraction & Cross-Verification:**
   - Extract full layout-preserved text of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/zimmermann_glibc244/glibc244.pdf` using `pdftotext -layout` (or Python `pypdf`/`pymupdf` if needed) into `zimmermann_glibc244/glibc244.txt`.
   - Audit the FULL paper thoroughly:
     * Exact title, date, version, methodology, libraries tested (glibc 2.44 vs 2.43, CUDA, LLVM libc, CORE-MATH, OpenLibm, Newlib, Musl, Intel, AMD, macOS, Windows), precisions (`binary32`, `binary64`, `binary80`, `binary128`), and rounding modes (`RN`, `RZ`, `RU`, `RD`).
     * Extract the exact worst-case ULP tables (especially `binary64` and `binary32` for glibc 2.44, CUDA, LLVM, CORE-MATH, and any function with `Inf`, `-Inf`, `NaN`, or `>10 ulp` / catastrophic errors like `sinh`, `pow`, Bessel `j0/j1/jn/y0/y1/yn`, `lgamma`, `tgamma`, `erf`, `erfc`, etc.).
     * **Cross-check Strike 3's `AuditGapClosure.lean` Pillar C** (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_nye_strike3_audit_gaps_qwen4/STRIKE3_RECEIPT.md` and `AuditGapClosure.lean` lines mentioning Zimmermann/glibc/CUDA/LLVM via `rg -n`): verify EVERY single ULP figure Strike 3 cited against the RAW T0 `glibc244.pdf` (and `navier-stokes-certificate-audit/CUDA.md`). Report exact `MATCH` vs `MISMATCH` vs `OMITTED_FROM_T0`!
     * Identify concrete, mathematically tight transfers to `Moissanite-Labs/kernels` (which GPU/CPU fp64/fp32 elementary functions are safe under `<=1.1 ulp` vs `<=3.1 ulp` vs `<=5.1 ulp` vs strictly banned in certified kernels, and what CORE-MATH / directed-rounding / 106-bit reference gates enforce soundness!).

3. **SOP-19 Bare-Operator Interposition & Receipt:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py` on a clean domain-stripped synthesis of BOTH the HF certificate schema and Zimmermann's `glibc244.pdf` worst-case ULP bounds -> save `LPI477_SOP19.json`.
   - Write a crisp, evidence-packed receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/LPI477_HF_CERT_AND_GLIBC244_RECEIPT.md`
   Include SHA-256 checksums of extracted files, full 80,670-file topology summary, exact `block_options.json`/`booking_rectangles.json`/`cells.json` numbers, exact Zimmermann `glibc244.pdf` table verification vs Strike 3 `AuditGapClosure.lean`, and concrete transfers to `Foundation-0/continuum` and `Moissanite-Labs/kernels`.
   Do not modify git-tracked files outside the scratch directory.
