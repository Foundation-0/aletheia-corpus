# Conductive networks, Elmore delay and stationary SRAM energy
https://github.com/Foundation-0/silic0n/pull/8 — open, mergeable, no GitHub checks reported.
Branch feat/conductive-medium-elmore-sram-certs from 8e8c034.
Verified origin and PR head 54676e6e0a58b4b418da7e1929f0cbc69b2ad3a2.
All 11 new files are under studies/conductive-medium-elmore-sram-certs/.
Lean 4.36.0 Init only, 97 universal theorems, all dependency lists empty.
lake build and leanchecker --fresh ConductiveElmoreCert both RC 0, peak replay RSS 144996 KiB.
Python 3 modes and C11 optimized plus ASan/UBSan agreed byte for byte on 177 rows.
Optimized C measured 16246431 valid row checks/s excluding parsing and mutations.
1564 mutants across 77 classes, zero accepted. Each reader rejected 11 additional files.
SHA-256 f8b931e375e16f02c60dcce70816353ae118a5fe18828fcb7545b3c41f6da3aa
Energy bound is ≥ K, strict iff either premise has slack. Modeled ratios include 8 and 32/3.
First winning lengths are 5 against bare A and 3 against A+B at alpha=3, B=12.
Near balance at 2^27 gives exact shunt numerator 1 and volatile binary64 difference 0.
Safety, host hygiene and Lean audit PASS, zero findings. Local check.sh RC 0.
Removed temporary checkout after remote verification.
