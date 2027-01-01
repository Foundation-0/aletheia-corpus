# Strike 1 · Stage 13 · 31 December 2026 T0
**Verdict — conditional method and synthetic checks PASS. Independent certificate NOT YET.**
Julia remains 328/866 and Stage 13 remains 0/64. J/STATUS.md:243–259 says only constructed data reached elimination.
J is navier-stokes-certificate-julia. P is navier-stokes/certificate/nsorbit at 04d6f97e4a3092e2ab0f210a319eb97b551068ee.
No 1.4 TB HF download, original failed matrix, Julia trial code, run margin or observed integer b. The trial cause remains unknown.
P/checks/clauses.py:18–23,810–823,906–914 and P/count/count.py:152–184 give 48 parameters, a 96-square global leaf and front bounds.
P/elimination/factor.py:650–671,1178–1193 uses 65,536 for a pass default and dense pivot cap. It is not a common front order.
P/count/tree_stage.py:26,312–319 and P/count/assembly.py:23–26,150–158 set the initial 1e-19 shift and check residuals.
P/assembly/final_system.py:589–617 counts real signed losses, doubling complex signs. P/count/count.py:50–67 demands n_neg = b.
P/checks/free_count.py:78–89 and P/final.py:256–257 require b = 48 + real_global + block_zero + 2 complex_ports with zero copies.
The core result bounds nonpositive dimension and proves a coercive lift. Strict negative index b needs a shift or additional evidence.
The rational box solver handles independent slaved entry intervals with fixed cross terms and free diagonal uncertainty.
Three synthetic 111-square families have b=51 and inertia (+,−,0)=(60,51,0). Natural interval LDL fails in 3/3.
Each verifier rejected 12/12 planted controls. A separate four-coordinate example defeats every tested-form row weighting by proof.
Lean 4.37.1 Init only, no custom axioms or proof holes. K-06 guard used for each build and replay. Temporary build removed.
Clean repeat lean -o RC=0, 1.068908235 s. [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh Stage13EliminationCert RC=0, 41.408162069 s.
Stage13EliminationCert.lean SHA-256 365e5250fc54fc96a7e384b170e3736c55f17ee7556ccdb9d24d399aa71d8388
verify_stage13_cert.py SHA-256 b0c5a4238c1bc05295d4b4db651e55f144fcaa1825caa3d3461aace20f84c9e5
verify_stage13_independent.py SHA-256 aba37ae32058afbf70b7956f5f0663107efd1d16e315bf9cad1bf2646af33a7a
Both scripts passed -I -B, -I -O -B and -I -B -W error. Six RC=0 results, empty stderr, byte-identical 261-byte stdout.
Stdout SHA-256 1a12fd80ad37c44587dbdf279e7b602d35882af258723a6896997d2b6067dc8d
STAGE13_DEEP_SOLVE.md contains proofs, limitations, source excerpts, costs and the Stage 6–14 plan. Check with sha256sum -c SHA256SUMS.txt.
