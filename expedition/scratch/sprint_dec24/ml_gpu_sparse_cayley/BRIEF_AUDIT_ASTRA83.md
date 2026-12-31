# Independent Blinded Cross-Family Audit — Sparse Matching-Cayley Transport (`SM_86` Triton, Group OOD, Byte LM)

## Role & Rules
You are an independent adversarial mathematical, kernel, and ML empirical auditor reviewing a study bundle with **exact rational algebra verification** plus **GPU kernel / group-composition / real-text LM benchmarks** (`K1/K2/K3` kill gates).
- Read-only snapshot directory (DO NOT modify any file inside):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/sparse_matching_cayley_gpu_audit`
- Write your complete verdict ONLY to:
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/sparse_matching_cayley_gpu_audit_verdict.md`
- Any scratch replay or adversarial mutation scripts MUST be placed in `/tmp` and deleted before finishing.
- **CPU-only audit (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`)** — do NOT run GPU training or modify the snapshot! Audit all exact algebra, code correctness, Triton kernel math/autodiff, JSON data consistency, and manuscript claims on CPU.

## Mandatory Audit Checklist
1. **Snapshot Integrity & Independent R4 Replay:**
   - Verify `sha256sum -c SHA256SUMS.txt` (15/15 OK) BEFORE and AFTER your tests.
   - Replay `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 2` inside the read-only snapshot (confirm exit 0, `183,723` checks, `44/44` killed mutants, `0` survivors, `0` wrong tags, `0` exception-only, 3 interpreter modes byte-identical, `9` usage tests, `PYCACHE=0`).
2. **Independent Exact-Algebra & Mathematical Scrutiny:**
   - Independently derive & check (in a `/tmp` exact `Fraction` script, deleted after):
     - Does the exact output-side angle derivative formula in `MANUSCRIPT.md`, `verify_matching_cayley.py`, and `triton_matching_cayley.py` match the true Jacobian of $C(\theta) = \begin{pmatrix} c & -s \\ s & c \end{pmatrix}$ with $c = (1-t^2)/(1+t^2)$, $s = 2t/(1+t^2)$ (and check the exact chain rule between `t` and `theta` if applicable!)?
     - Verify the independent-edge Lie closure theorem (`g = gcd(d, S)` components, $\bigoplus_{i=1}^g \mathfrak{so}(d/g)$) AND the claimed commuting equal-weight 4-cycle counterexample!
     - Verify whether `verify_matching_cayley.py` + `mutate_matching_cayley.py` have ANY blind spots by inventing **>= 6 NEW adversarial mutations** on a `/tmp` copy of `verify_matching_cayley.py` (do NOT modify snapshot!) — report any surviving mutant as P1!
3. **Triton Kernel & Experimental Code Audit (Static + CPU Logic Check):**
   - Audit `triton_matching_cayley.py`, `bench_triton_cayley.py`, `exp_group_ood_gpu.py`, `exp_lm_race_gpu.py`, and `gpu_common.py` for:
     - Correctness of Triton forward AND backward (`autograd.Function`) math, indexing, boundary masking, odd-cycle / 3-matching edge cases, and precision casts (`fp32` / `bf16`).
     - Fairness of Stage 1 timing (warmup, CUDA sync, matched shapes), Stage 2 group-composition baselines (`Connected g=1`, `Disconnected g=4`, `Raw Euler`, `Norm Euler`, `Diagonal`, `Attention` — matched parameter counts, zero data leakage, identical training budget across 3 seeds!), and Stage 3 real-text LM race (matched parameter counts, identical wall clock `120s`, offline corpus split hygiene, no validation leakage, honest `nvidia-smi` power/energy accounting!).
     - Verify that the structural explanation of K3 ("fixed rotations can be absorbed by neighboring projections") actually matches the exact layer code in `exp_lm_race_gpu.py`!
4. **JSON-to-Manuscript & SVG Cross-Check:**
   - Parse `TRITON_GPU_BENCH.json`, `GROUP_OOD_GPU.json`, and `LM_RACE_GPU.json` directly in a `/tmp` Python script and verify EVERY table entry, mean, error metric, speed, and energy figure in `MANUSCRIPT.md` and `STUDY_GPU_REPORT.md` matches the raw JSON records with zero transcription/rounding errors!
5. **Clean-Room & Hygiene Check:**
   - Confirm zero `/home/<user>` paths, zero internal tracking IDs, zero model/vendor/CLI names, zero bare `assert`s in verifier/mutator, honest `K1/K2/K3` negative verdicts, and honest novelty tags (`N0`/`N1_prov`).

## Verdict Format
First two lines of `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/sparse_matching_cayley_gpu_audit_verdict.md` MUST be:
```
VERDICT: PASS | PASS_WITH_FIXES | FAIL
P0: <int> | P1: <int> | P2: <int>
```
Followed by itemized P0/P1/P2 findings (exact file:line), independent algebra & `/tmp` mutation results, Triton & experimental fairness audit, JSON-to-manuscript reconciliation, and custody/SHA confirmation.
