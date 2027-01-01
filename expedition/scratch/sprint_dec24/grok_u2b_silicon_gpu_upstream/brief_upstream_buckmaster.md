# Brief: `upstream-buckmaster-patcher` — Swarm V (Ready-to-Submit Upstream Contributions to `tristanbuckmaster/*`)

## Mission
Prepare clean, surgical, zero-bloat, **100% verified upstream contributions** for ALL THREE active `tristanbuckmaster/*` WIP repositories (exact live state `2027-01-01`: ZERO competing PRs exist for any of these!):
1. **`tristanbuckmaster/navier-stokes`** (11 open issues incl. `#26, #27, #28, #29`, 1 open PR `#4`):
   - **Contribution A (Issue `#26`):** Verify and finalize the minimal, exact comparator wiring patch for the 8 unchecked theorems + `CellLayerChallenge.lean` against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_buckmaster_glibc_rudd/buckmaster/navier-stokes` (inspect Swarm J's `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_u1_mhd_mechanism_a/ISSUE26_COMPARATOR_WIRING_SPEC.md` and verify every single filename, line number, and Lean identifier directly against the repo!).
   - **Contribution B (Issues `#27`, `#28`, `#29`):** Audit the exact Lean & paper lines cited in `#27` (`small_third` vs `(7.27)` / `eps <= 1`), `#28` (`target`/`targetGap` vs `ell_bar`), and `#29` (`modelLabels` Nov 20 patch 3 / Prop. B.14) against our local mirror! Produce exact verified diagnostic notes + minimal Lean/doc patch diffs wherever a clean fix exists!
2. **`tristanbuckmaster/navier-stokes-certificate-audit`** (0 issues, 0 PRs):
   - **Contribution C (`Kernel.lean:336,347` `open_` past `|x|>2^{20}`):** Inspect the exact lines of `Kernel.lean` (and `CUDA.md` / `residue_product.py`) in our local mirror! Build a clean, self-contained **Payne–Hanek exact range-reduction bridge** + **certified complex quotient (`2.00u` vs `2.1u`)** + **`residue_product.py` aligned-modulus (`B>=131`) & Theorem-C tail audit**!
   - **Contribution D (`CUDA.md` 24 bound cuBLAS lines & `glibc244` Table-3 libm bounds):** Produce a concise, line-anchored technical audit & reference patch fixing the unaligned cuBLAS modulus sites and verifying `K_BLOCK_MAX = 131056` for Xeon AMX-INT8 `tdpbssd`!
3. **`tristanbuckmaster/navier-stokes-certificate-julia`** (0 issues, 0 PRs, pushed `2027-01-01T04:43:52Z`, currently status-only):
   - **Contribution E (`SymmetricOzakiSchur.jl` + Reference Audit):** Since `navier-stokes-certificate-julia` is currently status-only (`513 of 866 conditions`), write a clean, standalone, well-documented Julia module (or verified Python+Julia reference spec if `julia` binary is checked) implementing **Stage-13 Symmetric `21`-`dgemm` Ozaki `AA^T`** (vs `36` general `AB`, `1.71x` speedup, exact `< 2^52` mantissa-overflow bound) + **aligned CRT-RNS & Theorem-C tail bound** + **reproducible FP64 inertia-flip counterexample witness** (`-2 -> +1` and `+2 -> -1`), suitable as an upstream Issue/PR contribution!

## Concrete Deliverables (in `$WORKDIR/upstream_patches/`)
- `01_navier_stokes_issue26_27_28_29/` (exact unified diffs + verified line anchors + test scripts)
- `02_cert_audit_kernel_residue_cuda/` (exact diffs/modules for `Kernel.lean`, `residue_product.py`, `CUDA.md`)
- `03_cert_julia_stage13_ozaki/` (`SymmetricOzakiSchur.jl` + independent Python exact `fractions.Fraction` oracle verifying every constant & FP64 inertia-flip!)
- **ZERO** internal codenames, ZERO `/home/` paths, ZERO vendor/CLI names anywhere in deliverables — write like a respectful peer mathematician/engineer!
