# AUDIT FLASH — LOCAL14 Verdict: Rational S^3 Spherical Codes & Delsarte Certificates

- Auditor: independent adversarial audit (blind, zero-shared-code), `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`
- Object: `.../local14_spherical_codes_records/deliverable` (audited in a clean sandbox copy; source never modified)
- SHA-256 of `deliverable/SHA256SUMS`: `8215b7ebb9235b368d27a3275d2fd48e525dc0085a4f647a734ff681b75f72fd`

## 7-Point Checklist Result: 7/7 PASS

| # | Check | Result | Key evidence |
|---|-------|--------|--------------|
| 1 | Archive & checksum integrity | PASS | `sha256sum -c` RC=0, 14/14 OK in sandbox; 0 `.lake`/`__pycache__`/`.pyc`/`.o`/`.html` (15 files = 14 + SHA256SUMS) |
| 2 | Independent exact rational verification | PASS | Auditor-written `fractions.Fraction` verifier (no submission code): 112/112 exact unit norms (R=2415^2, 11^2, 134^2); max inner products exact over all 2,632 pairs (120+496+2016): `2288978/5832225`, `78/121`, `6953/8978` (=13906/17956), all reduced; 13/13 energy rows: exact 10^6*E <= upper < lower (strict gaps); 9/9 dual certs: exact price floors recomputed in Q(sqrt5), minorants hold, all 13 LP lower bounds `floor((N^2 A - N F8)/(2D))` match FINDINGS exactly; SOS factorization `d_j K_j = Sum w L L` verified on all 120x120 pairs x 5 degrees against auditor's own from-scratch 600-cell construction (120 vertices match; 24-cell subset even-class-only; covering identity H^2-11858Q verified) |
| 3 | Oracle modes & tamper rejection | PASS | `oracle_a.py`/`oracle_b.py` each RC=0 in `-I -B`, `-I -O -B`, `-I -B -W error`; stdout byte-identical across all 3 modes and across both oracles; 0 stderr bytes; external 1-coordinate perturbations in each block (16/32/64) rejected RC=1 by both oracles and by auditor verifier |
| 4 | Lean 4.37.1 clean rebuild + fresh kernel | PASS | `lean-toolchain` = `leanprover/lean4:v4.37.1`; sole import `Init` (no Mathlib); 0 `sorry`/`axiom`/`admit`/`unsafe`; `lake build --wfail` RC=0, 0 warnings; 24/24 `#print axioms` reports within {propext, Classical.choice, Quot.sound}; `lake env leanchecker --fresh -v Spherical` RC=0 (sanctioned invocation only) |
| 5 | Honest scope | PASS | FINDINGS.md: "There is no N1 or N2 table record here"; README.md: "unrestricted packing and design tables remain ahead"; 24-cell/600-cell subset baselines documented (23 mentions across the three docs) |
| 6 | External prose & hygiene gate | PASS | `verify_apros_gate.py README.md --dupes --strict`: PASS, 0 failures, 0 warnings; hygiene scan of all deliverable files for `/home/`, `/Users/`, `LOCAL14`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`, secrets: 0 hits |
| 7 | Clean teardown | PASS | Sandbox `chmod -R u+w` + `rm -rf`, confirmed absent; source re-verified `sha256sum -c` 14/14 OK RC=0, 0 build junk; end-to-end `./verify.sh` in sandbox RC=0 ("Fresh replay passed") |

## Defects found

None. No checksum mismatches, no build junk, no nonstandard axioms, no hygiene leaks, no overclaiming.
All exact rational claims (norms, 2,632 pairwise maxima, 13 energy gaps, 13 Delsarte LP bounds,
covering radius 5929/8978 > (3+sqrt5)/8) reproduced independently from first principles.

Verdict: 7/7 PASS — package cleared for repository publication.
