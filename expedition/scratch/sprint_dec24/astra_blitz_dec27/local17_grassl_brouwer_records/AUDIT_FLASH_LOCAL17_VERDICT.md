# AUDIT FLASH — LOCAL17 Verdict (Independent Blinded Verification)

Target: `deliverable/` — Brouwer lower bounds A(57,10,8)>=2916, A(60,10,8)>=3149
Auditor: independent adversarial pass; sandbox `$HOME/.cache/aletheia-snaps/audit_brouwer_d10/` (created, used, destroyed).
Env: `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`. Source `deliverable/` never modified.

## 7-Point Checklist

| # | Check | Result | Evidence |
|---|-------|--------|----------|
| 1 | Archive & checksum integrity | PASS | `sha256sum -c SHA256SUMS` 20/20 OK (RC=0) in sandbox copy; tar.gz extraction byte-identical (`diff -r` clean); 0 `.lake`/`__pycache__`/`.pyc`/`.o`/`.html` in deliverable |
| 2 | Independent zero-shared-code pairwise audit | PASS | Fresh verifier (written from scratch): code57 = 2,916 distinct weight-8 words, 4,250,070 pairs, min dist exactly 10; code60 = 3,149 distinct weight-8 words, 4,956,526 pairs, min dist exactly 10; total 9,206,596 pairs. oracle_a/oracle_b RC=0 under `-I -B`, `-I -O -B`, `-I -B -W error`; all three verifiers reject a bit-flipped corruption (RC=1) |
| 3 | Lean 4.37.1 clean rebuild + fresh kernel check | PASS | `lean-toolchain` = `leanprover/lean4:v4.37.1`; sole import `Init`; 0 `sorry`, 0 `axiom`; `lake build --wfail` RC=0; `#print axioms` reports "does not depend on any axioms" for N57.certified, A57_10_8, N60.certified, A60_10_8 (and all helpers); `lake env $HOME/.local/bin/leanchecker --fresh -v Records` RC=0 (~5 min real replay) |
| 4 | Honest scope | PASS | README states published baselines (2,905 / 3,146), upper bounds (5,187 / 6,697), gains (+11 / +3), and explicitly leaves both maximum sizes open |
| 5 | External prose & hygiene gate | PASS | `verify_apros_gate.py README.md --dupes --strict`: 0 failures, 0 warnings (RC=0); scan of all deliverable files for `/home/`, `/Users/`, `LOCAL17`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`, secrets: 0 hits |
| 6 | Clean teardown | PASS | Sandbox `chmod -R u+w` then fully deleted (verified absent); source `deliverable/` re-verified: `sha256sum -c SHA256SUMS` RC=0, untouched |
| 7 | Verdict receipt | PASS | This file |

## Verdict: 7/7 PASS

- Exact counts: A(57,10,8) >= 2,916 (4,250,070 pairs, 479,807 at distance 10); A(60,10,8) >= 3,149 (4,956,526 pairs, 496,226 at distance 10); total 9,206,596 pairs, minimum distance exactly 10 in both codes, all words distinct weight-8.
- SHA-256 of `deliverable/SHA256SUMS`: `ed8d17859e41408d7d7ad9b62c6bd1d3e5846b625b960f7ac48b3909aede3e53`
- SHA-256 of `coding-tables-exact-lower-bounds.tar.gz`: `4bbf9ef133469f196777ca5da907783f10d77c70bfc0fad0225d621cb9959a17` (contents byte-identical to deliverable)
- Defects found: none.
- Note: distance histograms from my independent verifier match the submission's `data/spectrum.txt` exactly (479807/759091/1864022/1147150 and 496226/853771/2182484/1424045).
