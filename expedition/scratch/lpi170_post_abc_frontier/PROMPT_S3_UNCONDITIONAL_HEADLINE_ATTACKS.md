# S3 — Unconditional Frontier Number-Theory Attacks Directly from the Internal Post-`abc` Engine

Stop treating `abc` as an external black box that only gives *conditional* corollaries. Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo` (and our `studies/abc-improved/`), there is an **UNCONDITIONAL** machine built from:
- Prime-power Haar digit filtrations (`HasFullNorm.inner_digitPoint_info`, $d\mu/\mu$),
- Finite-profile Strassen duality (`rel_of_forall_lt`),
- Cantor diagonalization (`+1/4 mod 1` + sorting network / diagonal rigidity),
- CAT(0) 4-point thin-cycle curvature → Gaussian log-volume scaling & Gibbs–Legendre duality.

**Ambitious Mandate (SOP-27 Future-Back Inversion + Exact Verification):**
1. **Survey What Classical Number Theory Assumed Needed Heavy Machinery:**
   Inspect the unconditional core lemmas in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo` (keep file reads bounded `<=500L` per slice!). Map which **currently OPEN** headline problems in number theory / Diophantine geometry / additive-multiplicative combinatorics can be attacked **UNCONDITIONALLY** (or given completely new effective structural reductions!) directly by this internal engine:
   - Candidate targets to evaluate honestly & ruthlessly:
     (a) **Skolem Problem / Linear Recurrence Zeros** (effective zero-multiplicity / decidability beyond order 4),
     (b) **Lehmer's Conjecture on Mahler Measure** (digit-profile / log-volume rigidity on cyclotomic vs non-cyclotomic algebraic integers),
     (c) **Grimm's Conjecture / Brocard–Ramanujan ($n!+1=m^2$) / Pillai's Conjecture / Hall's Conjecture ($|x^3-y^2| \gg x^{1/2-\varepsilon}$)**,
     (d) **Open Erdős Problems** (e.g., from `formal-conjectures` / `atlas-lean` — radical/smooth/powerful/prime-gap problems that don't require the full `abc` conjecture, only the Strassen+diagonal filtration engine!),
     (e) **Effective $S$-unit / Thue / Catalan-type equations** with dramatically simpler symbolic proofs.
2. **Select the #1 Highest-Leverage Target & Execute a Real Proof Strike:**
   - Do NOT settle for a wishlist! Pick the single strongest open or deep target where the internal engine actually bites.
   - Build an exact-arithmetic Python oracle (`fractions.Fraction` / `int` / `math.isqrt`, ZERO bare `assert`s, `3× R4` compatible: `-I -B`, `-I -O -B`, `-I -B -W error`) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/s3_exact_oracle.py` to test the exact mechanism + matched negative controls + counterexample search.
   - Formalize the resulting **new theorem** (unconditional breakthrough, sharp unconditional sub-case, or exact structural reduction theorem) in Lean 4 at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S3_HeadlineAttack.lean` and kernel-verify (`lean` + `leanchecker -v` + `#print axioms`)!

Lean v4.36.0 toolchain recipe (if compiling Lean):
  BASE="$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"
  PKG_PATHS=$(printf "%s:" "$BASE"/.lake/packages/*/.lake/build/lib/lean)
  export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
  OUT="/tmp/lpi170_s3_olean"; rm -rf "$OUT" && mkdir -p "$OUT"
  export LEAN_PATH="$OUT:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"
  Compile via "$LEAN_SYSROOT/bin/lean" -o "$OUT/<Mod>.olean" <file.lean> and verify via "$LEAN_SYSROOT/bin/leanchecker" -v <Mod>.
  Clean up "$OUT" when finished. ZERO sorry/admit/axiom/native_decide/unsafe; ONLY [propext, Classical.choice, Quot.sound].

**Outputs (MUST WRITE ALL):**
- Full report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S3_HEADLINE_REPORT.md`
- Compact summary (`<= 25 lines`!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S3_SUMMARY.md`
- Exact-Q oracle: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/s3_exact_oracle.py`
- Verified Lean file: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S3_HeadlineAttack.lean`
Do NOT push or modify any git repository.
