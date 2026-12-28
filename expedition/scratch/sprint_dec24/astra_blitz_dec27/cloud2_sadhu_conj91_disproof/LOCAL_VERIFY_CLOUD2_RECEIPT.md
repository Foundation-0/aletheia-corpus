# Local verification receipt: Cloud2 Sadhu Conjecture 9.1 disproof

Date: 2026-12-27. Verifier: independent local session (CPU-only: CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE=1, OMP_NUM_THREADS=2). Source document CLOUD2_OPEN_CONJECTURE_OUT.md was read only, never modified (size 33164 bytes, mtime unchanged).

## VERDICT: PASS

Every mandatory check passed. No mismatch was found at any step.

## 1. Extraction

- Lean source extracted byte-exact by script from the source report's fenced block: deliverable/lean/Zarankiewicz.lean (10814 bytes, 331 lines), plus minimal lakefile.toml and lean-toolchain (leanprover/lean4:v4.37.1).
- Python verifier extracted byte-exact: deliverable/python/verify.py (5415 bytes, 181 lines).
- Static audits: exactly one import (`Init`); 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`. Python AST: 0 bare asserts, 0 float constants, 0 true divisions in both Python files. No fixes were required.

## 2. Lean 4.37.1 fresh build and kernel check

- Fresh build in [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/verify_cloud2_sadhu/ (since removed): `lake build --wfail` exit 0, "Build completed successfully (5 jobs)". Toolchain commit 6be762c4573d467cf3159beda61a8e74cc269a36 matches the source report's claim.
- Theorem count: 23 named theorems (eraseDeg, addTotal, singleCol, doubleCount, liftBound, scCons, scNil, oneRow, truncBound, middle, sixLimit, localSix, roundRow, cost, upper, seed_ok, extra_ok, combine, lower, exactValue, designs, refutation, small_ok).
- `#print axioms` run on ALL 23 theorems (via a generated Audit.lean, exit 0): every theorem depends only on a subset of [propext, Classical.choice, Quot.sound]. No sorryAx, no custom axioms. The three embedded `#print axioms` outputs (exactValue, designs, refutation) match the source report byte-for-byte.
- `$HOME/.local/bin/leanchecker --fresh Zarankiewicz` (under `lake env`): RC=0. Verbose mode prints "replaying Zarankiewicz with --fresh". Negative control: `--fresh` on a nonexistent module exits 1 ("Could not find any oleans"), proving the checker is not a no-op. `--fresh Init` exits 0.
- Note: the elan proxy for leanchecker hangs when invoked outside a lake project (no LEAN_PATH); inside the project via `lake env` it works. This is an environment quirk, not a verification failure.

## 3. Dual zero-shared-code Python verification

- Extracted verifier verify.py, all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`): RC=0 each, output identical to the source report's claimed output ("25 3 123 122 121 / 61 6 303 302 301 / 97 9 483 482 481 / verified").
- Independent oracle deliverable/python/independent_oracle.py (written from scratch, zero shared code: set-based columns, direct subset-enumeration triple counting, own row-permutation extension generator, own deterministic exact-cover design search), all 3 modes: RC=0 each, "INDEPENDENT ORACLE: ALL CHECKS PASSED".
- Oracle receipts: j=0 witness 61 columns / 301 ones / max triple multiplicity exactly 5 (no K(3,6)); j=1,2,3: 97/133/169 columns, 481/661/841 ones, max triple multiplicity exactly 8/11/14; symmetric witness 25 columns / 119 ones / max multiplicity 2; upper bound argument re-derived for q=0..25 (weight inequality, supporting inequality with equality exactly at k in {4,5,6}, pair budget floor(16*lambda/3)=10+16q, identity E <= 122+180q, unique equality profile (5,18+36q,2), mod-3 row obstruction forcing E <= 121+180q); specific 302 exclusion (unique profile (5,54,2), no row-link solution with c in {1,2}); Conjecture 9.1 arithmetic (m=10, s=3, t=6, lambda=5, T=150, c=89, c mod 3 = 2, 1 <= 89 <= 90, Rom(10,61)=303, conjectured 302, proven 301); independent design existence (oracle's own search found two disjoint S(3,4,10), giving a simple 3-(10,4,2) and complement simple 3-(10,4,5), 150 blocks, distinct from the source report's construction).

## 4. Adversarial hypothesis audit

- Primary source confirmed to exist: arXiv:2608.07607v2 (19 Nov 2026), Discrete Mathematics 350 (2027) 115552, doi:10.1016/j.disc.2026.115552. Theorem A and Theorem B texts fetched and matched against the source report's quotes.
- Conjecture 9.1 full primary text was NOT directly fetchable (retrieval tool truncates at ~33k characters, before section 9); its statement was confirmed via three independent secondary renderings, all agreeing with the source report's quote (tightness of Theorem B's bound for every c congruent to (s+1)/2 mod s in range, provided the design exists).
- All quoted hypotheses of Theorem A, Theorem B, Conjecture 9.1 hold at (10, 61, 3, 6): s=3 odd, t=6, m=10 >= s+2, T=150 integral, c=89 in [1, 90], c mod 3 = 2, d=3, sigma(2)=2 with 1 <= 2 < 3, mu=0 with m*mu=0 != 6, simple 3-(10,4,5) design exists (kernel-verified in Lean and independently constructed by the oracle). Same for the symmetric case (10, 25, 3, 3) with c=35, T=60.
- Audit verdict: the counterexample is VALID under the strict simple-design interpretation for the 10x61 and 10x25 cases. Confirmed caveat (also flagged by the source report itself): for family members j >= 1, lambda >= 8, and a simple 3-(10,4,lambda) design cannot exist (30*lambda > 210 quadruples), so those members refute the conjecture only under a repeated-block design reading. Worldwide priority remains unestablished (bibliographic question).

## 5. Packaging

- deliverable/README.md, FINDINGS.md, REPORT.md written per the apros skill; `verify_apros_gate.py <file> --dupes --strict` on all three: PASS, summary "0 failure(s), 0 warning(s)" (0/0 on all 3 docs). Zero internal IDs, zero host home paths, zero em dashes, zero AI model/vendor/CLI names (interpretation: no AI-tooling provenance names; mathematical toolchain names such as Lean and Python appear only as subject matter and inside fenced repro commands).
- deliverable/SHA256SUMS generated over all 8 files; `sha256sum -c SHA256SUMS`: 8/8 OK, re-verified after all test runs. Zero .lake/, __pycache__/, .pyc, .o, .html entries.
- SHA256SUMS manifest hash (sha256sum of the manifest file itself): 2e91b1ce922d7df56e408d41dc14198bfacd97e8316e22cceecadbb5ecf44215
- Build directory [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/verify_cloud2_sadhu/ removed; scratch search directory removed.

## Final end-to-end re-verification (from the shipped deliverable files)

- Fresh `lake build --wfail` from a clean copy of deliverable/lean: RC=0.
- `leanchecker --fresh Zarankiewicz`: RC=0.
- verify.py and independent_oracle.py, each in all 3 modes, run from deliverable/python: all RC=0.
- SHA256SUMS re-checked after these runs: 8/8 OK (test runs wrote no files).

VERDICT: PASS
