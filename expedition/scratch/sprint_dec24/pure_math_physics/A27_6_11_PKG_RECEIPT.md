# A27_6_11 package receipt

Theorem: A(27,6,11) <= 65719 for binary constant-weight codes (length 27, weight 11, minimum Hamming distance 6).
Deficit: at M = 65720 the necessary integer-variance inequality fails by exactly 531063658125/1156 > 0; every size in [65720, 66079] fails directly and the dual LP ceiling 66079 excludes all larger sizes.
Gain: improves the cited table value 66078 by 359 and the earlier projection bound 65756 (reproduced at t = 0) by 37.
Multiplier: t = 19/68 is the unique global minimizer of H(t) = 800/86411 (tied at j = 1,2, slopes of opposite sign); a scan of all 7807 reduced p/q in [0,1] with q <= 160 certifies no bound below 65719 (48 ties, worst 65798 at t = 1).

Bundle: pure_math_physics/a27_6_11_exact_record/ containing verify_a27_6_11.py, independent_checks.py, mutate_a27_6_11.py, run_r4.py, A27_6_11.lean, MANUSCRIPT.md, README.md, a27_6_11_certificates.json, R4_RECEIPT.json, SHA256SUMS.txt.
Independence: independent_checks.py shares 0 defs and 0 lines of >= 30 chars with verify_a27_6_11.py and uses 0 rational-library objects; the decisive inequality is decided as 1156 x floor side vs 1156 x bound side in pure int arithmetic, difference exactly 531063658125.
Mutations: 50 planted (logic 22, data 13, boundary 9, prose 4, refusal 2); 50 killed by genuine semantic checks, 0 survivors, 0 crash kills.
Lean: A27_6_11.lean is standalone zero-Mathlib with 15 theorems by kernel decide; `lean` RC=0 in about 1.4 s (< 15 s); 0 sorry/0 axiom tokens; all 15 #print axioms report no axioms; `leanchecker --fresh` RC=0 (39.5 s wall, dominated by re-checking Init), run in a throwaway lake project on lean-toolchain v4.37.1.
R4: `run_r4.py --write` then `--check` both PASS; 3 modes x 3 scripts give byte-identical stdout, empty stderr, exit 0; 12 bad-argument probes all refused with exit 2; `--check` also verified PASS on a chmod a-w read-only copy.
SHA256SUMS.txt: `sha256sum -c` OK for all 8 listed files; digest of SHA256SUMS.txt itself is e522f0cd7c28e99c3482111135c94444fab3d6637d048b25a1fdfdfa5f48905c.
Certificates: a27_6_11_certificates.json sha256 72eed05b9d6da42d6b4418b7874c4b43eb4d0e01715bf419f36547a6b7c3a5d1 (matches the digest printed by the verifier).
apros: `verify_apros_gate.py --dupes --strict MANUSCRIPT.md README.md` reports 0 failures, 0 warnings.
PYCACHE=0: no __pycache__ directory and no .pyc file anywhere in the bundle after all runs.
