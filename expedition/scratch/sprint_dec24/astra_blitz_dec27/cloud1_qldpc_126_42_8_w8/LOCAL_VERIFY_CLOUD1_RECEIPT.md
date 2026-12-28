# Local verification receipt — Cloud #1 [[126, 42, 8]] weight-8 CSS qLDPC code

VERDICT: PASS

Date: 2026-12-27 19:29 UTC. CPU-only throughout (CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE=1, OMP_NUM_THREADS=2). Source record CLOUD1_QLDPC_RECORD_OUT.md was read only, never mutated (sha256 f219a7dd3c4f48a618858aa7233726c6d50f030c9f8d46bf52cc6a345a525e6f).

## Extraction fidelity

- deliverable/lean/Hunt.lean: byte-exact vs the record's Lean block (re-extraction diff clean).
- deliverable/python/verify.py: byte-exact vs the record's Python block (re-extraction diff clean).
- deliverable/data/HX.txt, HZ.txt: 42 x 126 binary matrices generated from the 16 exponents; match a third independent set-based construction.
- C++ source: the record contains NONE (its C++ run was in memory). deliverable/cpp/mitm_distance.cpp is a local independent re-implementation, not an extraction. Flagged in README/FINDINGS/REPORT.

## Lean 4.37.1 (commit 6be762c4573d467cf3159beda61a8e74cc269a36)

- Fresh build in [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/verify_cloud1_qldpc/: rm -rf .lake && lake build --wfail -> RC=0 (twice).
- Source scan: import Init ONLY; 0 sorry, 0 admit, 0 axiom, 0 native_decide.
- #print axioms on EVERY named theorem: commute [propext]; css none; groupCSS [propext]; certificate [propext, Classical.choice]. No sorryAx, no native_decide trust.
- leanchecker --fresh (via lake env, required for LEAN_PATH): RC=0 on two separate fresh builds. A bare invocation without LEAN_PATH fails to locate oleans; the lake env form is the working one.

## Exact oracle verification counts (all recomputed locally)

Extracted certifier python/verify.py (plain mode; it refuses -O by design): RC=0, output matches record exactly.

Independent Python oracle (zero shared code, built from the 16 exponents): RC=0 under -I -B, -I -O -B, -I -B -W error; all three outputs byte-identical (md5 b466428ebe71adce688254fed020fbc3); 0 bare asserts, 0 floats.

Independent C++17 MITM certifier: RC=0, 23/23 checks PASS.

Agreement across all verifiers, per side (H_Z certifies d_X, H_X certifies d_Z):
- n = 126; 42 checks per side; H_X H_Z^T = 0 mod 2 (1764 pairs, integer overlap histogram {0: 1302, 2: 462}, 0 odd).
- rank_F2(H_X) = rank_F2(H_Z) = 42, so k = 126 - 42 - 42 = 42.
- Max row weights (8, 8) (every row exactly 8); max column weights (3, 3); column distribution {3: 84, 2: 42} per matrix.
- 333502 subsets of size <= 3 enumerated per side, all syndromes distinct (0 collisions).
- 10009125 four-subsets tested per side, 0 matches against stored syndromes -> no nonzero kernel word of weight <= 7 on either side (d_X >= 8, d_Z >= 8).
- Explicit witnesses: L_X = {0,1,33,39,60,85,97,122}, L_Z = {0,2,4,57,62,64,116,118}; weight 8 each; H_Z L_X^T = 0, H_X L_Z^T = 0; rank([H_X;L_X]) = rank([H_Z;L_Z]) = 43 (nontrivial); L_X . L_Z = 1 (anticommute), intersection {0}. Hence d_X = d_Z = 8 exactly.

[[126, 42, 8]] EXACT_CERTIFIED locally: d_X = d_Z = 8, w = 8, q = 3, k = 42, kd^2/n = 64/3 = 21.333...

## Packaging gates

- apros gate (verify_apros_gate.py --dupes --strict) on README.md, FINDINGS.md, REPORT.md: 0 failures, 0 warnings on all three (0/0). No em dashes, no /home/ paths, no internal IDs, no @-mentions, no duplicate refs, no AI model/vendor names; honest qualification vs [[128,20,12]] kd^2/n = 22.5 included in all three docs.
- SHA256SUMS: 21 files, sha256sum -c -> 21/21 OK, 0 failures. No .lake/, __pycache__/, .pyc, .o, .html anywhere in deliverable/.
- SHA256SUMS manifest hash: 55efda3e480ff071e123d81848b04ff5a5682ee8809c0ac0b64fb66b44c0d348

## Qualifications carried forward

- Improves the checked weight-8 [[126,42,7]] entry at same n, k, w (kd^2/n 16.33 -> 21.33); does NOT beat [[128,20,12]] at 22.5; worldwide novelty not established.
- Lean proves algebra, orthogonality, weights, ranks, witnesses; the exhaustive distance lower bound rests on the three agreeing program runs, not on a formalized enumeration.
- The record's own weight-4 decoder experiment favored the older d=7 code (52164 vs 57897 failures); no stochastic decoder advantage is claimed.

## Cleanup

Temporary build directory [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/verify_cloud1_qldpc/ removed after verification. No processes left running by this verification.
