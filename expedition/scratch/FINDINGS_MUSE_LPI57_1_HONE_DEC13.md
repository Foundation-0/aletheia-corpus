# Receipt — PR https://github.com/Moissanite-Labs/hone/pull/18 | HEAD 1401072d7adacd950b43b7a06a96c8d5dbdafdea

- Repo: Moissanite-Labs/hone (shallow clone, deleted after bundle verify)
- Branch: feat/episodic-origin-epoch-carry-certs
- HEAD: 1401072d7adacd950b43b7a06a96c8d5dbdafdea (unsquashed audit fix on ff624c69, main a52a8a5)
- Bundle: scratch/hone-episodic-origin-epoch-carry.bundle
- Bundle SHA-256: b5f32118c2d8bb65a93cd632c520461aeb6bf30b007b30f6e5f431510e41f2f8
- Bundle verify: okay (RC=0); PR body: scratch/PR_BODY_LPI57_1_HONE_DEC13.md

Gate 1 (origin): naive gain 1000/1 at origin, 1000000/1001 at 1e-6 (>=500x);
Morozov tau=3/50, gain_sq<=2500/9, Lipschitz<=50/3, Cayley gain 8/13;
328 vanishing episodes: flips 328->0 (100% >= 90%), retention 0/328->328/328;
high band 240 episodes: naive 240 = reg 240 (0 regression).
Gate 2 (epoch/binding): FWHT rows 56, pairs 644 orthogonal (0 cross-talk),
isometry vectors 28 exact; doorbell stale rejected 63/63, fresh 1/1;
EMA decay age8 = 6561/65536; Gaussian-witness ratio 23/8 != 1.
Gate 3 (carry): lambda=1/2, delta=1/2, bound 2/1, steps 129;
continuous credit 1/2^32, 1/2^64, 1/2^128 all nonzero;
chunk-truncated (L=20) credit exactly 0 at 32/64/128.
Mutants: 72 killed / 72, false accepts 0 (16 stale, 16 non-iso, 16 unstable,
8 origin blowup, 16 off-by-one horizon).

Lean: 40/40 theorems in EpisodicCerts print "does not depend on any axioms"
(incl. rational carry stability & 32/64/128 truncation); lake build & leanchecker --fresh RC=0.
C11: exact U256 carry + real verifier/bench predicates; -O3 251M/s (--bench 260M/s);
ASan/UBSan clean; cert byte-identical Python vs C vs ASan.
Python parity: -I -B, -I -O -B, -I -B -W error all byte-identical.
certificate.json SHA-256: e77e71288bca32cedd7ea431564f53d9dcc0d35f9b54910716c7fa1a542d0918
check.sh: ALL CHECKS PASSED (54s); audit-check PASS; CI 1/1 green. Clones deleted.
