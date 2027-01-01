# Inference Graph Ratchet Receipt
Status: [FINAL_SEAL] exact-algebra release artifacts sealed; no deployment promotion.
Scope: stdlib `int`/`Fraction` only; NO_FORCED_LINK for GPU time, memory, perplexity, accuracy, or trained weights.
Ratchet: 22,060 checks PASS; full 2x2/3x3/block gate; 19,683 independent 3x3 differential cases.
Dwell: expansive exactly 4..17; safe 1..3 and all k>=18 by exact rational tail bounds; forward null PASS.
Feedback: B=129/512<C=2; one-shot/persistent/greedy L=64..512 PASS; matched unguarded breach step 2.
Graph: 76,519 declared read-gate cases; 65,536 words; 5,913 permutations; 120 direct overflow restores.
Repairs: rest-point overflow fail-closed; materialized iterator; T−1 spec-aligned edges with `v < end` replay PASS.
Seam: 510/510 clean accepts; 3,564/3,570 corruption rejections with six documented zero-residual no-op accepts; 0 false accepts.
Boundary: self-consistent reduced-modulus collisions accept; safety rests only on checked full-modulus injectivity (0/16,383 collisions).
Shells: exact lookup and scrambled nulls PASS through 16,384; excess-repeat and colliding-pair metrics reported separately.
Oracle: zero shared project code; 1,153,915 exact checks; 87 matched nulls; zero bare asserts and zero float constants.
Parity: all three scripts pass `-I -B`, `-I -O -B`, `-I -B -W error`; byte-identical stdout, 0 B stderr, PYCACHE=0.
Ratchet stdout SHA-256: 6fc7b8bf96ba8452e57eb4b0513a5a1d544f4d96f7ec7066e61992e3d9750efb.
Graph stdout SHA-256: 6ad3e4703205af40aedd47fcda5889ccdc49a1a55b7c6572b926df4225c5f6fe.
Oracle stdout SHA-256: 9301750faf2e525deaac5139b6329bba02396e751d28c2c4ba0c62e499ed2bc7.
SOP27: T1–T4 false-bedrock sieve and proof hypotheses recorded in SOP27_WHY_PEEL_INFERENCE_RATCHET.md.
Manifest: SHA256SUMS.txt covers all seven release artifacts; `sha256sum -c` PASS.
Seal: adversarial findings repaired or explicitly bounded; no unmeasured hardware or quality claim is made or implied.
