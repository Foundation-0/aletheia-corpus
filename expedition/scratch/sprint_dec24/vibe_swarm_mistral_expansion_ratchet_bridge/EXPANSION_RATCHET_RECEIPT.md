# EXPANSION_RATCHET_RECEIPT — [FINAL_SEAL]
- Role: independent exact oracle / falsifier / final sealer. UTC 2026-12-31T23:57Z.
- Scripts (pure stdlib int/Fraction, 0 bare asserts, 0 floats, PYCACHE=0):
  verify_expansion_ratchet_independent.py (ORACLE 21/21), verify_expansion_ratchet_attacks.py
  (PEER ATTACK 26/26, 0 shared code), verify_expansion_ratchet_sim.py (peer 92/92),
  verify_expansion_ratchet_theory.py (peer 18/18).
- 3-mode parity (-I -B / -I -O -B / -I -B -W error) ALL 4 scripts at seal time:
  rc=0, stdout byte-identical, stderr 0 B, no __pycache__. sim recorded output == fresh run.
- Oracle: det(I-A^T A)=(1-r1^2)(1-r2^2)-S^2 EXACT (proven); ceiling S^2<(1-r1^2)(1-r2^2)
  iff |r_i|<1 (det>0 alone insufficient, 73 counterex.; boundary semidefinite NOT PD);
  rival ceilings falsified both ways (tight); A^k closed form exact (600 pts);
  NO universal differential-LR win (G swap-symmetric; k=1 iff |r2|<|r1|; k=2 boundary
  r1^2=1/3; map 18/36/18); spectral null falsified (17/4>1); guard no-growth 2568 pts;
  peak k_* exact {1,2}/{3,4}/{9,10}.
- Attacks: ALL peer substantive claims withstand 0-shared-code recomputation (minors
  71/256..2265025/268435456; Jury 63/320,23/320,277/320 + |tr|<1+det; P2 260 vs 130eps^2,
  ratio 2/eps^2, step-k vs own GD; floor 9/5; blowup 85289/3200>20 despite rho<1; P4
  6,4,2,0/nullA=6/nullB=8; S4 both directions 726 pts; S5; S9b 264/264; S9c 44/44;
  S10 162/162 + transfer relation; S6 peak cross-confirms C7).
- T3 hygiene: 3 vacuous cannot-fail checks flagged in sim bench mid-blitz; peer FIXED
  all 3 (grad_S from traced state; trace-based per-step signal; FULL-forward-pass P1
  loop); my A7-A7c regression scans confirm defects absent at seal time.
- NO_FORCED_LINK enforced in all artifacts (exact linear-algebraic claims only).
- SHA256SUMS.txt: 9 artifacts, sha256sum -c PASS at seal time (hashes in file).
