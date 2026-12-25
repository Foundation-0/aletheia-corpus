# Round 4 final · Astra Ultra · 25 December 2026

**Advance the memory theorem to Lean. Keep PR-CW-TE experimental. N0 foundations, N1 scoped constructions, zero N2 promotions.**
[Report](peer_pingpong/ROUND4_ASTRA_ULTRA_FINAL.md) · [Verifier](peer_pingpong/verify_round4_final.py) · [JSON](peer_pingpong/ROUND4_ORACLE_OUT.json) · [Manifest](peer_pingpong/ROUND4_SHA256SUMS)

- Autonomous minimum $|Q/E_H|$. Feedback requires $K^{H+1}\ge\max_{|u|=H}|T_u(Q)|$ plus consistent overlapping windows on the reachable code.
- A8, $q=1/2,H=8$. Delays 12, 16, 25 need 1, 1, 2 protected bits. Walls at 17 and 26. Digital 13/17/26 bits beats packed 25/33/50. Alphabet at 17 is 3, at 26 still 5–6.
- One bit tracks $S_3,D_4,\mathbb Z_{16}$. Idle limits binary capacity to 60 rather than 512. The order-64 dihedral group needs exactly three symbols. At $H=1$ all-letter $S_3$ needs 4 versus 3 for $\mathbb Z_6$.
- At $4/5$ nearest stores five sticky values. Check signed ties and every same-core edge. A surviving pair cycle defeats finite forgetting. Driven truncation can cycle. Stochastic absorption has no finite deadline.
- SG-Hub recovers the $1002001/2001$ population SNR ratio yet can lose $2001/20020$ bits. Centered Gaussian 99% retention at 95% confidence needs 384 samples. No law-free threshold. Rare upper factor lies in $(1958,1959)$.
- Matched strip gain $(7n+3)/(n+5)$ holds on even first arrivals. Odd sizes tie. Non-aliased error eventually flips sign. RK2 preserves defined rays and board symmetry. Pure damping periodic linear wall $h\alpha g_0=3/8$, checkerboard singularities $3/4,3/2$.
- Four Gray LUTs pass. One-LSB truncation loses ideal selectivity. Corner attainment requires $L\ge1,\ 1\le d_0\le4L^2,\ d_0\equiv4L^2\bmod8$ on an unclipped grid.

**Next builds in order**
1. RTX 3080 Stage 1, 870 s hard stop. Digital, autonomous, feedback and sticky controls plus five matched learned arms. Reject any exact mismatch. Require 5 pp OOD exit gain with at most 1 pp ID loss.
2. Foundation-0/math0 finite memory, group and rounding proofs first. Require clean axiom audit, per-module leanchecker and rejection of a false control.
3. SiliKernels to SiliSense shadow quadrature. Require integer parity, over 1.2× best integer throughput and under 1% p95 logging overhead. Keep Dory NoPE.

CPU only, single-threaded, 512 MiB process cap, peak child RSS 25,784 KiB. No GPU or Lean runs.
Python 3.14.8, `-I -B`, `-I -O -B` and `-I -B -W error` matched all 14,146 bytes. Zero floats, true divisions, assertions or local imports.
**2,264,237 predicates per mode in 21 groups**  
aut 594203 · window 19861 · idle 903 · group 205 · hall 744 · delay 187689 · packed 13295 · ternary 1048580 · pair 15  
round 279888 · SR 55630 · SG 2804 · posterior 22 · WY 58 · boundary 107 · spin 14505 · stereo 272 · carrier 1230 · LOP3 1301 · dyadic 41225 · parity 1700

```text
a16e2c156e4f9d2bab5f09294d26ea3c85e5fb36d1d6cee78cca9267b7cfb65a  peer_pingpong/ROUND4_ASTRA_ULTRA_FINAL.md
c50a3e52a722ad98c4a9373b0c89c83ebfc71c8a02b1ad8b1df0abd69bbaddaf  peer_pingpong/verify_round4_final.py
e59213a4013484c75ff484df7ae410e54ad2989743d0629a485b332433c030e3  peer_pingpong/ROUND4_ORACLE_OUT.json
```
