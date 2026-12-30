# Grothendieck constant world records (as of 2026-12-30 UTC)
All entries below were read directly from arXiv abs/html pages this session. UNVERIFIED = claim not confirmed by a primary source.

## K_G(3) (real order-3; = 1/v_c^LHV, 2-qubit Werner projective threshold)
- Lower: K_G(3) >= 1.438746 — Márton, Bene, Diviánszky, Vértesi, arXiv:2611.22893 (17 Nov 2026); EXACT branch-and-bound local bound of a rectangular 81x321 ±1 matrix (exact rational computation, not floating point). Prior rigorous lower bounds: 1.43670 (arXiv:2409.03739 v4, 97x97 antipodal Bloch-sphere pairs, Frank-Wolfe + exact BB) and 1.4367 (arXiv:2302.04721, fully analytical).
- Upper: K_G(3) < 1.44705 — Porto, Designolle, Quintino, arXiv:2612.28059 (17 Dec 2026); exact LHV model for all projective measurements on the Werner state at visibility eta ~ 0.69106. Prior uppers: <= 1.4546 (arXiv:2302.04721: 1.4367 <= K_G(3) <= 1.4546); <= 1.4644 (Hirsch et al., arXiv:1609.06114; v = 999*689*1e-6*cos^4(pi/50) ~ 0.6829).
- POVM threshold: arXiv:2612.41286 (24 Dec 2026) proves an LHV model for arbitrary POVMs on 2-qubit Werner states exists iff v <= 1/K_G(3) (exact projective threshold).
- UNVERIFIED: GitHub bochencs/pc5544 claims K_G(3) <= 1.445134973191, but its cited arXiv IDs 2611.00009 / 2612.01243 are unrelated papers.

## K_G(4), K_G(5) (finite order)
- K_G(4) >= 1.486092 — arXiv:2611.22893, exact IBB on a 72x360 matrix. Prior: >= 1.4841 (Diviánszky, arXiv:1707.04719, 2017, branch-and-bound; also proves K_G(3) < K_G(4)); >= 1.48579 (arXiv:2409.03739, 60x360 instance).
- K_G(5) >= 1.498904 — arXiv:2611.22893, exact IBB on an 80x269 matrix. Prior: >= 1.49339 (arXiv:2409.03739, 65x385 Sloane line structure; SDP_1(M)=141074623 solved exactly by BB).
- Also: K_G(7) >= 1.499667 (M_91, arXiv:2611.22893); K_G(7) >= 1.48719 exact via E7 root system (arXiv:2409.03739). K_G(8) >= 165/109 ~ 1.51376 is CONJECTURAL/heuristic (E8-based, not exactly solved).
- UNVERIFIED: claims K_G(4) > 1.505844804648 and K_G >= 9pi/16 ~ 1.767146 — arXiv:2609.35399 (Bene-Vertesi) is explicitly heuristic/conjectural, not rigorous.

## K_G^R (general real Grothendieck constant)
- Lower: Davie (1984) / Reeds (1991): K_DR = 1.676956674215576... (unpublished notes). Improvements: +1e-26 (Heilman, arXiv:2603.22616, Mar 2026); +1e-12 (Jones-Malavolta, arXiv:2603.30039); 6pi/11 = 1.713596 (Saha et al., arXiv:2608.11158, Aug 2026); best verified: 1.773 <= K_G (Heilman-Jones-Malavolta, arXiv:2610.10477, Oct/Nov 2026).
- Upper: Krivine (1979) pi/(2 ln(1+sqrt2)) = 1.782213978...; BMMN arXiv:1103.6161 (2011): strictly < Krivine (per arXiv:2606.00247, < Krivine - 1e-500). Heilman arXiv:2606.00247: < Krivine - 1e-217 and computer-assisted < Krivine - 1e-5; Li et al. arXiv:2606.03991: < Krivine - 1e-5; arXiv:2608.11158: <= Krivine - 1e-4 = 1.782114 (tenths digit = 7); Peng arXiv:2609.20074: <= 1.7813 (computer-assisted); Peng arXiv:2610.24417: < 1.77987164 (computer-assisted); arXiv:2610.10477: <= 1.7799.
- UNVERIFIED (Dec 2026, self-marked "pending independent replay"): lower bounds 1.77325029862512 / 1.77325751406846 / > 1.77343656643021 and uppers < 1.77966...; several cite bogus arXiv IDs (e.g. 2612.07106 is an unrelated ShiftShield paper).

## K_G^C (complex Grothendieck constant)
- Davie (1984) lower 1.33807; Haagerup (1987) upper 1.40490913... (both as cited in arXiv:2609.25462).
- Heilman-Jones-Malavolta, arXiv:2609.25462 (21 Sep 2026): 1.4 < K_G^C < 1.404898554746 — improves both classic bounds.

## Lower-bound construction structures (finite d)
- Exact classical value beta_L(M) = max_{a,b in {+/-1}} a^T M b by branch-and-bound: exact for square matrices up to 130x130 and rectangular up to 81x321 (arXiv:2611.22893); arXiv:1707.04719.
- Frank-Wolfe + Lasserre SDP separating hyperplanes from line structures on S^{d-1} (arXiv:2302.04721, 2409.03739): 97 antipodal pairs on the Bloch sphere (d=3, 97x97); d=4 60x360; d=5 Sloane 65-/385-line structures (65x385).
- Symmetric polytope/root-system instances: 24-cell (D4), 600-cell, 120-cell (H4), E6/E7/E8, D7/D8, icosahedron/dodecahedron/icosidodecahedron; the 600-cell strategy gives XOR bias ratio ~ 1.44934 (arXiv:2611.22893). K_G(2) = sqrt(2) exact (Krivine 1979).

## arXiv:2612.19847 — Grover (submitted 12 Dec 2026)
- Title: "Rigorous lower bound on the Mott gap in the Hubbard model on arbitrary graphs"; author: Tarun Grover.
- Main theorem: at mu = U/2, adding/removing q electrons costs >= q*Delta with Delta = sqrt((U/2 - W)^2 - 2W^2), provided U > 2(1+sqrt2)W; W = operator norm of the |t_ij| matrix = z|t| for coordination number z. At T=0 the model stays at half filling and is incompressible for |mu - U/2| < Delta; bound uniform in volume.
- Explicit numerical lower bounds at U = 4, 6, 8, 12 on the 2D square lattice: NONE appear in the paper (full-text search of the arXiv HTML: zero occurrences of U=4/6/8/12). Square lattice z=4 => W = 4|t|, so the condition requires U > 8(1+sqrt2)|t| ~ 19.31|t|; U = 4, 6, 8, 12 with |t| = 1 lie outside the theorem's regime, hence no gap bound at those values. UNVERIFIED: any explicit U=4,6,8,12 numerical bounds.
