# PROGRESS
- 00:44 conventions fixed (`ed_sanity.py`): h_std - h_PH = +U/4 = 2 per site at n=1 (NOT U/2). Open 2x2: E0_std/4 = -0.330059; periodic 2x2 (doubled bonds) = -1.051374.
  L=2 torus is below the support diameter, so e_cert <= E(2x2 torus)/4 is NOT implied by the theorem; the open plaquette (tiles the plane) is a valid upper bound.
- Han table 2 (arXiv:2006.06002, K=7, n=1, U=8): -0.565 confirmed from the HTML source; AFQMC -0.5247(2).
- 00:46 PH reduction in the moment builder: b80 family -0.57009 in 4 s (24 s without PH, same value); J_125 family at n=1 about -0.565
- 00:48 stationarity rows <[H,X]>=0 (SW-type, X 2- and 3-pair): only +0.0011, dropped. J_125 at n=1: -0.564028 (already above Han -0.565)
- 00:51 NEW neutral spin-triplet sector (O^a = E(D) c+_i sigma^a c_j): base f3 -0.570395 -> S_i only -0.56824 -> + pair products on nn bonds -0.56571. Neutral singlets (one pair) useless.
- 00:53 f3 + triplets(S_i to r^2=18, nn-bond pair products, permutation strings on r^2<=4 pairs): -0.564159 (m=4833)
- 00:53 g1 = bigger one-fermion family (R^2=25, dressed bonds) + triplets: -0.559820 (PH-reduced m=7992, 39 s)
- 00:59 h4 (R^2=36, two-site strings to longer range): -0.558209 (m=10877). 3-site spin strings / diagonal dressed bonds add only 0.0003-0.0005 each
