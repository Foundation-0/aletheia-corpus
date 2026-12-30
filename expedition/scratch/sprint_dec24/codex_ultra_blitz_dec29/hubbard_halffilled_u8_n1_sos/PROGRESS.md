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
- 01:00 pruned base (110+40 orbits) -0.560348; + two(5,5) [knight-move dressed bonds] -0.55695; + spin pairs at r^2=5,8,9 -0.55886
- 01:08:27 pool r1 (one more shell of two-pair strings) float -0.555668; pool r2 (spin-dressed hops up to r^2=9 + triplet nn/2nn/3nn products) float -0.553769 (not Lean sized; used for pruning). Verifier draft passes end to end on the test certificate (80/80 mutations rejected).
- 01:09:29 pruned, Lean-sized families (float): 100+36 orbits -0.558496; 130+37 (from r2) -0.554980; 130+44 (from r1,r2) -0.555215.
- 01:11:47 EXACT certificate (130 fermion + 37 triplet orbits): e_std >= -41933872420224234341557/75557863725914323419136 = -0.554990180404..., e_PH >= -2.554990180404...; verify_halffilled_hubbard.py PASS, 80/80 mutations rejected, 17 s.
- 01:15:09 Lean core (three sectors, density 1, PH shift) compiles; generator reproduces the exact bound to the last digit (17260 classes, 178431 terms, 43 segments); Python simulation of all kernel statements PASS. Full build started.
