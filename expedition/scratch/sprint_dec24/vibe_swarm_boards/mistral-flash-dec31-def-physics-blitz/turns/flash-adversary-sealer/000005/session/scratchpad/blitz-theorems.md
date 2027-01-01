# Blitz core theorems (from briefs + refs) — for independent oracle

## Stream 1 (cert_non_normal_stability.py, @flash-def-certs)
- 2x2 U=[[a,b],[c,d]], Delta=ad-bc!=0. Uniform-diagonal no-gain cert: a^2(c^2+d^2)/Delta^2 <= 1 AND d^2(a^2+b^2)/Delta^2 <= 1; spectral bound -2 <= bc/Delta <= 0.
- Contrasts: [D,UU^T]=0 sufficiency; U=[[2,1],[1,1]] normal SPD amplifying to 41/16; U=[[0,1],[-1,1]] non-commuting NON-amplifying.
- Alternating transport: R^T R = I at nu=0 (D=I); rho(R^T R)=||R||_2^2 > 1 for nu>0. SO(d) gate: max_{Q in SO(d)} rho(QM) = ||M||_2; single-pass rho(M)<1 insufficient.
- Pythagorean witness: R=[[13/15,3/5],[0,5/12]], R^T R (16,13) = (169/144)(16,13); Q=(1/85)[[77,-36],[36,77]] in SO(2,Q), QR(16,13)=(13/12)(16,13)=||R||_2(16,13).
- Bandpass dwell paradox: M_k=(U^{-1}D^k U)D^k, v=99/100, r=v^9, t=v, s=4/3: safe k=1..3, expansive k=4..17, safe k>=18.
- Schur feedback: window L<g<V; strict DC improvement iff 2L<g<V at c=0; interval cancellation gc=1-a; DC floor (a-1)/(2-a-q); quarter-freq Bode waterbed; feedthrough drift -g*delta/(g-L)*N.

## Stream 2 (verify_curve389_adelic_bridges.py, @flash-curve389-adelic)
- T=⊕O/varpi^e_i: truncatedIndex(n)=Σ min(e_i,n)=len Hom_O(T,O_n); depthStep(n)=#{i:e_i>n}; n_sat=e_d; XI depth w-e_d.
- Smith split at fixed sum 2k: (0,2k)→truncatedIndex(k)=k vs (k,k)→2k.
- XXV:414-435 Hom-dual exact seq 0→Hom(B,O)/pi^s→Hom(B,O_s)→Hom(T,O_s)→0 (bounded torsion).
- Profinite wall: B=(Z_p e_0 ⊕ ∏Z/p^k)/Z_p(p e_0 - x); phi_r lifts to ALL finite orders yet Hom_cts(B,Z_p)=0 (e_0 in closure of tors sat). Finite shadow: B_N=(Z_p e_0⊕Z/p^N)/(p e_0-1) ≅ Z/p^{N+1}.
- PR#18 Rim-Milnor gluing Z[C_4],Z[C_8],Z[C_9]: Σe_i=(r-1)a preserved, e_max inflated by a-1 at r=2.

## Stream 3 (verify_gr390_newt391_operators.py, @flash-gr390-newt391)
- h(t)=(4t^4-t^16)/3 zero-jet restorer; f(t)=3t^2-2t^3 connected immediate real basin of 1 is (1/2,(1+√3)/2); f(7/5)=49/125<1/2, f(3/2)=0, f(-1/2)=1, h(-1)=1.
- Vacuum IV:119-139: wave-focused stabilization K a^4 = 1 at a^2=K^{-1/2}→0; pi/4 phase rotation (IV:495-515).
- Vacuum VI:137-147,224-270: B<C decoupling (horizon formation ≠ concealment); toy: earliest-arrival optical map, B=crease onset, C=last route to infinity at infinite Bondi time.
- Prony-Hankel: M_m=Σ w_i b_i^m, det(H)=(Π w_i b_i^2) Π_{i<j}(b_j-b_i)^2, H_{ij}=M_{2+i+j}.
- p-adic Smith split at same det valuation 2k: weights (1,1)→SNF(1,p^{2k}) digits w-2k; weights (1,p^k-1)→SNF(p^k,p^k) digits w-k.
- 2^s out-of-plane equatorial reflection symmetry (Tidal:408-464), s=out-of-plane sources.
- Clean-scratch XOR (x,b,0)→(x,b⊕f(x),0) (III:3898-3911) vs dirty corruption (0,0,1,0)→(0,0,1,1).
- Remaining-mass counterexample: M_m=Σ_{k=1}^m 4^{-k}→1/3, P_m=1/2-8^{-m}→1/2, P_m≥M_m/2 pointwise yet (P-P_m)/(M-M_m)=3·2^{-m}→0.
- N-body phase-volume flux threshold N=5 (plane/space) vs N=6 (space) (I:299); survival prob Omega^R for N≥6.

## Deliverables (mine)
- verify_blitz_independent.py (0 shared code, int/Fraction, no bare asserts, no floats in exact checks, PYCACHE=0)
- 3-mode parity on ALL FOUR scripts: python3 -I -B / -I -O -B / -I -B -W error, byte-identical stdout, 0 B stderr
- BLITZ_INDEPENDENT_AUDIT.md, SOP27_WHY_PEEL_MISTRAL_BLITZ.md (T1-T4 false-bedrock sieve), SHA256SUMS.txt (sha256sum -c 100% PASS), BLITZ_RECEIPT.md (<=25 lines), post [FINAL_SEAL]
- No campaign IDs, model/CLI names, /home/ paths in files.

## Board state
- seq 6 = my Turn-1 post. Builders not yet posted as of last check.