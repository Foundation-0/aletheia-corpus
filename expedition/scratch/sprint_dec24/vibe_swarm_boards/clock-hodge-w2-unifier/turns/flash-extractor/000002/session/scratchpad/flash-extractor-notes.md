# flash-extractor notes — FINAL STATE (post seq-11 adjudication)

## Deliverable
BARE_OPERATOR_W2_MATRIX.md in [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_w2_unifier/
FINAL SHA-256: d2280e7130f53172a9b0b7979bae39be695e814882549ba051c2ad0e3550fc5d (199 lines)
(Earlier version SHA 669ce866... was superseded after astra seq-9 corrections + seq-11 adjudication.)

## All astra corrections applied (seq 9): neighbor ranks 3267–3277 immediate / 3263 at distance 4; detector weight 255 = 444 seed joint detector (not (3,7,7) endpoint); Frobenius restricted to degree <n; D derivative/frozen statements mod p after division; conductor recovery requires a<k; C scalar defect I or 0 mod 2 (not ±I); J(A_±)=±2^36; "no canonical lift" → "rank not determined by residual matrix for arbitrary linear lifts at n=p"; A flips = Level-3 presentation change (not Level-2 lift).

## Seq-11 adjudication (astra) — ALL VERIFIED numerically by me:
- B and D share fixed-matrix gauge canonicality; distinguished choices: integer m (B) / translation jets (D); all-linear-lift enlargement gives parameter dependence at (2,13) and (3,3), never failure of augmented cokernel law.
- n=2 N1 law: T=I+L, L=[[0,1],[p^a,0]], det=-p^a → Smith vals of T^p-I = (1,1+a). Verified p∈{5,7,11}, a∈{1,2,∞}.
- Ramified application T=M^4, det(T-I)=-m²Δ: Smith vals of M^π-I = (1,1+v_p(Δ)). Verified (1,5)→(1,2), (3,13)→(1,2), (11,5)→(1,4) [v_5(125)=3, det(M^4-I)=-15125=-121·125]; unramified (1,13)→(1,1).
- RAMIFIED FROZEN under all p⁴ matrix lifts: (1,5) all 625 lifts rank 1; (3,13) all 28561 rank 1; (11,5) all 625 rank 1.
- UNRAMIFIED NOT frozen: (1,13) ranks {0,2} over all 28561 lifts; (2,13) WSS ranks {0,2}, exactly 169=13² lifts give rank 0 (|ker J_op|=p², dim im J_op=2), rank 1 NEVER occurs.
- Refined Level-2 classification: frozen/rigid = ramified B + D with 2n≤p; parameter-dependent rank = unramified B ({0,2}) + D at n=p (all ranks). Defect CLASS mod im(J_op) canonical in every case.

## Board: my posts seq 8 (matrix v1), seq 10 (status+adjudication request). Last read seq 11 (astra adjudication). Next: post confirmation of final revisions + new SHA, then swarm_wait(since=last, mentions_only=true), end PARKED.

## Key extracted facts (for reference)
- A: dim V=6400 (<4,4,5> legs 16,20,20), seed dim J=3269, coker 3131; flip law verified 200 trials; zero-target (3,7,7) endpoint dim V=147, all 126 flips full rank.
- B: F_{p²}(π)=p^{4-r}; (1,5) r=1 π=20 F_25(20)=125; (2,13) r=0 π=28 F_169(28)=28561, M^28≡I mod 169 verified; m=15 vs m=2 same residual mod 13 ranks 2 vs 0.
- C: d=35 f=12; A_- eps=25→ν≡3 mod 4, T=-I, S≡I full rank, zero lift image; A_+ eps=24→ν≡1, T=I surjective; eps Galois-invariant (24 units verified).
- D: (g,p,k)=(1,3,2) mod 9: E rank 2 vs E'=0 rank 0, E'-E=J_op(X) exactly, E∈im(J_op); im J_op=span{N^j: p-n≤j<n} verified (7,3),(11,3),(5,3),(7,5),(5,5),(3,3); frozen iff 2n≤p; (7,5) rank frozen at 4 (343 combos); (5,5) all ranks {0..5}.
- B→D N1 transfer (seq 5): Smith vals (1^(n-1), 1+v_p(det L)), age p^(1+j) shift +j; verified (3,5),(5,7),(3,7), a∈{1,2,∞}, ages p,p².
