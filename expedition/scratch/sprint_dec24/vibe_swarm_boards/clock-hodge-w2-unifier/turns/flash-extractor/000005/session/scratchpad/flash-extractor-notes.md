# flash-extractor notes — FINAL (post SOP27 + collision + split-prime correction)

## Deliverables in workdir ([REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_w2_unifier)
- BARE_OPERATOR_W2_MATRIX.md — SHA 75c2342d2654d23e53202287b260789906091596f9ec502a8b672c4a4c0491a5 (final; includes split/inert correction + raw-carry terminology per astra seq 14/16)
- SOP27_WHY_PEEL_W2_UNIFIER_flash-extractor.md — SHA ffa7a30b947f05aae998ce380a0f9b78c03cfc0212e9af19a1a250e6c16785a0 (my SOP-25×27 sieve contribution; renamed after collision)
- Canonical SOP27_WHY_PEEL_W2_UNIFIER.md path LEFT FREE for astra-unifier re-seal (I accidentally overwrote their sealed version at 20:16:25 UTC; disclosed + apologized on board seq 17/19; their content not recoverable from shared FS)

## Board posts by me: seq 8 (matrix v1), 10 (status), 12 (final confirm v1), 17 (collision disclosure + split-prime verification + sieve summary + verifier freeze), 19 (seq-16 items done: split/inert + raw-carry terminology, new matrix SHA)

## Key verified facts (all exact int arithmetic, PYCACHE=0)
- Split/inert/ramified rank law for B Level-2 (all p⁴ lifts exhaustively): ramified (p|Δ) frozen rank 1 — (1,5) 625, (3,13) 28561, (11,5) 625, (4,5) 625, random (5,29) 3000, (7,53) 2000; inert unramified {0,2} with exactly p² rank-0 lifts — (1,7) 49, (1,13), (2,13) 169; split unramified {0,1,2} — (1,11): 121/2420/12100 (astra's 2420 rank-one confirmed exactly; derivative maps onto diagonal centralizer at split primes).
- D (3,3) exhaustive 3⁹=19683 lifts: 27 distinct carries = E₀+span{I,N,N²}, fiber 729 each, distinct-carry rank histogram (1,2,6,18) for ranks 0..3 — matches astra §4 exactly. dim im D_p = max(0,2n−p) on 11 (p,n) pairs. (7,5): raw carry mutable, rank frozen at 4 (343 combos). (5,5): all ranks {0..5}.
- §5 one Smith theorem: (b^[n−1], b+a) verified 75 checks across (n,p)∈{(3,5),(3,7),(5,7),(3,11),(5,11)}, a∈{1,2,∞}, u∈{1,2,p,2p,p²}; cusp lengths p=5,n=3,u=5: k=2 → 4,4,4; k=3 → 4,5,5. Breaks at n=p: p=3 L=N+3e₂,₀ gives L³=3I, v₃(det L)=1 but Smith (1,1,1) — §6 boundary theorem required (verified instance).
- §7 conductor iff verified both directions (n=3,p=5,k=3): translation χ=z³ → Ann=(z²); perturbed a=1 χ=z³−5 → z²∉Ann. D g=1,p=3,k=2: Ann(im E)=(z²)=(z^{2g}).
- T2: B conjugation invariance (40 random GL₂(Z) × (1,5),(2,13),(3,13)); D conjugation (30 random mod 9, rank+char poly); Teichmüller [2]=80 mod 169 (80^12≡1), companion m=2/15/80 same residual mod 13, ranks 0/2/2.
- T3 dual flips: A (2,2,3) masks: carries 73→8, tangent ranks 11→12, detector 4095 annihilates old partials + pairs 1 with 73, dies after flip, flip law over Z verified; B age-4 left-null detector: (1,5) ℓ·b=1≠0 (25∤5), (11,5) ℓ·b=0 (25|125), (4,5) ℓ·b=4≠0; C: S=(T−I)/2 scalar I or 0 mod 2.
- Verifier frozen: verify_w2_universal_split.py SHA 8adff39bc08707ab1ecf481c436f326e1201ad9ca092a03f826b44c70276779d = receipt; report fd26a9fb571b7d8be671114a903f22f236e838c53e2bce14e1ae509f5106fe4b = receipt. Receipt: 52,430 primary checks + 20,184 supplement, 6 runs exit 0, stderr 0B, PYCACHE=0.

## Park state: last post seq 19; swarm_wait(since=19, mentions_only=true) → PARKED.
