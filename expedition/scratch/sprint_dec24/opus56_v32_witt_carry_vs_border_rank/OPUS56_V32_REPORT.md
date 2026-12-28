# Report: Witt carry vs degree-one border rank (mod p^2 lifting vs F_p[eps]/(eps^2))

## Verdict
- Fiberwise (Question 1): no cancelling tuple with nonzero class [kappa(U)] was found in any range searched. kappa(U) was in T(U) every time.
- Global (Question 2): L_Delta(p) = B_Delta(p) on every searched range. This follows from the Lean lifting criterion plus the census, and Part A of the verifier also checks it directly from the definitions on small cases.
- So there is NO minimal separating (Delta, p, n1, n2, n3) to report. The universal statement "kappa(U) in T(U) for all Delta, all p" is supported by the census but NOT proved. It is still open.
- Not achieved, compared with the brief: a Lean proof of Delta = 2, 3 in arbitrary dimensions. Lean proves Delta = 1 for every prime and every shape. For Delta = 2..7 the evidence is the census only.

## Lean (deliverable/lean, Lean v4.37.1, packages = [], Init only)
Files: WittCarryBorderRank/{Basic,DeltaOne,Example}.lean
- Definitions: ReachModP2 (L_Delta(p)), BorderRank1 (B_Delta(p)), TanFiber, IsCarry, tan, tri.
- lift_expand: sum (u+pa)(v+pb)(w+pc) = sum uvw + p*tan + p^2*R.
- witt_carry_coset_well_defined: re-lifting changes the carry only by a tangent vector, mod p.
- reach_iff_coset: L_Delta(p) is the union of kappa(U) + T(U) over cancelling U.
- border_iff_fiber: B_Delta(p) is the union of T(U).
- reach_iff_border_of_carry_trivial: (for all U, kappa(U) in T(U)) implies L_Delta(p) = B_Delta(p).
- rank_le_reach / rank_le_border: rank <= Delta tensors lie in both loci (checks the u_s = 0, eps*a' remark).
- carry_trivial_one, reachModP2_iff_borderRank1_one: L_1(p) = B_1(p) for every prime p (EuclidPrime) and all shapes.
- carry_nonzero_example: carry tensor nonzero (=1) but class zero (p=2, x1=x2).
Axioms (PrintAxioms.lean): all within {propext, Classical.choice, Quot.sound}; border_iff_fiber and carry_nonzero_example use [propext] only.
No sorry/admit/axiom/native_decide/unsafe (grep clean).
lake build --wfail: exit 0.  lake env leanchecker --fresh -v WittCarryBorderRank: exit 0 (~38 s).

## Census (deliverable/data/census.txt; nonzero classes = 0 in every row)
p=2: 2x2x2 Delta 2..7; 2x2x3, 2x3x3, 3x3x3 Delta 2..6 (3x3x3 Delta=6: 590,602 multisets).
p=3: 2x2x2 Delta 2..6 (Delta=6: 309,429); 2x2x3 Delta 2..5.  p=5: 2x2x2 Delta 2..4.
Reductions used: terms with a zero factor are dropped (they lift to 0 and only enlarge T); the first term is fixed to e1 e1 e1 because the group action is transitive and the class is equivariant.
For p=2, kappa = e2 of the terms entrywise; for Delta=4, kappa = e2(x1,x2,x3) mod T.

## Independent verifier (deliverable/src/verify.py)
Stdlib only, 0 bare asserts (AST check on all src/*.py), identical stdout under -I -B / -I -O -B / -I -B -W error
(sha256 of stdout ce8351fab0f27c9382e7681e6a1008926451bd6444e042131ff6477c79e4b918), ~12 s.
Part A: both loci built from definitions over Z/p^2 and F_p[eps]; equal for 2x2x2 p=2 Delta<=3 (28/244/256), 2x2x2 p=3 Delta<=2 (129/5697), 1x2x3 p=2 Delta<=3.
Part B: no symmetry reduction, lifts in {p..2p-1}; no nonzero class for 2x2x2 (p=2 Delta<=5, p=3 Delta<=4), 2x2x3 (p=2 Delta<=4).

## Packaging
deliverable/.gitignore (lean/.lake/, __pycache__/); no .lake, caches or binaries.
README: verify_apros_gate.py --dupes --strict: 0 failures, 0 warnings; 0 em dashes; no internal IDs or paths.
SHA256SUMS: sha256sum -c 100% OK; sha256(SHA256SUMS) = 56921c5a848cbe7f5658163fa6d2e6507bd483dd2e3b295800c3dd32c602c962

## Not done
- Bonus question (pencil / slice-rank invariant on 2x3x3 over F_2) was not attempted.
- General Delta >= 2 Lean proof; universal theorem open.
