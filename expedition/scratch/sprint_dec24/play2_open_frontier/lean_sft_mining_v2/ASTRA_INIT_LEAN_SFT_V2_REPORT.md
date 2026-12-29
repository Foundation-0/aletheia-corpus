# init-lean-437-sft-v2 Final Seal Report

Sealed locally only. No HF upload and no git PR; independent blinded audit runs next.

## Included studies (7, Apache-2.0 Foundation-0/math0, zero Classical.choice)
- FmmRigidity: PR #438, 24b9b605a2740bb0c2dff4102c69b26176edb5b0
- LubellRigidity: PR #439, f8dc5e401f850b96ea20ad095d327e1253dafb0a
- TcoreRank: PR #440, deda5efc180ea680efd3a318e49721f5f31ef454
- QldpcKunneth: PR #441, 12a8ae84283c6dfeb8534031da247165e6a980e5
- Eim1Cert: PR #442, 81d87427ad5e90657ff5e62c84e867b4bb136433
- A380592Congruence: PR #443, bab596897bd97d54c18b2ee8ec940756e80d9abe
- CycleWilf: PR #445, 8b33276439e838b980582b93d6567fa4443dc2f3

## Excluded studies (6, forbidden_axioms = ["Classical.choice"])
- SimplicialTopology: PR #436, witness SimplicialTopology.CellComplex.count
- FiniteGroupsSylow: PR #437, witness FiniteGroupsSylow.Dih.mul_flip
- OrderLatticeCombinatorics: [REDACTED_SECRET:private_org_ref] PR #65, witness OrderLatticeCombinatorics.LatticeOk.join
- ExtremalRamsey: [REDACTED_SECRET:private_org_ref] PR #66, witness ExtremalRamsey.Arrows.inside
- DiscreteGeometryConvexity: local snapshot, witness DiscreteGeometryConvexity.Convex.comb
- FiniteFieldsCyclotomy: local snapshot, witness FiniteFieldsCyclotomy.Adj.adj_mul_comm

## Exact counts (verification_receipt.json)
- Exercises: 6054 over 1288 theorems; 1597 written declarations; 20431 source lines; 628 theorems with all five tasks.
- Task types: full_proof 1288, proof_continuation 952, hinted_proof 1201, intermediate_lemma 1325, proof_repair 1288.
- Split rows (theorems): train 3171 (678), validation 1689 (372), test 1194 (238).
- Split bytes: train 46572185, validation 31985414, test 16261649; dataset_size 94819248 bytes; download_size 2491000 bytes; JSONL total 98361242 bytes. Token count not measured in the receipt.
- Verification: 97/97 restored modules compiled (restored_rc=0); 26/26 CLI failure+repair pairs verified (fail_rc=1, repair_rc=0, matched_full_diagnostic=true); 1288/1288 verified repairs; 6054/6054 exact reconstructions; allowed axioms only propext and Quot.sound.

## Gates and seals
- R4 miner tests: 9/9 PASS in each of 3 modes (-I -B, -I -O -B, -I -B -W error) = 27/27 runs, zero __pycache__.
- Forbidden-string leak scan: 0 hits across 124 release files and 27 deliverable files.
- apros gate --dupes --strict: 0 failure(s), 0 warning(s) on both release README.md and deliverable/README.md.
- WEIGHTS=0; no weight files, no stray build dirs in deliverable/.
- HF release SHA256SUMS: 123 files, sha256 b370a673ea457f34a6f82a9d8c33efe4644b5af89199ba7dc98b2922798aada4; sha256sum -c OK.
- Deliverable SHA256SUMS: 26 files, sha256 6f1a25b39a46af35326a337f7679b963bf915a036128f419a030b28bb432688b; sha256sum -c OK.
- Temp workspace [REDACTED_SECRET:unix_home_path]/lean437v2.XlfvoRvb deleted and confirmed absent.
