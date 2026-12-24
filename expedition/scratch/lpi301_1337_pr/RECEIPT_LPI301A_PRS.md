# LPI-301A PR receipt
https://github.com/Foundation-0/math0/pull/315 441fb8c2c291e6eef5643a629e25620c33bbb347 open 3 files mergeable True
https://github.com/1337isnot1337/solved-conjectures/pull/2804 5064a184a996ca1158318c068de558675bd45e09 open 13 files mergeable True
Verified both GitHub heads, file lists, titles, bodies, single final disclosures and upstream companion link.
Lean 4.35.0. lake build Conjectures.FreimanSparse Conjectures.Erdos361OddTarget returned 0 (2158 jobs).
lake env leanchecker --fresh Conjectures.FreimanSparse returned 0.
lake env leanchecker --fresh Conjectures.Erdos361OddTarget had no prior exit record. Retry pending (odd.log).
Used the pinned replay in place of the missing exit check for publication. Both bodies limit the fresh claim to FreimanSparse.
lake env python3 ../scripts/replay_lean.py --root Conjectures.Erdos361OddTarget passed with and without --per-module (PlagneExactOrder, FreimanSparse, Erdos361OddTarget).
lake env lean ../../Axioms.lean printed these #print axioms results.
'Erdos361OddTarget.freimanSparseLemma_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos361OddTarget.eventually_eq_evens' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos361OddTarget.matijasevick_conjecture_9_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos361OddTarget.size_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos361OddTarget.F_self_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
Saxton–Yu Schönheim recursion at B=2^54, D=c=1 rounded up to 1 via float instead of 2. Local saxton-yu-exact-ceiling.patch uses -(-B * previous // (B-D)) and adds this regression. Neither PR includes it.
Original and three patched runs matched SHA-256 e30e5226a88356eced5b6b34be1c576789c70b2d17169c2807f34abb3e26c1af.
Both live audits found 0 internal IDs, 0 host paths, 0 secrets, 0 private refs.
1337isnot1337/matrix-mult-bounds has no detected license or root LICENSE. Issue #247 remains open. No PR submitted there.
Removed both worktrees, pandoc.tar.gz, pandoc-3.1.3 and docenv.
