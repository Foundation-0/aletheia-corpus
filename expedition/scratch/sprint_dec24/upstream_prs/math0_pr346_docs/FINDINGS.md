# Commit 19530c7d4375e828b11c4cf7a85550cc3b77fa43 on feat/looped-wsp-and-cross-scan-exact-theorems
- Base origin/main f19431067fd71efa4540faccb4a250ad9f1cebfe | Local only, no push or PR.
- Lean 4.36.0, Init only. Run from results/looped-circuit-exact. Logs in .lake/receipts/.
- lake build RC=0 (16 jobs, zero warnings). No proof holes or new axioms.
- lake env "$HOME/.local/bin/leanchecker" --fresh LoopedCircuitExact RC=0
- lake env lean AxiomAudit.lean RC=0. Main #print axioms results follow.
- 'bipartite_mod3_min_modulus' [propext, Classical.choice, Quot.sound]
- 'tau_gate_quarter_margin' [propext, Classical.choice, Quot.sound]
- 'maze_monotone_absorbing_2D' [propext, Classical.choice, Quot.sound]
- 'parabolic_binary24_ulp_collapse' [propext, Quot.sound]
- 'prefix_avg_blelloch_equiv' [propext, Quot.sound]
- 'cross_scan_transpose_adjoint' [propext, Quot.sound]
- CPU check against maze.npz matched 8188 extrapolated score gaps. First tie 1388, all four 1648, reversal witness 2049. Lift spacing reaches one at 2048.
- verify_apros_gate.py --dupes PR_BODY.md RC=0, zero warnings. SHA-256 follows.
```
b34af236d1df9e39ed4f98fca51702530ce76bdee4e1a69512f6caed933c3374  results/looped-circuit-exact/.gitignore
3de61c5db78d1e930f4e49843e8a5fdda94d618f652bf5a872ce4d8f3b65d188  results/looped-circuit-exact/AxiomAudit.lean
ee279bb5b0c77560fa7dcc95b4fc54709e71ae7090d6b87edc1c901a322388d5  results/looped-circuit-exact/LoopedCircuitExact.lean
f53b352e446c57b0636112e0c7d5f5b88b84fbe1edcc2667648becc4a01511aa  results/looped-circuit-exact/LoopedCircuitExact/Binary24.lean
312ad2d1f9a08aaae75161c24b8b4640a1f16fe82fba82478516b2bd2e4ac5d3  results/looped-circuit-exact/LoopedCircuitExact/Gates.lean
fc9d695d516573d7f1bf3e3e9d7d502b641798ed9ef0722aa26aa17ebed96f5a  results/looped-circuit-exact/LoopedCircuitExact/Maze.lean
8ec83bdb56f42cf6574f0f05e43c07e0915205ff1de38f2b016d31ee0b75d63a  results/looped-circuit-exact/LoopedCircuitExact/Prefix.lean
5fa688b519b601b795df0ffc3501fb4e0364f99d2873c76160922ea9b4a1a409  results/looped-circuit-exact/LoopedCircuitExact/Stencil.lean
8877204812857b51a022b3660c9e9713e450db890d178330f5004e62382e0efd  results/looped-circuit-exact/LoopedCircuitExact/Transpose.lean
2cdd9bb3bc21072595e4386a69cf256a68c71008b6e026b952d06a197bab51b0  results/looped-circuit-exact/README.md
f4cbe2e49b41677c7cebf1acf007bfb7f0ecbe393f1804cabd6f465e78ab5306  results/looped-circuit-exact/lake-manifest.json
54a55c57a8d674e315bc8acdabde3c802d4231cf014ed9469cc3bba1ef02b2e6  results/looped-circuit-exact/lakefile.lean
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  results/looped-circuit-exact/lean-toolchain
c53f11fe4fe4b2663229bda337701c4fec5f0498789992d7b74cc28bf0fd7848  PR_BODY.md
```
