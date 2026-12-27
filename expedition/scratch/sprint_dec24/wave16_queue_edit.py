import io

p = 'cartography/EXPERIMENTATION_QUEUE.md'
s = io.open(p, encoding='utf-8').read()
orig = s

# 1. Header line: Wave-15 -> Wave-16
old_hdr = '## Active Ranked Queue (22 open rows + 1 reserved program slot / 25; K-09 counts 22 rows, 2026-12-27 Wave-15 ledger sync)'
new_hdr = '## Active Ranked Queue (22 open rows + 1 reserved program slot / 25; K-09 counts 22 rows, 2026-12-27 Wave-16 ledger sync)'
assert s.count(old_hdr) == 1
s = s.replace(old_hdr, new_hdr)

# 2. Insert Wave-16 note before the Wave-15 note
wave15_note_start = '> Dec 27 Wave-15 ledger sync (batch reconciliation of the four newly shipped Flash-audited CI-green PRs #21-#24):'
assert s.count(wave15_note_start) == 1
wave16_note = ('> Dec 27 Wave-16 ledger sync (batch reconciliation of the four newly shipped Flash-audited CI-green PRs #25-#28): '
 'rows 92-94 (`EXP-Q-LPI403-V12-PEBBLING-ML-TRANSFER`, `EXP-Q-V15-RIGIDITY-PRESTRESS-COLLAPSE`, `EXP-Q-V16-EPIDEMIC-ERROR-THRESHOLD`) closed `DONE / SHIPPED` in place '
 '(weft-loom#71 @ `55e0f4eb`, definition#55 @ `6887e781`, definition#56 @ `66fa36d2`; also recorded shipped with no prior open row: weft-loom#72 @ `100b8c86` '
 'LPI-404 Stage-2 ML transfer of V14 definition#54; exact SHAs + audit verdicts in `verification/AUDIT_LOG.md` and `cartography/PI_IDEAS_LEDGER.md` Wave-16 section). '
 'New active rows 95-97: `LPI-405` (Stage-2 ML & hybrid sequence-model transfer of V13 definition#53, Astra xhigh), `V17` (equilibrium/transport/dissipation certificates, Opus 5.6 xhigh), '
 '`V18` (mechanism/matching/consensus certificates, Opus 5.6 xhigh). K-09 WIP `22 -> 22` open rows (+1 reserved LPI-347 slot = `23/25 <= 25`).\n\n')
s = s.replace(wave15_note_start, wave16_note + wave15_note_start, 1)

# 3. Close rows 92-94 in place
# Row 92 (LPI-403)
old92_tail = 'Kill gate: any checkpointing win without a matched `revolve`/uniform-`sqrt(L)` control at equal memory budget, or any wall claim without the exact `t* = sqrt(A/B)` dual derivation, is scoped `PARTIAL`. | `@astra63` (`H4=0`) | **`IN_PROGRESS`** |'
new92_tail = ('Kill gate: any checkpointing win without a matched `revolve`/uniform-`sqrt(L)` control at equal memory budget, or any wall claim without the exact `t* = sqrt(A/B)` dual derivation, is scoped `PARTIAL`. '
 '**CLOSED 2026-12-27 Wave-16: SHIPPED** as [weft-loom#71](https://github.com/Moissanite-Labs/weft-loom/pull/71) @ `55e0f4eb628decaca4439b22ea85a3a1958cea8e` — `studies/reversible-pebbling-ml-transfer/` '
 '(29 files, 28/28 SHA-256 OK; 162 Init-only Lean 4.37.1 thms (124 PathCore + 38 Transfer), 0 sorryAx, axioms within {propext, Classical.choice, Quot.sound}; 23 primary tests / 368 paired rows / 16 seeds, exact two-sided sign tests, Holm: 7 wins, 9 losses, 2 exact ties, 5 unresolved, 16/23 reject at alpha = 0.05; '
 'depth 8 / 4 slots: divide 25 moves / 50 evals vs Bennett 27 / 54, uniform 27, revolve 18 evals, divide beats Bennett 11/11 and uniform 7/7 feasible cells, all 3,344 feasible one-way + clean gradient runs zero error; erasure drift misses first acceptable reset 318/480; depth 64 / 5 slots reset_e (6 resets) beats no-reset inverse 16/0, splits 9-7 vs 7 resets; '
 'KV periodic 287,552 vs divide 746,432 bytes/batch under 6,144 cap, both strict_ok = 0 (honest), divide vs 4-bit hard retrieval 4W/12L, soft attention 16/16 ample-time wins and 16/16 tight-time losses; predicted refresh interval t = 5 minimizer on 0/16 activation, 0/16 KV, 2/16 revnet, 16/16 ideal control; '
 'Flash PASS 7/7 incl. 162/162 independent axioms + 513/513 spot checks, apros 0/0, 8/8 CI green incl. CodeQL). Receipts: `scratch/sprint_dec24/lpi403_v12_pebbling_ml_transfer/{NANO_SHIP_LPI403_RECEIPT.md,AUDIT_FLASH_VERDICT.md}`. | `@astra63` (`H4=0`) | **`DONE / SHIPPED`** |')
assert s.count(old92_tail) == 1
s = s.replace(old92_tail, new92_tail)

# Row 93 (V15)
old93_tail = 'Kill gate: any stability/collapse claim without an exact index count or a worked discriminant-side witness is scoped `PARTIAL`. | `@opus56` (`$0` CPU/Lean) | **`IN_PROGRESS`** |'
new93_tail = ('Kill gate: any stability/collapse claim without an exact index count or a worked discriminant-side witness is scoped `PARTIAL`. '
 '**CLOSED 2026-12-27 Wave-16: SHIPPED** as [definition#55](https://github.com/[REDACTED_SECRET:private_org_ref]/pull/55) @ `6887e781bc4344f37b419b066f951346e53d60bc` — `studies/rigidity-prestress-collapse/` '
 '(35 files, 34/34 SHA-256 OK; 543 Init-only Lean 4.37.1 thms across 22 modules, 0 sorryAx, axioms exactly {propext, Classical.choice, Quot.sound}; 142 certificate inputs: 52 genuine accepted / 68 tampered rejected (identical fault lists Python vs Lean) / 22 malformed refused; '
 'Maxwell-Calladine m - s = d|V| - |E| - d(d+1)/2 with double banana 24-18-6 = 0 yet m = s = 1; K(3,3) self-stress iff six joints on a conic; collinear prestress (2,2,-1) stabilizing Q = +1 vs negated (-2,-2,1) destabilizing Q = -1; buckling k = 3, L = 2: critical loads exactly 3 (2 links) and 3/2 (3 links); cusp double well iff 4a^3 > 27b^2 (a = 3: 3 equilibria at b = 1.99, 1 at b = 2.01), fold release 27/4 with jump 3; two-bay truss COM falls exactly 12/25 with zero lateral drift; asymmetric cut moment 180 >= bound M(g-a)d = 100; four common phrasings refuted with proved corrections; '
 'Flash PASS 7/7 incl. 543/543 independent fresh-kernel axiom audit + 88/88 zero-shared-code spot checks, apros 0/0, CI verify pass). Receipts: `scratch/sprint_dec24/v15_rigidity_prestress_collapse/{NANO_SHIP_V15_RECEIPT.md,AUDIT_FLASH_VERDICT.md}`. | `@opus56` (`$0` CPU/Lean) | **`DONE / SHIPPED`** |')
assert s.count(old93_tail) == 1
s = s.replace(old93_tail, new93_tail)

# Row 94 (V16)
old94_tail = 'Kill gate: any threshold claim without an exact witness vector or a worked counterexample is scoped `PARTIAL`. | `@opus56` (`$0` CPU/Lean) | **`IN_PROGRESS`** |'
new94_tail = ('Kill gate: any threshold claim without an exact witness vector or a worked counterexample is scoped `PARTIAL`. '
 '**CLOSED 2026-12-27 Wave-16: SHIPPED** as [definition#56](https://github.com/[REDACTED_SECRET:private_org_ref]/pull/56) @ `66fa36d2d8a333253d2bd1781c110160dcc9d370` — `studies/epidemic-error-threshold/` '
 '(29 files, 28/28 SHA-256 OK; 535 Init-only Lean 4.37.1 thms (324 theory + 211 certificate) across 16 modules, 0 sorryAx; 20,581 exact checks, 18 cert kinds, 63 fault tags; 51 genuine accepted / 109 tampered rejected with predicted tags / 36 malformed refused; '
 'Collatz-Wielandt R = 109/19 with uniform floor 90/109, targeted 91/100 doses vs uniform > 900/109, dose floors 9/10 (hub) and 8/9 (star, uniform 20/3); SIS b = 1/2, g = 1/5 endemic 3/5; SIR overshoot s + hI/(h+I) < h with gap 315211/10^6 and temporary-policy wall; Eigen (99/100)^100 > 1/4 > (49/50)^100, length ceilings 229/44/2301, collapse factor > 40000; RAF ring of 3 of 5; hypercycle parasite bound 99199/19701 exact; compartmentalization variance threshold 1/12 lifting 1/2 to 91/159; founder rescue 7/58 and 61/139; '
 'Flash PASS 7/7 incl. 535/535 independent axioms + 146/146 spot checks, apros 0/0, CI verify pass (run 52125924899). Receipts: `scratch/sprint_dec24/v16_epidemic_error_threshold/{NANO_SHIP_V16_RECEIPT.md,AUDIT_FLASH_VERDICT.md}`. | `@opus56` (`$0` CPU/Lean) | **`DONE / SHIPPED`** |')
assert s.count(old94_tail) == 1
s = s.replace(old94_tail, new94_tail)

# 4. Add rows 95-97 after row 94 line
row94_line_start = '| 94 | **`EXP-Q-V16-EPIDEMIC-ERROR-THRESHOLD`**'
idx = s.index(row94_line_start)
end = s.index('\n', idx)
new_rows = (
'\n| 95 | **`EXP-Q-LPI405-V13-HYBRID-GRAPH-ML-TRANSFER`** (`LPI-405`, Stage-2 ML & hybrid sequence-model transfer of V13 definition#53) | `2026-12-27` | `TBD` | '
'Stage-2 ML & hybrid sequence-model transfer of `V13` [definition#53](https://github.com/[REDACTED_SECRET:private_org_ref]/pull/53) stochastic-algebraic coupling to neural sequence models with a deterministic graph/algebraic sidecar: '
'Pillar 1 series vs side-by-side product Dobrushin algebraic fiber beside mixing neural layers (`||(mu-nu)P^L||_1 <= alpha(P)^L ||mu-nu||_1`, sharp `(4/5)^6 = 4096/15625`, minimum readout error `>= 1 - alpha^L`, series strict loss vs side-by-side zero drift + quiet-guard exact marginal preservation + `alpha^m` cross-stream interference fade, noisy-parser stress arm); '
'Pillar 2 non-abelian `S_3` & abelian `H^1` cycle-holonomy auditor + LP fractional frustration layer (`K_4`: `1 -> 2 = min`; `K_5`: `10/3` vs `min = 4`); '
'Pillar 3 exact zero-error `2^k` interface communication cliff vs `delta`-tolerant randomized hashing bypass. Running on `GPT-6.3-Astra xhigh`. Dir: `scratch/sprint_dec24/lpi405_v13_hybrid_graph_ml_transfer/`. '
'Kill gate: any sidecar win without a matched pure-mixing trunk control at equal budget, or any interface claim without the exact `2^k` fooling-set derivation, is scoped `PARTIAL`. | `@astra63` (`H4=0`) | **`IN_PROGRESS`** |'
'\n| 96 | **`EXP-Q-V17-EQUILIBRIUM-TRANSPORT-DISSIPATION`** (V17, Frontier V-wave, pure math & statistical physics) | `2026-12-27` | `TBD` | '
'Pure math & statistical physics over exact `Q`: finite Kantorovich-Monge optimal transport duality (weak duality `sum C_ij pi_ij >= sum u_i a_i + sum v_j b_j` with complementary slackness `u_i + v_j = C_ij` iff `pi_ij > 0`; `c`-cyclical monotonicity; `W_1` Kantorovich-Rubinstein `sum d(i,j) pi_ij >= sum f_i (a_i - b_i)` for 1-Lipschitz `f`; Monge splitting obstruction); '
'Kolmogorov cycle criterion for detailed balance vs Schnakenberg algebraic entropy production (`Sigma_alg = sum_e 2 J_e^2 / A_e = 0 iff J = 0`); '
'discrete JKO proximal gradient flow vs Helmholtz-Hodge curl obstruction & explicit Euler `2/L` reversal cliff; exact rational precision-dissipation TUR (`V_c / J_c^2 * Sigma_alg >= 2`) & Onsager reciprocity (`L = L^T`). Running on `Opus 5.6 xhigh`. Dir: `scratch/sprint_dec24/v17_equilibrium_transport_dissipation/`. '
'Kill gate: any duality/dissipation claim without an exact rational witness on both sides of the boundary is scoped `PARTIAL`. | `@opus56` (`$0` CPU/Lean) | **`IN_PROGRESS`** |'
'\n| 97 | **`EXP-Q-V18-MECHANISM-MATCHING-CONSENSUS`** (V18, Frontier V-wave, pure math, mechanism design & consensus) | `2026-12-27` | `TBD` | '
'Pure math, mechanism design & consensus over exact `Q`: Arrow impossibility (`|A| >= 3`: Pareto unanimity + IIA => dictatorial) & Black median voter / single-peaked transitivity restoration + Gibbard-Satterthwaite manipulation witnesses (Plurality/Borda/IRV) vs May binary-majority strategy-proofness boundary; '
'VCG / Clarke-pivot dominant-strategy truthfulness & Green-Laffont budget-balance impossibility; Gale-Shapley stable matching extremality / Rural-Hospitals invariance / receiver truncation manipulation; '
'exact Byzantine consensus wall `n <= 3f` impossibility vs `n >= 3f+1` with `q = 2f+1` quorum-intersection safety. Running on `Opus 5.6 xhigh`. Dir: `scratch/sprint_dec24/v18_mechanism_matching_consensus/`. '
'Kill gate: any impossibility claim without an exact finite witness on both sides of the threshold is scoped `PARTIAL`. | `@opus56` (`$0` CPU/Lean) | **`IN_PROGRESS`** |'
)
s = s[:end] + new_rows + s[end:]

assert s != orig
io.open(p, 'w', encoding='utf-8').write(s)
print('queue OK')
