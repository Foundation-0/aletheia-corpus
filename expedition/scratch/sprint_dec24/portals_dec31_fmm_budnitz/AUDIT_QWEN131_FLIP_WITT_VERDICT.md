VERDICT: PASS_WITH_FIXES | P0: 0 | P1: 1 | P2: 7

# Referee Report — Flip-Carry Witt Cohomology & Four-Flip Integer Lift of ⟨4,4,5⟩ Rank-63

## Scope and method

I read `REPORT.md` in full (364/364 lines, slices ≤450) and `verify_flip_witt_cohomology.py` in full (2462/2462 lines, slices ≤450, including the boundary gaps at 1296–1355 and 917–927), and inspected the schema and sampled terms of `integer_445_rank63.json` (64 lines = header+term 1, terms 2–63, closing row; 63 terms of leg-lengths 16/20/20, entries in {−2,…,2}, flip pairs `[[57,52],[59,57],[59,58],[60,56]]`). Per the prompt, an independent zero-shared-code exact check already confirmed all 63 terms sum to the trace-dual ⟨4,4,5⟩ tensor over ℤ.

**This is a static audit.** No execution environment/shell is available to me in this read-only session, so I did **not** run the verifier; runtime claims (wall times, stdout SHA-256, verifier SHA-256) are not independently reproduced here. All algebra below was verified by hand against the code, and all finite combinatorial identities were re-summed. The load-bearing acceptance checks are `need(...)` exceptions (verify:23), active under `-O`; there are no `assert` statements, no float/complex literals, and no true division (only `//`; grep confirms the sole `/` outside `//` is the shebang).

Overall the mathematics is correct, the code faithfully implements the asserted claims, and the arithmetic is exact. One robustness gap on a load-bearing enumeration (P1) and seven minor/presentational items (P2) warrant revision. No fatal flaw (P0).

---

## Axis 1 — Four-flip unlock of ⟨4,4,5⟩ rank-63 over ℤ

**Flip-pair algebra (verified).** With bit representatives and `x⊕y = x+y−2x⊙y`,
`F(S')−F(S) = 2u[dc − (b⊙d)c − d(c⊙e)]`, exactly as REPORT:26–28. The code's `law` (verify:140–151) returns `col(u,d,c) ^ col(u,b&d,c) ^ col(u,d,c&e)`, the mod-2 reduction of the bracket; `direct` asserts `(C ^ c) == law(...)` (verify:1349), i.e. the carry increment equals the law. The common space `H = J₀ + uB⟨c,e⟩ + u⟨b,d⟩C + A(bc+de)` satisfies `J_S = H+Abc`, `J_{S'} = H+A(b+d)c`, `J_S+J_{S'} = J_S+Adc` (REPORT:32–36); I checked the span identities over 𝔽₂ (e.g. `span{bc+de,(b+d)c} = span{(b+d)c,d(c+e)}`). The cross block `Adc` is realized in code as `cols(d,(1,d,c),i)` (verify:1170–1172, 1626–1637). The "gain/lose ≤ dim A−1" claim holds because `ubc ∈ ubC ⊆ H` and `u(b+d)c ∈ u⟨b,d⟩C ⊆ H`.

**Non-invariance of the mod-4 obstruction (verified).** The switching criterion (REPORT:38–42) is correct: with `k=K_S+H`, `P=(H+Abc)/H`, `Q=(H+A(b+d)c)/H`, attainable carry sets are `k+P`, `k+Q` (the increment lies in `H`, checked term-by-term), so equality ⟺ `P=Q`, switch ⟺ `k∈P△Q`, common detector ⟺ `k∉P+Q`. The GL₂(𝔽₂) transport via `YG, ZG^{-t}` lifted invertibly mod 4 (REPORT:46–50) is valid: `(YG)(ZG^{-t})ᵗ = YZᵗ` exactly, and recanonicalization changes the residual by `J`. The §3 switches and the 445 unlock concretely demonstrate non-invariance.

**The 127 / 553,190,400 census (verified sound).** Mode-2 groups `(52,57,58,59),(44,49,56,60),(16,17,24),(29,35,41)` (verify:1233). The move is `(U,V)↦(EU,E^{-T}V)` for elementary `E`, generating the full GL_q orbit; unordered orbit size `|GL_q(2)|/q!` = 840 (q=4), 28 (q=3), 3 (q=2), asserted by closure (verify:1228). Product `840²·28² = 553,190,400` ✓. The group-completeness guard `Σq(q−1) = #mode-2 moves = 36` (verify:1236) is exhaustive because `audit` forbids seed reductions (verify:264), so no third-factor class is hidden by zero-producing flips. Distinct shared third factors make the Cartesian product injective.

The two-stage filter is exact, not merely a relaxation: `B₀` carries all mode-0/1 blocks (row-spans preserved under the orbit) plus fixed mode-2 blocks; each group's relaxation equals `(span U_k⊗span V_k)⊗C`, containing every bilinear derivative. I verified `R = B₀ + Σ mode2(U_k)` equals the **true** tangent image of each product vertex (changed-term mode-0/1 blocks lie in `B₀`; mode-2 blocks are added explicitly), and all carries agree mod `B₀` because the actual increment lies in `A⊗⟨b⟩⊗w ⊆ B₀`. Hence the 756-tuple elimination (`3·9·28·1`, asserted verify:1264) gives exactly the mod-4 liftable set; `need(len(ans)==len(LIFTS)==127)` (verify:1280). Failures `553,190,400−127 = 553,190,273` ✓.

**Integer lifts (verified).** `integer` (verify:211–222) checks every one of the 6400 coefficients equals 0 over ℤ (the redundant `%4/%8/%16` are harmless), for all 127 lists; `parity(W)==tuple(R0)` and `max(abs)==2` are asserted (verify:1283–1289). Exact ℤ identity implies mod 8/16. The exported JSON bytes are regenerated and SHA-pinned (verify:1326–1330, `c55b9bb4…`), and the coefficient census `2927+347+199+21+34 = 3528 = 63·56` ✓ is indirectly pinned by that SHA. The shortest path replay asserts the four pre-step vertices fail and `j==0, length==4` (verify:1313–1314); radius-4 uniqueness is asserted (verify:1215). Distance histogram `1+6+16+38+57+9 = 127` ✓; rank histogram sums to 127 ✓.

**Necessity/uniqueness scope.** Radius BFS keys are exact (symmetric difference of term serials; new terms checked absent, verify:1166), projection is a fixed linear map killing the seed image (verify:1142) with full fallback on inconclusive results — no probabilistic inference. `need(hits==[(4,parity(LIFTS[0]))])` proves no liftable vertex at distance ≤3 and exactly one at distance 4 in the ordinary-flip graph. See P2-4 on wording scope.

---

## Axis 2 — Exact flip-carry cohomology law

All derivations audited and correct:
- Carry increment in `H`; image update formulas; cross block `Adc` (Axis 1).
- Quotient-image switching criterion and "no pair-only test" (REPORT:38–44) — valid since `k` depends on target and untouched terms.
- Deletion/splitting (REPORT:52): split image `J_S+xBc+xbC`, carry change `(x⊙(u⊕x))bc ∈ Abc`; I verified `J_new = J_0+Abc+uBc+ubC+xBc+xbC`. Hence split preserves success, merge preserves failure; identical-pair removal carries its tangent contribution. Correct.
- **Minimum lengths.** Arbitrary integer target, 2 terms (REPORT:56): for `s=(1,1,1), t=(1,2,2)`, `z=col(2,3,1)=E211+E221`, old carry `K=z∉U`, new carry `K'=z⊕E121∈V` (both summands in `V` via `a=(1,3,1)`'s mode-0 block). I confirmed `flip(0,s,t)={(1,3,1),(1,2,3)}` preserves the bit sum `E111+E122`. The code checks the proxy `z∈U, z∉V` (verify:198) — see P2-2. "No one-term flip" is trivial (a flip needs a pair). Bit target, 2 terms cannot switch (REPORT:58): criterion `b⊙d∈⟨b,d⟩` or `c⊙e∈⟨c,e⟩`, proved by quotienting `(B/⟨b,d⟩)⊗(C/⟨c,e⟩)`; invariance under `(b+d)⊙d = b⊙d+d` etc. holds. The exhaustive 756 ordered nondegenerate pairs in 2,2,3 matches `3·(3·2)·7·6 = 756` (verify:155–190); persistent obstruction in 1,3,3 checked. Three-term bit switch (REPORT:60–67): I recomputed target mask `585^195^45 = 679`, carry `65^8 = 73`, detector `4095` (all 12 bits), ranks 11/12, and the code asserts `(11,4095)/(12,0)` (verify:184–186). Target rank 3 confirmed via independent last-leg slices. Minima correctly scoped to fixed targets; zero-target treated separately (§7).

---

## Axis 3 — ⟨4,4,4⟩ R47 isolation & ⟨5,5,5⟩ R96 bounds

**⟨4,4,4⟩ (verified; accounting clarification needed).** Per-leg factor distinctness is implicitly certified: `need(len(set(start))==len(start)==6486)` (verify:1471) forces all `6·C(47,2)` pluses present, hence every pair differs in all three legs; `audit` forbids reductions; `direct` asserts 0 moves (verify:1362). Splits `47·3·(2¹⁵−1) = 4,620,147` ✓ (complementary choices halved, unique repeated pair identifies term+leg). BFS from pluses asserts `len(seen)==12729`, `back==12972` (verify:1526); every reducible exit is checked to merge uniquely to the seed (verify:1512–1516). Component table re-summed: vertices `6·946+42·13+270·6+312·3+1317·3 = 12,729` ✓; incidences `71,880` ✓; exits `12,972` ✓; components 971. The batch certificate relaxation (opposite-pair basis + free remaining vector) contains every cross block (dependent pairs already in `B`), and per-member target+pairing are checked (verify:1518–1521). Slice certificate `E_s = aBC+AbC+ABc` realized by `protected` (verify:1452–1463), `K∉J+E_s` asserted for every seed term; the plus-exclusion projection argument (REPORT:172–174) checks out term-by-term.

**Accounting (P2-3):** the 6,486 pluses are a **subset** of the 12,729 irreducible R48 vertices (`seen ⊇ start`). Thus the length-48 total is `12,729 + 4,620,147 = 4,632,876` (REPORT:5) — **correct**. The question's framing "6,486 + 12,729 + 4,620,147 = 4,632,876" double-counts the pluses (that sum is 4,639,362). The report is right; recommend an explicit inclusion sentence to prevent reader miscounting. The rank-49 excursion caveat (REPORT:192) is honestly scoped.

**⟨5,5,5⟩ (verified).** 66 direct flips asserted (verify:1362); mode split 10+44+12 ✓. Joint detector persists through radius 3 and vanishes at radius 4, asserted by `need(bool(red(C,Joint))==(j<3))` (verify:1203); fourth-shell edges use radius-3 span + last cross block with full fallback. Family: greedy disjoint groups, orbit sizes 3/28/840 asserted, cross-group and vs-untouched disjointness asserted (verify:1370–1380), and every orbit term's shared-mode block lies in the neighborhood joint image `Q` with `C∉Q` (verify:1365, 1376) — so all `3¹⁷·28·840 = 3,037,376,633,760` vertices fail ✓ (the other two mode-spans are unchanged, so checking only shared-mode blocks suffices). The 16-step greedy walk asserts all 64 candidates fail (verify:1404); 512-step segments certified by joint span with bisection (verify:1418–1440). "Counts may overlap and are not added" (REPORT:160) — correct caveat. PF/PFR certification (verify:1590–1707): the pair-key skip for disjoint flips is sound (any q-vs-unchanged reduction already makes `P` reducible); `block` reductions modulo `E_s` and seed-pair omission are valid; retries use `J+J_P+`actual cross block with `need(red(C,R))`. `Pcount==len(Pset)` asserted (verify:1666). Table values re-summed consistently.

---

## Axis 4 — Inclusion-minimal dual detectors & ternary L=13 narrowing

**Detectors (verified).** `audit` asserts `D` pairs oddly with the carry and evenly with every tangent column (verify:267–271), and restricted equation rank `= |D|−1` (verify:273) ⇒ one-dimensional dependency spanned by the full-support `D` ⇒ inclusion-minimal ✓. **Weights confirmed exactly by literal list length:** DET["444"] lines 354–501 = **148**; DET["445"] 504–684 = **181**; DET["555"] 687–921 = **235** (one entry per line). Restricted ranks 147/180/234 ✓. Flattening-rank computation (verify:275–281) is correct; the quotient-transport claim (REPORT:87–89) is mathematically valid (D descends, π(J_S)⊆J_π(S), D̄(πK)=D(K)≠0) with the stated canonical-bits caveat — but it is prose-only (P2-1/P2-5). "Old weights" 272/320/541 are external comparisons not re-checked here (P2-6).

**Ternary theorem (verified sound, conditional on cited inputs).** Reduction to minimal counterexample, injective flattenings, pair rank exactly 8 (floor 8 for (3,5); connectedness `r≥4+5−1` for (4,5)), no whole fiber (radical), no proper cancelling subsum, no proportional pair points, length ≥13, `r+c≤L` — all correct (REPORT:272–276). `solve3` (verify:2082–2125) checks purity, builds `W+T(P)`, and asserts consistency via `0 not in E` (pivot-at-constant ⟺ contradiction) — the exact linearized criterion. Cover machinery audited: `left3` exchange map `g(y)=y+v_i y_i(e_i−v)` sends `v↦e_i`, fixes other units, invertible since `1+v_i(1−v_i)=v_i≠0` (verify:1916–1925, bijection asserted); `better3` pruning via marking table; `right3` normal form; `subflags` transporter `h_u^{-1}gh_s` with ≤12 generators (subgroup of stabilizer ⇒ coverage preserved); `planes` bitset rank-one criterion; the (4,5) full-span filter requires exactly 27 zero strings among 6561 (nullity 3 ⟺ rank 5), implemented by bit-sliced population count compared to `27=0b11011` (verify:2375–2385) — correct. `masksfast` demands ≥5 extra pure points and 7-round connectivity on 8 indices ✓. Table arithmetic re-summed: (3,5) systems **82,064**, adjustments **7,240**, left lists 73 ✓ (asserted verify:2394); (4,5) systems **13,053**, adjustments **2,087**, left lists 167 ✓. Length consequence (REPORT:331–339): connectedness `dims sum ≤ r+1 ≤ L+1 = 14` eliminates all ordered formats except (4,4,4) with all pair ranks 9 ✓. Intervals `16≤L₂*≤28`, `13≤L₃*≤32` unchanged ✓. The mod-9 nonlinear absorption is prose-only (P2-5); the (4,5) totals lack a `need` guard (**P1**).

---

## Axis 5 — Exact arithmetic, code-to-prose fidelity, novelty

**Arithmetic purity (verified).** 100% Python `int`/bitmask arithmetic; `//` only; no floats/complex/asserts; deterministic SHA-256 projection vectors and LCG (`state*1664525+1013904223 & 2³²−1`, verify:1392). `need` exceptions remain active under `-O`. Verifier reads no external files (embedded DATA/LIFTS). ✓

**Fidelity (verified, minor gaps).** `flip`/`moves`/`law`/`kmplus`/`reduce2`/`reductions`/`protected`/`full` all match the prose conventions (including §5 output convention `u_s←u_s⊕u_t, v_t←v_t⊕v_s` and the JSON order strings). The §7 zero-target corollary count `7·4·3+7·3·2 = 126 = 84+42` matches the analytic proof and the supplementary snippet; binary contraction trials `13420+14079+11906+11082 = 50,487` asserted (verify:1783); endpoints 28/32 terms and pairings asserted (verify:1799–1800, 1824, 1837). Gaps: P2-2 (§3 proxy), P2-7 (pf vs cube per-member asymmetry — sound but worth a note).

**Novelty accounting (good).** Explicit "no optimal-rank proof / no historical priority" (REPORT:15); external inputs cited as inputs (REPORT:270); heuristic search disclaimed ("integer identities themselves are the proof", REPORT:154); open problems stated (minimum weight, full component classification, remaining ternary four-cube); supplementary cross-check labeled non-required (REPORT:363). No overclaim detected.

---

## Findings

**P1-1 — Missing regression guard on the load-bearing (4,5) ternary totals.** `run8` asserts only `totals[3]==82064 and totals[-3]==7240` (verify:2394); the (4,5) counts 13,053/2,087 (REPORT:305–319), which exclude the (4,5,5) format in the L=13 narrowing, are print-only. `solve3` enforces that every *enumerated* system passes, but a silent enumeration regression would not be caught. **Fix:** add `need(totals[4]==13053 and totals[-4]==2087)` (and ideally assert the 555 group multiset `{2:17,3:1,4:1}` behind `3¹⁷·28·840`).

**P2-1 — Print-only numerics pinned solely by the claimed stdout hash.** Detector/flattening ranks, carry weights 396/477/980, shell counts, joint dims 4089/8305/9411/10738/11655, detector weights 630/1289/2315, 445 distance/rank histograms and the 18–55 twos range (verify:1283–1301; REPORT:148), 976 batches/6321 boundary (REPORT:190), 292 retries (REPORT:207), 8127/9611/9621/6853 (REPORT:160) are computed exactly but not `need`-guarded; they rely on stdout SHA-256 (REPORT:356), unverified here. Detector weights 148/181/235 are independently confirmed by list length. **Fix:** assertion-back the load-bearing table values or label them stdout-hash-pinned observations.

**P2-2 — §3 two-term example checks a proxy.** REPORT:56 claims the flip removes the obstruction for target = bitsum + 2·col(2,3,1); verify:194–198 checks only `z∈U, z∉V`, not the constructed target/new carry `K'=z⊕law∈V`. The claim is correct (hand-verified). **Fix:** construct `M` and assert both carry memberships.

**P2-3 — 444 plus accounting clarity.** REPORT:5/178–190: the 6,486 pluses are included in the 12,729 irreducible total (verify:1469–1471, 1526); `4,632,876 = 12,729+4,620,147`. The report is correct; the question's sum double-counts. **Fix:** state the inclusion explicitly.

**P2-4 — Scope of "unique liftable vertex at distance four."** REPORT:3 uniqueness is within the ordinary-flip ball (verify:1215); mixed split/merge/plus paths of length ≤4 are obstructed by §2 monotonicity and §6 P/PF/PFR but not exhaustively enumerated. **Fix:** make the ordinary-flip scope explicit in the header.

**P2-5 — Ternary mod-9 absorption is prose-only.** REPORT:278–283 nonlinear coefficient/factor absorption and relation-killing are argued, not executable; `solve3` checks the linearized crux (verify:2124). **Fix:** label as proof sketch or spot-check a few adjusted lifts.

**P2-6 — External inputs unreplayed.** Thin-mode exclusions, (4,4) floor 9, (3,5) floor 8, L≥13, prior census/"old weights", archive SHA and local-code line references (REPORT:13–15, 71, 81–83, 270) are outside this directory. **Fix:** mark conditional conclusions explicitly.

**P2-7 — Verification-scope notes.** Runtime/SHA claims (REPORT:341–364) not reproducible in this read-only audit; `pf`'s `anchor_job` certifies by subspace nonmembership without the per-member target/pairing check that `cube` performs (verify:1551–1560 vs 1518–1521) — sound (bit-sum preserved automatically) but worth a sentence.

---

## Bottom line

The flip law, cohomology switching criterion, exact 127/553,190,400 census with ℤ lifts in {0,±1,±2}, the 444 rank-48 closure (4,632,876 vertices, pluses included), the 555 radius-4 and 3,037,376,633,760-vertex obstructions, the inclusion-minimal 148/181/235 detectors, and the ternary L=13 → (4,4,4) all-pair-ranks-9 narrowing are all mathematically sound and faithfully implemented with exact integer arithmetic. Recommend **PASS_WITH_FIXES**: add the (4,5) totals guard (P1) and address the seven minor clarity/robustness items (P2).
