# Repair receipt: 7 of 7 audit items addressed (P1-2 with a corrected formula)
M = MANUSCRIPT.md, V = verify_j3o_g9_supremum.py, X = mutate_j3o_g9_supremum.py, R = OPUS68_J3O_G9_SUPREMUM_REPORT.md (there is no REPORT.md here).

**Deviation, P1-2.** The derivative formula in the audit and the brief, y²sm²(T²−80/81)[8m+s(T²+28/81)−32y] with T = sin θ, is **false**, so it was not used.
For lengths (s,m,m,s) the N-derivative is zero at *every* θ. Counterexample y=s=m=1, sin θ=4/5: exact oracle value 0, formula 32809216/4100625.
The conclusion (witnesses critical along N) is true. It is now proved by the correct identity M:219 and by a symmetry argument M:223.

| Item | Fix |
|---|---|
| P1-1 | M:95 invariants y·abs(p₃)², y·abs(m₁)²; M:99 order of reductions; M:191 boundary y=0, E=O(y²); M:197 SL₂ first, L orthogonal; M:199 Spin(8) alone; M:161 invariant in slots 1, 3; M:153-155, 177 no division at Δ=0 or d=0 |
| P1-2 | M:211-225 Lemma 5; M:227 kernel; M:229 inertia; M:288; V:1152-1176 identity for free lengths and angle, zero at both witnesses, all 78 gradient components exact at both; X:110-116 |
| P2-3 | M:67 ordered frame (1,e₁,e₄,e₅), j=e₂, conjugate-first; M:111 pairing 2⟨β,γ⟩; M:185; V:362, 549 frame check; V:633 conjugate-first; X:43-44, 56 |
| P2-4 | M:233-243 (a) < 2⁻¹³⁰, (b) ≤ 23·2⁻¹²⁰, shift 2⁻²⁰; V:1245-1247, 1325 exact budget check; X:125-127 |
| P2-5 | (i) V:1100, X:107; (ii) V:1342, X:121-122; (iii) V:1345-1356, X:123-124; clean exit 1, empty stderr, assigned check in baseline X:166, 178 |
| P2-6 | M:52-55 G8x64 = 64 G₈ = 128 ∇_C Q₈ with proof; V:314, 507; X:36-37; R:20 |
| P2-7 | R:22-24 and M:50, 304, 324 four seeded triples, quaternionic test separate; V:511-523 cyclic identity and pairings as polynomial identities in 37 variables; X:39-40 |

**Totals.** Checks 72 → 84 (2623 → 2875 items), 0 failed. Mutants 86 → 107, all killed on the assigned check, 0 survivors; baselines 9 → 11, CLI cases 5.
**R4.** `run_r4.py --write` exit 0, `--check` exit 0, R4 PASS in three modes. Lint: 0 asserts, 0 float/complex, 0 true divisions. No `__pycache__`.
**Not done.** The repaired proofs have not been re-audited. Theorems 1-4 and v are unchanged; sup = v for all traceless C stays open (v ≤ sup ≤ 3v).

SHA256SUMS.txt:
```
cba3643d5c26f5c78c15a1741d6199edfb2b4d8d25cab7b03afe1b31db0e19fe  MANUSCRIPT.md
de83132d10f7d2a3823c9efd4a9620e52ba6b2e46ba9d43666805b8bac96f131  verify_j3o_g9_supremum.py
98cf27394572175193a25e6af4d8b2c7eaf313e02ac5025e0b460d21cca5480c  mutate_j3o_g9_supremum.py
25769f7abf1d0a293a649e9a043f332a42aca4393435cdad2f7f57aad03ee1e0  run_r4.py
87fe382f7c09a508c4ddaf1b524f5cae0f92e41da602ad947bde69f05615ccbf  R4_RECEIPT.json
7e41df995e74265f14753762e3ca21f51b9cb1926ce1895a2d2aa03b22ba212d  OPUS68_J3O_G9_SUPREMUM_REPORT.md
```
