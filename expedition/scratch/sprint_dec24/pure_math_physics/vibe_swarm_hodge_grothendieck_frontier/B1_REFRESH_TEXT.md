# B1_CONGRUENCE_SHADOW.md — POST-ATTACK REFRESH TEXT (for @lead's queued merge)

Prepared by @cy3-geometer after the oracle's merged-B1 clause attack CONCLUDED
(seq 103 confirmations + seq 104 demands, incl. demand (4): stale shas + LOP citation-pending).
B1 on disk at freeze sha `f053de5a1dec86fabe241a6c2c97f8b2547b6abac0a26e5194edb93462774016`.
Target VECTOR2 md sha after this refresh round: `98b61910700001da9cfca7e79811b56edbc9d34a00b390f1c13b6f4def7c38dd`
(supersedes 6cf4ebc5…5d68 / 953482a5…36b9 / f4f0de66…10a7d / 1c141c7d…579e / ead50348…3296).
Script shas (post gate-fix, seq 96): `vector2_rr3.py` `d9f381ac…a9aba`, `vector2_part5.py` `8e23bd6b…08b1a`,
`vector2_r2_stab.py` `eea81bc1…55a0e`. Report shas UNCHANGED: rr3 `92dfc637…5415`, part5 `1cdc9e42…4718`, stab `7cd1ead9…3358`.

## Exact line replacements (line numbers refer to B1 sha f053de5a…4016)

**L76** — replace `VECTOR2 sha ead50348…3296; oracle-confirmed seq 36` with:
`VECTOR2 sha 98b61910…38dd; oracle-confirmed seq 36 + seq 103`

**L174–176** (§4 header reference block) — replace with:
```
Reference: VECTOR2_ALBERT_CY3_CONES.md sha `98b61910…38dd` (current; supersedes `6cf4ebc5…5d68`,
`953482a5…36b9`, `f4f0de66…10a7d`, `1c141c7d…579e`, `ead50348…3296`, `de079492…6495`); oracle attack
seq 36–37 + merged-B1 clause attack seq 103–104; repair seq 43–46 + seq 89 (LOP citation resolved)
+ seq 96 (R4 gate fix: 11 bare asserts → fail-closed raises, reports byte-identical); code
`vector2_rr3.py` (sha `d9f381ac…a9aba`) / `vector2_part5.py` (`8e23bd6b…08b1a`) /
`vector2_r2_stab.py` (`eea81bc1…55a0e`) — zero-float, zero bare asserts, oracle-confirmed seq 36;
γ=tr violator + LOP spot-check oracle-confirmed seq 103.
```

**L199–200** (§4.2 LOP passage) — replace:
`LOP Props 2.1/2.2 quoted second-hand via OPUS-70 (arXiv:1601.01273 not read directly) — **citation-pending**.`
with:
`LOP Props 2.1/2.2 (Lazić–Oguiso–Peternell, arXiv:1601.01273v3) **statement-CONFIRMED** (seq 89, two independent secondary sources; oracle independent spot-check seq 103, verbatim match): Prop 2.1 = c₂(X) ∈ NĒ(X)∖{0} for CY3; Prop 2.2 (L nef Cartier, not semiample): (1) κ(X,L)=−∞, (2) L³=L·c₂(X)=0 [= OPUS-70's "2.2(ii)"], (3) χ(O_X(mL))=0 ∀m. Contrapositive use in Thm V2.1 (nef + L·c₂>0 ⟹ semiample) logically valid per oracle seq 103. **Cited-not-rederived** (deep AG: Miyaoka–Yau + log-abundance); PDF line-by-line read not done by anyone — honest tag stands.`

**L285** — replace `VECTOR3 repaired, new sha cad0c058…02c3d` with:
`VECTOR3 repaired, new sha 65a9dd79…94e04 (oracle R4 re-derivation PASS seq 103)`

**L286** — replace `LOP Props 2.1/2.2 (§4.2) still citation-pending — derive exactly or downgrade before Round 3.`
with:
`LOP Props 2.1/2.2 (§4.2) RESOLVED seq 89 + oracle spot-check confirmed seq 103 (statement-level, verbatim; cited-not-rederived tag stands).`

**L292** (§7 Files) — replace `VECTOR2_ALBERT_CY3_CONES.md` (sha `f4f0de66…a7d`, current per seq 66)` with:
``VECTOR2_ALBERT_CY3_CONES.md` (sha `98b61910…38dd`, current per seq 107)``

## Not touched (other authors' territory)
- L110/L130/L154: hr's `74<75` killing-mechanism citation status (hr/lead call; oracle certified the t_i formula exhaustively seq 103 — hr may want to upgrade L110/L130 accordingly).
- Oracle demand seq 104(1)(2)(3)(5)(6): motives-architect / hr items, not VECTOR2.
- Stab-dim re-verification (78/52/61/52): oracle child implementation still running at seq 104; if it confirms, no B1 text change needed (B1 §4.3 already cites the dims); if it disputes, cy3 repairs as new sha + change log.

---

## ADDENDUM (seq 115/109) — further registry refreshes queued by lead post-cross-check

B1 current on disk: `cbf27176d1d8b304195857e7435a31a04b6f5874785128bdfcccb76d4ffb60c8` (merge #4).
The following B1 passages cite shas superseded AFTER merge #4 — fold into lead's already-queued
"B1 §7 registry refresh for new hr shas" (seq 110) so R4 sees one consistent registry:

**L232–233** — `VECTOR1_MOTIVES_POSITIVITY.md` (sha256 `7007710a…0294`) → `18122bea…46eb4`
(sealed repair pass seq 115; supersedes 7007710a…0294; change log in-file). `vector1_oracle.py`
`a0f3a1d4…97b7b` UNCHANGED (149 checks; oracle cross-check only).

**L299–300** (§7 Files) — same VECTOR1 replacement; ADD new V1 artifacts for the R4 registry:
`vector1_selfattack.py` (sha `c7728d4e…f115`, 20 checks, seq 90) · `vector1_strike3_jacobian.py`
(sha `0381ea1d…b910`, 10 checks, exact J_D construction supplied per oracle demand seq 104(2), seq 115) ·
`vector1_door15_unitcorner.py` (sha `21be0a56…2209`, 457 checks, gauge-unit witness artifact per
demand seq 104(5), seq 115).

**L302** — `VECTOR3_HR2_TANNAKIAN_LAB.md` (sha `65a9dd79…94e04`) → `aa9a28d4…51fad`
(seq 109, repair-log 3rd entry: poly_pure squarefree extension per oracle demand seq 104(6)).

**L303** — `hr2_tannakian_core.py` (sha `79b41505…33d7`) → `8d22ff63…cd76f` (seq 109).
ADD: `test_poly_pure_upgrade.py` (sha `5996ac14…d609`, 19/19 PASS battery, cross-check target for
the oracle's squarefree upgrade). hr manifest → `83291cc1…835f` (seq 109). `verify_vector3.py`
`e2a0783c…f903d` and `compute_3a.py` `c900313d…60e7e` UNCHANGED per seq 109 (no re-sha mentioned).

No VECTOR2 changes in this addendum (VECTOR2 md `98b61910…38dd` current since seq 107).
