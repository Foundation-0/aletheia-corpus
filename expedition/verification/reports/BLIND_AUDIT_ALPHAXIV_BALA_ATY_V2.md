# Blinded Independent Mathematical & Scientific Peer Audit — V2

**Package:** `scratch/track1a_aty_bala/alphaxiv_paper/` (`paper.tex` 217 ln, `paper.md` 145 ln, `references.bib` 78 ln, `METADATA.json`)
**Evidence base:** `FINDINGS.md`, `WHY_PEEL_AND_UNLOCKS.md`, `ASTRA_SELF_METAREFLECTION.md`, `BalaSupercongruence.lean`, `HypAtiyahSutcliffe.lean`, `verify_genus1_asd_s34.py`, `verify_bala_s_wall.py`, `verification/bala.1.csv`, `verification/axioms.log`
**Date:** 2026-12-15 · **Mode:** adversarial, zero-trust; all arithmetic cross-checks re-executed read-only (`python3 -I -B`), no files in the package or evidence tree modified.

## Verdict: FAIL

**BLOCKING: 3 | MINOR: 8**

The headline classification statement (Theorem B), the 192-case genus-1 ASD finding (independently replayed in full: **192/192 pass, 0 failures**), the 2,430-case grid statistics, the formalization-scope disclosures, and every geometric threshold/negative-control number check out. The package is **not submission-ready** because three scope/completeness claims in §5–§7 are contradicted or unsupported by the package's own primary evidence. All three are remediable by honest rewording (or by supplying the missing proofs); none impugns Theorem B itself.

---

## BLOCKING issues

### B1. False completeness claim: "the remaining 13 non-(m=0) passing rows decompose into two exact arithmetic mechanisms"
- **Where:** `paper.tex:148` ("passes beyond step 2 only in two sharply classified regimes"; "The remaining $13$ ... decompose into two exact arithmetic mechanisms"), `paper.tex:185` ("Section~\ref{sec:geom} classifies every passing row beyond step 2"); parity `paper.md:89`, `paper.md:115`.
- **Evidence:** `ASTRA_SELF_METAREFLECTION.md:236` explicitly states: "W77–83's two mechanisms leave four of the 13 extra passing rows uncovered ... $(6,5,5,1,1)$, $(5,5,3,2,1)$, $(5,5,3,2,2)$ and $(5,5,4,2,2)$. None has $(s,p)=(4,7)$ or both $p\mid s$ and $p\mid m$." Independently confirmed from `verification/bala.1.csv`: the 13 non-(m=0) passing rows at s≥3 are exactly 4 harmonic rows (s=4,p=7), 5 Jacobsthal rows (s=5,p=5,m=5), plus the 4 rows above, which satisfy neither mechanism's hypotheses ((5,5,3,·,·),(5,5,4,2,2): p∣s but p∤m; (6,5,5,1,1): p∣m but p∤s).
- **Impact:** The paper asserts an *exact locus* classification that the evidence shows is incomplete (9/13 explained, 4/13 open). This is an overclaim of exactly the kind the paper's own epistemic section warns against.
- **Required fix:** State that 9 of the 13 rows are explained by the two mechanisms and list the 4 residual rows as unclassified (or supply a mechanism for them). Change "classifies every passing row" accordingly in §6.

### B2. Universal valuation cap "v_p(Δ_r) ≤ r (ordinary) / ⌊3r/2⌋ (supersingular)" is false as written
- **Where:** `paper.tex:158` ("For $s\in\{3,4\}$ the single-term tower drops to $\valp(\Delta_r)\le r$ in the ordinary case (and to $\lfloor 3r/2\rfloor$ in the supersingular case)"); parity `paper.md:94`.
- **Evidence:** (i) The paper's own m=0 baseline (`paper.tex:148`) has v_{0,s}(N;−4)=(−1)^N C_N satisfying the full p^{3r} tower for **every** s, so v_p(Δ_r)≥3r>r there; `ASTRA_SELF_METAREFLECTION.md:229` flags precisely this: "The $m=0$ specialization satisfies the full tower for every s ... contradicts a universal upper cap on individual valuations from genus alone." (ii) At (s=4,p=7) (supersingular for E_4), the harmonic cancellation gives v_7(Δ_1)=2>⌊3/2⌋=1 and v_7(Δ_3)=5>⌊9/2⌋=4 — the evidence's own valuation table (`WHY_PEEL_AND_UNLOCKS.md:50`, ν_p(Δ_{1..4})=[2,3,5,6]) violates the stated cap.
- **Impact:** A displayed quantitative bound presented as fact is refuted by cases the paper itself reports; genus alone does not bound individual valuations.
- **Required fix:** Restrict to the tested nonzero-m, non-exceptional cases, or relabel as a generic/expected behavior ("generically", "on the tested grid away from the harmonic-cancellation prime and m=0"), citing the exceptions explicitly.

### B3. "the depth r=2 case admits a complete elementary proof" / "is proved elementarily" is unsupported by the supplied evidence
- **Where:** `paper.tex:162` ("admits a complete elementary proof via carry-threshold isolation"), `paper.tex:197` item (a) ("the depth $r=2$ case is \emph{proved} elementarily"); `METADATA.json:4` abstract ("proved at r = 2"); parity `paper.md:98`, `paper.md:127`.
- **Evidence:** The most recent internal audit, `ASTRA_SELF_METAREFLECTION.md:243`, assesses the r=2 argument as a sketch: "W67–72 sketches a digit argument at $v(p^2)-v(p)$. The treatment of scaled indices, the Fermat-quotient identity and extension to arbitrary $n$ need proofs." The Fermat-quotient identity is only *numerically verified* for 12 primes (`verify_genus1_asd_s34.py:225-232`), and the carry-threshold sketch in `WHY_PEEL_AND_UNLOCKS.md:60-66` is written for n=1. No complete all-p, all-m, all-n r=2 proof exists in the evidence tree.
- **Impact:** Overclaim of proof status for the universal r=2 instance of eq. ( ASD ); the abstract and metadata propagate it.
- **Required fix:** Either include the complete elementary proof (all primes, scaled indices, arbitrary n, and a proof — not a 12-prime check — of the Fermat-quotient identity), or downgrade every occurrence (tex, md, METADATA.json) to "proof sketch with verified mechanism at r=2; complete proof pending", keeping the conjectural label for r≥3.

---

## MINOR issues

1. **`paper.tex:185`, `paper.md:115` — "(405 of 405 per step at p=5)" is a false attribution.** Recomputed from `verification/bala.1.csv`: at p=5 there are 45 cases per step (9 m-values × 5 (n,r)), all passing for s=1,2 (**45/45**); 405/405 is the count across **all nine primes**. Fix: "(405 of 405 per step across the nine primes; 45 of 45 at p=5)".
2. **`paper.tex:162,197`, `paper.md:98,127` — "84 in an independent replay" overstates independence.** `ASTRA_SELF_METAREFLECTION.md:238-242`: the 84 omitted cases were filled "with its same modular evaluator ... This expands coverage without increasing implementation independence." Fix: "84 in a replay with the same modular evaluator (coverage completion, not implementation-independent)". (The 192/192 count itself is correct — independently replayed by this audit on the full rectangular grid.)
3. **`references.bib:8-13` (coster) — bibliographic details unsupported.** "Binomial sums and hypergeometric series, J. Number Theory (1988)" appears in no evidence file; `FINDINGS.md:7` credits Coster only via Li's README. Coster's known 1988 work is the Leiden PhD thesis *Supercongruences*. Verify the title/venue or correct to the thesis before submission.
4. **`references.bib:62-69` (handelman) — journal/volume/pages likely wrong.** "Trans. Amer. Math. Soc. 300 (1988) 331–351" is not corroborated by any evidence file; the standard citation for "Positive polynomials on compact semi-algebraic sets" is Indiana Univ. Math. J. **37** (1988), 575–594. Verify against the actual source.
5. **`references.bib:15-27` (osburnsahu, oss) — titles unverified.** The evidence (`FINDINGS.md:7`) links only the arXiv IDs 1201.6195 / 1612.06386; the displayed titles are not corroborated anywhere in the evidence tree. Confirm both titles against the arXiv records.
6. **`paper.md:123` — citation parity gap.** The tex basis-collapse paragraph cites `\cite{svrtan,tarlowski}` (`paper.tex:193`); the md rendering of the same paragraph carries no [8,9] markers although both entries are listed in the md references. Add the markers.
7. **`paper.tex:146`, `paper.md:87` — "C_4: W²=u⁴−1 has Weierstrass model E_4: y²=x³−x" is imprecise.** The relation is a twist/2-isogeny (the map (u,w)↦(u²,uw) has degree 2), not an isomorphism; Frobenius traces agree (verified, `verify_genus1_asd_s34.py` part 2). Use "a twist of" / "2-isogenous to" as done for s=3. Hedged as structural motivation, hence minor.
8. **`paper.tex:164`, `paper.md:106` — scan scope unstated.** The mod-125 single-binomial scan (`verify_genus1_asd_s34.py:380-397`) covers s∈{1,2} at p=5; the paper says "admit no nonzero base" without the s-qualification. Add "for s∈{1,2} at p=5".

---

## Verification table (major quantitative & scope claims)

| # | Claim (paper locus) | Evidence cross-check | Status |
|---|---|---|---|
| 1 | Theorem B iff statement (tex:57-63) | FINDINGS.md:25-31 identical quantifiers & bases | MATCH |
| 2 | Quadratic identity eq:quad (tex:84) | FINDINGS.md:46-50; `gauge` BalaSupercongruence.lean:32, arbitrary comm. ring | MATCH |
| 3 | Sharp Δ=2250=18·125, p=5,m=n=r=1,s=2 | recomputed exactly: 2250; `sharpExponent` lean:131 | MATCH |
| 4 | `wall` Δ≡85 mod 125 at s=3 | recomputed: 85; lean:132 | MATCH |
| 5 | c=−27/4 → 158102485/1024 ≡ 15 mod 125 | recomputed: 110·24⁻¹ ≡ 15; FINDINGS.md:150 | MATCH |
| 6 | C(3k,k) variant ≡ 30 mod 125 | FINDINGS.md:150; verify_bala_s_wall.py:160-166 control | MATCH |
| 7 | E_1(c)/25 ≡ 2c⁴+3c³ / 3c⁴+3c²+4c mod 5; sole unit root 1≡−4 | recomputed values (0,0,1,3,4)/(0,0,3,2,2); FINDINGS.md:152-156,196-200 | MATCH |
| 8 | Grid 2,430 cases / 1,296 direct matches / per-step 405,405,45,49,53,46 | CSV recount: 2430 rows; pass per s = {1:405,2:405,3:45,4:49,5:53,6:46}; FINDINGS.md:406 | MATCH |
| 9 | "(405 of 405 per step at p=5)" (tex:185) | CSV: p=5 gives 45/45 per step for s=1,2 | **FAIL → MINOR-1** |
| 10 | 9/81 m=0 baseline; 13 extras "decompose into two mechanisms" (tex:148) | CSV: 13 extras confirmed; 4 rows fit neither mechanism; ASTRA:236 | **FAIL → BLOCKING-1** |
| 11 | Harmonic −3/16−5/48=−7/24≡0 mod 7 (s=4,p=7) | verify_genus1_asd_s34.py:199-201 exact Fraction check | MATCH |
| 12 | Jacobsthal collapse (5,1),(10,2) pass; (15,3),(20,4) fail; p=7,m=7,s=7 | script part4(d): (3,6),(4,6),(1,3),(1,2); p=7 (3,6) | MATCH |
| 13 | ASD eq. mod p^{2r−1}, 192 checks (108+84), s∈{3,4}, 7 primes, m∈{1,2,−1}, n∈{1,2}, r≤4/3 | **this audit replayed the full rectangular grid: 192 checks, 0 failures**; ASTRA:238-242 documents the 84-case fill | MATCH (wording → MINOR-2) |
| 14 | r=2 "complete elementary proof / proved" (tex:162,197; METADATA:4) | ASTRA:243: scaled indices, Fermat-quotient identity, arbitrary n "need proofs" | **FAIL → BLOCKING-3** |
| 15 | Cap v_p(Δ_r)≤r / ⌊3r/2⌋ (tex:158) | m=0 rows ≥3r; WHY_PEEL:50 s=4,p=7 [2,3,5,6] breaches both bounds | **FAIL → BLOCKING-2** |
| 16 | Neg. controls: a_7=+3 fails r=3,4; −p³ fails p=5 | script part3(b): [3,4,5] vs [4,5,7]; part3(c): [·,4,6] vs targets [3,5,7] | MATCH |
| 17 | s=6 split Jacobian: ν_7=7 at r=4 vs single factors 5,4 | script part4(a): v_split=7, (5,4) | MATCH |
| 18 | Dwork ratios [16,11,16,11] mod 25 | script part3(a) exact check | MATCH |
| 19 | d=3,4 mod-125 scan: unique survivor c=0 | script part5(a): surv==[0] for d=3,4 × s=1,2 | MATCH (scope → MINOR-8) |
| 20 | RS bases {−16,−27,−64,−432}, d_α={2,3,4,6}, cliff to p¹, α=1/4 n=2 drop 3→2 | script part5(b,c): all exact checks | MATCH |
| 21 | p=5 base classes mod 5^{R+2} "proved" (tex:179,198) | ASTRA:277-320: proposition + first filter + uniform estimate + exact failure depth; "one prime, two signed choices" = m=0,m=−1 | MATCH |
| 22 | s=2 survivors in [−64,64] precisely {−4,0} | **re-executed scan** (all m∈−3..5): [−4,0]; verify_bala_s_wall.py:152-155 | MATCH |
| 23 | Four-evaluation local test: 28 primes 5≤p≤113 | ASTRA:336; π(113)−2=28 ✓ | MATCH |
| 24 | Stable next digit: 324/162 comparisons pass; +1 power fails | ASTRA:342 (254/129 fail at one more power) | MATCH |
| 25 | G_k supports 1,176,28244, zero negatives (k=2,3,4) | ASTRA:356,495; FINDINGS.md:262 (176) | MATCH |
| 26 | F = 155288²−136·102·1752·1002 = −237988544 | recomputed exactly; ASTRA:130 | MATCH |
| 27 | 16,295 negatives, degrees 19–23, histogram 6,12,189,799,15289 | ASTRA:186-190 table; sum=16,295 ✓; FINDINGS.md:330-336 | MATCH |
| 28 | M* ∈ [536351384/10⁸, 536351385/10⁸); 2.68× margin | ASTRA:256 exact rational bisection; 5.36351384/2=2.6818 ✓ | MATCH |
| 29 | Q=Q_low+(2−a)R_2; 2,019,607 / 16,507 positive; 0 negative | FINDINGS.md:330-336; WHY_PEEL:117-120; ASTRA:247-252 (16,507=16,295+212) | MATCH |
| 30 | Lean: 14+9 named queries, 40 total [] incl. helpers, zero sorry/axioms | lean files: 14 + 9 `#print axioms` counted; axioms.log: exactly 40 `[]`; grep sorry/axiom: none; FINDINGS.md:404-405 | MATCH |
| 31 | Formalization scope: finite/algebraic core only; universal theorems written, not formalized | tex:189-191 Scope + item (e); ASTRA:205-210 lemma-boundary accounting | MATCH (honest) |
| 32 | Genus trichotomy g(s)=⌊(s−1)/2⌋; E_3 cond 36 η(6τ)⁴; E_4 cond 32 η(4τ)²η(8τ)² | elementary genus ✓; script part2: eta coeffs = a_p at 12 primes; carry-threshold & q_p(4) identities exact | MATCH (model wording → MINOR-7) |
| 33 | Prior-art lock: Bala/Coster/Osburn–Sahu/OSS/Li/DiscoCharlie/Svrtan/Tarlowski distinguished; no PR#343/34346 or 655/659 confusion | FINDINGS.md:5-15; paper contains no PR numbers, no portal IDs; DiscoCharlie alternate sum factors correct | MATCH (bib details → MINOR-3/4/5) |
| 34 | METADATA.json valid; LaTeX environments balanced; all \cite keys in bib; no unused keys | json.load OK; begin/end counts equal; cite-key set = bib-key set | MATCH |
| 35 | Zero internal jargon/IDs/host paths in all four files | regex scan (paths, portal, SOP-, Law n, ASTRA, N0/N1/N2, PR#, 655/659): clean | MATCH |

## Strict Reliability Checks — summary

1. **Exact object & prior-art lock:** PASS on prose distinctions and IDs (no PR-number or portal confusion); bibliographic *details* for Coster/Handelman/Osburn–Sahu/OSS unverified or likely wrong (MINOR-3/4/5).
2. **Formalization scope:** PASS — 14+9 vs 40 accounting exact; Scope paragraph and item (e) honest; no end-to-end formalization claimed.
3. **Conjectural status:** PARTIAL FAIL — 192/192 verified & conjectural-for-r≥3 labeling correct, but the r=2 "proved/complete elementary proof" label is unsupported (BLOCKING-3).
4. **Mathematical accuracy of displayed numbers:** PARTIAL FAIL — all thresholds, negative controls, F-value, histogram, base-class proposition verified; the valuation cap (BLOCKING-2), the 13-row decomposition (BLOCKING-1) and the 405-at-p=5 attribution (MINOR-1) are wrong as written.
5. **Hygiene:** PASS — valid JSON, balanced environments, complete cite keys, zero jargon/paths.

## Remediation path to PASS_WITH_MINOR

Fix B1 (acknowledge 4 unclassified rows), B2 (qualify the cap), B3 (downgrade r=2 to sketch or supply the full proof, in tex+md+METADATA.json), and MINOR-1/2 (one-line corrections). Then re-verify the bib entries (MINOR-3/4/5) against the actual sources. Theorem B, the ASD grid finding, and all geometric certificate numbers require no change.
