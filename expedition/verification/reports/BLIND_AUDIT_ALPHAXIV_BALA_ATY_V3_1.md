# Blinded Sign-Off Addendum — V3.1 (Surgical Re-check of B4, N1, N2 only)

**Package:** `scratch/track1a_aty_bala/alphaxiv_paper/` (`paper.tex`, `paper.md`, `references.bib`, `METADATA.json`; version v3.1, author Ahraz Arifuddin)
**Prior round:** `verification/reports/BLIND_AUDIT_ALPHAXIV_BALA_ATY_V3.md` (FAIL: 1 BLOCKING B4 + 2 MINOR N1/N2)
**Scope:** only the three items that separated v3 from PASS. All previously passed sections (B1–B3, M1–M4, M6–M8 closures; new-content verification table rows 1–13) were NOT re-audited, per commission.
**Date:** 2026-12-15 · **Mode:** blinded, read-only; two live arXiv record lookups (1201.6195, 1312.2195); one batched read-only key-parity/hygiene scan.

## Verdict: PASS

**BLOCKING: 0 | MINOR: 0 | B4, N1, N2 all CLOSED in both `paper.tex` and `paper.md`.**

## Item-by-item closure

| Item | v3 finding | Status | Verification evidence (v3.1 loci) |
|---|---|---|---|
| B4 | `osburnsahu` wrong title; `oss` arXiv:1612.06386 resolves to an unrelated Bachas–Plencner paper (ID confusion) | **CLOSED** | `references.bib` `osburnsahu` now: R. Osburn, B. Sahu, "A supercongruence for generalized Domb numbers", arXiv:1201.6195 (2012) — exact match to the live arXiv record (title + both authors). `oss` replaced with: R. Osburn, B. Sahu, A. Straub, "Supercongruences for sporadic sequences", arXiv:1312.2195 (2016) — live record confirms exact title and all three authors; 2016 is the journal-publication year of this preprint, consistent with the §1 prose. The bogus ID 1612.06386 appears in **zero** package files. §1 prose corrected in `paper.tex:48` and `paper.md:23` ("proved a supercongruence for generalized Domb numbers" / "proved supercongruences for sporadic sequences") — accurate characterizations of the corrected sources. `paper.md` refs [3]/[4] (ll. 167–168) match the bib exactly. `\cite` keys == bib keys: 11/11, no missing, no unused. **0 misattributed arXiv IDs.** |
| N1 | Lean `poisson` constant-mode-only scope not named | **CLOSED** | `paper.tex:163` and `paper.md:100`: "the kernel-checked `poisson` declaration verifies only the constant-mode numerator identity $A^2+2y^2=4yA+1+y^4$ over $\mathbb{N}$", with the full formal-series factorization $PF=-4y$ explicitly listed among the prose-proved analytic steps. Repeated in Scope: `paper.tex:208` and `paper.md:139` ("the kernel-checked `poisson` identity covers the constant-mode numerator only"). Both renderings, both loci. |
| N2 | 409/409 staircase prime sets phrased as a cross product | **CLOSED** | `paper.tex:169` and `paper.md:106` now list the per-step inert-prime sets: $s=3$: $p\in\{5,11,17,23\}$; $s=4$: $p\in\{7,11,19,23\}$; $s=6$: $p\in\{5,11,17\}$, with the explicit disclaimer "not a Cartesian product". Exact match to the primary evidence (`CM_ASD_WHY_PEEL_AND_UNLOCKS.md`, Check 2, 409 exact evaluations). Conjecture labeling unchanged and intact (`paper.tex:220`, `paper.md:151`: "empirically verified conjectures, not theorems"). |

## METADATA.json check

- `version`: **v3.1** ✓ · `author`: **Ahraz Arifuddin** ✓ · valid JSON ✓
- Strict word-boundary hygiene scan of all four files: **0** host filesystem paths, **0** internal tracking IDs, **0** AI model/vendor/CLI names. (An initial loose substring scan flagged only "cliff"/"cyclic"/"Sutcliffe" as false positives of the `cli` substring; the tightened scan is clean.)
- Abstract retains the honest scope labels (274 kernel-checked theorems; 12 algebraic cores; staircase and second-twist towers "labelled conjectures, not theorems"; 9 of 13 extra rows classified, 4 residual unclassified) — consistent with the v3-verified content; no regression introduced by the v3.1 edits.

## Strict Reliability Checks — delta summary

1. **Exact object & prior-art lock:** v3 FAIL → **PASS** (B4 closed; both arXiv entries verified against live records; prose characterizations corrected in both renderings).
2. **Formalization scope:** PASS (unchanged; N1 closure makes the `poisson` boundary explicit).
3. **Conjectural status:** PASS (unchanged; N2 closure preserves conjecture labels).
4. **Mathematical accuracy:** PASS (no mathematical content touched by v3.1; per-$s$ prime sets now match the evidence exactly).
5. **Hygiene:** PASS (key parity 11/11; strict scan clean; v3.1 / correct author).

## Conclusion

The bibliography-only blocker and both minor notes are genuinely resolved in both renderings and in the metadata. No new issues were introduced within the checked scope. The package is submission-ready with respect to all findings of the V3 round.

**Verdict: PASS**
