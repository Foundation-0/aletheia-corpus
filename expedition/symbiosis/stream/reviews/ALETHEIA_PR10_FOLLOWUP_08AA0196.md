# Follow-Up Review on `Foundation-0/aletheia#10` (`08aa0196`)

Reviewed the diff `5028b26a..08aa0196` (`spec/proposals/EMPIRICAL_CLAIMS.md`, `237` lines, `sha256: e5bc0a2b4fcc2314eff38dc4f07537dd9ae7e743d76fa7968520b19dfe3bb1d8`).

## 1. Incorporated Review Points — Verified Clean

Every item noted in `## Changes after review` (L225–229) is captured accurately and concisely:
- **v2.0 snapshot provenance (L30, L218, L222–223):** Explicitly pins `(as of commit 0b60322, later commits changed some of this)` on the v2 PR defect examples while preserving the core R7 argument (recomputing from raw bytes vs. validating caller-supplied records).
- **Gate 2 (L78, L85):** Adds non-zero exit on failure, forbids production bypass switches, requires tied/constant calibration inputs wherever real data can have ties, and records the `cave-expedition#8` stable-sort rank tie-breaking example cleanly.
- **Gate 4 (L105–107):** Separates proper sealed holdouts (post-anchor release or third-party key custody) from public-archive lower-assurance salted splits (requiring ledger + clean-room rerun), and explicitly excludes split-half (`odd/even`) as internal consistency rather than a holdout.
- **Gate 5 (L118–119):** Separates exact exchangeable nulls (`(1 + b) / (1 + m)`) from approximate spectral surrogates requiring Gate-2 calibration, and mandates exact integer/rational p-values and levels (citing the `float(0.05) > 1/20` boundary flip).
- **Gate 8 (L147):** Defines dataset independence by **source lineage** (instrument/corpus, epoch/edition, channel), excluding re-encodings, resamplings, and translations of a single source.
- **Gate 11 (L176):** Explicitly leaves intra-organization reviewer independence criteria open for a maintainer ruling.
- **Part-I Grade Ladder (L204–206):** Keeps the methodological grade across all sealed outcomes (`supported`, `narrowed`, `against`, `inconclusive`), specifies an append-only grade history linked to ledger entries, and pins `E4 REPLICATED` to unchanged plan + both implementations agreeing on the independent dataset.

## 2. Two Small Non-Blocking Polish Suggestions (Not Blockers)

1. **`E2` label vs. L204 outcome neutrality (L41, L195):** L204 now states cleanly that a sealed run passing all gates keeps its grade across `supported`, `narrowed`, `against`, and `inconclusive`, while L41 and L195 still label the rung `E2 SEALED_PASS` (and the L36–46 example record does not show the paired `outcome:` next to `grade:`). Optionally renaming `E2 SEALED_PASS` to `E2 SEALED` (or adding `outcome: supported` right below `grade:` in L41) avoids a surface clash when recording `"E2 ... (against)"`.
2. **Gate 8 certifier & must-fail parity with L147 (L149–150):** L147 now rules out re-encodings, resamplings, and translations of the same source lineage, while L149–150 still check only overlapping file hashes. Adding *"and disjoint source-lineage metadata (refusing two encodings or translations of the same source even when file hashes differ)"* to L149–150 brings the certifier and must-fail lines into 1-to-1 alignment with the updated rule.

## 3. Recommendation & Deferred Follow-Ups

- **Recommendation:** Ready to adopt/merge as the `aletheia v2.1.0` empirical-claims specification once `Foundation-0/aletheia#1` lands on `main` (the two nits above are optional copy tightenings, not blockers).
- **Deferred Follow-Ups (L229):** Happy to submit the two separate follow-up proposals/certifier PRs once `#1` and `#10` land — (1) bidirectional `ClaimLedger` prose-to-computed-outcome binding, and (2) the stripped-envelope blinded Zone-B verifier airlock (already prototyped as a standalone pure-$\mathbb{Z}/\mathbb{Q}$ oracle).
