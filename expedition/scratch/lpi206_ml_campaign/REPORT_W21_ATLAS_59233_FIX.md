# ATLAS #59233 local fix

Nothing was pushed or posted. The branch is ready for independent review.
The GitHub PR still points to the previous head.

* Clone `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59233`, branch `feat/fermat-catalan-beal-from-abc`
* Direct parent `origin/main` at `696b1189bef69016b9ea711fa068979f635f58c8`
* Local HEAD `7082116683d4612b81ad74fc9e6e2a6f3cdee193`
* Author and committer Ahraz Arifuddin <ahraz.arifuddin@gmail.com>
* The original #59233 worktree was read only. The new branch adds four files, 454 lines.

## Files and SHA-256

Compared each of the first three files byte for byte with the committed versions in
`atlas-clean-59229` and `atlas-wt-59231`. All three copies of each file match.

* `library/MathlibExt/NumberTheory/AbcConjecture.lean`
  `d7dc2b8d84904e29e6a541e2b49e7bf8187402e494a8db8d14b1ccdaf0def599`
* `graph/references/granville2002abc.bib`
  `d4133b08ef0714061c8b7b299c0e6803235cf408a62269cc96e8008924705ef9`
* `graph/references/chan2023powerful.bib`
  `b2e1c9a48f25d26eaaa6e5e441ff5354d1b5b58d763e4f262048fa72dcd629cf`
* `library/MathlibExt/NumberTheory/FermatCatalanBealFromAbc.lean`

## Review

* Per-key references resolve the obsolete `docs/references.bib` conflict. No generated graph files changed.
* The signed abc hypothesis matches the wanted statement. Neither module imports or changes `WantedExt`.
* Only documentation changed from the original finiteness module. Both results count ordered triples of powers.
  Beal finiteness follows by inclusion with the same ε = 1/84 and allows counterexamples.
* Verified Granville and Tucker p. 1227, Chan Conjecture 5 p. 2 and the three pinned Formal Conjectures files.
* No planned page states either conditional result. The graph parser accepted `Graph: new` and both placements.
  The taxonomy gives `abc conjecture` and `Generalized Fermat equation` under `higher-degree-equations`.

## Verification

* Focused `lake build` of both modules passed using independently copied package caches. Zero errors, warnings or `sorry`.
* `#print axioms` on all 13 public declarations gave exactly `[propext, Classical.choice, Quot.sound]` each.
* `scripts/check.sh preflight` exited 0. Copyright, graph fragments and enforced quotation checks had zero findings.
* The first run inherited Git author variables that overrode test identities. The full rerun passed without them.
  The final log is `preflight-clean.log`. No code or check changed between runs.
* The 52 report-only wanted-module findings were byte-identical on `origin/main` and HEAD. Zero new findings.
* Public references on the full commit range and each draft with title and branch found zero issues.
* `pr_reviews/DRAFT_ATLAS_59233_REPLY.md` passed `verify_apros_gate.py --dupes` with zero failures or warnings.
* Logs are in `expedition/scratch/w21_59233_out/`. The working tree is clean.
