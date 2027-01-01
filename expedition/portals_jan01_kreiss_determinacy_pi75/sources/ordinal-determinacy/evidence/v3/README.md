# Version 3 proof records

Start with the [statement guide](CORRESPONDENCE.md), [final Lean theorem](../../lean/V3Becker/Review.lean#L49) and [expanded type check](ReviewTypes.lean). [Section 25](../../paper/determinacy.pdf#page=95) describes the interpretation of models, games and measures. The [build guide](../../BUILDING.md) explains reproduction.

**Scope of Corollary 24.3.** The proof covers the elementary ranks and Ramsey cardinals for every permitted parameter. It gives strict containment in generic HOD for the empty parameter. The paper makes no claim about the absence of measurable cardinals in this intersection. See the [exact corollary](../../checks/v3/Corollary243.lean) and [its Lean axiom report](../../verification/Corollary243.txt). The retained [equivalence](../../lean/V3Main/Further.lean#L44) proves neither side separately. The proof of the final theorem uses no external lower-bound assumption.

## The three stages

Each `paper` selection exports one joint Lean theorem. General results with different hypotheses also have separate selections. The [statement guide](CORRESPONDENCE.md) links each result to its declaration and a list of roots selected for export.

| Stage | Joint root | Selections | Reachable declarations for this root | Records in its export |
| --- | --- | ---: | ---: | ---: |
| [Initial](v3a/suites.tsv) | [`V3Main.paper`](v3a/paper/acceptance.json) | 8 | 33,723 | 34,516 |
| [Supplement](v3b/suites.tsv) | [`V3Main.combined`](v3b/paper/acceptance.json) | 4 | 33,749 | 34,542 |
| [Opening and abstract](cases.json) | [`V3Becker.with_opening`](paper/acceptance.json) | 2 | 33,771 | 34,564 |

The counts overlap. In the last stage all 13 [aggregate roots](aggregate/roots.txt) are reachable from the single joint root. The exports for [the aggregate](aggregate/identity.json) and [the single root](paper/identity.json) have identical byte lengths and hashes. The structural [comparison](CheckReview.lean) with the preceding theorem checks the premise, five existential binders, 40 preceding conjuncts, the final `Further D W` clause and the separately quantified results. [Its output](proof-only.txt) counts 33,770 dependencies before adding the root itself.

## How to read the records

For any selection, follow the same filenames as for the [final selection](paper/).

- [`roots.txt`](paper/roots.txt) and [`identity.json`](paper/identity.json) identify the declarations, export and intentionally damaged control. [`native.txt`](paper/native.txt), [`guest.txt`](paper/guest.txt) and Nanoda's [positive](paper/proof.ndjson.nanoda.json) and [negative](paper/negative.ndjson.nanoda.json) logs record each verdict. Lean 4.36.0, offline Doppio and Nanoda accepted all 14 proof exports and rejected their respective corruptions. Doppio ran each verdict three times.
- [`report.txt`](paper/report.txt) records the comparison of normalized statements and bodies against the live Lean environment. Each joint selection additionally [tested six well-typed alterations and a duplicate root list](paper/substitutions.json). The matcher rejected all of them. The [15 final type mutations](negative-types.txt) failed elaboration as intended.
- [`live/roots.tsv`](paper/live/roots.tsv) and [`live/differences.tsv`](paper/live/differences.tsv) compare dependency walks and stored axiom summaries. The uncached walks agree. Only `propext`, `Classical.choice` and `Quot.sound` occur. The final selection has 121 incomplete stored summaries, none at its root. In the [initial aggregate](v3a/aggregate/live/roots.tsv) one selected projection, `V3Main.Bits.Context.model`, had an incomplete summary. The audits used the explicit traversals.
- Each stage includes the audit sources, an inventory of imports, declaration names, dependency data and a `validation.json` summary. The [earlier records](../clean-logs/) document the preceding joint theorem and the relative comparison results.

## Provenance

These are records of the original checks, which preceded the narrower manuscript wording. The 239 retained files were copied byte for byte. The first two stages retain the proof directories and suite tables from their original archives. This directory also retains the final review records except an obsolete manuscript comparison log. Build intermediates, exported proof streams and unrelated development logs are omitted. Files such as `imports.sha256` and `local-objects.sha256` describe the historical build environments.

The [public source ledger](../../verification/v3-sources.sha256) identifies all 1,048 added modules. The original [library ledger](continuum-sources.sha256) lists 887 files, of which 863 are imported by the audited stages and included here. The [initial](v3a/local-sources.sha256), [supplemental](v3b/local-sources.sha256) and [final](local-sources.sha256) ledgers cover another 158, 21 and 6 modules respectively. Paths in those four historical source lists are relative to `lean/`. The [package manifest](MANIFEST.sha256) covers this directory apart from the manifest itself.
