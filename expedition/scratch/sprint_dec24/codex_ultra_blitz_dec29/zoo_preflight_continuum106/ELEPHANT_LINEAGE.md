# ELEPHANT Lineage — Foundation-0/continuum#106

**Gate:** ELEPHANT (Git provenance) · **Target:** `Foundation-0/continuum#106` · **Head:** `277882825fcd1e134c853247ef7ad8d30717d4ad`

## Verdict: PASS (provenance only — not proof validity)

Lineage terminates at the PR base, covers all 7 supplied commit records oldest-to-newest, and exactly one active pinned record (head) exists. This is selected file-version provenance, not complete Git-DAG ancestry.

## Commit lineage (oldest → newest, first-parent)

| # | SHA | Message |
|---|-----|---------|
| 1 | `63027078b6338340e24d1bcc63bca086d8a31d0c` | Add equilibrium resolution obstructions study |
| 2 | `de05d3ce7b0aed3e33b491ea7c966941c1e58c34` | Add independent attack on the A_min bounce-size formula |
| 3 | `0dcd4496cc6c6c757392d5eb4b4669e1730b188b` | Add next order of the first-bounce size for charge and spin |
| 4 | `4fd5a2e30a035065f7517fcf358b772b0018647f` | Register predictions for the third bounce |
| 5 | `184ea796ce2e6357e59b18e1955f0da2a70a4e85` | Add the polar solver past phase 1.99 for charge and spin |
| 6 | `f60f0f240e41fbadd84b51a3a23ee5ad423c047e` | Add third-bounce diagnosis of the charged spinning interior |
| 7 | `277882825fcd1e134c853247ef7ad8d30717d4ad` | Add bounce-4 study: fourth-peak solver, verifier, and exact peak theorems |

- **Base SHA:** `681c2b2fd35661b6f62709000be18d32d069f6c0`
- **Branch:** `feat/equilibrium-resolution-obstructions`
- **State:** open, mergeable, 0 comments, 0 review comments
- **Changed files:** 53 (+217050 / -0)
- **Study path:** `studies/equilibrium-resolution-obstructions/`

## Upstream Zoo reference pins

| Reference | Repo | SHA |
|-----------|------|-----|
| Zoo registry (46 animals) | `enuminous/Monolithic-Zoo-Lean4` | `1bc8e595a4ae5a9e57a29ccd199309143b920865` |
| Harness template + dissertation | `enuminous/papers` | `aec8b96974c7195a8ef671e7ea8e81705badd727` |
| Template directory | `research/physlib-maxwell-zoo-2026-11-16/` | (within papers pin above) |

## Fuel check

History length = 7 commits. Fuel = 7 + 1 = 8. Lineage walk consumed 7 records + 1 base anchor = 8. Terminates at origin (base SHA). PASS.
