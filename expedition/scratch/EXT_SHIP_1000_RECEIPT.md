# EXT SHIP 1000 — merge + preservation receipt (2026-12-01)

All 4 theorem packages squash-merged to `main`; 1,000 pure-Init Lean 4.36.0 theorems (230+266+292+212).

| PR | Slug | Merged `main` SHA (40) | Author = Committer (UTC) |
| --- | --- | --- | --- |
| continuum#30 | schur-steklov-galois | d12fcf82f43f3469941b46ed742c32fb6355cc4a | 2026-12-01T09:10:31Z |
| continuum#31 | kahler-schur-ptkrein | 43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd | 2026-12-01T09:11:17Z |
| math0#74 | strassen-spectrum-dsi | df559baf3167ea8a11d01676673445474a88f3d9 | 2026-12-01T09:43:29Z |
| formal-claims-audit#21 | boltzmann-lumpability-metashield | 6b1347dd72201e31c724f8684cba6c341bae793b | 2026-12-01T09:10:36Z |

Anchors verified on all 4 (`FOUR_ANCHORS_OK`): annotated `preserve/ground0/<slug>` tag pushed to origin pointing at the merged SHA, `preservation-critical` PR label, and a `PRESERVATION ANCHOR` commit comment linking https://github.com/Foundation-0/ground0. All 4 origin repos public; commit author `38987266+ahrazzle@users.noreply.github.com`.
math0#74: 16/16 checks green (from-scratch rebuild, `use-github-cache: false`, `OK: build succeeded; 153 statement checks passed`, then `scripts/test_audit.sh`); first-hand `lake build` RC 0 (14 jobs) + `VerifyAxioms` RC 0, 292/292 within `[propext, Quot.sound]`, 0 `sorryAx`/`Classical.choice`. Approved as `43therean`, immediately switched back to `ahrazzle`; merged package tree byte-identical to audited head `95a08186b821f479bf15ef88b3dfe7e92b9ece90`.
Note: Breakthrough Tracker issues continuum#21 / math0#54 track unrelated PRs (#51/#53) and name none of these 4 slugs, so they were deliberately NOT labelled; the PRs carry the label.
