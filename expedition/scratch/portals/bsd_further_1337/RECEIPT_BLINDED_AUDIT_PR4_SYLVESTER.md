# Blinded Audit Receipt — PR4 `refactor/principal-minor-binet` (56ab21f27f318240562c1aa6a55329a616bb1f07) vs main (7dea51c01b28a559f8e1422641a67d92a4abd5ec)

VERDICT=PASS

## Git diff --stat main..HEAD (exact)
 OAI/NumberTheory/Transcendence/Shared/Compound.lean             | 303 ---------------------
 OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean |  42 ++-
 2 files changed, 30 insertions(+), 315 deletions(-)
 Name-status: D Shared/Compound.lean, M Shared/SpectralBooks/Fermion.lean. Working tree clean on branch (only pre-existing untracked lake-manifest.json, present before audit; .lake/ untouched).

## Exclusion / leak checks
 Overlap with shared_costs_files.txt + excluded_files.txt: 0 (both touched paths absent from both lists).
 Commit trailers: none (no Co-Authored-By). Author=Committer=Ahraz Arifuddin <ahraz.arifuddin@gmail.com>.
 Leak scan `rg 'TODO|FIXME|sorry|admit|axiom |/home/'` over diff: RG_EXIT=1 (no matches). Second scan `native_decide|set_option|unsafe|extern`: RG_EXIT=1.
 Repo-wide `git grep 'Shared.Compound'`: RC=1 — ZERO imports/references to deleted module anywhere; no uses of its decls (enumSub/Matrix.compound/CauchyBinet) outside the deleted file.

## CONTRIBUTING.md notice check
 Fermion.lean line 1 now `/- Modified by the bsd-further project from OpenAI Math, result 386. -/` — byte-identical to the Induction.lean exemplar. main had no header notice; nothing removed, marker added. PASS.

## scripts/check-imports.sh main (exact)
 RC=0; output: "All tracked project modules are reachable. Proof terms were not checked."
 Base: 14071 modules, 1933988 lines, 74002329 bytes -> Current: 14070 modules, 1933703 lines, 73991749 bytes.
 Delta: -1 modules, -285 lines, -10580 bytes (NET NEGATIVE). PASS.

## Builds (PATH=$HOME/.elan/bin:$PATH; from-source via `lake env lean -o /tmp/...`, .lake untouched)
 Fermion: lake build RC=0 (3s); from-source lean RC=0 (5s)
 Energy (direct importer): lake build RC=0 (1s); from-source RC=0 (6s)
 Wick (direct importer): lake build RC=0 (1s); from-source RC=0 (4s)
 Direct importers of Fermion (git grep): Energy.lean, Wick.lean — both checked. Zero broken imports repo-wide.

## #print axioms (lake env lean, scratch file in /tmp, outside repo/)
 Fermion.pascal_gram_minor: [propext, Classical.choice, Quot.sound]
 Fermion.pascal_gram_entry: [propext, Classical.choice, Quot.sound]
 Fermion.pairing_left_inverse: [propext, Classical.choice, Quot.sound]
 Fermion.eq_or_weight_lt_of_pascalMinor_ne_zero: [propext, Classical.choice, Quot.sound]
 New private helpers (coeff_det_one_add_X_smul_card, rewritten principal) are in pascal_gram_minor's dependency chain (principal used at Fermion.lean:339), so covered transitively. ONLY the 3 permitted axioms. PASS.

## Mathematical audit notes
 pascal_gram_minor signature byte-identical main vs HEAD; all public decl names unchanged (only line shifts +1). New proof of private `principal` routes via Mathlib Sylvester identity (Matrix.det_one_add_mul_comm + coeff_det_one_add_X_smul_eq_sum_minors) — same statement, non-vacuous, strictly more direct than the deleted Compound.cauchyBinet indirection. No signature drift, no hidden axioms, no broken callers.
