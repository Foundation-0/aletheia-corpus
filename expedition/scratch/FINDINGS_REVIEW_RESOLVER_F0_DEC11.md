# Findings: review-resolver-f0 (2026-12-11/12)

Scope: `Foundation-0/{verge,ground0,incentre-lattices}` + `Moissanite-Labs/{abios,transverse-interp}` (org note: `Foundation-0/{abios,transverse-interp}` do not exist; both live under `Moissanite-Labs`, disjoint from `review-resolver-ml`).
Constraints: `orda-aska`, CPU-only (0 GPU), 0 pushes to `main`, `flock`-serialized Lean 4.36.0 + `leanchecker --fresh`, `apros` replies, `aletheia audit-check` PASS, `/tmp/rev-f0-*` deleted.

## 1. Foundation-0/verge (merged: 1 [#1]; open: 3 fixed)
- `#12` (`81c9181abf`, 1 inline `#4895963117` -> `#4896395583`): separated status/child-tree RSS reads, exit-mm race guard, `/proc/*/status` PPid fallback, fail-closed `RssSamplingUnavailableError` + `--allow-unverified-rss`, `test_reproduce.py`, `SHA256SUMS` 36/36; CI `1/1 SUCCESS` (`MERGEABLE/CLEAN`).
- `#11` (`b9c3dfcb73`, 1 inline `#4895960306` + 1 review -> `#4896442483`): transitive imported local source closure + kernel `moduleNames` check, `source_freshness` block, topological `betaCappedSet` propagation, capped lower-bound keys & `LeanMemoryLimitExceededError`; CI `1/1 SUCCESS` (`MERGEABLE/CLEAN`).
- `#3` (`1ae51fbb21`, 1 inline `#4895959943` + review `#6299595906` §1-§3 -> `#4896395651`, `#7642667989`): capped `null` exact ratio + named lower-bound JSON/CLI keys, `LeanMemoryLimitExceededError` + 64 MiB test, docstring counts (`124`/`786,401`); CI `1/1 SUCCESS` (`MERGEABLE/CLEAN`).

## 2. Foundation-0/ground0 (merged: 21 [#28..#1]; open: 3 fixed, 1 fresh)
- `#29` (`53cfa0c234`, 1 inline `#4895975713` -> `#4896395826`): merged `main` (`#28`), aligned README counts (`34` pkgs / `53` mods / `7,548+65` / `6,764 []` / `13,591`), `SHA256SUMS` 398/398; CI `39/39 SUCCESS` (`MERGEABLE/CLEAN`).
- `#30` (`a642d4a470`, 2 inlines `#4895976129`,`#4895976136` -> `#4896395914`,`#4896396003`): wired `incentre-elastic-all-n-lean` (`71/71 []`) & `gf7-delsarte-sharpness-lean` (`44/44 []`) into `verify-lean.yml` + `r>0` note, scoped `verge-phys-v2` RSS host note, `SHA256SUMS` updated; CI `39/39 SUCCESS` (`MERGEABLE/CLEAN`).
- `#31` (`2f37dba8e2`, 1 inline `#4895976399` -> `#4896396093`): separated pinned `116/116 []` Lean/oracle from CPU ablation (`90.47%`), flagged `hone#7` open, removed surrogate H5/M2 claim; CI `4/4 SUCCESS` (`MERGEABLE/CLEAN`).
- Audited no-edit: `#32` (`c1613be`, freshly opened, 0 reviews).

## 3. Foundation-0/incentre-lattices (merged: 59 [#116..#1]; open: 7 fixed, 28 audited no-edit)
- `#118` (`5995347f7f`, 1 inline `#4896002538` + `#7641281525` -> `#4896442555`): added `r>0` balanced-bipartite shear note distinct from `K_n`, added `verify-lean-all-n.yml` (`71/71 []`, `leanchecker --fresh`, 3-mode Python); CI `4/4 SUCCESS` (awaiting review).
- `#117` (`5447707cb0`, review `#6308826429` -> `#7642669603`): clarified `attaining the affine bulk bound` + `SHA256SUMS` 20/20; CI `3/3 SUCCESS` (awaiting review).
- `#113` (`a20add4046`, 1 inline `#4896001530` -> `#4896442643`): added `verify-silver-polytope.yml` (`lake build -R`, `290` decls, `leanchecker --fresh`, 8/8 Python + JSON diffs); CI `4/4 SUCCESS` (awaiting review).
- `#112` (`6c16fbe75e`, review `#6309334655` -> `#7642863136`): added `verify-kappa-kernel.yml` (`make lean` on Lean 4.36.0 + axiom check); CI `4/4 SUCCESS` (awaiting review).
- `#107` (`2c86f097be`, 1 inline `#4896000449` -> `#4896396233`): narrowed README to exact finite `n=3..8` replay vs analytical conjectures, removed internal tag, added `verify-fold-sheaf-collapse.yml`; CI `4/4 SUCCESS`.
- `#106` (`915145d263`, review `#6309332938` -> `#7642670284`): separated replay/proofs/open prior-art in README, added `verify-dn-e8-folds.yml` with exact certificate parity; CI `4/4 SUCCESS`.
- `#98` (`e2dab48863`, 1 inline `#4895999872` -> `#4896396361`): merged `main`, preserved v3.0.0 preprint `.zenodo.json` metadata with additive identifiers/keywords; CI `3/3 SUCCESS`.
- Audited no-edit (28): `#119` (0 reviews), drafts `#114/#102/#100` (0 reviews), and 24 ancient Oct 2026 stale-conflict audit PRs (`#43..#80`, 0 Dec 12 comments).

## 4. Moissanite-Labs/abios (merged: 19 [#54..#2]; open: 1 fixed, 4 audited no-edit)
- `#41` (`4e880de32d`, review `#6309443263` -> `#7642670843`): squashed onto `21154fdc` as `mithrax` (`0` blocklist findings vs 7), cleaned PR body, `80/80` + `63` tests PASS; CI `5/5 SUCCESS` (awaiting review).
- Audited no-edit (4): `#51` (`97820aa`, APPROVED, `5/5`, stacks on `#49`), `#49` (`df09de0`, `zero-aska` APPROVED x2, `5/5`, stale Nov `abu-aska` review; do not force-push), `#47` (`9701c65`, `zero-aska` APPROVED x2, `5/5`, stale Nov `abu-aska` review), `#34` (`bfff94a`, rebased, `5/5`, ready for approval).

## 5. Moissanite-Labs/transverse-interp (merged: 1 [#7]; open: 2 fixed, 1 checkpoint)
- `#10` (`b01827aea2`, 1 inline `#4896073790` -> `#4896396511`): marked 0-KV-shared Gate 2 `NOT_APPLICABLE` (`passed: false`, `outcome_kind: architecture_absence_zero_kv_shared_layers`), +2 negative controls (`126/126`), rebuilt `SHA256SUMS` 4/4; CI `8/8 SUCCESS` (`MERGEABLE/CLEAN`).
- `#8` (`1ff5f627e7`, 1 inline `#4896073473` + `#7387643933` -> `#4896396565`,`#7642671980`): merged `main` (`#7`), pinned `requirements-paper-assets.txt` (`matplotlib==3.10.8`,`cycler==0.12.1`) + `paper-assets-verify` CI, plotted measured-only Fig 2B points & receipt-derived counts, regenerated 13 assets; CI `9/9 SUCCESS` (`MERGEABLE/CLEAN`).
- Audited no-edit: `#6` (`18204b8`, "do not merge - checkpoint only", 0 reviews).
