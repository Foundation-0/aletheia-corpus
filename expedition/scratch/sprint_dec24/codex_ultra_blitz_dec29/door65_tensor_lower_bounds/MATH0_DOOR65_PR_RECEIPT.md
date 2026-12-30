# PR receipt: tensor complexity lower bounds -> Foundation-0/math0

- Live PR: https://github.com/Foundation-0/math0/pull/469 (state: OPEN)
- Commit SHA: 13ee622ef535da486f509c3eb01e13891b99dfdd
- Branch: feat/tensor-complexity-lower-bounds-shtuka
- Package path in repo: studies/tensor-complexity-lower-bounds/ (31 tracked files)

## Lean kernel

- `lake build` RC=0 and `leanchecker --fresh TensorLowerBounds` RC=0 on Lean 4.37.1,
  both run inside host_resource_guard --pool lean (heavy=0/1 at start).
- 48 theorems; 0 sorry, 0 admit, 0 axiom, 0 native_decide, 0 unsafe; imports only Init.
- The source had never been compiled. Five proofs relied on `simp only [def]`
  unfolding partially applied definitions, which Lean 4.37.1 does not do (equation
  lemmas fire only at fully applied positions). Fixed with six helper lemmas proved
  by funext plus rewrites; no theorem statement changed. Also updated deprecated
  if_pos/if_neg to ite_eq_left/ite_eq_right and removed one unused simp argument.
  Build is warning-free.

## Replay and manifest

- `CUDA_VISIBLE_DEVICES="" python3 -I -B run_r4_all.py` RC=0 inside the staged repo:
  all 9 verifier processes pass, byte-identical stdout across -I -B, -I -O -B and
  -I -B -W error modes; 0 bare asserts, 0 float literals. R4.txt regenerated.
- `sha256sum -c SHA256SUMS` RC=0 over all 30 listed files (every tracked file
  except the manifest itself); manifest regenerated after all edits.

## Hygiene

- apros gate `verify_apros_gate.py --dupes --strict`: 0 failures on README.md,
  REPORT.md, BORDER.md, SHTUKA.md, STRONG.md, PR title, PR body, and the live
  fetched PR body (A8 paragraph-length warnings only, never failures).
- Scrubbed: all Door* internal IDs and internal relative links, the
  `door65.flags.1` certificate format string (renamed tensor_flags.1 in verifier
  and certificate), internal host paths, em dashes in tables, and the
  uncompiled_source status text. No /home paths, no model or vendor names,
  no @-mentions in committed files.
- 0 secrets, 0 __pycache__, 0 .pyc. Door65.zip and astra_ultra_door65.log excluded.
  lake-manifest.json (build artifact) not committed, matching PR #464 precedent.
  .lake/ build directory not committed.

## Cleanup

- Staging directory $HOME/.cache/pr_stage/math0-door65 deleted after live PR
  verification; confirmed absent with test -d.
