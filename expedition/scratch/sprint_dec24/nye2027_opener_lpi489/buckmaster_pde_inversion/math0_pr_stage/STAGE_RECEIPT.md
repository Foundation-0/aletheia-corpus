# De Gregorio spectral index verification

- Lean 4.37.1 compiled the single file with `import Init` and `lean -DwarningAsError=true` (exit 0).

- The source declares 86 theorems and 0 lemmas. It contains no `sorry`, `admit` or `axiom` declarations.

- Standalone `leanchecker --fresh DeGregorioSpectralIndex` passed (exit 0). An isolated `LEAN_PATH=/tmp` exposed the same compiled module through a read-only mount.

- All Lean commands ran under `host_resource_guard.py --pool lean`.

- `#print axioms` covered 86/86 proofs. Eight used no axioms. The rest used only `propext`, `Classical.choice` and, in 75 cases, `Quot.sound`. There were zero uses of `sorryAx` or custom axioms.

- The proofs establish rational bounds and residue counts. The spectral interpretation and the passage to the infinite tail remain analytic assumptions.

- R4 passed with exit 0 in all three modes, `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. The verifier uses integers and fractions, with zero bare assertions and zero floating-point literals.

- All three outputs matched byte for byte (719 bytes). Their SHA-256 was `eee1dffd47539f9bd863f93347230d1a17c204fad6520307d85d44d8917541fa`.

- `sha256sum -c SHA256SUMS.txt` passed for 3/3 files.

- `apros --dupes --strict` passed for README.md and PR_BODY.md with 0 failures and 0 warnings each.

- The leak scan found 0 matches across the four study files, PR_BODY.md and STAGE_RECEIPT.md.

