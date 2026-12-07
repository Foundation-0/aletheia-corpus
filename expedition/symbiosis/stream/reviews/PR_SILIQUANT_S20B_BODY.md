## Summary

Adds a strictly additive, self-contained pure-$\mathbb{Z}/\mathbb{Q}$ research study (`AUDIT-119BR`) under `studies/expedition-e8had-anisotropy-audit119br/` providing:

1. **Exact-$\mathbb{Q}$ Coordinate-Axis Outlier Anisotropy & $O(8)$ Minimax Uniqueness (`Laws 1–2`):** Proves in zero-float exact rational arithmetic that rotating $E_8 \to E_8^{\mathrm{Had}}$ (`PR #24` / `AUDIT-028`) eliminates all `128` weight-8 roots (`128 -> 0`) and aligns `16` weight-1 roots $\pm\sqrt{2}\,e_i$ on the coordinate axes, halving 1-sparse Voronoi error ($\max d^2: 1 \to 1/2$, $\mathbb{E}[d^2]: 1/3 \to 1/6$) and raising the 1-sparse neighbor-bleed threshold from $0$ to $\varepsilon_{\mathrm{crit}}^2 = 1/2$ — globally minimax-optimal across all $R \in O(8)$ and unique up to $S_8$ coordinate permutation via doubly-even self-dual `[8,4,4]` codes ($\mathcal{H}_8$). On `bayan/charming-gates-jlas14 @ 51235fa7`, this accounts for `95.78%` (`3949/4123`) of Llama-3.2's `HBG128` KL gain and its `+K10` collapse (`10.27% -> 0.69%`).
2. **Voronoi-Gauge Reversal (`Law 3`) & Low-Bitrate Shell-Gap / Steiner-Quadruple Crossover (`Law 4`):** Mechanistically resolves both Qwen2.5's `VH8Z32` reversal (`+7.03%` KL degradation via $g^2(e_i; E_8^{\mathrm{Had}}) = 2$ vs $1$) and SmolLM2's 3.0-bit `ZBG` win (`0.4196` vs `0.6299`/`0.6642`, quantitatively matching the `2:1` Steiner-quadruple forced-jump ratio to within `0.12 dB`).
3. **`Block-H2 == WHT_8` Exact Infinite-Lattice Identity (`Law 5`):** Proves $U_{\mathrm{BH2}}^{-1} U_{\mathrm{WHT8}} = \frac{1}{2}(H_4 \otimes I_2) \in W(E_8)$ preserves all `240/240` roots of $E_8$, so the 1-stage pairwise transform $U_{\mathrm{BH2}} = \frac{1}{\sqrt{2}}(I_4 \otimes H_2)$ (`8` add/subs per 8-block) generates the exact same infinite lattice $E_8^{\mathrm{Had}}$ as 3-stage `WHT_8` (`24` add/subs) at **`3x` lower butterfly cost**.
4. **Cryptographically Anchored Gate-8 Pre-Registration (`G8-P1`..`G8-P4`):** Deterministic pure-$\mathbb{Z}/\mathbb{Q}$ scorer (`evaluate_gate8_rows`) anchored read-only to `bayan/charming-gates-jlas14 @ 51235fa753ecd32a15c9af0251560156e3bf440f` (`13/15` landed rows, `results.jsonl` SHA-256 `e4023053...`).

## Scope & Attribution

- **Strictly additive standalone study (`6` files under `studies/expedition-e8had-anisotropy-audit119br/`):** Zero edits to `shape/`, `bounds/`, `experiments/`, `tests/`, or `.github/`. Not wired into the core `shape/` runtime.
- **Novelty & Attribution:** Honestly classified `N1` (`exact+empirical-corpus`). $E_8^{\mathrm{Had}}$ construction credited to `Moissanite-Labs/siliquant` PR `#24` (`AUDIT-028`); empirical real-weight runs credited to `bayan/charming-gates-jlas14 @ 51235fa7`.

## Verification

- **4-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`):**
  - `e8had_anisotropy_oracle.py --standalone --json`: bit-identical across all 4 modes (`SHA-256: 84e79bb9f2dab219228b5fc80688301fde92710f9c0978f6385f6a7f30ee4b0d`, matching committed `e8had_anisotropy_certificate.json`).
  - `e8had_anisotropy_audit.py --check e8had_anisotropy_certificate.json`: `PASS` across all 4 modes.
  - `test_e8had_anisotropy_r5.py`: `6/6` tests `OK` across all 4 modes (including `30/30` Zone-B strict-type public-API and partial-row regressions).
- **Hygiene & Mutation Strength (external `aletheia v2.0.0` verification):**
  - `aletheia v2.0.0 audit-check studies/expedition-e8had-anisotropy-audit119br --strict-ancestors --safety-scan --scripts e8had_anisotropy_audit.py test_e8had_anisotropy_r5.py`: `PASS` (`6` files, `0` bare `assert`s, `0` AST floats on trust paths, `0` leaks, `0` CRLF, `0` pycache, `0` safety findings).
  - External `aletheia v2.0.0 mutate --max-mutants 0` (`-I -O -B -W error`): `62/62` (`100.0%`) killed (`45/45` oracle + `17/17` audit) + `18/18` (`100.0%`) exhaustive AST `BoolOp` killed.
- **Merge Compatibility:** Clean `git merge-tree --write-tree` (`RC=0`) against live `origin/main` (`fa5f397f`) and all `8` open `Moissanite-Labs/siliquant` PRs (`#24`, `#26`, `#28`, `#31`, `#35`, `#36`, `#38`, `#40`).
