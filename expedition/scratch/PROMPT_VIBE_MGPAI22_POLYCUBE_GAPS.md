# Task: Stage-1 Exact-$\mathbb{Z}/\mathbb{Q}$ Frontier Probe of Polycube Convex-Hull Volume Gaps (`mgpai22/math`: `small-spectrum`, `from-twenty`, `missing-119`, `upper-spectrum`)

Working directory: `$HOME/Projects/expedition/scratch/mgpai22_polycube_gaps` (create if absent).
Read-only portal repo: `$HOME/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/` (inspect `small-spectrum/README.md`, `small-spectrum/lean/Scalar69.lean`, `missing-119/README.md`, `from-twenty/README.md`, `upper-spectrum/README.md`, and their `checks/` scripts).

## Goal
Apply exact-operator dissection (pure stdlib Python, exact integers / `fractions.Fraction`, ZERO floats, ZERO bare `assert`s, ZERO personal/home paths, ZERO internal IDs in code/comments) to the polycube hull-volume spectrum $m = 6 \mathrm{Vol}(\mathrm{conv}(P)) - 6n$ across `small-spectrum`, `missing-119`, `from-twenty`, and `upper-spectrum` in `mgpai22/math`:
1. **Reproduce & Unify the Three Unexpected Small-Spectrum Gaps ($n=69, m=19$; $n=82, m=17$; $n=119, m=16$):**
   - Independently re-verify from exact arithmetic / box-deficit Diophantine inequalities why $(n, m) = (69, 19)$, $(82, 17)$, and $(119, 16)$ are obstructed while neighboring $n$ values succeed (`68, 70` for $m=19$, etc.).
   - Extract the exact bare-form prime/box-factorization obstruction mechanism (why prime / near-prime $n + \text{missing}$ blocks clean 3D box decompositions, e.g. $69 = 3 \cdot 23$ vs $70 = 2 \cdot 5 \cdot 7$, $82 = 2 \cdot 41$, $119 = 7 \cdot 17$, or the exact $(a,b,c)$ bounding-box deficit inequality used in `Scalar69.lean` and `missing-119`).
2. **Probe the Frontier Boundary Between `from-twenty` ($m \ge 20$) and `upper-spectrum` ($n \ge 144$):**
   - Check the exact coverage interval of `from-twenty` vs `upper-spectrum` for $n \in [9, 143]$: identify the EXACT smallest/largest uncovered $(n, m)$ pairs (if any!) left open between `from-twenty` and `upper-spectrum`, OR verify exact overlap/closure where they meet.
   - Independently construct & verify exact face-connected polycube witnesses (3D integer lower corners + BFS face-connectivity check + exact integer `6 * Vol` hull determinant check!) for at least 10 boundary pairs $(n, m)$ probing the $n < 144$ `upper-spectrum` frontier (e.g., whether the `upper-spectrum` tree/bridge construction actually works below $n = 144$ down to a sharper threshold $n_0 < 144$, or where it genuinely first breaks!).
3. **Honest Novelty & Obstruction Accounting:**
   - Distinguish clearly what reproduces `mgpai22/math` (`N0` independent cross-check) vs any genuinely new sharper threshold $n_0 < 144$ or newly certified gap/witness!

## Exact Verification Gates
1. Write `verify_polycube_gaps_frontier.py` (pure stdlib, exact integer arithmetic, ZERO bare `assert`s, ZERO home paths) emitting deterministic JSON `POLYCUBE_GAPS_CERT.json` with `CERT_SHA256`.
2. Run `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) -> `FAILURES=0`.
3. Run `"$HOME/.local/bin/aletheia" audit-check "$HOME/Projects/expedition/scratch/mgpai22_polycube_gaps"` -> `0` failures.
4. Write concise receipt (`<=14` lines) to `$HOME/Projects/expedition/scratch/mgpai22_polycube_gaps_receipt.txt`:
   ```
   TOTAL_CHECKS=...
   FAILURES=0
   CERT_SHA256=...
   GAP_69_19_REPRO=PASS
   GAP_82_17_REPRO=PASS
   GAP_119_16_REPRO=PASS
   BOUNDARY_WITNESSES_EXACT=...
   UPPER_SPECTRUM_MIN_N_FOUND=...
   NOVEL_GAP_OR_SHARPENING=...
   PY_3X_PARITY=PASS
   AUDIT_CHECK=PASS
   ```
   Keep stdout concise.
