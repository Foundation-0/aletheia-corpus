# Independent Cross-Family Audit, Formalization & Seal: Braced Kagome & Pin-Jointed Lattice Metamaterials

You are an independent mathematical, computational-mechanics, and Lean 4 verifier (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, max 4 worker processes).

## Primary Deliverable Directory Under Audit
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v5_metamaterials/deliverable/`
(Existing files: `bloch.py`, `geom.py`, `independent_verifier.py`, `kfield.py`, `lattice_solver.cpp`, `results.json`, `run_all.py`, `THEOREM_AND_LEAN_BLUEPRINT.md`.)

## Mission (Cross-Family Adversarial Audit + Formalization + Complete Seal)
1. **Run & Inspect Every Existing Script and Solver:**
   - Read all existing files in `deliverable/` (`THEOREM_AND_LEAN_BLUEPRINT.md`, `run_all.py`, `independent_verifier.py`, `lattice_solver.cpp`, `bloch.py`, `geom.py`, `kfield.py`, `results.json`).
   - Compile `lattice_solver.cpp` with `-Wall -Wextra -Werror` (check for undefined behavior, integer overflows, or boundary-condition leaks) and run `run_all.py` + `independent_verifier.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
2. **Adversarial Stress-Testing & Zero-Shared-Code Independent Verifier (`audit_verifier.py`):**
   - Write a completely independent pure-Python verifier (`deliverable/audit_verifier.py`, ZERO shared imports from existing modules, ZERO bare `assert`s — use explicit `if not cond: raise RuntimeError(...)`) that checks:
     - **Theorem 1 & Corollaries 1a/1b:** Exact rational (`fractions.Fraction`) equilibrium of affine displacement $u(x) = \varepsilon x$ on infinite straight-line strut lattices; exact stiffness tensor $C_{ijkl}$ yielding $E = r/3$, $\nu = 1/3$ independent of brace weight $w \ge 0$; test what happens when straight-line/constant-thickness assumptions break (minimal counterexample!).
     - **Theorem 2 (Isotropic upper bound & Hashin-Shtrikman comparison):** Verify rotational averaging $E \le r/3$ for pin-jointed lattices, check finite-thickness bending contribution $(t/L)^2$ AND node-overlap density correction against the 2D Hashin-Shtrikman bound $E \le r/(3-2r)$ across the full reported density sweep — catch any parameter regime where un-corrected centerline density appears to beat Hashin-Shtrikman!
     - **Theorem 3 (Maxwell/Calladine counting $b - 2j = s - m$):** Independently compute exact rational rank (exact Gaussian elimination over $\mathbb{Q}$, NO floating-point SVD tolerance!) of the periodic compatibility/equilibrium matrix for triangular, kagome, braced kagome ($w > 0$), and $3\times 3$ thickened cells.
     - **Theorem 4 & Fracture / Bloch Wave Claims:** Audit the post-brace-breakage residual theorem, $K$-field fracture-toughness scaling (`kfield.py`, `lattice_solver.cpp`), and Bloch dispersion/wave-stability claims (`bloch.py`). Catch any hidden finite-size, boundary-clamping, mesh-sensitivity, or linearized-strain leakage!
     - **Negative / Tampered Controls:** Include explicit tampered lattices / broken equilibrium / violated bounds and verify 100% rejection.
   - Check novelty honestly (`N0`/`N1`/`N2` — standard Fleck/Deshpande/Hutchinson/Guest/Calladine kagome/triangular results MUST stay `N0` unless a genuinely new sharp quantitative bound or finite-overlap obstruction survives prior-art scrutiny!).
3. **Lean 4 Formal Verification (Clean, Fresh-Checked, Standard Axioms Only):**
   - Check if `lake` / `lean` and `$HOME/.local/bin/leanchecker` exist (and check `lean/` layout from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v6_universal_cert_metatheory/deliverable/lean` for the exact Lean toolchain version installed on this machine — reuse the installed toolchain with ZERO network downloads!).
   - Formalize the core algebraic theorems (Theorem 1 straight-line affine equilibrium & bracing invariance, Theorem 1b isotropic stiffness tensor components $C_{1111}=C_{2222}=3r/8, C_{1122}=r/8 \Rightarrow E=r/3, \nu=1/3$, Theorem 2 variational/rotational upper bound, Theorem 3 Maxwell-Calladine rank-nullity identity $b - 2j = s - m$, and Theorem 4 post-breakage lower bound) in `deliverable/lean/LatticeMetamaterials.lean`.
   - Build cleanly (`lake build` / `lean`) and run `$HOME/.local/bin/leanchecker --fresh` -> save receipt to `deliverable/lean/replay.txt` (MUST exit `0`, ZERO `sorry`, ONLY standard axioms!).
4. **External-Clean Sealed Deliverables:**
   - Write (with ZERO internal IDs like `V5`/`R1`/`R2`/`R4`/`Track S*`/`SOP-*`/`LPI-*`, ZERO `/home/` paths, ZERO em-dashes U+2014):
     - `deliverable/AUDIT_FINDINGS.md` (detailed adversarial audit, every bug/caveat caught & repaired, exact rational tables, honest `VERIFIED` / `PARTIAL` / `OBSTRUCTION` verdict, novelty `N0`/`N1`).
     - `deliverable/FINDINGS.md` (`<=30` lines: verdict, exact theorems & verbatim numbers, falsifiers, Lean theorem count, file pointers).
     - `deliverable/README.md` (clean external repo-ready README with exact reproduction commands).
     - `deliverable/audit_receipt.json` (deterministic output from `audit_verifier.py`).
   - Run 3-flag parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) across `run_all.py`, `independent_verifier.py`, and `audit_verifier.py` — fix any warnings/bare asserts so ALL THREE exit `0` byte-identically!
   - Generate `deliverable/SHA256SUMS` covering all deliverable files (excluding any temporary build artifacts `.lake/`) and verify `sha256sum -c SHA256SUMS` exits `0`.
   - Test `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, `AUDIT_FINDINGS.md`, and `THEOREM_AND_LEAN_BLUEPRINT.md` and fix until `0/0 PASS`!
