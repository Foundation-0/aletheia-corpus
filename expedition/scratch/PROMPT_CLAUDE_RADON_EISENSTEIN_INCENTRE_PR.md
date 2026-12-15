You are a pure-mathematics Lean 4 formalizer packaging and shipping a stranded verified discovery from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1b_radon_eisenstein/` into a clean Pure-`Init` Lean `v4.36.0` PR on **`Foundation-0/incentre-lattices`** (`projects/radon-eisenstein-l1/`, branch `feat/radon-eisenstein-l1-obstruction`).

### Existing Clean-Room Source Files (Read & Audit First!)
Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1b_radon_eisenstein/`:
- `FINDINGS.md`
- `RadonSpectralGap.lean` (`31` public theorems)
- `EisensteinPolyiamondBifurcation.lean` (`9` public theorems)
- `FiniteL1CutObstruction.lean` (`9` public theorems)
- `spectral_gap.py` (`6,492` exact checks)
- `eisenstein_bifurcation.py` (`4,130` exact checks)
- `finite_l1_braid.py` (`211` exact checks + `65,536` sign-grid exhaustion)
- **STRICT LICENSE RULE:** **DO NOT copy `vendor/`!** Copy ZERO external/third-party code; only package our clean-room `.lean` and `.py` files.

### Mission & Upgrades
1. Clone `Foundation-0/incentre-lattices` into `/tmp/incentre_radon_eisenstein` (`git clone https://github.com/Foundation-0/incentre-lattices.git /tmp/incentre_radon_eisenstein`) and create branch `feat/radon-eisenstein-l1-obstruction` off `origin/main`.
2. Create folder `projects/radon-eisenstein-l1/` with:
   - `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`)
   - `lean/lakefile.lean` (Pure `Init` ONLY, defining libraries `RadonSpectralGap`, `EisensteinPolyiamondBifurcation`, `FiniteL1CutObstruction`, or one clean root `RadonEisensteinL1` importing all three!)
   - `lean/lake-manifest.json` (`{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "lakeDir": ".lake"}`)
   - `lean/.gitignore` (`.lake/`)
   - `lean/RadonSpectralGap.lean`, `lean/EisensteinPolyiamondBifurcation.lean`, `lean/FiniteL1CutObstruction.lean`, and `lean/VerifyAxioms.lean` (`#print axioms` on EVERY public theorem across all 3 modules).
   - **Axiom Polish:** Currently 36/49 public theorems are already `[]` (axiom-free) and 13/49 use `[propext]` or `[propext, Quot.sound]` (0 `Classical.choice`, 0 `sorry`, 0 `native_decide`). Eliminate `[propext]` / `[propext, Quot.sound]` wherever straightforward (e.g. avoid `Array`/`Quot`/tactics that inject `propext`/`Quot.sound` in favor of direct `decide`/structural `Int`/`Nat` proofs!) so as many as possible — ideally **all `49/49` (`[]`)** — are completely axiom-free! Keep every single theorem statement semantically faithful (zero weakening, zero `sorry`, zero `native_decide`).
   - `spectral_gap.py`, `eisenstein_bifurcation.py`, `finite_l1_braid.py`: audit and clean any hardcoded `/home/` paths, bare `assert`s, unseeded RNG warnings, or `vendor/` references; ensure all 3 run cleanly and deterministically under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` with `0` errors and emit deterministic JSON receipts (or add a tiny `run_all_verifiers.py` emitting a combined deterministic `RADON_EISENSTEIN_L1_CERT.json` with bit-identical `3× -I` SHA-256 and `"all_checks_passed": true`!).
   - `RADON_EISENSTEIN_L1_CERT.json` and `README.md` (clean concise prose in Ahraz Arifuddin's voice — highlighting the two honest falsifications: `Y-star(m) - HalfHex(m) = 1` constant vs refuted `2m-1`, and even-$k$ $\eta_4 = \sqrt{2}-1, \eta_6 = 2-\sqrt{3}$ vs refuted `(1/2) tan(pi/k)` — plus the $\mathbb{F}_3^*$ $4\times 4$ obstruction & $H_4$ cut certificate; **ZERO internal IDs** like `P663`/`P664`/`Track`/`SOP-`/`LPI-`/`EXP-`, **ZERO AI/model/CLI names**, **ZERO `/home/` paths**, **ZERO `vendor/` references**, honest provenance noting independent exact recheck).

### Mandatory Verification Gates (ALL MUST PASS!)
1. Acquire Lean build lock: `flock /tmp/lean_build.lock bash -lc 'cd /tmp/incentre_radon_eisenstein/projects/radon-eisenstein-l1/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh RadonSpectralGap && lake env "$HOME/.local/bin/leanchecker" --fresh EisensteinPolyiamondBifurcation && lake env "$HOME/.local/bin/leanchecker" --fresh FiniteL1CutObstruction'` (DO NOT pass `-j 1` to `leanchecker` on `v4.36.0`!).
2. Run `lake env lean VerifyAxioms.lean` under the same lock and record exact theorem count and exact `#print axioms` count (`[]` vs any remaining `[propext]`/`[propext, Quot.sound]`, strictly `0` `Classical.choice`, `0` `sorry`, `0` `native_decide`).
3. Run 3x `-I` Python parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) on `run_all_verifiers.py` (invoking all 3 verifiers cleanly) and confirm bit-identical SHA-256 of `RADON_EISENSTEIN_L1_CERT.json` and `"all_checks_passed": true`.
4. Run `"$HOME/.local/bin/aletheia" audit-check --safety-scan /tmp/incentre_radon_eisenstein/projects/radon-eisenstein-l1/` and confirm `status=PASS`, `leak_count: 0`, `bare_assert_count: 0`, `unseeded_rng_warning_count: 0`, `pycache_count: 0`.
5. Commit cleanly (add-only under `projects/radon-eisenstein-l1/`), `git push -q -u origin feat/radon-eisenstein-l1-obstruction`, and open PR on `Foundation-0/incentre-lattices` via `gh pr create` (clean prose, zero internal IDs/model names).
6. Write a compact receipt (`<=22` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/radon_eisenstein_incentre_pr_receipt.txt` with PR URL, branch, commit SHA, exact theorem & axiom counts across all 3 modules, `leanchecker --fresh` RCs, 3x `-I` SHA-256 & check counts, and `audit-check` status.
