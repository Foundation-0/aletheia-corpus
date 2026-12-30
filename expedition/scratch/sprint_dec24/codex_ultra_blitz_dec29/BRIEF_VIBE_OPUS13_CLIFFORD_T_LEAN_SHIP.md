# Ship Pure-`Init` Lean 4.37.1 Formalization of Exact Clifford+T Arithmetic Circuit Equivalences (`CliffordT`) to `Foundation-0/math0`

You are a verified publication shipper running Mistral 5 Flash. Your job is to stage, independently fresh-clone verify, `apros`-gate (`0/0`), and open a clean companion Pull Request on `Foundation-0/math0` (cross-referencing `Foundation-0/math0#498` and `Foundation-0/math0#494`) for our pure-`Init` Lean 4.37.1 formalization proving exact unitary amplitude equivalence (including global phase, zero extra ancillas, zero measurements, arbitrary $n$-bit inputs $x, y < 2^n$) for five fixed-width Clifford+T arithmetic circuits:
- `adder10_79_20_208_exact` (`qcla_adder_10`, 36 wires, `79 T / 20 T-depth / 208 CNOT, 0 extra`)
- `com7_67_16_120_exact` (`qcla_com_7`, 24 wires, `67 T / 16 T-depth / 120 CNOT, 0 extra`)
- `gf4_39_4_138_exact` (`gf2^4_mult`, 12 wires, `39 T / 4 T-depth / 138 CNOT, 0 extra`)
- `u14_adder_exact` (36 wires, `90/25/238, 0 extra`, prior baseline)
- `u14_com_exact` (24 wires, `67/27/203, 0 extra`, prior baseline)

## Source Artifacts (READ-ONLY — do not modify source files)
- Source directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus13_clifford_t_lean`
- Read `OPUS13_CLIFFORD_T_LEAN_REPORT.md` completely FIRST for exact theorem signatures, timing/RSS tables, 24/24 negative controls, and Law-4 boundaries!
- Study target folder in `Foundation-0/math0`: `studies/clifford-t-fixed-width-arithmetic-lean/`
- Include clean source/data/dev/receipt files (NO `.lake/`, NO `.olean`, NO `*.log`, NO `__pycache__/`, NO host paths):
  - `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`
  - `CliffordT.lean`, `CliffordT/**/*.lean`
  - `dev/Axioms.lean`, `dev/Neg.lean`, `dev/NegComparator.lean`, `dev/Statements.lean`, `dev/check_literals.py`, `dev/measure.py`
  - `gen_lean_data.py`, `inputs/lean_handoff_bundle.json` (SHA-256 `2078e80af10e711db3ab211f369e43df92ecba8462e6f1337ca24caee1bd9a84`)
  - Clean `lean_receipt.txt` (regenerated inside staging clone with relative paths only!), `README.md` (`apros 0/0`), `SHA256SUMS` (`sha256sum -c` 100% OK).

## Critical Lean 4.37.1, Hardware Guard (`K-06`), & `apros` Rules
1. **NEVER run `leanchecker --help` or `leanchecker --version`!** (Known Lean 4.37.1 memory leak!)
2. **Serialize ALL Lean builds/replays** under `flock "$HOME/.cache/aletheia-pools/lean.lock"` with `LEAN_NUM_THREADS=4` and `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0` (if available), verifying `nvidia-smi` GPU `< 200 MiB` before starting!
3. **Stage directory:** Clone `Foundation-0/math0` strictly inside `$HOME/.cache/pr_stage/math0_clifford_t_lean` (and fresh clone `$HOME/.cache/pr_stage/math0_clifford_t_lean_fresh`); delete BOTH completely after verification!
4. **Mandatory `apros` Gate (SOP-24):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST!
   - Zero internal IDs in prose/commit/PR (`OPUS-`, `ASTRA-`, `VIBE-`, `SOP-`, `LPI-`, `CS-`, `EXP-Q`, `Track `, `Door `, `Braid `, `CLOUD-`, `W18-`, `W19-`, `AUDIT-`, model/vendor/CLI names, `/home/<user>`, em dashes `—`, `@`-mentions). Note: keep Lean declaration names `u14_adder_exact` / `u14_com_exact` unchanged so proof hashes match, while describing them in prose cleanly as the two prior-baseline circuits!
   - End PR body with: `Posted via an automated research workflow on behalf of ahrazzle.`
   - Gate `README.md`, staged PR body, and re-fetched LIVE PR body with `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict <file>` -> `0 failure(s), 0 warning(s)`.
5. **Exact Execution & Fresh-Clone Check:**
   - Inside staging clone (`studies/clifford-t-fixed-width-arithmetic-lean/`), under `flock "$HOME/.cache/aletheia-pools/lean.lock"`:
     * Clean `lake build CliffordT` (empty `.lake/`) -> RC=0, 0 warnings!
     * `lake env leanchecker --fresh CliffordT` -> RC=0!
     * `lake env lean dev/Axioms.lean` -> ONLY `propext, Classical.choice, Quot.sound` on all 5 headline theorems + soundness theorems!
     * `lake env lean dev/Neg.lean` and `lake env lean dev/NegComparator.lean` -> RC=0, 24/24 negative controls rejected!
     * `python3 -I -B dev/check_literals.py` (3× R4 `-I -B`, `-I -O -B`, `-I -B -W error` if applicable) + regenerate check confirming 27 files byte-identical!
     * DELETE `.lake/` before committing!
   - Generate `SHA256SUMS`, commit on branch `feat/clifford-t-fixed-width-arithmetic-lean`, push, open PR on `Foundation-0/math0` linking `#498` and `#494`.
   - Fresh-clone verify (`sha256sum -c SHA256SUMS` + clean `lake build CliffordT` + `lake env leanchecker --fresh CliffordT` under `flock` + `apros 0/0` on live PR body), delete staging dirs, and write receipt to:
     `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus13_clifford_t_lean/MATH0_CLIFFORD_T_LEAN_PR_RECEIPT.md`.
