## Change and scope

Advances #103 without closing it (add-only under `studies/silver_polytope/`, `18` files, `+6,766/-0`, `0` changes to `results/`, `certificates/`, `commitment/`, `formal/`, `Makefile`, or `.github/workflows/`).

- **Arm A — Pure-`Init` Lean `4.36.0` Package (`studies/silver_polytope/lean/`, Apache-2.0):**
  - `5` modules (`FieldQ.lean`, `OrderedFieldQ2.lean`, `SilverFarkasPolytope.lean`, `PellSimplexHierarchy.lean`, `CrossPolytopeElasticSOS.lean`), root `SilverPolytope.lean`, and `VerifyAxioms.lean` (`212` theorems / `290` public declarations, `"packages": []` in `lake-manifest.json`, zero Mathlib).
  - Covers constructive irrationality of $\sqrt{2}$ via 2-adic descent and ordered `QSqrt2`, universal two-branch Farkas minimax duality, exact $\mathrm{CaB}_6$ optimum/volume/FCC window identities, Chebyshev incentre maximin, Pell–Lucas square-triangular parity dichotomy, dihedral half-angle & silver-ratio sandwich bounds, and all-$n$ cross-polytope Maxwell/elastic sum-of-squares identities ($C_{11}/C_{12}=(n-1)^2$).
  - Scope notes: `stellar_split_preserves_outer_base_edge` is combinatorial over an arbitrary type `T` (Euclidean diameter bounds are verified in Arm B1), `shear_relaxation_C44_zero` is a scalar cancellation identity (full spring-tensor $C_{44}=0$ proof remains in `results/rigidity-nd/PROOF.md`), and Lean `zeroModes n = n*(n-1)/2` excludes the `n` rigid translations whereas the Python oracle includes them (`zero_modes - self_stresses = n` in both).
- **Arm B1 — Zero-Shared-Code Exact $\mathbb{Q}(\sqrt{2})$ Oracle & $S_d$-Reduced Census (`studies/silver_polytope/src/exact_qsqrt2_oracle.py`, `results/oracle_results.json`):**
  - Exact `Fraction`-backed `QSqrt2` verification (`6`-point Farkas minimax, $\mathrm{CaB}_6$ volume $-\frac{41}{6}+5\sqrt{2}$, FCC window $\sqrt{2}$, all-$n$ elastic SOS for $n \in \{3,4,8,16,64\}$, Pell–Lucas parity up to `max_r = 8`).
  - Dihedral angle-halving law across $d \in \{3,4,8,16,64\}, L = 0..4$ (`max_abs_err = 5.5511e-17 <= 1e-16`), and $S_d$-reduced census up to $d=64, L=3$ (`274,625` cells, `630.9049x` worst-case `min_r` gain over centroid subdivision, `2.427465x` centroid/incentre `mean_r` ratio, `max_diam = 1.0`).
- **Arm B2 — Honest Matched-Bit-Rate RVQ Falsification (`studies/silver_polytope/src/silver_rvq_bench.py`, `results/rvq_bench_results.json`):**
  - CPU-only calibrated synthetic proxy (`128 x 512`, disjoint calibration/evaluation splits, zero GPU, zero model weight file I/O).
  - **Honest `FALSIFIED` verdict:** `d=64` Silver-Incenter RVQ (`4.5015` bpw) loses `-8.78 / -9.02 / -9.12 dB` net against $D^* + U_{64} + \mathrm{BW}_{16}^{\mathrm{int}}$ (`4.5625` bpw) and `-7.34 / -7.23 / -6.15 dB` net against $D^* + U_{64} + \mathrm{NVFP4}$ (`4.5625` bpw), and loses `-1.32..-1.54 dB` net against 1-bit sign quantization at `1.41` bpw, matching the unsplit-outer-edge diameter ceiling and `2.427x` mean-inradius tradeoff.

## Validation

- [x] `make verify-fast` and `make check-hashes` pass locally; `git diff --exit-code -- results certificates commitment` is empty.
- [x] **Lean `4.36.0` (Pure-`Init`):** Cold `lake build -R` (`14/14` jobs, `RC=0`), `lake env lean -DwarningAsError=true` on all `7/7` `.lean` files (`RC=0`), `lake env leanchecker --fresh SilverPolytope` (`RC=0`), and `lake env lean VerifyAxioms.lean` auditing `290/290` declarations (`174` axiom-free, `96` `[propext, Quot.sound]`, `13` `[propext]`, `7` `[Quot.sound]`; `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` `dsimp`, `0` `simp`).
- [x] **Python isolated parity (`3x -I -B`, `-I -O -B`, `-I -B -W error`):** `tests/test_silver_polytope.py` passes `8/8` (`0` skipped, `0` bare `assert`s) in all 3 modes; `src/exact_qsqrt2_oracle.py` and `src/silver_rvq_bench.py` produce bit-identical JSON matching `results/oracle_results.json` and `results/rvq_bench_results.json`.
- [x] **Negative controls:** Tamper/refusal controls for Farkas weights/identities, elastic SOS bounds, Pell–Lucas parity mismatches (`d=8` CF trap `2/5` vs `3/7`), degenerate/nonfinite simplices, and wrong rotation transpose control (`ctrl_d_star_u64_wrong_inv`) all verified.

## Prior art

- Builds on the repository's existing constructions and proofs in `results/rigidity-nd/PROOF.md`, `results/cab6-packing/PROOF.md`, `results/radius-ratio/PROOF.md`, and `docs/formalization.md`.
- Evidence labels follow `docs/audit.md`: Arm A is machine-checked (`PROVEN` in core Lean `4.36.0` kernel); Arm B1 exact `Fraction` algebra and Arm B1/B2 finite numerical evaluations are `VERIFIED` on the reported parameters and synthetic proxy regimes.

## AI assistance

- AI used: yes.
- Models and roles: AI agents under user direction drafted, hardened, and cross-checked the Lean `4.36.0` formalization, exact Python oracle, RVQ benchmark, and documentation.
- What a person verified: no independent human review is claimed; machine-checked Lean kernel verification (`lake build -R`, `leanchecker --fresh`, `#print axioms`) and deterministic Python checks are reproducible locally.

## Credit and licence

- [x] `studies/silver_polytope/lean/` retains its Apache-2.0 license (`studies/silver_polytope/lean/LICENSE` and `lakefile.toml`); Python scripts and documentation follow repository licensing (`MIT` / `CC BY 4.0`).
- [x] Zero private data, credentials, internal identifiers, or local host paths are included (`0` `__pycache__`, `0` `.lake` artifacts).
