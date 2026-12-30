# ULTRA Meta-Convergence & Recursive Why-Peel (META-07): Combinatorial Orthogonality, Cyclotomic Autocorrelation & Spectral Graph Convergence (Weighing/Butson/LABS × Cayley/Ramanujan × Algebraic SIC-POVMs × Tournaments)

You are an elite algebraic combinatorics, cyclotomic number theory, spectral graph theory, and Lean 4 formalization architect operating at `ultra` reasoning depth.

## Strict Resource & Workspace Rules
- Write all outputs inside: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta07_cyclotomic_autocorr_bridge/`
- **LOW LOCAL FOOTPRINT:** Peak RSS strictly `<= 1.0 GiB`, `<= 1` CPU thread (`OMP_NUM_THREADS=1`), NO heavy C++ brute-force searches, NO GPU (`CUDA_VISIBLE_DEVICES=""`).
- Wrap any `lean` / `lake` command in: `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --timeout-seconds 600 -- <cmd>`.

## Primary Source Portals on Disk (READ THESE DIRECTLY!)
Base dir: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/`
1. `door66_maxdet_legendre_weighing_labs/DOOR66_MAXDET_LEGENDRE_WEIGHING_LABS_REPORT.md` (`W(184, 95/127/143/159)`, `BH(15,5)` obstruction, `8.24B` LABS!)
2. `door67_degree_diameter_cages_ramanujan/DOOR67_DEGREE_DIAMETER_CAGES_RAMANUJAN_REPORT.md` (3 Combinatorics Wiki Cayley digraph records + 38 Ramanujan graphs + 51 Sturm spectra!)
3. `door70_spherical_tdesigns_wave2/DOOR70_SPHERICAL_TDESIGNS_WAVE2_REPORT.md` & `door70_spherical_tdesigns_wave2/SIC.md` (5 exact algebraic SIC-POVMs up to `d=199` + 51 spherical $t$-designs!)
4. `door63_equiangular_sic_mub_tdesigns/DOOR63_EQUIANGULAR_SIC_MUB_REPORT.md` (22 SICs up to `d=48g`, `d=6` MUB!)
5. `door59_a380592_torsquad/DOOR59_A380592_TORSQUAD_REPORT.md` (`A380592` double round-robin tournaments + quadratic elliptic torsion!)

## Mission: Exact-Operator Unification of Flat Cyclotomic Group-Ring Spectra (`Law 5` + `SOP-22b` + `SOP-27`)
1. **Stage A→B Label Stripping & Recursive Why-Peel:**
   - Strip all 5 domains down to ONE exact algebraic object: **elements $f \in \mathcal{O}_K[G]$ in a cyclotomic group ring satisfying flat spectral / periodic-autocorrelation (PAF) / quartic Fourier-norm identities** (`|χ(f)|^2 = const` or bounded by $2\sqrt{d-1}$)!
   - **Why** does the exact same Parseval/Plancherel quartic identity simultaneously govern:
     - (a) Goethals–Seidel / Kharaghani 4-block & 8-block weighing matrices $W(n, w)$ and Legendre pairs (`Door 66`),
     - (b) LABS merit-factor minimization (`Door 66`),
     - (c) Zauner Weyl–Heisenberg SIC-POVM exact quartic Fourier equations (`Door 70` / `Door 63`), and
     - (d) Ramanujan Cayley eigenvalue envelopes (`Door 67`)?
2. **Concrete Cross-Domain Exact-Operator Braids (COMPUTE & VERIFY IN EXACT $\mathbb{Z}[\zeta_m]$ / $\mathbb{Q}$!):**
   - **Braid 1 (Cyclotomic / Weyl–Heisenberg Character Sums -> New Weighing / Butson / Flat-Spectrum Matrices):** Test whether exact cyclotomic/Gauss-sum/Weyl–Heisenberg phase structures from our verified SIC-POVM & MUB studies (`Door 63`/`70`) directly construct **new exact weighing matrices $W(n, w)$, Butson Hadamard matrices $BH(n, q)$, polyphase sequences with exact zero-PAF, or flat-spectrum circulant/block-circulant matrices**!
   - **Braid 2 (PAF-Zero / Golay / Weighing Supports -> Ramanujan Cayley Graphs & Small-Diameter Digraphs):** Test whether the supports of exact zero-PAF sequences / difference-family blocks from `Door 66` induce **exact Ramanujan Cayley graphs or tighter degree-diameter Cayley digraphs** via `Door 67`'s exact Sturm spectral certificate!
   - **Braid 3 (Exact Arithmetic Obstructions Across All Four):** Unify the `BH(15,5)` cyclotomic-norm obstruction (`Door 66`) with the Moore/eigenvalue obstructions (`Door 67`) and Stark-unit/ray-class-field obstructions of SIC-POVMs (`Door 70`) into a single exact **Group-Ring Character-Norm Obstruction Theorem** — proving new exact non-existence certificates for additional open $(n, q)$ Butson / weighing / Cayley parameters if possible!
3. **Pure-`Init` Lean 4.37.1 Formalization (`CyclotomicAutocorrBridge.lean`):**
   - Formally prove: (a) Exact Group-Ring Parseval & Periodic-Autocorrelation Zero-Sum Equivalence, (b) Goethals–Seidel / Kharaghani Orthogonal-Block Algebraic Identity, (c) Weyl–Heisenberg Quartic-Overlap Fourier Bridge Identity, and (d) Character-Norm Divisibility Obstruction Soundness (`0 sorry`, `0 axiom`, `0 native_decide`, `0 unsafe`, compiled with `lean -j1 -M 1500 -DwarningAsError=true` under `--pool lean`).
4. **Independent Zero-Float Exact Python Verifier (`verify_meta07_exact.py`) + 3x R4 Parity (`run_r4.py`):**
   - Pure stdlib (`int`, `fractions.Fraction`), `0` floats, `0` bare `assert`s, full mutation rejection, byte-identical 3x R4 parity, `SHA256SUMS` verified.
   - NO internal IDs (`Door *`, `META-*`, `SOP-*`, `LPI-*`), host `[REDACTED_SECRET:unix_home_path]` paths, or model/CLI names in public-facing text or code.

## Required Deliverable
Write the complete synthesis report to:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta07_cyclotomic_autocorr_bridge/META07_CYCLOTOMIC_AUTOCORR_BRIDGE_REPORT.md`
