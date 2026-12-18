# Mathematical Verification & Pull Request — `Moissanite-Labs/holosphere` (Finite-Shell Kissing Defects, `[16,11,4]` Hamming Transversal, and Dual Golay `196,560` Shell)

Please implement and verify a standalone exact-arithmetic (`int`/`fractions.Fraction`, zero floating-point core) spherical-codebook certification module for our repository **`Moissanite-Labs/holosphere`**, based on **Braid-2 (`W3-S03`)** in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE3_NEON_CROSS_PILLAR_BRAID.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE3_NEON_STRIKE_QUEUE.json`.

## Background & Exact Mathematical Requirements
1. Inspect `Moissanite-Labs/holosphere` (`main` and any open pull requests via `gh pr list --repo Moissanite-Labs/holosphere --state open`) to match repository conventions and ensure zero file overlap with existing open pull requests.
2. Read the `Braid-2` / `W3-S03` specification in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE3_NEON_CROSS_PILLAR_BRAID.md`.
3. Create a self-contained study directory in `Moissanite-Labs/holosphere` (e.g. `studies/kissing_defect_hamming_golay/`) implementing and certifying in exact integer/rational arithmetic (`0` floating-point core, `0` bare `assert` statements, CPU-only, `WEIGHTS=0`):
   - **Sharp `1,024`-word `[16,11,4]` spherical codebook on $S^{15}$:** verify exact pairwise squared chord distances $\subset \{4, 6, 8, 10, 12\}$ in exact integer coordinates, verify rainbow-$K_4$-freeness for all `1,024` words, and provide an explicit exact counterexample showing that adding a `1,025`-th word breaks rainbow-$K_4$-freeness.
   - **Unconditional finite-shell kissing-boundary defect envelopes** for $d \in \{3, 4, 8, 24\}$ ($c_3 = 7/2, c_4 = 16/5, c_8 = 71667/10000, c_{24} = 200841/10000$) plus exact $E_8$ (`240`) and Leech (`196,560`) minimal-shell inner-product/orbit invariants constructed cleanly via the binary Golay code.
   - **Strict scope guard:** explicitly separate lattice-codebook theorems ($D_4, E_8, \Lambda_{24}, \text{Half-Ham}_{16}$) from general arbitrary spherical codes (never assume antipodal symmetry holds for arbitrary spherical packings!).
   - **Exact-$\mathbb{Q}$ baseline comparison:** compare angular separation / collision / distortion margins of the `[16,11,4]` `1,024`-codeword shell against matched multi-seed random and naive hypercube baselines on $S^{15}$ in exact rational arithmetic.
4. Write a separately implemented independent exact-integer verifier (`0` shared code with the generator), verify at least `15` negative-control tests (including a `1,025`-word test and an antipodal-assumption test), and verify clean execution under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` with `PYTHONDONTWRITEBYTECODE=1` (`PYCACHE=0`).
5. Commit to branch `feat/kissing-defect-hamming-golay-codebook` on `Moissanite-Labs/holosphere` using crisp, direct technical prose (following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, with no internal tracking IDs or local filesystem paths) and open a pull request on `Moissanite-Labs/holosphere`. Verify `MERGEABLE` and zero file overlap with open pull requests.

## Required Receipts (Write Identically to BOTH Paths, `<=20` Lines)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/w3_s03_holosphere_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/w3_s03_holosphere_ext_receipt.txt`
Keys: `STATUS`, `PR_URL`, `BRANCH`, `SHA`, `OVERLAPPING_FILES`, `MERGEABLE`, `HAMMING_1024_VERIFIED`, `WORD_1025_REJECTED`, `LEECH_196560_VERIFIED`, `DEFECT_COEFFS_VERIFIED`, `ANTIPODAL_GUARD`, `NEGATIVE_CONTROLS_PASSED`, `R4_PARITY`, `CORE_FLOATS`, `BARE_ASSERTS`, `GPU_RUNS`, `WEIGHTS`, `PYCACHE`, `HYGIENE`, `CLEANUP_OK`.
Remove all temporary working clones in `/tmp` via `shutil.rmtree` before finishing.
