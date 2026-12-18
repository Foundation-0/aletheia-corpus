# Wave 3 Cross-Pillar ML Unlock W3-S01 — `Moissanite-Labs/siliquant` (Braid-1: Shifted-Grid Block Energy x C1a Sparse Tilt x XOR-Flat Hadamard & Exact QR Guard)

You are executing **Rank #1** from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE3_NEON_CROSS_PILLAR_BRAID.md` & `WAVE3_NEON_STRIKE_QUEUE.json` (`W3-S01`), looping our newly verified pure-math breakthroughs directly back into **`Moissanite-Labs/siliquant`**!

## Primary Specification (Read First!)
- Read the `Braid-1` / `W3-S01` section of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE3_NEON_CROSS_PILLAR_BRAID.md` and the `W3-S01` object in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE3_NEON_STRIKE_QUEUE.json`.
- Also inspect `Moissanite-Labs/siliquant` (`main` AND open PRs per `SOP-9`, e.g., `#203`!) to see exact directory layout, coding conventions, test suites, and ensure ZERO file overlap with open PRs!

## Exact Mathematical Operator & Stage-1 Kill Gates (Laws 3, 4, 5)
1. **Bare Operator (`Braid-1`):**
   - **Shifted-grid safe-cut digit/block partition** from our audited Erdős `#160` theorem ($y_0^2 + y_3^2 - y_1^2 - y_2^2 = 4u^2$, $\le 3m$ near-grid sites)
   - $\otimes$ **Sparse mass-preserving 2-child affine tilt** $(D \pm t)c_i$ from our live `teorth/optimizationproblems#1133` ($C_{1a} < 1.502664611731$)
   - $\otimes$ **`0thernes` `I01/I03` exact-$\mathbb{Q}$ orthogonal preconditioning & QR guard** (`448` XOR-flat Hadamard transforms vs `0` cyclic-flat; exact QR validity guard rejecting silent-success failure `QR_10 = -1.3167` while passing `x^2 - 26x + 9`).
2. **CPU-Only Exact-$\mathbb{Q}$ + Synthetic/Real-Distribution Stage-1 Verification (ZERO GPU needed; `GPU_RUNS=0`, `WEIGHTS=0`):**
   - Implement a clean, self-contained, zero-float-core (`int`/`Fraction`) verification & exact-$\mathbb{Q}$ block-quantization module inside a strictly disjoint directory in `Moissanite-Labs/siliquant` (e.g. `studies/shifted_grid_tilt_guard/` or matching repo conventions — check `siliquant` structure & open PRs first!).
   - Verify EVERY mathematical identity & falsifier cleanly:
     a. Exact shifted-grid block-energy identity $y_0^2 + y_3^2 - y_1^2 - y_2^2 = 4u^2$ and safe-cut bound ($\le 3m$ near-grid sites).
     b. Exact XOR-flat Hadamard count (`448` XOR-flat vs `0` cyclic-flat; **XOR $\to$ mod-16 mutant MUST fail!**).
     c. Exact QR validity guard (**bad QR `QR_10 = -1.3167` MUST be rejected** while exact `x^2 - 26x + 9` passes!).
     d. Exact-$\mathbb{Q}$ head-to-head block $\ell_2$ quantization error benchmark comparing uniform vs shifted-grid + mass-preserving 2-child sparse tilt + XOR-flat Hadamard preconditioning on matched multi-seed heavy-tailed / outlier / real-scale block distributions (explicitly test the `>= 15%` exact-$\mathbb{Q}$ block $\ell_2$ drop kill gate + matched scrambled-input null control! Report the EXACT measured reduction honestly under Law 4 — if it beats 15% promote, if it lands lower or identifies a sharp regime boundary where the gain activates vs vanishes, prove & document that exact boundary!).
   - Build a 0-shared-code independent verifier (`int`/`Fraction`, `0` core floats, `0` bare `assert`s), run `>= 15` adversarial mutations (including XOR$\to$mod-16 and bad-QR mutants), and pass `3/3` R4 parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`).
3. **Ship via PR on `Moissanite-Labs/siliquant` (`SOP-11b` Build-in-Public):**
   - Branch `feat/shifted-grid-tilt-qr-guard`, author `Ahraz Arifuddin <shahid@askaconsult.com>`, crisp `apros` prose (read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`), ZERO internal IDs (`LPI-*`, `SOP-*`, `W3-S01`, `Track *`, `AUDIT-*`), ZERO host paths, ZERO AI vendor/model names, ZERO `Co-Authored-By`, `WEIGHTS=0`, `PYCACHE=0`.
   - Open the PR on `Moissanite-Labs/siliquant` and verify `MERGEABLE`, `0` overlapping files with other open PRs!

## Required Receipts (Write BOTH Identically, `<=20` Lines!)
Write identical key=value receipts to BOTH:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/w3_s01_siliquant_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/w3_s01_siliquant_ext_receipt.txt`
Keys: `STATUS`, `PR_URL`, `BRANCH`, `SHA`, `OVERLAPPING_FILES`, `MERGEABLE`, `XOR_FLAT_COUNT`, `CYCLIC_FLAT_COUNT`, `BAD_QR_REJECTED`, `L2_DROP_PCT`, `KILL_GATE_15PCT`, `MUTANTS_KILLED`, `R4_PARITY`, `CORE_FLOATS`, `BARE_ASSERTS`, `GPU_RUNS`, `WEIGHTS`, `PYCACHE`, `HYGIENE`, `CLEANUP_OK`.
Clean up `/tmp` workdirs via `shutil.rmtree` before exit.
