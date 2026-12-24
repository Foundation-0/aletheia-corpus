# Wave 1B: Hardware/Silicon & Weight-Space ML Portals (03-lop3-net, NeuralSplice 1.0, Inkling-SelfSpec)

You are an Aletheia frontier ML systems, hardware-math, and weight-space researcher working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/wave1b_silicon_wsp`.
Apply The Aletheia Method (Laws 1-5, SOP-9/10/18/19/22/25/27). NOTE: Do NOT invoke Claude on any ML/RL/quant/inference task (`H4`).

## Portals to Excavate Thoroughly (ZERO Skimming!)
1. **TOP PRIORITY — Weird Silicon / `03-lop3-net`:**
   - `https://github.com/alesha-pro/weird-silicon/tree/main/03-lop3-net`
   - Also inspect the ENTIRE `alesha-pro/weird-silicon` repo (all sibling folders `01-*`, `02-*`, branches, open PRs per `SOP-9`) AND scan `alesha-pro`'s public GitHub author graph (`SOP-10`)!
   - Understand the exact math, bit-packing, `LOP3.B32` 3-input Boolean LUT truth-table parameterization, training/STE/discrete optimization dynamics, GPU kernel arithmetic intensity, memory bandwidth, and exact accuracy/speed metrics.
2. **NeuralSplice 1.0 (Blog + Deep Dive + GitHub Repo + Author Graph):**
   - `https://joshuawarren.com/blog/neuralsplice-1-0/`
   - `https://joshuawarren.com/blog/neuralsplice-1-0-deep-dive/`
   - `https://github.com/joshuaswarren/neuralsplice` (+ branches/PRs `SOP-9` + `joshuaswarren` public repos `SOP-10`)
   - Extract the exact splicing/merging/routing/weight-space mechanics, equations, failure modes, and benchmarks.
3. **Inkling Self-Speculation (+ Author Graph):**
   - `https://github.com/TarunTomar122/inkling-selfspec` (+ branches/PRs `SOP-9` + `TarunTomar122` public repos `SOP-10`)
   - Extract the exact self-speculative decoding / early-exit / draft-head / verification mechanics (note direct link to `thinkingmachines/inkling-2-mini`, `HoloEmit`, `SiliKernels`!).

## Required Analysis & Execution
1. **Domain-Stripped Interposition (`SOP-19`):** Strip labels (`Stage A -> B`) to bare mathematical operators and run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json` against our 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`/`SiliSense`, `math0`/`quotient-lp`/`ramanujan`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma`).
2. **Deep SOP-27 Recursive Why-Peeling + T1-T4 False-Bedrock Sieve** on ALL THREE portals — especially **`03-lop3-net`**!
   - Why does a 3-input Boolean LUT (`LOP3.B32`, 256 possible functions per gate = 8-bit truth table!) represent neural computation so efficiently?
   - **HARD MATH CONVERGENCE CHECKS (test with exact-$\mathbb{Q}$/exact-$\mathbb{Z}$ R4 Python probes RIGHT NOW!):**
     - **Convergence A (`03-lop3-net` × `Foundation-0/ramanujan` `000115` $A_{2^n}$ Parity Wall & FWHT):** Each `LOP3` gate is a 3-variable Boolean function $f: \{0,1\}^3 \to \{0,1\}$ with an exact **Walsh–Hadamard spectrum** (`WHT_3`, 8 entries in $\{-8..8\}$)! What is the exact spectral gap, nonlinearity, algebraic degree, and parity-obstruction structure of `LOP3` layers vs `000115` reversible circuits and our **Universal Hadamard / Clebsch 1/32 Cut / LiftedConeDefect** work?!
     - **Convergence B (`03-lop3-net` × `Moissanite-Labs/quant` SiliQuant / Weft / `SiliKernels` / `000071` BDD covering):** Can a `LOP3` LUT layer be viewed as an exact **0-multiplier Boolean-quotient / bit-sliced LUT quantization** (compare bits-per-weight, energy/op, and exact `LOP3.B32` PTX instruction count vs `hA16BG128` / ternary / 1.58-bit / `E8` lattice quant)? Does `LOP3` break the `S220` affine-rotation wall or compose cleanly with Hadamard/Walsh rotations (`H_3` / `H_8`)?
     - **Convergence C (`NeuralSplice 1.0` × `P537` Metric / Schur Complement / `SGQ4` Orthogonal Subspaces):** Does `NeuralSplice`'s layer/weight splicing reduce to a Schur-complement / block-Hessian / $\cos(\Delta W_A, \Delta W_B) \approx 0$ orthogonality condition? What exact obstruction breaks naive splicing, and can our exact-$\mathbb{Q}$ Schur/Faddeev-LeVerrier or `SGQ4` orthogonality metric predict splice failure BEFORE running inference?
     - **Convergence D (`inkling-selfspec` × `quotient-lp-bounds` `$L$-Excursion` & `HoloEmit`):** Self-speculation accepts/rejects $k$-token drafts with local excursion cost when draft diverges from full model — is the optimal draft-length/exit-layer policy an exact instance of our **`$L$-Step Bounded-Excursion Deficit Composition`** (`(L+1)|V_Q|` bound)?!
3. **Run R4 Exact-$\mathbb{Q}$ / Exact-$\mathbb{Z}$ Verification Scripts** (using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s; CPU-only for Wave 1B so we don't contend with GPU yet — design GPU Wave 2 experiments cleanly!) verifying at least 2 of the convergences above (`03-lop3-net` WHT3/parity/covering algebra + `NeuralSplice` / `inkling-selfspec` mathematical model).
4. **Design Wave 2 GPU / Lean / Repo-PR Strike Specs** (`KG-WS-1..4`) with sharp falsifiable kill gates and target repos (`Moissanite-Labs/quant`, `Moissanite-Labs/SiliKernels` or `siliconcordat/*`, `Foundation-0/ramanujan`, `Foundation-0/quotient-lp-bounds`).

## Deliverables (write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/wave1b_silicon_wsp/`)
1. `WEIRD_SILICON_LOP3_WHY_PEEL_CONVERGENCE.md` (Dual-Layer `LPI-306` plain-English + full deep dive, SOP-27 Why-Peel + T1-T4, author graph, exact WHT3/Hadamard/SiliQuant/000115 probe receipts).
2. `NEURALSPLICE_INKLING_WHY_PEEL_CONVERGENCE.md` (Dual-Layer plain-English + full extraction of NeuralSplice 1.0 + Deep Dive + repo + Inkling-SelfSpec + author graphs, SOP-27 Why-Peel + T1-T4, exact math convergences).
3. `verify_lop3_and_splice_math.py` (R4 3-mode verified exact-$\mathbb{Q}$/$\mathbb{Z}$ probe script, zero bare `assert`s).
4. `SUMMARY_WAVE1B.md` (STRICTLY <=25 lines: key discoveries, exact probe receipts, top 4 Wave 2 GPU/Lean/PR strikes + target repos, file paths + SHA-256).

Clean up any `/tmp/` clones before exiting.
