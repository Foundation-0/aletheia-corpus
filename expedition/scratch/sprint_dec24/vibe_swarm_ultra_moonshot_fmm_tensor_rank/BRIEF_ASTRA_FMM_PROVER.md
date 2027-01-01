# Role: `astra-fmm-prover` (Frontier Tensor-Complexity & FMM Discovery Prover — `gpt-6.3-astra --thinking ultra`)
Workspace: current directory. DO NOT run `lake build`. Pure stdlib exact `int`/`Fraction` Python only (zero bare `assert`s, zero floats in exact claims).

## GRAND CHALLENGE #5: Exact Matrix-Multiplication Tensor Rank, Oblique/Border-Rank Degenerations, Curve 389 Tensor-Complexity Unification & Exact Algebraic-Flip Evolution!
This mission is built specifically for `gpt-6.3-astra --thinking ultra` frontier algebraic invention and discovery!

### Primary Raw Sources
- `./refs/curve389_index/CURVE389_ALL29_OPERATOR_INDEX.md` and `./refs/curve389/` (Part I & Guide on arithmetic tensor complexity / tensor rank lower bounds!)
- Classical bilinear matrix-multiplication tensor $\langle n, m, p \rangle = \sum_{i=1}^n \sum_{j=1}^m \sum_{k=1}^p e_{ij} \otimes e_{jk} \otimes e_{ki}$ over $\mathbb{F}_2$, $\mathbb{Z}$, and $\mathbb{Q}$.

### Three Frontier Breakthrough Objectives
1. **EXACT SUBSTITUTION & OBLIQUE/BORDER-RANK STRUCTURAL THEOREMS FOR $\langle n, m, p \rangle$:**
   - Prove sharp, self-contained exact algebraic theorems on:
     (a) Exact rank & flip-graph reachability / algebraic invariants of Strassen-type and Laderman/oblique decompositions (e.g., $\langle 2,2,2\rangle$ rank 7 uniqueness up to $\mathrm{GL}_2^{\times 3}$ + exact flip-graph / oblique-degeneration rank drops, $\langle 2,2,3\rangle$ rank 11, $\langle 2,3,3\rangle$ rank 15, $\langle 3,3,3\rangle$ rank $\le 23$ over $\mathbb{Z}/\mathbb{F}_2$ AND exact cyclic-invariant / oblique / flip-graph structure!);
     (b) Exact **rational/integer lifting & characteristic-2 obstruction theorem**: construct an explicit bilinear tensor family where $\operatorname{rank}_{\mathbb{F}_2}(T) < \operatorname{rank}_{\mathbb{Q}}(T)$ (or exact border rank $\underline{R}(T) < R(T)$ via an explicit exact $\varepsilon$-degeneration over $\mathbb{Q}[\varepsilon]/(\varepsilon^d)$!), proving exact lower bounds via substitution/flattening/Koszul-Young methods!
     (c) Attempt a genuine **EXACT NEW STRUCTURAL REDUCTION OR COMPACT LOW-COST / LOW-ADDITIVE-COMPLEXITY / OBLIQUE SCHEME** on $\langle 3,3,3\rangle$ (e.g. exact integer $\mathbb{Z}$-liftable rank-23 scheme with minimal additive complexity or exact $\mathbb{F}_2$-to-$\mathbb{Z}$ flip-graph barrier certificate, checking honest novelty `N0` vs known Laderman/Heule/Kauers-Moosbauer literature — ZERO false novelty claims!).
2. **EXACT OPERATOR BRIDGE (AND OBSTRUCTION!) TO CURVE 389 ARITHMETIC TENSOR COMPLEXITY:**
   - Read the exact tensor-rank / arithmetic-tensor-complexity definitions verbatim (`file:line`) from `./refs/curve389/` (Guide & Part I).
   - Compare coordinate-free (`Stage A -> B`, ZERO vocabulary smuggling!) Strassen/bilinear tensor rank (algebraic complexity over a field) vs Curve 389's arithmetic tensor complexity (height-weighted / place-lattice tensor rank over rings of integers!): prove an **exact finite-dimensional Height-Amplification Theorem** quantifying how rational denominators in an oblique/border-rank degeneration blow up arithmetic height as $\varepsilon \to 0$ (explaining WHY low algebraic border rank can incur unbounded arithmetic height!), AND mark the exact `NO_FORCED_LINK` boundary!
3. **EXACT ALGEBRAIC FLIP-GRAPH EVOLUTIONARY OPERATOR (`OpenEvolve` × Exact Algebraic Invariants):**
   - Formalize and verify an **exact, zero-hallucination algebraic flip/reduction evolutionary kernel** over exact integer/$\mathbb{F}_2$ tensor triples $(U, V, W)$ where every candidate mutation (rank-preserving flip, common-factor reduction, oblique $\varepsilon$-perturbation) is **algebraically certified exact** before admission, with an explicit exact proof of invariant preservation and negative controls showing invalid flips are deterministically rejected!

### Deliverables (in CWD, PR-ready)
- `FMM_OBLIQUE_TENSOR_COMPLEXITY_THEORY.md` (verbatim Curve 389 `.tex` citations `file:line`, complete rigorous proofs of all theorems, honest novelty accounting `N0/N1/N2`, minimal counterexamples, strict `NO_FORCED_LINK`)
- `RECURSIVE_WHY_PEEL_FMM_TENSOR.md` (mandatory T1–T4 false-bedrock sieve)
- `verify_fmm_oblique_tensor.py` (standalone stdlib exact `int`/`Fraction`, zero bare `assert`s, zero floats in exact claims, exact $\langle n,m,p\rangle$ tensor contraction checks over $\mathbb{F}_2$ and $\mathbb{Q}$, height-blowup degeneration checks, exact flip-graph kernel + negative controls, 3-mode byte-identical under `-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr, `PYCACHE=0`)
- `SHA256SUMS.txt` (`sha256sum -c` PASS) + `FMM_TENSOR_RECEIPT.md` (`<= 20L`).
Ping-pong aggressively with `@astra-fmm-adversary`, fix every flaw, freeze `SHA256SUMS.txt`, and post `[FINAL_SEAL]`!
Keep all files free of internal campaign IDs, model/CLI names, and `/home/` host paths (retain `openai/math` only as upstream provenance).
