# LPI396 SUMMARY — Graph-theoretic alternatives to tokenizers & Transformers

**Law-4 N0. SOP-19 Turn-0 complete. Full report: `PRIOR_ART_AND_INTERPOSE.md`.**

## Interposition (SOP-19)
4/7 pillars hit vs `epistemic_rag.sqlite`: architecture_silicon (4), bio_connectome (2), pure_math_formal (2), optimization_quantization (1). Output: `interpose_lpi396.json`.

## Local theorem bridges (verified, bounded reads)
- **weft-loom#61** = our prior statement of "reconfigurable typed hypergraph over frozen operator banks"; capacity=min-cut (Menger), Jacobian rank <= capacity [P].
- **braid_schur_eig**: SEIG-1 Woodbury-Schur telescoping, exact Fraction, 24/24.
- **lpi393**: exact Green functions (err 1.11e-16); sparse-hybrid = dense to 4.45e-16.
- **lpi392**: SL(2,C) Cayley/loxodromic relative PE + complex coherent attention.
- **new_math_why_peel_braid**: sign obstruction = actual coboundary (Lean-verified).

## Prior art — ALREADY solved (arXiv, fetched live)
- Track A: BLT (2412.09871), SpaceByte (2404.14408), MEGABYTE (2305.07185), Re-Pair/SLP, e-graphs in compilers, Kron reduction in networks.
- Track B: Exphormer (2303.06147), BigBird (2007.14062), Neural Sheaf Diffusion (2202.04579), Connection Laplacians (2206.08702), MPSN, TN-LM (1710.10248), BP-NNs, Graphormer/GPS.
- Obstructions SOLVED: saturated/log-precision transformers in TC0 fail parity/cycle tasks (2106.16213, 2207.00729, 2008.03229).

## Genuine open gaps
- A: canonical WL/e-graph/SLP **graph tokenizer** as neural front-end (zero-hit A5/A7).
- B: Cayley/Ramanujan **expander attention for LMs** with spectral-gap guarantees; sheaf/holonomy attention `T = sum Re tr(C* B A*)` vs scalar softmax; Kron-coarsened inference preserving Green's functions.

## Stage-1 pure math (zero ML framing)
S1 WL-quotient vs prefix-free codes; S2 Schur/Kron chain identities; S3 exact Ramanujan certificates over frozen banks; S4 sheaf holonomy coboundaries; S5 treewidth of network-induced factor graphs.

## Stage-2 experiments + kill gates
E1 graph tokenizer vs BPE (kill: >5% ppl regression); E2 expander attention vs dense (kill: fails recall/parity or <2x at N>=4096); E3 sheaf+holonomy vs softmax (kill: <3pp); E4 Kron-coarsened inference (kill: replay parity fail / err>1e-8); E5 weft-loom#61 arms A-D per preregistration (9 arms, >=5 seeds, Pareto).

## Safety
All commands `timeout 45`-capped; arXiv `timeout 20/30`; no pkill/killall. Raw XML: `prior_art/`.
