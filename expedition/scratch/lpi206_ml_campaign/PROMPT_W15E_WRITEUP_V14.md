# Task W15-E: Single-Pass Exploratory Writeup V14 (For Raz — NO Verification/Review Loops)

You are writing the next rolling edition of Raz's personal exploratory narrative:
`scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V14.md`

## Rules from Raz (LPI-208, LPI-209, LPI-211)
- **Single-pass writeup for Raz's own reading and curiosity** — NO verification loops, NO multi-pass review theater, NO pruning of earlier chapters!
- Preserve ALL 18 existing chapters of `scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V13.md` cleanly (copy/extend V13 directly, updating the header/TOC/Executive Snapshot to V14, and adding new deep chapters 19 and 20 + refreshed synthesis/roadmap!).
- Write clearly, vividly, concretely, and honestly — explain *why* each experiment mattered, *what* surprised us, *what* layer-peeling uncovered, what actually holds up vs what collapsed as a mirage (`FALSE_BEDROCK_SUSPECT`) or stayed `OPEN_BOUNDARY`. Use exact numbers verbatim from the receipts and reports (zero invented metrics!).
- Do NOT write anything to `/tmp`.

## New Source Reports to Read and Fold Into V14
Read these primary files carefully and weave every key finding accurately into V14:
1. `scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V13.md` (baseline V13 — preserve all 18 chapters!).
2. `scratch/lpi206_ml_campaign/RECEIPT_W14C.md` and `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W14C_RELU2_GAUGE_AND_WHITENING.md` (the `ReLU^2` `(c, c^-2)` gauge + sign + Prime Intellect whitening peel!).
3. `scratch/lpi206_ml_campaign/RECEIPT_W14_ORG_TRANSVERSE_PR.md` (`Moissanite-Labs/transverse-interp#35` live PR packaging `mechanistic_tomography`) and `scratch/lpi206_ml_campaign/RECEIPT_W13C_WEFT_LXE.md` (`Moissanite-Labs/weft` 331/331 zero-pending audit -> HOLD/CONDITIONAL).
4. `scratch/lpi206_ml_campaign/RECEIPT_W15A_GOLDBACH_COLLATZ.md` and `scratch/lpi206_ml_campaign/REPORT_W15A_GOLDBACH_COLLATZ_PORTALS.md` (`Goldbach-Proofs` + `goldbach.tech` + `lsernau/grh-lean` lineage + Zenodo `25445161` K64 1-factorization + `pml777/collatz-cycle-bound`).
5. `scratch/lpi206_ml_campaign/RECEIPT_W15B_MATMUL_BUDNITZ.md` and `scratch/lpi206_ml_campaign/REPORT_W15B_MATMUL_BUDNITZ_PORTALS.md` (`aviv-stack/matmul-explicit-schemes` 1,245 explicit schemes + `jacobbudnitz.com/mathematics/` 504 manuscripts incl. reduced-graph Schur inertia & Conway-99 LP duals).

## Structure to Add to V14
- Update title, date (`2026-12-20`), Executive Snapshot, and Table of Contents to V14.
- Keep Chapters 1-18 intact.
- **Add Chapter 19: The `ReLU^2` Gauge Mirage, Non-Negative Opposition, and the 443x Whitening Law (`W14-C` + `transverse-interp#35` + `weft` 331/331 Closure):**
  - Why independent-channel RTN cancels `(c, c^-2)` and `(c, c^-1)` identically (`7/7` tie — pure mirage!), whereas shared-scale/tensor gauges win `9/9` SwiGLU and `7/9` `ReLU^2` (Zipfian cubic group-16 cuts MSE `0.452 -> 0.0198`, `22.8x`, while real slices only `2/9`).
  - Why `ReLU^2` having zero negative coefficients does NOT block negative finite feedback (`FALSE_BEDROCK_SUSPECT`!), SwiGLU `V-` holding `52.24/52.53/53.06%` negative readout mass, and how `W14-C` caught a `27/28` trie-index bug in `W14-A`'s saved focus trace (`Q20` value `-1.426` vs gate `+0.678`).
  - Prime Intellect whitening peel across `63` real slices: `7.00` isotropic whitening vs `0.421` radius-matched polar vs `0.0158` covariance-aware (`443x` better, beats polar `63/63` on `SUB`, `55/63` on KL); exact 2x2 flat-spectrum counterexample `[(3,-4)/5, (4,3)/5]` (`2/1225 -> 3.08e-32` under Hadamard-2) killing "flat spectrum = rotation blindness"; and Group-16 + `Cathedral5` beating plain polar `63/63` (`100%`).
  - Shipping update: `Moissanite-Labs/transverse-interp#35` live (`12/12` tests x3 R4 modes), `Moissanite-Labs/weft` `331/331` zero-pending audit (`HOLD / CONDITIONAL ONLY`).
- **Add Chapter 20: Six New Math Portals Meet ML & Our Number-Theory Lineage (`LPI-216` / `W15-A2` + `W15-B2`):**
  - `Goldbach-Proofs` + `goldbach.tech`: 11 public repos, 964 branches, 47 open PRs, 26 papers, `2,920` Lean files scanned — surprise discovery that it builds on **`lsernau/grh-lean`** (same author lineage as `abc-lean`, with `RealShells.lean`, `TwoGauges.lean`, `OneSidedBound.lean`, `New.grh`), while honestly separating what `binary-goldbach-chowla` (signed correlations) and `Linnik K=3` (`p1 + p2 + 2^a + 2^b + 2^c` under `EH + GRH`) actually prove vs classical binary Goldbach (`FALSE_BEDROCK_SUSPECT` for prime-only inference).
  - Zenodo `25445161`: surprise — NOT Goldbach at all, but an explicit perfect 1-factorization of `K_64` (63 matchings, 2,016 edges, all 1,953 Hamilton unions independently verified exact-integer PASS!).
  - `pml777/collatz-cycle-bound`: conditional lower bound `k >= 1,643,749,725,074` odd terms / `t >= 2,605,281,674,813` shortcut / `4,249,031,399,887` ordinary steps (`jump_law`, exact-Q checks PASS on all 3 determinants/log brackets/ladder; Hercher's 91 = local minima trap caught!).
  - `aviv-stack/matmul-explicit-schemes`: 1,245 explicit JSON schemes (`69/69` sampled exact-Q Brent PASS, `60/60` corrupt controls rejected, best sampled `omega_eff = 2.820071`), pure dyadic `<2,10,12>:184` cuts products `23.3%` (`240 -> 184`) but blows up direct additions `9.1x` (`216 -> 1,968`) and growth factor `G = 1,243.7` vs `240`, causing INT4/INT8/BF16 error to exceed schoolbook (`OPEN_BOUNDARY` for ML kernels; full 1,245/1,245 sweep running next!).
  - `jacobbudnitz.com/mathematics/`: all 504 unique manuscripts cataloged; high-signal hits on `reduced-graphs-attaining-inertia-equality` (potential bridge to our Schur-complement inertia crystal `C1+C2+C8`), `conway-99-obstructions` (rational LP duals), `appointment-rounding`, `typed-memory`, `line-signature-density`.
  - Honest Math x ML synthesis: zero vocabulary smuggling — clearly separate exact verified bridges from vocabulary-only mirages (`RealShells` archimedean norm vs 2-adic quantization, Fourier major/minor arcs vs ML FFT) and lay out the next concrete strikes (`W15-B3`, `W15-A3`).

## Deliverables
1. `scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V14.md`
2. `scratch/lpi206_ml_campaign/RECEIPT_W15E_WRITEUP_V14.md` (<=10 lines: word count, byte size, SHA-256, chapters added).
