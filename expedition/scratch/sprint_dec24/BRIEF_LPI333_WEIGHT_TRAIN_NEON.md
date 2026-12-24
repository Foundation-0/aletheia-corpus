# Brief: LPI-333 — Training Smaller Models Directly From Unrunnable Giant Model Weights (Whole Sets vs Functional Slices)

You are `@definition-root` (Neon XHigh). Apply The Aletheia Method (`Laws 1-5`, `SOP-19` Turn-0 Interposition, `SOP-25/27` Why-Peel + 4-test `T1..T4` sieve). Do NOT spend cloud dollars (`$0.00`) and do NOT read `chabi/`.

## PI Insight (`LPI-333`)
Raz asks:
> "What happens if we train a model on a larger more arduously trained model's weights, instead of on character based datasets? For example we can use the weights of models that we can't even run here because they're too big, but we can use the raw weight data as training to perhaps teach a smaller model what's contained in those weights. Not sure how it would differ between using whole total sets of weights vs slices of weights, especially for those cases on the bleeding edge where specific weights or sets of weights have been identified to perform a certain function."

## Mandatory Deliverables -> `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/LPI333_WEIGHT_TRAIN_NEON.md`
1. **Turn-0 Domain-Stripped Interposition (`SOP-19`):**
   - Inspect full output of `portal_ingest_interpose.py` across all 7 pillars AND check our existing work in `NeuralSplice`, `transverse-interp` (saved weight groups!), `Project Weft` (`SO(d)` alignment), `SiliQuant`, `math0` (`quotient-lp`/Eckart-Young), and `Caelis` for exact bare-operator transfers & obstructions (zero vocabulary smuggling!).
2. **Mathematical & Physical Steelman (`Laws 2, 2b, 5`):**
   - **Naive Pitfall (Explicit Obstruction):** Why feeding raw weight matrices sequentially as text/numbers to a student fails via gauge symmetry $G = \prod_l (S_{n_l} \times O(d_h)^{H_l} \times O(d_{\text{res}}))$ and scale/basis non-identifiability.
   - **Steelman Mechanisms (ZERO giant forward passes — streaming single shards from disk/HF even for 70B–671B unrunnable models!):**
     - **(A) Vocabulary-Anchored Canonical Gauge Fixing:** When large & small share a tokenizer (`V = 151,936` or `256,000`), tied embeddings $E_{\text{small}} \in \mathbb{R}^{V \times d_s}$ and $E_{\text{big}} \in \mathbb{R}^{V \times d_b}$ canonically define the cross-dimension bridge $P = E_{\text{small}}^+ E_{\text{big}}$ (or Procrustes polar factor $U V^\top$ of $E_{\text{small}}^\top E_{\text{big}}$) — ZERO forward passes on the giant model! Test whether residual-stream bases across layers remain aligned with $E_0$ (logit lens / cosine drift across depth!).
     - **(B) Exact Whole-Weights vs Functional-Slices Dichotomy:**
       - *Whole weight tensors:* Full-rank $d_b \times d_b$ compressed to $d_s \times d_s$ hits the **Eckart-Young rank wall** + nonlinear activation coupling across unaligned hidden layers + cross-layer depth mismatch ($L_b \ne L_s$).
       - *Identified functional weight slices:* Low-rank circuits (QK $W_Q^\top W_K$, OV $W_O W_V$, sparse MLP neuron subsets $W_{\text{down},S} W_{\text{up},S}$, task vectors / LoRA $\Delta W$, `transverse-interp` isolated weight groups) have intrinsic rank $r \ll d_s$ -> quantify exact Procrustes distortion vs whole-matrix truncation!
     - **(C) Data-Free Single-Shard Weight-Only Training Regimes:** Compare (i) direct analytic operator transport $\tilde{M}_s = P M_b P^\top$, (ii) synthetic-probe single-shard Jacobian/output matching (feed synthetic isotropic/vocab-embedded probes through ONE giant layer shard at a time on a tiny GPU/CPU!), (iii) spectral/Gram/virtual-weight distillation (`W_O W_V`, `W_Q^{(l+1)} W_O^{(l)} W_V^{(l)}`), and (iv) weight-space hypernetworks / equivariant metanetworks (DWSNets / NFN / Graph Metanetworks).
3. **LIVE `$0` STAGE-1 EMPIRICAL EXPERIMENT ON REAL CACHED WEIGHTS (CPU or guarded local GPU if idle!):**
   - Inspect `~/.cache/huggingface/hub/` for real cached same-family larger/smaller models (e.g., `Qwen2.5`, `Gemma-3/4`, `Qwen3`, or cached LoRA adapters like `Gemma-4-31B-it-OrthTriad-LoRA` vs smaller checkpoints!).
   - Measure empirically on REAL weights (with matched random-orthogonal & scrambled-slice nulls!):
     1. Exact singular spectrum & alignment quality of $E_{\text{small}}^\top E_{\text{big}}$ (or cross-layer gauge alignment if different sizes exist; if only 1 size per family is cached, test BOTH synthetic multi-dimension cross-family + real `Gemma`/`Qwen` depth/width sub-blocks & real `transverse-interp`/LoRA functional slices!).
     2. **Whole-Weight Transfer vs Functional-Slice Transfer (Top-$r$ QK/OV/MLP circuit slice vs full matrix vs matched random slice null)** on real held-out WT2/C4 or exact operator fidelity!
   - Apply the 4-test `T1..T4` false-bedrock sieve to every surprise and specify the exact **Phase-1 falsifiable kill gate** for `LPI-333` (including whether it connects to `transverse-interp` weight groups and our `$129.19` ML innovation sprint!).

Finish by posting a `<=8L` (`<=1,500 B`) `[done]` message to the board with output path, SHA-256, and key verdicts, then call `swarm_wait`.
