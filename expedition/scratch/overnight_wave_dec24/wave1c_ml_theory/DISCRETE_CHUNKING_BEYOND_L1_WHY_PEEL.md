# DISCRETE CHUNKING BEYOND LAYER 1: SOP-27 WHY-PEEL (LPI-306, Wave 1C)

Date: 2026-12-23. Workspace: `scratch/overnight_wave_dec24/wave1c_ml_theory/`.
Method: Aletheia Laws 1-5, SOP-9/10/18/19/22/25/27. H4: zero Claude on this ML track.
Verifier: `verify_multilayer_chunking_and_rl_math.py`, 64/64 exact checks, R4 3-mode
bit-identical stdout SHA-256 `7c5baef4a8da628000e0d1714e87ba04ee38fdc004501f0fa5c2c26f65dbd354`
(modes `-I -B`, `-I -O -B`, `-I -B -W error`; runtimes 0.259s / 0.263s / 0.266s).

---

## PART I: PLAIN ENGLISH (Layer 1)

**The portal.** The commissioned paper `arXiv:1803.03382v6` is Kaiser, Roy, Vaswani,
Parmar, Bengio, Uszkoreit, Shazeer, "Fast Decoding in Sequence Models Using Discrete
Latent Variables" (the **Latent Transformer**, LT). Read in full (body + references,
1474 extracted lines). It autoencodes a target sequence of n subwords into m = n/8
**discrete** latents, generates the latents autoregressively, then decodes all n
outputs in parallel. Key facts we will use:

- Discreteness is load-bearing: the authors state continuous latents "does not work
  as well as the discrete case in our setting" (Sec 1).
- Conditional independence is the design contract: y_i independent of y_j given
  (l, x) (Sec 4, graphical-models paragraph). The latents are a learned 1-layer
  graphical model that absorbs ALL cross-position dependence.
- VQ-VAE fails at large K by **index collapse** (rich-get-richer EMA): only 5% of
  2^16 codes used at n_d=1; **DVQ** (sliced/projected product quantization,
  K' = 2^{(log2 K)/n_d}) lifts usage to 74.5% at n_d=2 (Table 3). BLEU: VQ-VAE 2.78
  vs s-DVQ 19.7 / p-DVQ 19.8 / semhash 19.8 (Table 2).
- Rate-distortion tradeoff is explicit (Table 4): reconstruction log-ppl at n/m=8
  is 2.44 with 8 bits vs 1.77 with 14 bits; compressing less (n/m=2) gives 0.64.
- Decoding: 105 ms (b=1) / 8 ms (b=64) vs 408 ms autoregressive baseline; BLEU
  19.8 raw, 22.5 with top-100 rescoring vs 22.7 baseline no-beam (Tables 1-2).
- The paper's own future work (Sec 7) proposes generating latents **hierarchically**:
  "we will apply the LT model to generate the latents in a hierarchical manner".
  That is exactly "discrete tokenization beyond layer 1", left open by the authors.

**The peer hypothesis.** Discrete info-theoretic chunking (BPE/MDL/VQ/grammar) buys
a claimed 7-10x compute multiplier to reach a given BPB vs raw bytes. The claim is
commission-provided; we did NOT locate a primary source measuring 7-10x at matched
FLOPs, and our toy does not reproduce that multiplier. We treat it as N2 (open) and
peel the mechanism instead of the number.

**The peel in one paragraph.** "Shorter sequences" is false bedrock: at matched
parameter-FLOPs a flat byte model processes exactly as many underlying phrases per
step as a chunked model (it just spends l steps per phrase). The real mechanisms
are (1) **credit depth**: the flat model must push gradient through l-1
informationally dead steps per informative step, multiplying attenuation rho^l
instead of rho; (2) **context reach**: the flat model needs order-l context to see
the same dependency the chunked model sees at order 1; (3) **hard quotient
geometry**: discrete symbols are a piecewise-constant partition with zero Lipschitz
bleed across boundaries, so credit is routed to a finite codebook instead of
smearing across a continuum. Our exact toy shows the statistical table size is
UNCHANGED (12 free parameters for every optimal model): the gain is depth and
compute, not parameter count. That is the sharp, falsifiable core.

---

## PART II: DEEP FORMAL ANALYSIS (Layer 2)

### 1. Future-Back Inversion (SOP-27)

Target future: a Layer-k re-chunking operator that beats Layer-1 BPE at matched
FLOPs on a real corpus. Invert to present requirements:
(a) an exact mechanism separating depth-gain from length-gain (else we cannot
design the matched-FLOPs control); (b) a merge criterion computable online on the
residual stream (else no Layer-k operator); (c) a collapse guard (else DVQ's
index-collapse kills large codebooks, Table 3); (d) a Lean-checkable certificate
family (else no Foundation-0 release). Sections 2-5 supply (a)-(c); KG-ML-1
supplies (d) as a Wave-2 strike.

### 2. Recursive Why-Peel

**W0. Why does discrete chunking help at all?**
Answer given by the hypothesis: "shorter sequence length".
**T1 sieve: FAIL as bedrock.** "Shorter" is a label, not a mechanism. Attention is
O(T^2) and MLP O(T), so length compression l gives a trivial FLOPs factor l (MLP)
or l^2 (attention). **T3 inversion:** at MATCHED FLOPs the flat model consumes l
times more symbols per step, i.e. the SAME number of phrases; throughput per FLOP
is equal, yet the empirical gap persists. Therefore length alone cannot explain
the matched-FLOPs gap. Peel deeper.

**W1. Why does the flat model lose at matched FLOPs?**
Because each phrase-level dependency spans l byte steps, and gradient signal
attenuates per step. Exact toy (verifier Part A): 3-level source, top chain S_t on
{0,1,2,3} with circulant dyadic rows (1/2, 1/4, 1/8, 1/8), stationary uniform
(A2), h_top = 7/4 bits/super-phrase (A3); grammar expands super-phrase -> 2
phrases -> 8 bytes with 7 of 8 byte positions informationally DEAD (A11:
H(X_j|X_{j-1}) = 0 for j=1..7, = 2 bits at j=0). True byte entropy rate 7/32
(A4). With per-step attenuation rho = 1/2:
- signal across one boundary: flat rho^8 = 1/256, layer-1 rho^2 = 1/4, layer-2
  rho = 1/2 (A12);
- SNR ratio (noise variance proportional to step count):
  SNR_L2/SNR_flat = (rho/rho^8)^2 * 8 = 2^14 * 8 = **131072** at k=1 (A13);
- across k=4 boundaries the flat/L2 signal ratio is 2^-28 (A14): exponential
  separation in dependency depth.
**This is the carry-depth phenomenon.** Compare `[REDACTED_SECRET:private_org_ref]`
(`~/[REDACTED_SECRET:private_org_ref]/explorations/lean/Explorations/S6Parent/`):
`GuidedFlow.lean` `f5_carry_degree_stratification` splits kernels by carry degree
(b=0: 3 pure x_0 vectors; b=1: +6 kernel/+0 rank; b=2: +1 rank/+0 kernel), and the
top Witt coordinate x_m adds **+0 kernel** at D=1, M=2 (dead-weight saturation);
`TowerObstruction.lean` `sequential_cutoff_tower_lower_bound` forces tower2 m
lower bounds when cutoffs are broken sequentially across m stages. Structural
analogy (DECLARED, not isomorphism): un-quotiented byte chains multiply
attenuation across dead coordinates exactly as un-stratified carry chains blow up
kernel dimensions (9 -> 137 at p=5, 11 -> 330 at p=7, per
`verify_carry_depth_and_gluing.py`); quotiented (chunked) coordinates separate
scales and skip the dead steps. The arithmetic object differs (probability
kernels vs Witt carries); the shared exact operator is **telescoping products over
a stratified index set where dead strata contribute factor rho but information 0**.

**W2. Why do discrete symbols (not learned continuous vectors) carry the gain?**
Three exact sub-mechanisms:
(a) **MI quotienting.** Chunking is a quotient map q: bytes -> symbols that
identifies informationally dead coordinates. The entire entropy gain in the toy
is the mutual information I(S_t; S_{t-1}) = 2 - 7/4 = **1/4 bit/super-phrase**
(A19): shuffle the dependency (iid null) and the gain vanishes. Misalign the
boundaries (offset-1 null, same 4x compression, same byte frequencies) and the
gain vanishes too (A18: 2 bits/super-phrase, no better than flat order-1).
So the gain is MI captured at the RIGHT equivalence classes, not compression per se.
(b) **Covering-code / Voronoi geometry.** VQ's argmin_j ||enc(y) - e_j|| is a
piecewise-constant map: zero local Lipschitz bleed across cell boundaries, credit
lands on a finite codebook. DVQ's K' = 2^{(log2 K)/n_d} is an information-theoretic
product decomposition (Sec 2.4.1): total code bits preserved, per-table collapse
pressure reduced. Direct SiliQuant transfers: product/codebook quantization
(`siliquant` Block-H4, `track-s67`), Kronecker product-code factored embeddings
(`track-s104`, RAG hit), Construction-A covering lattices (`track-s47`, RAG hit:
Hamming A8/A16/A32). Index collapse (5% usage) is a rich-get-richer positive
feedback on EMA counts c_j (Eqs 9-10): the SAME operator class as reward-seeking
positive-drift cycles (File 2, Part B2). One guard pattern (usage-balancing /
decomposition) serves both portals.
(c) **Hard boundaries kill gradient smear.** A continuous bottleneck leaks
sensitivity across neighboring codes (Gumbel-softmax at tau > 0 is an
approximation, Sec 2.1); the discrete argmax/rounding bottleneck has zero
cross-boundary derivative, so the latent prediction loss l_lp trains a clean
autoregressive factor on m symbols. The LT paper's conditional-independence
contract y_i ⟂ y_j | (l, x) is precisely "all dependence routed through the
quotient coordinates".

**W3. Why does Layer-k beat Layer-1 (the actual hypothesis)?**
Because context reach compounds. Exact toy (A5-A9): to achieve the optimal rate
7/4 bits/super-phrase, flat bytes need order **8**, layer-1 phrases need order
**2**, layer-2 super-phrases need order **1**. Each quotient layer divides the
required Markov order by the expansion factor. Compute at N=1024 super-phrases
(A15): attention 64x, MLP 8x (flat vs layer-2); 16x/4x vs layer-1. MDL (A20,
N=1024, 8 bits/param, shared 64-bit codebook): flat order-1 = 2136 bits; flat
order-8 = layer-2 order-1 = **1952 bits** (tie). The tie is the honest punchline:
**all optimal models have exactly 12 free transition parameters** (A17: flat8
(32 contexts, 12), L1 order-2 (8, 12), L2 order-1 (4, 12)). Chunking does not
shrink the statistical problem here; it shrinks the DEPTH at which the problem
must be solved. The 7-10x empirical multiplier, if real at scale, must come from
this depth/SNR channel plus vocabulary-softmax and embedding-table effects absent
from the toy. We do not claim to have reproduced it (N2).

**W4 (bedrock). What is the exact finite mechanism?**
Telescoping credit over a finite stratified index set + pigeonhole on context
reach. T4 certificate: verifier checks A1-A21 (exact Fraction entropy rates via
dyadic log2, stationary law pi T = pi, dead-step entropies, attenuation products,
reachable-context counts, MDL totals, two matched nulls, one witnessed
obstruction). No open conjecture is claimed proved.

### 3. T1-T4 False-Bedrock Sieve (summary table)

| Claim | T1 exact mechanism | T2 coordinates/units | T3 counterfactual witness | T4 finite certificate | Verdict |
|---|---|---|---|---|---|
| "Shorter sequences explain the gap" | FAIL: label only | T-dependent | matched-FLOPs inversion: throughput equal, gap persists | A15 factors trivial | FALSE BEDROCK |
| Credit-depth / SNR separation | rho^8 vs rho per boundary; dead steps 0 bits | rho declared per-step; phase-aware contexts declared | k=4 ratio 2^-28; iid null kills gain | A11-A14, A19 | BEDROCK (toy-exact) |
| MI quotienting at aligned boundaries | I = 1/4 bit/super-phrase | bits, stationary law exact | misaligned null A18 = 2 bits (no gain) | A18-A19 | BEDROCK (toy-exact) |
| Voronoi zero-bleed + DVQ product guard | argmax piecewise-constant; K'^nd bits preserved | codebook basis declared | n_d=1 collapse 5% vs n_d=2 74.5% (paper Table 3) | paper-reported, not replayed | N0 mechanism, empirical values cited |
| "Chunking reduces statistical complexity" | FAIL in this toy | - | 12 = 12 free params across optimal models | A17 | FALSE (sharp negative result) |
| Phase-blind flat model is exact-comparable | FAIL: mixes 7 PAD phases | positional encoding declared | P(next=s|PAD) = 1/28 non-dyadic | A21 guard rejection | OBSTRUCTION (witnessed) |

**A21 is a genuine find:** without positional encoding the stationary order-1 byte
model mixes 7 dead phases into one context, producing conditional 1/28 whose log2
is irrational. The exact-arithmetic guard refused it. Chunked representations with
aligned boundaries have strictly less phase ambiguity; positional encoding is the
minimal fix on the flat side. This is a coordinate-declaration requirement (T2),
not a modeling convenience.

### 4. Layer-k Information-Theoretic Re-Chunking Operator (design spec)

Operator `ReChunk_k` on a residual-stream codebook, three exact ingredients:
1. **Merge criterion (MDL/MI):** candidate merge (a,b) -> c accepted iff
   freq(a,b) * [H(before) - H(after)] > codebook_cost(c), all quantities estimated
   with dyadic-rational counts where possible; this is BPE's frequency rule
   replaced by its information-theoretic parent (BPE = greedy MDL surrogate).
2. **Collapse guard (DVQ):** decompose K into n_d product tables of
   K' = 2^{(log2 K)/n_d}; monitor per-table usage; reject merges that concentrate
   usage (the 5% -> 74.5% lesson). Online variant: EMA counts with usage floor.
3. **Dynamic boundaries (L-Excursion link):** close a chunk when an excursion
   counter on the quotient graph exhausts budget L (quotient-lp-bounds PR #19
   counter 0..L); a chunk that would create a positive-drift cycle in the
   prediction quotient is refused (same feasibility test as File 2 B16).
   This is the formal bridge between chunking and reward-hacking guards:
   both are "no unintended positive-drift cycle in the quotient".

### 5. Exact Toy Receipts (verifier Part A, all PASS)

A1 block 8/4/2; A2 pi T = pi; A3 h_top = 7/4; A4 7/32 bit/byte; A5 flat1 = 2
bits/sup; A6 flat8 = 7/4; A7 L1o1 = 2; A8 L1o2 = 7/4; A9 L2o1 = 7/4; A10 excess
1/4 bit/sup; A11 7 dead steps + 1 informative (2 bits); A12 attenuation 1/256,
1/4, 1/2; A13 SNR ratio 131072; A14 2^-28 at k=4; A15 attention 64x / MLP 8x;
A16 flat1 (11 ctx, 3 free); A17 optimal tie (32,12)/(8,12)/(4,12); A18 misaligned
null 2 bits; A19 iid null 2 bits, MI 1/4; A20 MDL 2136/1952/1952; A21 phase-blind
1/28 obstruction.

### 6. Novelty Grading (Law 4) and Proof Meter

- **N0 (classical, no credit):** entropy rate of deterministic expansions;
  attention/MLP flop accounting; VQ/DVQ/product-quantization history (paper Sec
  2.4 cites Huang 1989, Jegou 2011); BPE-as-MDL folklore.
- **N1 (new exact isolations, this workspace):** (i) the parameters-tie theorem
  witness: chunking gain at matched statistical complexity is purely depth/compute
  (A17 + A15 + A13 together, with both nulls); (ii) the phase-mixing 1/28
  obstruction and its positional-encoding cure (A21); (iii) the dead-step
  attenuation product as the exact shared operator with GuidedFlow/TowerObstruction
  stratification (declared structural analogy, arithmetic objects distinct).
- **N2 (open):** the 7-10x matched-FLOPs multiplier at scale; online Layer-k
  merges on real residual streams; whether depth-gain survives stochastic
  (non-deterministic) expansions where table sizes DO differ.
- **Proof meter:** 64/64 exact checks green in 3 R4 modes; 0 open conjectures
  claimed; 0 floats in exact paths; all empirical paper numbers cited as
  paper-reported, not replayed.

### 7. Wave-2 Strike KG-ML-1 (GPU, RTX 3080 Laptop 8 GiB, 1-pass budget)

**KG-ML-1 "Layer-2 re-chunking at matched FLOPs".** Train 3 tiny modern decoders
(<= 30M params, d=256, 4 layers, ctx 512, bf16, <= 7.5 GiB) on (i) a synthetic
hierarchical grammar corpus generated by the verifier's source family extended
with stochastic expansions, and (ii) TinyStories byte control:
arm A flat bytes + BPE-4k (repo `src/tokenizer/bpe.py`); arm B BPE + online
Layer-2 phrase merges (ReChunk_2, MDL criterion, DVQ guard n_d=2, K'=256);
arm C misaligned-chunk null. Matched-FLOPs ledger 6*P*tokens per arm.
Metrics: BPB vs FLOPs curve; boundary-position gradient norms (SNR proxy).
**Kill gates:** KG-ML-1a: arm B must beat arm A by >= 0.02 BPB at matched FLOPs
else NO_GO_FOR_PAPER; KG-ML-1b: arm C must be >= 0.01 BPB WORSE than arm B else
the alignment mechanism is falsified; KG-ML-1c: VRAM <= 7.5 GiB, wall <= 45 min.
**Lean companion:** math0 pure-Init lemma: phase-aware conditional entropy
decomposition H(X|C,j) = sum_j P(j) H(X|C,j) with dyadic witnesses; axiom budget
propext/Quot.sound only.
**Targets:** Moissanite-Labs/silitok (operator), Foundation-0/math0 (lemma),
outbound demo notebook to FareedKhan-dev/train-llm-from-scratch (H4_ML_NON_CLAUDE).

---
Receipts: SOP-19 interpose `receipts_interpose/interpose_p1_latent_transformer.json`
(pillars 3/7; RAG hits track-s47 Construction-A, track-s104 Kronecker embeddings,
track-s108 tokenizer-looping bridge). Full portal text: /tmp fetch, read in full,
clones cleaned at exit.Sibling strikes not opened (SOP-27 independence).
