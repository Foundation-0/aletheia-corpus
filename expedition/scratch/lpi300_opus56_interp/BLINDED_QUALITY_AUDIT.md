# Blinded referee report | Multi-model interpretability and architecture

**PARTIAL · 6/10 for frontier research.** The package supports a useful exploratory result. A local parallelization error ranks interventions surprisingly well on these two causal checkpoints. The same selection fails at half depth on Qwen2.5. The strongest unresolved question is whether this score adds value over picking late layers and protecting the endpoints. The work merits a controlled replication. A claim of architectural improvement or a new mathematical mechanism would be premature.

I examined only the ten specified package files. No logs, other project files, checkpoints or author information entered the audit. Public literature was used solely to assess priority. I re-executed the verifier and recomputed summaries from captures. Replay errors, forward outputs, digest flags, timings and intervention scores are recorded observations. The files cannot independently regenerate these from weights or recover per-prompt KL. The absence of 1.5B results in these files is verifiable. The account of why the run ended is outside scope.

## Claim register

**12 verified, 2 disputed out of 14** grouped numerical or protocol claims. Each row counts once, including a multi-model row. The mechanistic interpretations are evaluated separately. The four requested headline checks all reproduce.

| ID | Claim tested | Finding |
|---|---|---|
| 1 | A0 four configurations, zero replay, sampled unchanged flags | Verified in captures. E5 has 12 distinct KV heads and no sharing. |
| 2 | A1 swap, parallel, minima and scrambled summaries | Verified. Pre-norm median relative errors span 0.380095–0.500353. |
| 3 | A1 real/random versus real/other, counts above one | Verified. 1.069343–1.346424 versus 0.998143–1.026622. |
| 4 | A1 three correlation rows | Verified. Partial ranks 0.627087 and 0.586628 round to 0.63 and 0.59. |
| 5 | A2 spread reversal and arrows | Verified. E5 content/random is 6.597033 within E5. Decoder ratios are 0.785, 0.621 and 0.538. |
| 6 | Preamble's common eight-prompt, token-median protocol | **Disputed.** A2 has four natural fit prompts. Ledger, coupling and cone reductions differ from that rule. |
| 7 | A3 survival, null, top-eight and counts | Verified. Qwen's same 21 layers (1–21) remain below null after removal. |
| 8 | A4 pooled energy and wrong-layer controls | Verified. Energy-weighted reconstruction agrees within 0.0000001. |
| 9 | A4 ordinary median constant fractions | **Disputed.** Smol MLP 0.15471232 rounds directly to **0.15**, printed 0.16. |
| 10 | A4 median damage and B2 attention wins | Verified. Counts include layer zero, damage medians exclude it. |
| 11 | A5 gaps, participation ratios, sink and B3 positive layers | Verified for the implemented absolute metric. All 84 GQA layer means positive. |
| 12 | B1 six joint rows, low sets and three sweeps | Verified. All low memberships independently recovered. |
| 13 | B1 Qwen 12 failure and two better random sets on both metrics | Verified. Three beat it on agreement alone when counting all agreement wins. |
| 14 | B1 reconstructed layer bins, depth example and endpoint KL | Verified conditional on generator replay. The bins are descriptive. |

The count excludes ancillary GUI arithmetic, design ideas and causal explanations. I found no other numerical rounding mismatch in A0–A5 or B1–B4 at the displayed precision. L23's 0.50 is the all-natural score. Its selection score is 0.488393, rounding to 0.49. The D range of roughly 9–92 for embedding survival is consistent.

## Reproducibility

Using the requested CPU-only offline environment and interpreter, all three commands on `verify_lpi300_interp.py` returned 0 with 51 checks, empty stderr and mutually identical 2,484-byte stdout. Modes were `-I -B`, `-I -O -B` and `-I -B -W error`. AST counts of `Assert` were 0 in the verifier and 0 in the instruments. Raw stdout SHA-256 was `39b023dcf4b51b1222c902bf51ced00affb8ef9b2140c87ddd8d7fe6e6c1a475`.

The warning test intentionally filters FutureWarning during one lazy PyTorch import. A separate JVP test did encounter that third-party deprecation. The checks survive optimization. Embedded hashes detect accidental changes but can be resealed. Each stored identity error averages noninitial tokens, concealing extremes. Only one natural prompt per model stores a full mean Gram. The verifier accepts three models, defaults missing causal leakage entries to zero, and skips joint files entirely. Weight sampling covers every ninth named parameter and stores only the comparison flag. Joint revision, high/random membership, per-example outcomes and generator version are missing. Save these and pin revisions instead of picking the first matching snapshot.

## Mathematical review by source line

Line references below are to `interp_instruments.py` unless qualified.

### 1. Exchange and controls, lines 11–70

Write A = FA − I and M = FM − I. Define P = h + A(h) + M(h). Then

- FM(FA(h)) = P + M(h + A(h)) − M(h) = P + R_M.
- FA(FM(h)) = P + A(h + M(h)) − A(h) = P + R_A.

Subtraction proves the identity for arbitrary full maps including post-norm. Lines 39–48 implement both residual differences exactly in real arithmetic. Lines 49–57 divide by the stated quantities. Only R_M is the signed sequential-minus-parallel defect. The bracket can vanish with two large equal reactions. Even commuting linear writes can do this. The check is partly tautological because it reuses the same evaluations. Captured errors are compatible with float32 cancellation. Lines 62–70 apply the same construction to adjacent blocks with two-block displacement. Post-norm P combines two normalized outputs minus an input and need not be a viable normalized block.

Lines 14–19 compute L2 despite the name rms. Common widths cancel in ratios. Denominator floors break exact relative interpretations at degeneracy. Very small displacements or null reactions inflate ratios. Token medians in the runner use Torch's lower middle for even counts. A median of ratios differs from a ratio of medians.

Lines 22–31 match radius for nondegenerate CPU inputs. Gaussian directions are uniform on the sphere, an appropriate isotropy comparator. They miss activation covariance, alignment with h, normalization's radial suppression and trained subspaces. One draw per case adds denominator noise. The fixed cyclic predecessor excludes position zero but wraps the last noninitial write to position one, generally uses adjacent overlapping contexts and can leak future information as a counterfactual. Equal or zero donors defeat the control. Attention's reverse control changes the entire sequence together. Near-one medians cannot establish equivalence or absence of token information. E5 reaches 1.283 in one layer. Repeat with many derangements, independent same-position prompts, radial-angle matching and a prespecified equivalence margin.

### 2. Transport, lines 74–101

The batch expansion assumes one original sequence and no cross-batch operations. Copy s receives only tangent v_s at position s. The transpose gives target rows. For fixed mask and rotary positions, differentiating scores gives dQ Kᵀ + Q dKᵀ with the usual scaling, then dP = P ⊙ (dZ − row_sum(P ⊙ dZ)), then dP V + P dV. The JVP covers both residual paths, normalizations, output projection and MLP. Runner lines 46–70 and 97–110 use eager evaluation. Reverse gradient disabling leaves forward AD active. No detach was found on this path. Hooks and parameter digest are separate. Cached position factors are constants for the stated derivative.

As an extra check I compared the instrument against source-by-source central differences on independent eight-token, width-12 synthetic blocks with softmax, SiLU and residuals (seed 247). Maximum absolute energy differences for post-LayerNorm bidirectional and pre-RMSNorm causal blocks were respectively 1.38e−10 and 6.18e−11 in double precision at step 1e−5, about 5.6e−5 and 3e−4 in float32 at step 0.003. These include finite-difference error. Production Jacobians remain unverified by finite differences. No evidence of hidden detachment emerged.

Runner lines 165–169 scale random directions to **h**, not to h minus the mean. This violates literal norm matching but cancels under linear JVP and squared normalization away from the floor. The content tangent includes context, position and often a radial component. The first and last positions are excluded from both axes, yet the last contributes to centering. Interior share pools normalized energies including the diagonal in its denominator. A change in self-gain alone can move it. The floor 1e−20 generates the finite causal arrows. A zero tangent is uninformative and empty or zero interior energy can yield undefined summaries.

The 6.60 figure is a ratio of layer medians. E5's median of layerwise ratios is 5.42 and its ratio of median off-diagonal sums is 8.64. It is neither an encoder/decoder quotient nor an identified architecture effect. One post-norm encoder differs in training, tokenizer, special tokens, width and normalization. Diffusion content and random arrows correlate strongly across layers (rank 0.9075). This supports shared variation but does not isolate attention from the other derivatives. The diffusion reference is the same explicit full-mask Qwen3 adaptation, with no native denoising trajectory tested.

### 3. Ledger and static writes, lines 105–137

The double-precision Gram sums to the squared norm of the summed increments, up to roundoff. This is the pre-final-norm residual for decoders. The strict upper triangle counts each future projection once. Survival projects the current plus future increments onto the current write, excluding the past. Zero means cancellation of that projection. Information may move elsewhere. Tiny or zero writes make the statistic unstable or arbitrary. Interference excludes the embedding.

Lines 116–122 correctly average all other tokens' future sums, equivalent to the expected donor under uniform derangement. This is a mean comparator with no null variance. Position, future magnitude, common context and causal history differ. Runner lines 180–191 weight tokens by write energy, reselect top coordinates per prompt on running states, and then average prompt estimates. The top-eight row's “final-state” title is incorrect despite the footnote. Removal is basis-dependent. The last MLP has no future and is structurally tied. Qwen has a strong own-versus-other projection gap, yet its full median 1.033 indicates slight reinforcement. Smol's 3.082 is stronger reinforcement. “Erasure” and deliberate token decisions go beyond these data. Post-norm shrinkage is a genuine additional issue.

The mean minimizes squared loss. Explained energy uses zero as baseline, not centered variance. Runner lines 203–215 pool tokens and roll one layer within each type, rescaling the donor. This tests one often-neighboring direction, not generic layer specificity. Use all alternative layers and report paired constant-minus-zero damage. Smol MLP wins 23/32 despite slightly worse separate medians. Differences of medians obscure paired effects.

### 4. Coupling and encoding, lines 141–172

Writes are projected head contributions before common bias and post-norm. The gap uses **absolute value after averaging signed cosines over tokens**. Opposing heads can count as similar. The stream instead retains signed C. Patterns use histogram intersection after dropping source zero and targets zero and one, then renormalizing. Dropping target one has a causal justification only. Tiny non-sink mass can amplify noise. Write cosines retain sink contributions.

Relabelling preserves group sizes and pair dependence under exchangeability. Two hundred random permutations with replacement approximate the distribution. Calling this an exact permutation test is incorrect. Even 7+7 has 1,716 unordered partitions. A standardized gap is no calibrated tail probability. KV sharing mechanically couples outputs, and E5 pseudo-groups differ in architecture and size. Participation ratio uses the unnormalized head Gram, so energy inequality alone lowers it. It is not a count of functionally independent heads. Degenerate groups, zero spectra and short sequences need guards. CPU allocations match the stated run. Quantization uses a global maximum per tensor, with half-step error in ideal arithmetic. The design's p99 clipping is absent.

## Novelty and insight

Scores give math and signal out of ten. N1 denotes a plausible measurement refinement with no priority guarantee. N0 denotes established practice. No N2.

|Instrument|Math|Novelty|Signal|Increment over standard probes|
|---|---|---|---|---|
|Exchange|9|N1|8|Separates composition from deletion with two controls. Bypassing attention dependencies has [precedent](https://arxiv.org/abs/2510.14614).|
|Cone|8|N1|7|Directional derivatives extend [token mixing](https://aclanthology.org/2022.emnlp-main.595/) beyond attention weights.|
|Ledger|8|N1|6|The donor baseline adds to established [projection erasure](https://openreview.net/pdf?id=bKawydfGhb). Norms miss cancellation.|
|Coupling|7|N0|5|Standard similarity and permutation applied to [activation-informed grouping](https://arxiv.org/abs/2406.14963). Weak functional inference.|
|Plaquettes|5|N0|Unmeasured|Standard [interaction difference](https://proceedings.mlr.press/v119/sundararajan20a). Specify interventions and readout. Curvature alone can create nonadditivity.|

## Architecture and candor

- B1 is the sharpest proposal. Every low set is deeper on average than every corresponding random draw. Compare against late-only and depth-matched sets with identical endpoint protections. Partial Spearman residualizes both ranks linearly against depth after dropping zero. Eight-prompt scores overlap the two damage prompts. Fit-only correlations remain positive. Layers and nested sets are dependent. Five draws give at best 1/6 rank resolution. Single damage includes the last position, joint excludes it and perturbs the first. Endpoint bins are post hoc. Factorially toggle 1 and 23. Agreement measures fidelity, not accuracy.
- B2 is weak. A bias can absorb a constant. Compare equal-cost biased narrow networks.
- B3 is plausible. Test shared output subspaces against shuffled groups at equal parameter and latency budgets.
- B4 is speculative. Code ranks absolute backward energy, not arrow. Later bidirectional dependencies can invalidate caching. Test masked trajectories and actual latency.
- GUI 128 tokens require 1.16416 MB or 1.11 MiB. The stated rate amortizes one snapshot. Rolled reactions and cone nulls are missing too. Flux stores amplitude, so square before computing residual energy.

Failures, absent results and missing speed measurements are unusually candid. No evidence of concealment. The main overreach is mechanistic language from descriptive controls. Replicate across prompts and checkpoints before optimization.

## Independent reconstruction

Smol, Q2, Diff and E5 follow the original order. Entries show eight decimals, agreement as fractions. Pooled scores weight test fractions by token count times mean write energy. Random memberships use seed 301.

| Measure | Smol | Q2 | Diff | E5 |
| --- | --- | --- | --- | --- |
| A0 L,H,KV,d | 32 / 15 / 5 / 960 | 24 / 14 / 2 / 896 | 28 / 16 / 8 / 1024 | 12 / 12 / 12 / 384 |
| Wall, RSS | 75.27111340 / 2.79406738 | 85.87455440 / 3.92609406 | 149.27713037 / 5.45832825 | 11.53978300 / 5.45832825 |
| Max replay, digest flag | 0.00000000 / True | 0.00000000 / True | 0.00000000 / True | 0.00000000 / True |
| Max stored identity error | 0.00000007 | 0.00000007 | 0.00000007 | 0.00000033 |
| A1 swap, parallel | 0.44064763 / 0.39090592 | 0.57287239 / 0.50035320 | 0.49128128 / 0.38009480 | 1.50194928 / 1.40455081 |
| Minimum, index | 0.06967792 / 31 | 0.08324015 / 22 | 0.20329560 / 24 | 0.71919360 / 11 |
| Real/random, count above 1 | 1.31592361 / 29 | 1.34642400 / 24 | 1.06934291 / 18 | 1.17902688 / 12 |
| Real/rolled, min, max | 0.99814274 / 0.95407416 / 1.07175113 | 1.00201073 / 0.90985373 / 1.07801865 | 1.00169516 / 0.96331485 / 1.08324865 | 1.02662204 / 0.98801319 / 1.28263110 |
| Scrambled bracket | 0.43621990 | 0.56037395 | 0.48904946 | 1.51244023 |
| Rank r all, drop 0, partial | 0.65175953 / 0.61693548 / 0.62708742 | 0.67130435 / 0.63142292 / 0.58662803 | 0.79529283 / 0.77167277 / 0.39875905 | -0.32167832 / -0.61818182 / 0.46163466 |
| Partial fit-only, fit quadratic | 0.64964823 / 0.84285242 | 0.53838857 / 0.66044233 | 0.44888201 / 0.46141512 | 0.48969795 / 0.50656065 |
| Rank r depth vs damage excl 0 | -0.20725806 | -0.29841897 | -0.75946276 | 0.88181818 |
| A2 cone N natural | 4 | 4 | 4 | 4 |
| content arrow med, min@index, max@index | 64.96340752 / 62.74121189 / 31 / 73.91147423 / 0 | 65.18209934 / 63.42413712 / 11 / 72.07486916 / 0 | 0.53948002 / -3.08570462 / 16 / 2.48557794 / 1 | 0.53130455 / -0.97209920 / 2 / 2.12703693 / 0 |
| content max interior backward | 0.00000000 | 0.00000000 | 24.57420540 | 7.55989695 |
| random arrow med, min@index, max@index | 65.08257675 / 63.40065765 / 28 / 72.74607277 / 0 | 65.62318802 / 63.86120987 / 23 / 73.18412018 / 0 | 0.36817490 / -1.95822579 / 16 / 2.53528720 / 5 | 0.07804966 / -1.23825219 / 2 / 0.89889918 / 0 |
| random max interior backward | 0.00000000 | 0.00000000 | 38.04761505 | 0.86641562 |
| Share C, R, ratio | 0.02326414 / 0.02963709 / 0.78496693 | 0.02539721 / 0.04091384 / 0.62074866 | 0.06522659 / 0.12119573 / 0.53819214 | 0.46511831 / 0.07050416 / 6.59703343 |
| Median paired ratio, C above R | 0.70079010 / 10 | 0.67185717 / 7 | 0.60913467 / 1 | 5.42281251 / 12 |
| Off-diagonal sums C, R, ratio | 0.49307824 / 0.50706106 / 0.97242378 | 0.52876398 / 0.65405910 / 0.80843456 | 1.31778563 / 1.83267045 / 0.71905215 | 5.04234491 / 0.58339696 / 8.64307704 |
| Arrow rank correlation | 0.50513196 | 0.31391304 | 0.90749863 | 0.69230769 |
| ledger A own, null, below | 0.70969228 / 0.72933722 / 15 | 0.44530418 / 0.54918589 / 16 | 3.14249007 / 3.20827492 / 6 | -0.40135098 / 0.39126046 / 11 |
| ledger M own, null, below | 3.08231686 / 3.34598089 / 18 | 1.03295092 / 1.27187022 / 21 | 1.44905689 / 1.38668388 / 3 | 1.37334503 / 1.19055024 / 0 |
| Embedding survival | 9.44470429 | 12.90651234 | 92.44100419 | 0.09767843 |
| ledger_no_top8 A own, null, below | 0.69574104 / 0.71782947 / 13 | 0.91335600 / 1.10472560 / 18 | 1.32400533 / 1.23936367 / 6 | -0.61987922 / 0.35174139 / 11 |
| ledger_no_top8 M own, null, below | 1.02554303 / 1.10397889 / 18 | 0.75415831 / 0.96654924 / 21 | 1.13286580 / 0.91378309 / 6 | 1.34951856 / 1.13993808 / 0 |
| Top 8 share | 0.69482286 | 0.51551801 | 0.33673181 | 0.37389214 |
| A4 pooled reconstructed, saved | 0.59949789 / 0.59949797 | 0.55161862 / 0.55161864 | 0.32694019 / 0.32694015 | 0.39271573 / 0.39271575 |
| r2 A, M | 0.17694777 / 0.15471232 | 0.14665988 / 0.12784192 | 0.24811894 / 0.13730651 | 0.43651083 / 0.39787859 |
| r2_wrong_layer A, M | -0.14110827 / 0.04260361 | -0.11536217 / -0.05287677 | -0.33402747 / -0.15108567 | 0.30201229 / 0.25625587 |
| attn constant, zero excl 0, wins all | 0.01520359 / 0.01939206 / 22 | 0.03097347 / 0.04542122 / 21 | 0.22990148 / 0.26302847 / 21 | 0.01431511 / 0.02386096 / 10 |
| mlp constant, zero excl 0, wins all | 0.04254335 / 0.04243230 / 23 | 0.11607501 / 0.14913964 / 20 | 0.08389460 / 0.12944229 / 26 | 0.05043966 / 0.03396126 / 5 |
| A5 write, minimum, positive layers | 0.15007397 / 0.06143831 / 32 | 0.10939524 / 0.02332047 / 24 | 0.17237044 / 0.02752307 / 28 | -0.00377073 / -0.02089728 / 5 |
| Pattern, effective, sink | 0.06301732 / 7.32556001 / 0.67001211 | 0.03285120 / 6.83639358 / 0.55750941 | 0.13767252 / 11.13396737 / 0.08089518 | -0.00953873 / 7.50209029 / 0.34747556 |

| Model | k | Low KL | Low agree | High KL | High agree | Random KL | Random agree | Min KL | Max KL | Random better KL / agree |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| smollm2-360m | 8 | 0.06222688 | 0.86525974 | 0.34892662 | 0.70569137 | 0.11641567 | 0.77055004 | 0.07279372 | 0.16140543 | 0 / 0 |
| smollm2-360m | 16 | 0.13770000 | 0.80509931 | 0.64405569 | 0.65832698 | 0.38917787 | 0.69956074 | 0.26561692 | 0.50723522 | 0 / 0 |
| smollm2-360m | 31 | 0.95130859 | 0.52186784 | 0.95130859 | 0.52186784 | — | — | — | — | — |
| qwen2.5-0.5b | 6 | 0.12188461 | 0.74627578 | 4.46150744 | 0.18726127 | 0.67883541 | 0.54755539 | 0.21885689 | 1.22842386 | 0 / 0 |
| qwen2.5-0.5b | 12 | 1.50082642 | 0.30242552 | 4.79925060 | 0.18067227 | 2.49550667 | 0.40521391 | 0.46196250 | 4.19058830 | 2 / 3 |
| qwen2.5-0.5b | 23 | 5.06812894 | 0.10255921 | 5.06812894 | 0.10255921 | — | — | — | — | — |

Both-metric sweeps 3/4.

- smollm2-360m k=8 mean index low 25.875000, random 12.750000–21.625000.
- smollm2-360m k=16 mean index low 20.625000, random 12.250000–18.250000.
- qwen2.5-0.5b k=6 mean index low 16.000000, random 11.666667–15.000000.
- qwen2.5-0.5b k=12 mean index low 15.583333, random 11.583333–13.166667.
- Random (KL, agreement) [[4.190588295459747, 0.20339955016970634], [3.1540224254131317, 0.30595875531435013], [0.7555086463689804, 0.5817417874932289], [0.4619624987244606, 0.6794308722019196], [3.9154514968395233, 0.255538584664464]]
- L23 all/fit error 0.49924668/0.48839272, KL 0.57388961, maximum outside 0 at 23. L1 KL 0.26329610.
- 1 present, n=5, KL 3.15402243–4.79925060.
- 23 only of pair, n=3, KL 1.10660349–1.50082642.
- neither, n=6, KL 0.12188461–0.75550865.
- GUI bytes [512, 512, 8192, 7200, 67600, 1040, 3120] total 88176 serialized 131456 triangular 54896 128 tokens 1164160
