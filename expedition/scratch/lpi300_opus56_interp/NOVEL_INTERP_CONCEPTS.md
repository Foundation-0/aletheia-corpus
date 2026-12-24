# LPI-300 · Interpretability concepts beyond the seven LPI-299 lenses

**Novelty labels.** `N0` = known math or known practice. `N1` = known math, but the measurement, null or data format is new as far as I know. `N2` = new mathematics. **Nothing here is N2.** The run was offline, so labels rest on memory, not a literature search. Treat every N1 as "not known to me", not "verified first".

**Shared vocabulary.** `FA` and `FM` are the full attention and MLP sublayer state maps, residual add and norms included. This lets one code path measure pre-norm decoders and the post-norm encoder.

| # | Concept | Built? | Label | Extra cost per layer |
|---|---|---|---|---|
| 1 | Order-exchange field | yes | N1 (commutator and parallel blocks are N0) | 2 sublayer evals, +4 for the nulls |
| 2 | Tangent light cone and flow arrow | yes | N1 (JVP is N0) | 1 JVP over a batch of T copies |
| 3 | Write–erase ledger with token-swap null | yes | N1 (Gram matrix, mean ablation are N0) | one (2L+1)² Gram per token |
| 4 | KV-group coupling against head relabelling | yes | N1, narrow (head similarity is N0) | one H×H Gram |
| 5 | Interaction plaquettes | **no**, design only | N1 at best | 4 block evals per plaquette |

## 1. Order-exchange field — "does it matter who writes first?"
**Look inside.** At the live state, run the block both ways and subtract:
`FM(FA h) − FA(FM h) = R_M − R_A`, where `R_M` is how the MLP's write changes because attention wrote first, and `R_A` is the reverse. The identity is exact and is checked on every capture.

**Reading it.** `|R_M| / |block displacement|` is the exact local error of a parallel attention+MLP block. A linear MLP also has nonzero `R_M`, so this measures *composition*, not nonlinearity.

**Null.** Give the MLP a same-norm random perturbation, or another token's attention write rescaled to the same norm. A ratio above 1 means the MLP is specially sensitive to the real write.

**Stream.** `[layer, token]` vector field reduced to magnitude plus null ratio. Two bytes per cell.

**What standard tools miss.** Knockout removes a component. It cannot say whether the component's *position in the sequence* matters. LPI-299's reactive gain is the projection of `R_M` onto the attention write; this keeps the full vector and adds the reverse reaction and the nulls.

**Known relatives.** Parallel blocks (GPT-J, PaLM), layer-swap robustness studies.

## 2. Tangent light cone — "if this token's content moved, who would feel it?"
**Look inside.** Put one tangent on source token *s* (its deviation from the token mean), push it through a block with an exact forward-mode JVP, and record the energy arriving at every target *t*. This gives `F[t, s]` and includes query, key, value, softmax-competition, norm and MLP derivatives together.

**Flow arrow.** `log2(past→future energy / future→past energy)` over interior tokens. Causal models are infinite by construction. For bidirectional models it is a real measurement of residual directionality.

**Null.** Same-norm random tangent at the same state, plus scrambled token order.

**Stream.** One directed T×T transport matrix per layer. Draw edges in 3D from source to target, with width = amplitude.

**What standard tools miss.** Attention weight is not influence: it ignores value size, key and query derivatives, and the MLP. **Blind spot:** first order only, so it says nothing about large replacements.

**Known relatives.** Jacobian saliency, value-zeroing, attention rollout.

## 3. Write–erase ledger — "which writes survive, and is the erasure about this token?"
**Look inside.** Treat the final state as a sum of 2L+1 writes. The signed Gram matrix `w_i·w_j` closes exactly on `|h_L|²`. Survival of write *i* is `1 + Σ_{j>i} w_i·w_j / |w_i|²`: 1 persists, 0 is erased, below 0 is reversed, above 1 is reinforced.

**Null.** Recompute survival using the *later writes of other tokens*. If the result matches, erasure is generic bookkeeping, not a decision about this token. A companion split fits one constant vector per sublayer on some prompts and scores explained energy on held-out prompts, with a wrong-layer null.

**Stream.** `[token, 2L+1, 2L+1]` signed cosines in int8. Triangular, so half can be dropped on the wire.

**What standard tools miss.** Norms show how much is written, never how much is undone. Direct logit attribution credits writes that later layers cancel.

**Known relatives.** "Memory management" and erasure heads, mean ablation, massive activations. A few outlier dimensions can dominate any such inner product, so results are always reported again with the top 8 dimensions removed.

## 4. KV-group coupling — "do heads that share keys and values act as one?"
**Look inside.** Compare head-write cosine and attention-pattern overlap inside KV groups with those across groups.

**Null.** Exact label null: shuffle which head belongs to which group, 200 times. The encoder has no KV sharing, so contiguous pseudo-groups act as a negative control.

**Stream.** H×H coupling matrix per layer, drawn as springs between head clusters.

**Limit.** With 2 groups of 7 or 6 heads the null has few distinct relabellings, so z-scores have a ceiling. Compare gaps, not z, across models.

## 5. Interaction plaquettes — design only, not built
Take a square: layer *l* → *l+1*, token *s* → *t*. Perturb both corners separately and together. `f(both) − f(a) − f(b) + f(0)` is a discrete mixed derivative, a true two-token interaction and not a sum of single effects.

**Why it was not built.** Cost grows as L·T² block evaluations. **Why not "gauge holonomy"?** Minimal rotations around a square of four activation vectors depend only on their six pairwise inner products. It would be cosine similarity in geometric costume, so I rejected it.

## From stream to screen (LPI-299 bindings)
| Data | Processing | 3D binding |
|---|---|---|
| Order field | int8, clip at p99 | Seam colour between each layer's head cloud and neuron cloud |
| Light cone | keep top 3 targets per source, always print residual mass | Directed arcs between token columns |
| Ledger | triangular int8, sort by erased energy | Tethers from a write to its strongest later eraser |
| Coupling | group order fixed by config | Springs between head points |

Always show the null beside the value. A cell that matches its null should fade out, not glow.
