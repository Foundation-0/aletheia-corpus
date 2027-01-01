# Recurrent depth in ReDAPT

`ReDAPTModel` wraps an existing causal language model and runs its middle
layers several times per token. The wrapper reuses the original layer
objects. The parameters in `model.side` control how those layers read
residual states, following [LoopRes](https://arxiv.org/abs/2611.31094).

## Running a forward pass

This example starts with an in-memory Hugging Face causal LM and a batch
of unpadded token IDs on the same device.

```python
from redapt.model import ReDAPTModel

model = ReDAPTModel(base_model, passes=3)
logits = model(input_ids)                          # [batch, length, vocabulary]
hidden = model.hidden_states(input_ids)            # [batch, length, hidden size]
next_token_logits = model.project(hidden[:, -1])   # [batch, vocabulary]
```

Each call recomputes the full prefix. To save memory when scoring only
selected positions, call `hidden_states` and `project` directly and skip
the full-logit call. All rows in a batch must have equal lengths and
contain one sequence each. Attention is causal, and each visit uses the
original token positions. Gradients flow through every visit.

The implementation supports Qwen3, Qwen3-MoE, OLMo 3 and Ministral 3 text
decoders. It uses their native attention, feed-forward networks, final
normalization and language modeling head. Qwen3-MoE computes fresh expert
assignments at every visit. OLMo 3 applies normalization after each branch
and uses layer-specific rotary embeddings and sliding attention. For
Ministral 3, the wrapper also accepts a text decoder under
`base_model.model.language_model`. The input consists of text tokens only.

## Layer layout

For an even depth $L$ of at least four, the prelude and coda each contain
$\lfloor L/4 \rfloor$ layers. The recurrent core splits the remaining
layers into two equal blocks. The prelude and coda run once. The same
two core blocks run in order on every pass.

| Decoder depth | Prelude | Core block 1 | Core block 2 | Coda | Layer visits with three passes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 28 | 7 | 7 | 7 | 7 | 56 |
| 32 | 8 | 8 | 8 | 8 | 64 |
| 34 | 8 | 9 | 9 | 8 | 70 |
| 36 | 9 | 9 | 9 | 9 | 72 |
| 48 | 12 | 12 | 12 | 12 | 96 |

## What each block reads

A block starts with the prelude state, the two completed blocks from
the previous pass if available, and any completed block from the current
pass. Within a block, each attention and feed-forward branch adds its
output to a running sum of updates. Once the first attention branch has
run, later reads in that block also see the running sum. Its final value
becomes the completed block state.

For three passes, the final read combines the prelude and the four
block states from passes two and three. Pass one influences this read
through its contributions to pass two. The coda processes the resulting
mixture and the decoder applies its final normalization.

For each source state $x_s$ and its learned key $k_s$, the read computes

$$
z_s = k_s^\top q +
\frac{x_s^\top(g \odot c)}{\sqrt{\operatorname{mean}(x_s^2)+\epsilon}},
\qquad
y = \sum_s \operatorname{softmax}(z)_s x_s .
$$

The vectors $q$ and $c$ are specific to the layer, branch and pass.
Each branch shares its scale $g$ across passes. The final read has its
own parameters. The implementation computes the mixture in FP32 and
returns it in the source dtype.

At initialization, $q$ and $c$ are zero and $g$ is one, so every read
averages its available sources uniformly. Source keys are sampled from
a standard normal distribution with a dedicated generator seeded by
`init_seed`, which defaults to 42. Even a single pass changes the
residual computation of the starting model. The converted model needs
adaptation before evaluation.
