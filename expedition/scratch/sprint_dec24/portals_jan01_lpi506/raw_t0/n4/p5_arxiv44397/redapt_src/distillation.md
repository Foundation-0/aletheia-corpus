# Offline on-policy distillation

ReDAPT samples responses from the current looped student. At each supervised
position, the rollout student, a reference model and a post-trained teacher
score the same prefix. The resulting cache fixes the supervision for 200
updates. The updated student then generates the next batch of responses.

## Build a cache

Pass three floating-point tensors of shape `[N, V]` to
[`build_cache`](../redapt/distillation.py). Each row predicts the next token
from the same prefix across models. All three inputs must use the same token
IDs, vocabulary size and device. Cross-tokenizer experiments need a separate
alignment step before scoring.

```python
import torch
from redapt.distillation import build_cache, opd_loss

behavior, reference, teacher = torch.randn(3, 8, 128)
cache = build_cache(behavior, reference, teacher, top_k=16, alpha=2.0)

# A later training step uses the same prefixes and cached token IDs.
current = behavior.clone().requires_grad_()
losses = opd_loss(current, cache, alpha=2.0)  # [8]
losses.mean().backward()
```

The cache contains detached tensors. To train on a subset, apply the same
row selection to all four tensors and the current logits.

| Key | Shape | Contents |
| --- | --- | --- |
| `indices` | `[N, K]` | Token IDs chosen by the rollout student |
| `behavior` | `[N, K+1]` | Rollout probabilities |
| `target` | `[N, K+1]` | Tilted target probabilities |
| `log_target` | `[N, K+1]` | Log targets retained through probability underflow |

## Compute the objective

Let $K$ be the rollout student's top 16 tokens, or the full vocabulary if
smaller. Pool the omitted tokens into one final outcome $\bot$. The two
anchors normalize their scores over the full vocabulary before we take
the log ratio on the selected tokens.

$$
r(v) = \log T^+(v) - \log T^-(v) \quad (v\in K), \qquad r(\bot)=0.
$$

With rollout probabilities $b$ and $A=K\cup\{\bot\}$, the cached target is

$$
q(v) = \frac{b(v)\exp(r(v)/\alpha)}
{\sum_{u\in A}b(u)\exp(r(u)/\alpha)}.
$$

`opd_loss` projects the current student onto the cached token IDs, even
if its own most likely tokens have changed. It returns one loss per row.
Use the same $\alpha$ for both calls. The paper uses $\alpha=2$.

$$
\ell = \frac{\alpha}{2\sum_{u\in K} b(u)}
\sum_{v\in A} b(v)\left(\log p_\theta(v)-\log q(v)\right)^2.
$$

The implementation sums omitted probabilities directly, floors a nonempty
tail at $10^{-8}$ and renormalizes. An empty tail has zero weight. Student
probabilities use a $10^{-30}$ floor inside logarithms. The training loop
handles causal alignment, response masking and reduction across rows.
