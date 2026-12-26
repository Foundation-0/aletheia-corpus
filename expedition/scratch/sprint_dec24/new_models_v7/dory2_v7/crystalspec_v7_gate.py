"""C1 uses velocity l2-l1 at one prefix. C2 requires a confident top pair."""
import torch


def fisher(logits, velocity):
    p = logits.softmax(-1)
    mean = (p * velocity).sum(-1, keepdim=True)
    t2 = (p * (velocity - mean).square()).sum(-1)
    first, second = logits.topk(2, dim=-1).values.unbind(-1)
    return t2, first - second


def exit_two(t2, margin, threshold, minimum):
    return (t2 < threshold**2) & (margin >= minimum)


def halfshift_pointer(ids, width=4, window=128):
    """Parameter-free two-token induction, with exact token one-hot features.

    Key at i = [onehot(x[i-1]),onehot(x[i])]. Query is the latest pair.
    Attend to earlier pairs with a known successor, scatter attention mass
    to successor IDs, and roll forward causally. O(window) sparse dot products.
    """
    from collections import Counter
    from math import exp
    from math import fsum
    seq = list(ids[-window:])
    proposals = []
    for _ in range(width):
        if len(seq) < 3:
            break
        scores = Counter()
        for i in range(1, len(seq)-1):
            dot = int(seq[i-1] == seq[-2]) + int(seq[i] == seq[-1])
            scores[seq[i+1]] += exp(8 * (dot - 2))
        mass = fsum(scores.values())
        token = min(scores, key=lambda x: (-scores[x]/mass, x))
        seq.append(token)
        proposals.append(token)
    return proposals


def verify_prefix(proposals, target, remaining):
    """Consume M=1 target steps only through the first rejection or bonus."""
    out = []
    for proposal in [*proposals, None]:
        if len(out) == remaining:
            break
        exact = target()
        out.append(exact)
        if exact != proposal:
            return out, len(out)-1
    return out, len(out)
