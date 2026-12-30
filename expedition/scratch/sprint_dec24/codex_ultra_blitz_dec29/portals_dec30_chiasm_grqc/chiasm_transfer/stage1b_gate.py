"""Drop alongside ASTRA-61 reader.py. No device discovery, vocabulary or test labels."""
import torch
from torch import nn
from torch.nn import functional as F

from arms_spec import budget
from graph_ledger import OPS
from reader import Reader


def proposal_indices(tags, lengths):
    """Match reader.extract on non-query clauses. Stable role ordering on ties."""
    n, width, _ = tags.shape
    ix = torch.arange(width, device=tags.device).expand(n, -1)
    real = ix < torch.as_tensor(lengths, device=tags.device)[:, None]
    labels = tags.detach().argmax(-1)
    ent = real & ((labels == 1) | (labels == 2))
    rel = real & (labels >= 3)
    valid = (ent.sum(1) == 2) & (rel.sum(1) == 1)
    first = ix.masked_fill(~ent, width).amin(1).clamp_max(width-1)
    last = ix.masked_fill(~ent, 0).amax(1)
    relation = ix.masked_fill(~rel, 0).amax(1)
    row = torch.arange(n, device=tags.device)
    # Python subtracts two converted float values, not a rounded float32 margin.
    def margin(i):
        z = tags.detach()[row, i, 1:3].double()
        return z[:, 1]-z[:, 0]
    swap = margin(first) > margin(last)
    idx = torch.stack((torch.where(swap, last, first), relation,
                       torch.where(swap, first, last)), dim=1)
    return idx.masked_fill(~valid[:, None], 0), valid


class Stage1b(Reader):
    """Arm 1 only. Return separate training context so forward is side-effect free."""
    def __init__(self, d=64):
        super().__init__("1", d)
        if OPS != ("WRITE", "REJECT", "RETRACT", "ABSTAIN"):
            raise ValueError("operation order")
        self.ff = nn.Sequential(nn.Linear(d, 2*d, bias=False), nn.GELU(),
                                nn.Linear(2*d, d, bias=False))
        self.projection = nn.Linear(4*d, d, bias=False)
        # Counts indexed by predicted validity, target operation, clause-only vote.
        self.register_buffer("hist", torch.zeros(2, 4, 4, dtype=torch.int64))
        if sum(p.numel() for p in self.parameters()) != budget("1", d):
            raise ValueError("parameter count mismatch")

    def log_offsets(self):
        # Normalized joint P(y,b | S), factored as P(y | S) C(b | y,S).
        # Half counts ensure finite log odds before every class has been seen.
        joint = self.hist.float() + 0.5
        class_count = joint.sum(2, keepdim=True)
        prior = class_count / class_count.sum(1, keepdim=True)
        channel = joint / class_count
        return prior.log() + channel.log()

    def decision(self, words, context, tags, lengths):
        idx, valid = proposal_indices(tags, lengths)
        rows = torch.arange(len(idx), device=words.device)
        chosen = words[rows[:, None], idx].masked_fill(~valid[:, None, None], 0)
        feat = torch.cat((context, chosen.flatten(1)), dim=1)
        residual = self.gate(context + F.gelu(self.projection(feat)))
        # This vote indexes a conditional base measure. It is not a second
        # independent observation. The readout learns the residual against it.
        vote = self.gate(context.detach()).detach().argmax(1)
        sel = valid.long()
        offsets = self.log_offsets()[sel, :, vote]
        return residual + offsets, (sel, vote)

    def proposal_heads(self, words, context, lengths):
        # Same closed-clause tap and six tags as Arm 1. No gold role addresses.
        taps = F.pad(words, (0, 0, 2, 2)).unfold(1, 5, 1).flatten(2)
        c = context[:, None].expand(-1, taps.shape[1], -1)
        tags = self.tags(F.gelu(self.tap(torch.cat((taps, c), dim=2))))
        logits, aux = self.decision(words, context, tags, lengths)
        return tags, logits, aux

    def heads(self, *args, **kwargs):
        raise RuntimeError("Use proposal_heads with real word counts. See stage1b.patch.")

    def operation_loss(self, logits, target, aux):
        if not self.training:
            raise RuntimeError("no updating calibration in evaluation")
        # The present batch never supplies its own prior. Query targets are -100.
        mask = target.ne(-100)
        loss = F.cross_entropy(logits, target, ignore_index=-100, reduction="sum")
        with torch.no_grad():
            sel, vote = aux
            index = 16*sel + 4*target.masked_fill(~mask, 0) + vote
            delta = F.one_hot(index, 32) * mask[:, None]
            self.hist.add_(delta.sum(0).reshape(2, 4, 4))
        return loss / mask.sum().clamp_min(1)
