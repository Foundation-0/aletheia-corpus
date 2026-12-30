"""Algebraic and implementation probes. The only token loop is the CPU reference."""
import json
from fractions import Fraction
from pathlib import Path
import sys
import torch
import torch.nn.functional as F

sys.path.insert(0, str(Path(__file__).resolve().parent))
from shtuka_stage2_models import (ARMS, PURE, HYBRID, ByteLM, gauge, rotor, su2_scan)
from door23_data import require, generator

SEEDS = (2303, 2311, 2333)
LENGTHS = (16, 64, 256, 1024)
TOL = 1e-5


def hamilton(x, y):
    a,b,c,d = x
    e,f,g,h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def rational():
    q = [(1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1),
         (Fraction(3,5),0,0,Fraction(4,5)),
         (Fraction(1,2),)*4]
    require(hamilton(q[1],q[2]) == q[3] != hamilton(q[2],q[1]), 'order')
    for a in q:
        for b in q:
            p = hamilton(a, b)
            require(sum(t*t for t in p) == 1, 'rational norm')
            for c in q:
                require(hamilton(p, c) == hamilton(a, hamilton(b, c)), 'associativity')
    return len(q)**3


def scan_probe(seed, device):
    g = generator(seed)
    x = torch.randn(2, max(LENGTHS), 16, 4, generator=g)
    # Independent FP64 Hamilton recurrence on the actual rounded FP32 inputs.
    state = torch.zeros(2, 16, 4, dtype=torch.float64)
    state[..., 0] = 1
    truth = []
    for token in F.normalize(x.double(), dim=-1).unbind(1):
        state = torch.stack(hamilton(state.unbind(-1), token.unbind(-1)), -1)
        truth.append(state)
    truth = torch.stack(truth, 1)
    errors = {}
    for n in LENGTHS:
        pred = su2_scan(x[:, :n].to(device))
        m = rotor(pred)
        gram = torch.linalg.matrix_norm(m.mT @ m - torch.eye(4, device=device)).max().item()
        diff = (truth[:, :n] - pred.cpu()).abs().max().item()
        errors[str(n)] = dict(max_abs_err=diff, gram_frobenius=gram)
    return errors


def loss(logits, labels):
    return F.cross_entropy(logits.flatten(0,1), labels.flatten())


def birth_probe(arm, seed, device):
    torch.random.default_generator.manual_seed(seed)
    model = ByteLM(arm, 8).to(device)
    data = torch.randint(256, (2, 129), generator=generator(seed+1)).to(device)
    x, y = data[:, :-1], data[:, 1:]
    with torch.no_grad():
        before = model(x)
    banks = model.birth_heads(8)
    params = [p for b in banks for p in b.parameters()]
    after = model(x)
    loss0 = loss(after, y)
    loss0.backward()

    def minimum(incoming, grad=True):
        scores = []
        for b in banks:
            p = (b.incoming if incoming else b.outgoing).weight
            z = p.grad if grad else p.detach()
            z = z.reshape(3,8,4,-1).permute(1,0,2,3) if incoming else z.mT.reshape(8,4,-1)
            scores.append(z.flatten(1).norm(dim=1).amin())
        return torch.stack(scores).min().item()

    result = dict(max_abs_logit_diff=(after.detach()-before).abs().max().item(),
                  delta_loss=(loss0.detach()-loss(before,y)).abs().item(),
                  incoming_min_norm=minimum(True,False),
                  outgoing_max_abs=max(float(b.outgoing.weight.detach().abs().max()) for b in banks),
                  step0_in_max=max(float(b.incoming.weight.grad.abs().max()) for b in banks),
                  step0_out_min=minimum(False))
    with torch.no_grad():
        for p in params:
            p.add_(p.grad, alpha=-0.1)
    model.zero_grad(set_to_none=True)
    loss(model(x),y).backward()
    result['step1_in_min'] = minimum(True)
    return result


@torch.no_grad()
def causal_probe(arm, seed, device):
    torch.random.default_generator.manual_seed(seed)
    model = ByteLM(arm).to(device).eval()
    x = torch.randint(256,(2,128), generator=generator(seed+2)).to(device)
    base = model(x)
    values = []
    for t in (0, 30, 31, 63, 94, 126):
        z = x.clone()
        z[:,t+1] = (z[:,t+1]+1) % 256
        values.append((base[:,:t+1] - model(z)[:,:t+1]).abs().max())
    return torch.stack(values).max().item()


def valid(result):
    if result['rational_triples'] != 216 or set(result['seeds']) != set(map(str, SEEDS)):
        return False
    for row in result['seeds'].values():
        if not (set(row['causal']) == set(ARMS) and all(x == 0 for x in row['causal'].values())
                and set(row['scan']) == set(map(str,LENGTHS)) and row['metric_max_abs'] < TOL
                and set(row['birth']) == {PURE, HYBRID}):
            return False
        for v in row['scan'].values():
            if not (v['max_abs_err'] < TOL and v['gram_frobenius'] < TOL):
                return False
        for b in row['birth'].values():
            if not (b['delta_loss'] < TOL and b['max_abs_logit_diff'] < TOL
                    and b['step0_in_max'] == b['outgoing_max_abs'] == 0
                    and min(b['step1_in_min'], b['step0_out_min'], b['incoming_min_norm']) > 0):
                return False
    return True


def verify(device='cpu'):
    out = dict(rational_triples=rational(), seeds={})
    for seed in SEEDS:
        a, w = gauge(torch.randn(64,64,generator=generator(seed)).to(device))
        residual = (a @ (w @ w.mT) - torch.eye(4, device=device)).abs().max().item()
        out['seeds'][str(seed)] = dict(
            scan=scan_probe(seed, device), metric_max_abs=residual,
            birth={arm:birth_probe(arm,seed,device) for arm in (PURE,HYBRID)},
            causal={arm:causal_probe(arm,seed,device) for arm in ARMS})
    out['pass'] = valid(out)
    return out


if __name__ == '__main__':
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    report = verify()
    print(json.dumps(report, sort_keys=True, indent=2, allow_nan=False))
    require(report['pass'], 'algebra or causality failure')
