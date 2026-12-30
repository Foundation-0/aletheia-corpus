"""Paired timing, byte LM, permutation composition and the distinct original 8B task."""
import itertools
import math
import os
import sys

import torch
import torch.nn.functional as F

from csp1_models import ARMS, DIAG, HYBRID, PURE, ROPE, ROOT, SPEED, UNIT, fresh
from door23_data import lm_stream, require
from door23_meter import energy, now

D8 = ROOT.parent / 'door8b_shtuka_reversible_gpu'
sys.path.insert(0, str(D8))
# The archived CLI modifies process settings on import. Restore them immediately.
_visible = os.environ.get('CUDA_VISIBLE_DEVICES')
from run_door8b_gpu_bench import Words
if _visible is None:
    os.environ.pop('CUDA_VISIBLE_DEVICES', None)
else:
    os.environ['CUDA_VISIBLE_DEVICES'] = _visible

LM_SEEDS, WORD_SEEDS = (2303, 2311, 2333), (811, 823, 827)
EVAL, LONG = (128, 512, 1024), (256, 1024)
LM_STEPS, WORD_STEPS = 192, 256
GROUPS = ('S4', 'door8b_binary_tetrahedral')


class S4Words(Words):
    """Replace only the alphabet and table in the Door 8B train/test generator.

    Map each cube rotation to its permutation of the four unoriented body
    diagonals. Input is one fixed signed lift per permutation. Labels use
    permutation composition p[q[i]], never a signed quaternion product.
    """
    def __init__(self):
        axes = torch.eye(4, dtype=torch.float64)
        lifts = list(axes)
        lifts += [torch.tensor((1, *t), dtype=torch.float64)/2
                  for t in itertools.product((-1, 1), repeat=3)]
        lifts += [(axes[i] + s*axes[j])/math.sqrt(2)
                  for i,j in itertools.combinations(range(4), 2) for s in (-1,1)]
        lines = torch.tensor([(1, *t) for t in itertools.product((-1,1), repeat=2)],
                             dtype=torch.float64)
        lookup = {}
        for q in lifts:
            v = q[1:].expand_as(lines)
            cross = torch.linalg.cross(v, lines)
            rotated = lines + 2*(q[0]*cross + torch.linalg.cross(v, cross))
            dots = (rotated @ lines.T).abs()
            require(bool((dots.amax(1) - 3).abs().max() < 1e-12), 'invalid cube action')
            lookup[tuple(dots.argmax(1).tolist())] = q
        perms = list(itertools.permutations(range(4)))
        require(set(lookup) == set(perms), 'missing permutation')
        self.atoms = torch.stack([lookup[p] for p in perms]).float()
        self.table = torch.tensor([[perms.index(tuple(p[i] for i in q)) for q in perms]
                                   for p in perms])
        self.complete = self.table.argsort(1)


def rotate(i):
    k = i % len(ARMS)
    return ARMS[k:] + ARMS[:k]


def objective(logits, targets):
    return F.cross_entropy(logits.reshape(-1, logits.shape[-1]), targets.reshape(-1))


def forward_backward(model, ids, target):
    model.zero_grad(set_to_none=True)
    logits = model(ids)
    loss = objective(logits, target)
    loss.backward()
    return loss.detach()


def finite_model(model, require_grad=False):
    values = list(model.parameters())
    if require_grad:
        require(all(p.grad is not None for p in values), 'missing gradient')
        values += [p.grad for p in values]
    require(bool(torch.isfinite(torch.cat([p.detach().flatten() for p in values])).all()),
            'nonfinite parameters or gradients')


def measure(run, arm, sample):
    """Resident inputs and labels, full byte forward, CE, backward, no optimizer step."""
    model = fresh(arm, LM_SEEDS[0], run.device)
    x, y = sample[:, :-1].contiguous(), sample[:, 1:].contiguous()
    loss = forward_backward(model, x, y)
    require(bool(torch.isfinite(loss)), 'nonfinite speed loss')
    finite_model(model, True)
    if not run.gpu:
        return dict(tokens=x.numel(), iterations=1, loss_nats=loss.item(), tok_s=None,
                    energy_tok_per_j=None, wall_s=None, peak_allocated_bytes=None, power_samples=0)
    run.sync()
    run.check()
    torch.cuda.reset_peak_memory_stats()
    # Warm up after compilation, then time batches of four with a synchronized boundary.
    warm = now()
    while now()-warm < .5:
        for _ in range(4):
            forward_backward(model, x, y)
        run.sync()
    loops = 0
    start = now()-run.start
    while True:
        for _ in range(4):
            last = forward_backward(model, x, y)
        run.sync()
        loops += 4
        end = now()-run.start
        if end-start >= 1.5:
            break
    require(bool(torch.isfinite(last)), 'nonfinite timing result')
    finite_model(model, True)
    tokens = loops*x.numel()
    run.check()
    run.tokens += tokens
    return dict(**energy(run.meter.samples.copy(), start, end, tokens), iterations=loops,
                tok_s=tokens/(end-start), loss_nats=last.item(),
                peak_allocated_bytes=torch.cuda.max_memory_allocated())


def speed_task(run, val):
    batch = 8 if run.gpu else 1
    return {str(n):{arm:measure(run, arm, val[:batch, :n+1]) for arm in rotate(i)}
            for i, n in enumerate(SPEED)}


def fit(run, arm, seed, x, y, group=False):
    model = fresh(arm, seed, run.device, group)
    peak = .01 if group else .003
    opt = torch.optim.AdamW(model.parameters(), lr=peak, weight_decay=0. if group else .01,
                            betas=(.9, .999 if group else .95))
    history = []
    for i, (ids, labels) in enumerate(zip(x, y, strict=True)):
        opt.param_groups[0]['lr'] = peak*.5*(1 + math.cos(math.pi*i/len(x)))
        loss = forward_backward(model, ids, labels)
        norm = torch.nn.utils.clip_grad_norm_(model.parameters(), 1.)
        opt.step()
        history.append(torch.stack((loss, norm.detach())))
        if i % 16 == 0:
            run.check()
    finite_model(model, True)
    hist = torch.stack(history).cpu()
    require(bool(torch.isfinite(hist).all()), 'nonfinite loss or gradient')
    model.zero_grad(set_to_none=True)
    run.tokens += y.numel() * (16 if group else 1)
    return model.eval(), dict(steps=len(x), batch=x.size(1), first_loss_nats=hist[0,0].item(),
                              last_loss_nats=hist[-1,0].item(), max_grad_norm=hist[:,1].max().item())


@torch.no_grad()
def bpb(run, model, val, n):
    # Evaluate the same 1024 targets from each article with independently reset contexts.
    x, y = val[:, :1024].reshape(-1,n), val[:, 1:1025].reshape(-1,n)
    total = torch.zeros((), dtype=torch.float64, device=run.device)
    for a,b in zip(x.split(8192//n), y.split(8192//n), strict=True):
        total += F.cross_entropy(model(a).flatten(0,1), b.flatten(), reduction='sum').double()
    run.tokens += x.numel()
    score = total.item() / (x.numel()*math.log(2))
    require(math.isfinite(score), 'nonfinite bpb')
    return score


def lm_task(run, train, val):
    result = {}
    for i,seed in enumerate(LM_SEEDS):
        batches = lm_stream(train, seed+10000, LM_STEPS if run.gpu else 2,
                            16 if run.gpu else 2).to(run.device)
        cells = result[str(seed)] = {}
        for arm in rotate(i*2):
            model, hist = fit(run, arm, seed, batches[:, :, :-1], batches[:, :, 1:])
            cells[arm] = dict(train=hist, validation_bytes=len(val)*1024,
                              bpb={str(n):bpb(run, model, val, n) for n in EVAL})
            del model
            run.check()
    return result


@torch.no_grad()
def score_words(run, model, x, null, labels):
    def hits(inputs):
        logits = torch.cat([model(batch) for batch in inputs.split(12)])
        require(bool(torch.isfinite(logits).all()), 'nonfinite group output')
        return int((logits.argmax(1) == labels).sum())
    correct, other = hits(x), hits(null)
    run.tokens += 2*len(labels)*x.size(1)
    return dict(examples=len(labels), correct=correct, null_correct=other,
                accuracy=correct/len(labels), null_accuracy=other/len(labels))


def group_task(run, words):
    result = {}
    for i,seed in enumerate(WORD_SEEDS):
        x,y = words.train(seed+10000, WORD_STEPS if run.gpu else 2, run.device)
        tests = {n:words.test(seed+20000+10*n, n, run.device) for n in LONG}
        if not run.gpu:
            x,y = x[:,:4], y[:,:4]
            tests = {n:tuple(t[:4] for t in data) for n,data in tests.items()}
        cells = result[str(seed)] = {}
        for arm in rotate(2*i+1):
            model, hist = fit(run, arm, seed, x, y, group=True)
            cells[arm] = dict(train=hist, scores={str(n):score_words(run, model, *tests[n])
                                                 for n in LONG})
            del model
            run.check()
    return result


def check_grid(d, gpu):
    require(set(d['speed']) == set(map(str, SPEED)), 'missing speed length')
    for n, cells in d['speed'].items():
        require(set(cells) == set(ARMS), 'missing speed arm')
        for v in cells.values():
            require(v['tokens'] == v['iterations'] * int(n) * (8 if gpu else 1), 'token count')
            if gpu:
                require(v['wall_s'] >= 1.5 and v['tok_s'] == v['tokens']/v['wall_s']
                        and 0 < v['peak_allocated_bytes'] < 4*1024**3, 'short or invalid window')
                replay = energy(d['resources']['raw_s_w_bytes'], v['start_s'], v['end_s'], v['tokens'])
                require(all(v[k] == x for k,x in replay.items()), 'energy replay mismatch')
            else:
                require(v['tok_s'] is None and v['energy_tok_per_j'] is None, 'unexpected CPU rate')
    require(set(d['lm']) == set(map(str, LM_SEEDS)), 'missing LM seed')
    for cells in d['lm'].values():
        require(set(cells) == set(ARMS), 'missing LM arm')
        for row in cells.values():
            require(row['train']['steps'] == (LM_STEPS if gpu else 2) and
                    row['train']['batch'] == (16 if gpu else 2) and
                    row['validation_bytes'] == (60 if gpu else 2)*1024, 'LM budget')
            require(set(row['bpb']) == set(map(str, EVAL)) and
                    all(0 < x < math.inf for x in row['bpb'].values()), 'LM scores')
    require(set(d['groups']) == set(GROUPS), 'missing group')
    for group in d['groups'].values():
        require(set(group) == set(map(str, WORD_SEEDS)), 'missing group seed')
        for cells in group.values():
            require(set(cells) == set(ARMS), 'missing group arm')
            for row in cells.values():
                require(row['train']['steps'] == (WORD_STEPS if gpu else 2) and
                        row['train']['batch'] == (64 if gpu else 4), 'group budget')
                require(set(row['scores']) == set(map(str, LONG)), 'missing group length')
                for v in row['scores'].values():
                    require(v['examples'] == (576 if gpu else 4), 'group count')
                    for key in ('','null_'):
                        require(0 <= v[key+'accuracy'] == v[key+'correct']/v['examples'] <= 1,
                                'group scores')


def speed_ratios(speed):
    return {n:{metric:cells[PURE][metric]/cells[ROPE][metric]
               for metric in ('tok_s','energy_tok_per_j')} for n, cells in speed.items()}


def speed_pass(ratios):
    cell = ratios['2048']
    return cell['tok_s'] >= 1.5 and cell['energy_tok_per_j'] >= 1.4


def lm_compare(lm):
    deltas, winners = {}, []
    for arm in (PURE, HYBRID):
        rows = deltas[arm] = {}
        ok = True
        for seed in map(str, LM_SEEDS):
            cells = lm[seed]
            rows[seed] = {}
            for n in map(str, EVAL):
                score = cells[arm]['bpb'][n]
                rows[seed][n] = {ref:score-cells[ref]['bpb'][n] for ref in (UNIT, DIAG, ROPE)}
                ok &= score <= cells[UNIT]['bpb'][n] - .25 and score <= cells[DIAG]['bpb'][n] + .05
        if ok:
            winners.append(arm)
    return dict(bpb_candidate_minus_control=deltas, satisfying_arms=winners)


def group_pass(group):
    for seed in map(str, WORD_SEEDS):
        for n in map(str, LONG):
            scores = {k:group[seed][k]['scores'][n]['accuracy'] for k in (PURE, DIAG, ROPE)}
            if not (scores[PURE] >= .95 and max(scores[DIAG], scores[ROPE]) < .20):
                return False
    return True
