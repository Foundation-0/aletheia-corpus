"""Three paired experiments. Only the CUDA branch uses elapsed time for training."""
import math
import time
import torch
import torch.nn.functional as F

from door23_data import lm_stream, recall, recall_holdout, require
from door23_meter import now
from shtuka_stage2_models import ARMS, PURE, ByteLM, count, HEADS
from verify_door23_exact import SEEDS, loss

EVAL = (128, 512, 1024)
SPEED = (*EVAL, 2048)
POLICIES = ('differential', 'naive_freeze', 'single_cosine', 'full_scratch')
PEAK = 0.003
WALL = 9.0
STEPS_A, STEPS_B, BATCH = 192, 256, 16
EPISODES = 128


def rotate(values, i):
    return values[i:] + values[:i]


def fresh(arm, seed, device, heads=HEADS):
    torch.random.default_generator.manual_seed(seed)
    return ByteLM(arm, heads).to(device)


def optimizer(model):
    return torch.optim.AdamW(model.parameters(), lr=PEAK, weight_decay=0.01, betas=(0.9,0.95))


def cosine(phase):
    return PEAK*0.5*(1+math.cos(math.pi*phase))


def update(model, opt, logits, labels):
    opt.zero_grad(set_to_none=True)
    objective = loss(logits,labels)
    objective.backward()
    grad = torch.nn.utils.clip_grad_norm_(model.parameters(), 1.)
    opt.step()
    return torch.stack((objective.detach(), grad.detach()))


def stats(history):
    h = torch.stack(history).cpu()
    require(bool(torch.isfinite(h).all()), 'nonfinite training')
    return dict(steps=len(h), first_loss_nats=h[0,0].item(), last_loss_nats=h[-1,0].item(),
                peak_grad_norm=h[:,1].max().item())


@torch.no_grad()
def bpb(run, model, validation, n):
    # Every length scores exactly the same targets. No cross-document concatenation.
    x = validation[:, :1024].reshape(-1,n)
    y = validation[:, 1:1025].reshape(-1,n)
    total = torch.zeros((), dtype=torch.float64, device=run.device)
    for a,b in zip(x.split(8192//n),y.split(8192//n)):
        total += F.cross_entropy(model(a).flatten(0,1), b.flatten(), reduction='sum').double()
    run.tokens += x.numel()
    return total.item()/(x.numel()*math.log(2))


def train_lm(run, arm, seed, batches, val):
    model = fresh(arm,seed,run.device)
    opt = optimizer(model)
    hist = []
    for i, row in enumerate(batches):
        opt.param_groups[0]['lr'] = cosine(i/len(batches))
        hist.append(update(model,opt,model(row[:,:-1]),row[:,1:]))
        if i%16 == 0:
            run.check()
    train = stats(hist)
    run.tokens += len(hist)*len(row)*128
    opt.zero_grad(set_to_none=True)
    del opt
    model.eval()
    fp = {str(n): bpb(run,model,val,n) for n in EVAL}
    speed = {str(n):run.measure(model,val[:4,:n].contiguous()) for n in SPEED}
    model.quantize(batches[0,:,:-1])
    quant = {str(n): bpb(run,model,val,n) for n in EVAL}
    return dict(train=train, validation_bytes=len(val)*1024, bpb=fp, w8a8_bpb=quant,
                delta_bpb={k:quant[k]-fp[k] for k in fp}, speed=speed)


def task_a(run, data, val):
    records = {}
    for i, seed in enumerate(SEEDS):
        batches = lm_stream(data,seed+10000,STEPS_A if run.gpu else 2,
                            BATCH if run.gpu else 2).to(run.device)
        records[str(seed)] = {arm:train_lm(run,arm,seed,batches,val) for arm in rotate(ARMS,i*2)}
    return records


def queries(model, ids):
    # Score the final key symbol at the four query locations against the 16 possible values.
    return model(ids)[:, -14::4, 64:80]


def recall_batches(seed, steps, batch):
    require(batch % 2 == 0, 'balanced batch required')
    groups = [recall(seed+20000+j*10000, steps*batch//2,128,j==1)[:2] for j in (0,1)]
    return [torch.cat([t.view(steps,batch//2,-1) for t in pair],dim=1)
            for pair in zip(*groups)]


@torch.no_grad()
def recall_score(run, model, held):
    data, proof = held
    x,y,z,null = [t.to(run.device) for t in data]
    n = x.size(1)

    def predict(t):
        logits = torch.cat([queries(model,row) for row in t.split(8192//n)])
        require(bool(torch.isfinite(logits).all()), 'recall nonfinite')
        return logits.argmax(-1)

    pred = predict(x)
    hits = dict(correct=(pred==y).sum().item(), random_label=(pred==null).sum().item(),
                scrambled_input=(predict(z)==y).sum().item())
    run.tokens += x.numel()*2
    return dict(queries=y.numel(), hits=hits, table_audit=proof, **{k:v/y.numel() for k,v in hits.items()})


def train_recall(run, arm, seed, x, y, held):
    model = fresh(arm,seed,run.device)
    opt = optimizer(model)
    hist = []
    for i,(ids,targets) in enumerate(zip(x,y)):
        opt.param_groups[0]['lr'] = cosine(i/len(x))
        hist.append(update(model,opt,queries(model,ids),targets))
        if i%16 == 0:
            run.check()
    train = stats(hist)
    run.tokens += x.numel()
    model.eval()
    scores = {kind:{str(n):recall_score(run, model, held[stress,n]) for n in EVAL}
              for kind,stress in [('mqar',False),('q8',True)]}
    return dict(train=train, scores=scores)


def task_b(run):
    records = {}
    for i,seed in enumerate(SEEDS):
        x,y = recall_batches(seed,STEPS_B if run.gpu else 2,BATCH if run.gpu else 2)
        held = recall_holdout(x,seed,EVAL,EPISODES if run.gpu else 4)
        x, y = x.to(run.device), y.to(run.device)
        records[str(seed)] = {arm:train_recall(run,arm,seed,x,y,held) for arm in rotate(ARMS,2*i+1)}
    return records


def expand(model, opt, policy, row):
    x,y = row[:,:-1], row[:,1:]
    with torch.no_grad():
        before = model(x)
        if policy == 'naive_freeze':
            model.requires_grad_(False)
        banks = model.birth_heads(HEADS//2)
        opt.add_param_group(dict(params=[p for b in banks for p in b.parameters()], born=True))
        after = model(x)
        return dict(delta_loss=(loss(before,y)-loss(after,y)).abs().item(),
                    max_abs_logit_diff=(before-after).abs().max().item())


def rates(opt,policy,phase,grown):
    for group in opt.param_groups:
        if grown and policy in POLICIES[:2]:
            group['lr'] = PEAK if group.get('born') else (0.35*PEAK if policy=='differential' else 0.)
        else:
            group['lr'] = cosine(phase)


def growth(run, seed, policy, stream, val):
    full = policy == 'full_scratch'
    model = fresh(PURE, seed, run.device, HEADS//2)
    if full:
        model.birth_heads(HEADS//2, from_scratch=True)
    opt = optimizer(model)
    initial = count(model)
    hist, spans, shock = [], [], None
    run.sync()
    start = now()
    birth_time = None
    for stage, frac in enumerate((0.4, 1.0)):
        if stage and not full:
            birth_time = now()-start if run.gpu else None
            shock = expand(model,opt,policy,stream[0])
        previous = len(hist)
        stop = start + WALL*frac
        # Same fixed dispatch cutoff for every arm. No credit for overruns.
        while (now() < stop-0.080 if run.gpu else len(hist) < round(5*frac)):
            i = len(hist)
            require(i < len(stream), 'growth stream exhausted')
            phase = (now()-start)/WALL if run.gpu else i/5
            row = stream[i]
            rates(opt,policy,phase,bool(stage))
            hist.append(update(model,opt,model(row[:,:-1]),row[:,1:]))
            run.sync()
            if i%16 == 0:
                run.check()
        require(len(hist) > previous, 'empty growth phase')
        finish = now()
        if run.gpu:
            require(finish <= stop, 'growth deadline exceeded')
            time.sleep(max(0., stop-now()))
        spans.append(dict(steps=len(hist)-previous,last_step_s=finish-start if run.gpu else None))
    elapsed = now()-start if run.gpu else None
    if run.gpu:
        require(WALL <= elapsed < WALL+0.025, 'wall slot mismatch')
        if not full:
            require(0.4*WALL <= birth_time < 0.4*WALL+0.025, 'birth slot mismatch')
    train = stats(hist)
    run.tokens += len(hist)*stream.size(1)*128
    model.eval()
    return dict(train=train, initial_parameters=initial, final_parameters=sum(p.numel() for p in model.parameters()),
                trainable_final=count(model), shock=shock, birth_time_s=birth_time,
                budget_s=WALL if run.gpu else None, elapsed_s=elapsed, phases=spans,
                validation_bpb=bpb(run,model,val,128))


def task_c(run, data, val):
    records = {}
    for i,seed in enumerate(SEEDS):
        stream = lm_stream(data,seed+60000,4096 if run.gpu else 5,
                           BATCH if run.gpu else 2).to(run.device)
        records[str(seed)] = {p:growth(run,seed,p,stream,val) for p in rotate(POLICIES,i)}
    return records
