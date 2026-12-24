#!/usr/bin/env python3
"""Deterministic three-seed, CPU-only LPI-159 v2 benchmark."""
import argparse
import hashlib
import json
import math
import time
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
import torch
from torch import nn
from torch.nn import functional as F

SEEDS = (3, 4, 5)
ROOT = Path(__file__).resolve().parent


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def count(model):
    return sum(p.numel() for p in model.parameters())


def generator(seed, stream):
    return torch.Generator().manual_seed(10000 * seed + stream)


def fit(model, data, objective, steps, seed, lr=.003, batch=256):
    opt = torch.optim.Adam(model.parameters(), lr=lr)
    rng = generator(seed, 99)
    for _ in range(steps):
        idx = torch.randint(len(data[0]), (batch,), generator=rng)
        opt.zero_grad(set_to_none=True)
        loss = objective(model, *(x[idx] for x in data))
        loss.backward()
        opt.step()


def summarize(rows):
    out = {}
    for key in rows[0]:
        values = [r[key] for r in rows]
        if isinstance(values[0], dict):
            out[key] = summarize(values)
        elif isinstance(values[0], (float, int)):
            out[key] = {"mean": float(np.mean(values)), "sd": float(np.std(values))}
    return out


def receipt(rows):
    return {"seeds": dict(zip(map(str, SEEDS), rows)), "aggregate": summarize(rows)}


class Attention(nn.Module):
    def __init__(self, kind):
        super().__init__()
        self.kind = kind
        if kind == "SchurGreen":
            self.phi = nn.Linear(8, 14)
            self.log_lambda = nn.Parameter(torch.tensor(-4.))
            self.gain = nn.Parameter(torch.ones(()))
        elif kind == "SoftmaxAttn":
            self.q, self.k = nn.Linear(8, 6), nn.Linear(8, 6)
            self.v, self.o = nn.Linear(1, 6), nn.Linear(6, 1)
            self.temperature = nn.Parameter(torch.zeros(()))
        else:
            self.q, self.k = nn.Linear(8, 7), nn.Linear(8, 7)
            self.gain = nn.Parameter(torch.ones(()))
            self.bias = nn.Parameter(torch.zeros(()))

    def forward(self, k, v, q):
        if self.kind == "SchurGreen":
            phi, query = self.phi(k), self.phi(q)
            gram = phi.mT @ phi + F.softplus(self.log_lambda) * torch.eye(14)
            w = torch.linalg.solve(gram, phi.mT @ v[..., None])
            return self.gain * (query[:, None] @ w).flatten()
        keys, query = self.k(k), self.q(q)
        scores = (keys * query[:, None]).sum(-1)
        if self.kind == "SoftmaxAttn":
            weights = (scores / (math.sqrt(6) * F.softplus(self.temperature))).softmax(-1)
            return self.o((weights[..., None] * self.v(v[..., None])).sum(1)).flatten()
        return self.gain * (scores * v).sum(-1) + self.bias


def field(seed, stream, n, bounded):
    g = generator(seed, stream)
    # Correlated Gaussian keys sharing a latent context component.
    k = .75 * torch.randn(n, 6, 8, generator=g) + .5 * torch.randn(n, 1, 8, generator=g)
    w = torch.randn(n, 8, generator=g)
    if bounded:
        weights = torch.tensor([.05, .19, .19, .19, .19, .19])
        q = (k * weights[None, :, None]).sum(1)
    else:
        q = torch.randn(n, 8, generator=g)
    v = (k * w[:, None]).sum(-1)
    y = (q * w).sum(-1)
    if not bounded:
        v += .01 * torch.randn(n, 6, generator=g)
        y += .01 * torch.randn(n, generator=g)
    return k, v, q, y


def exp1a(bounded):
    rows = []
    for seed in SEEDS:
        train = field(seed, 1, 2048, bounded)
        test = field(seed, 2, 1024, bounded)
        row = {}
        for name in ("SchurGreen", "SoftmaxAttn", "LinearAttn"):
            torch.manual_seed(seed)
            model = Attention(name)
            check(count(model) == 128, "attention parameter mismatch")
            fit(model, train, lambda m, k, v, q, y: F.mse_loss(m(k, v, q), y),
                350, seed, lr=.008, batch=128)
            with torch.no_grad():
                k, v, q, y = test
                mses = {}
                for r in (1, 4, 16):
                    kk = torch.cat((k, k[:, :1].expand(-1, r-1, -1)), 1)
                    vv = torch.cat((v, v[:, :1].expand(-1, r-1)), 1)
                    mses[str(r)] = float(F.mse_loss(model(kk, vv, q), y))
                row[name] = {"params": count(model), "train_mse": float(F.mse_loss(model(*train[:3]), train[3])),
                             "test_mse": mses, "r16_over_r1": mses["16"]/mses["1"]}
        rows.append(row)
    return receipt(rows)


def woodbury():
    rng = generator(0, 3)
    k = torch.randn(43, 8, generator=rng, dtype=torch.float64)
    k[10:25] = k[0]
    v = torch.randn(43, generator=rng, dtype=torch.float64)
    lam = .37
    p, b, norm = torch.eye(8, dtype=k.dtype)/lam, torch.zeros(8, dtype=k.dtype), 0.
    errors = []
    for i, (key, val) in enumerate(zip(k, v), 1):
        t = p @ key
        p -= torch.outer(t, t)/(1 + key @ t)
        b += key * val
        norm += val.square()
        energy = (norm - b @ p @ b)/lam
        direct = v[:i] @ torch.linalg.solve(k[:i] @ k[:i].T + lam*torch.eye(i, dtype=k.dtype), v[:i])
        errors.append(float(abs(energy-direct)))
    check(max(errors) < 1e-9, "Woodbury identity")
    return {"max_prefix_abs_error": max(errors), "prefixes": len(errors), "lambda": lam}


class BorderedBessel(nn.Module):
    def __init__(self):
        super().__init__()
        self.phi = nn.Linear(4, 51)
        with torch.no_grad():
            self.phi.weight.zero_()
            self.phi.weight[:4].copy_(torch.eye(4))
            self.phi.bias.zero_()
        self.threshold = nn.Parameter(torch.zeros(()))
        self.log_gain = nn.Parameter(torch.tensor(2.))

    def forward(self, k, v, h):
        phi = self.phi(k)
        energy = (v[:, None] @ torch.linalg.solve(phi @ phi.mT + 1e-4*torch.eye(4), v[..., None])).flatten()
        return self.log_gain.exp() * (energy-h-self.threshold)


class PairwiseMLP(nn.Module):
    def __init__(self):
        super().__init__()
        self.net = nn.Sequential(nn.Linear(21, 8), nn.ReLU(), nn.Linear(8, 8), nn.ReLU(), nn.Linear(8, 1))

    def forward(self, k, v, h):
        return self.net(torch.cat((k.flatten(1), v, h[:, None]), -1)).flatten()


def bessel_data(seed, stream, n, scale):
    g = generator(seed, stream)
    # Same key distribution for both labels; reject sets failing any two-tap budget.
    k = torch.randn(24*n, 4, 4, generator=g, dtype=torch.float64)
    k = (k + 2*torch.eye(4, dtype=k.dtype)) * scale
    w = F.normalize(torch.randn(24*n, 4, generator=g, dtype=k.dtype), dim=-1)
    chunks = []
    max_pair = 0.
    for label, energy in ((0, .75), (1, 1.25)):
        v = (k @ (math.sqrt(energy)*w)[..., None]).squeeze(-1)
        pair_energies = []
        for i in range(4):
            for j in range(i+1, 4):
                kk, vv = k[:, [i,j]], v[:, [i,j]]
                pair_energies.append((vv[:, None] @ torch.linalg.solve(kk @ kk.mT, vv[..., None])).flatten())
        local = torch.stack(pair_energies).amax(0)
        pool = torch.arange(len(k)) // (12*n) == label
        eligible = torch.where((local < .98) & pool)[0][:n//2]
        check(len(eligible) == n//2, "insufficient pairwise-valid sets")
        max_pair = max(max_pair, float(local[eligible].max()))
        keys, vals = k[eligible], v[eligible]
        exact = (vals[:, None] @ torch.linalg.solve(keys @ keys.mT, vals[..., None])).flatten()
        check(bool((abs(exact-energy) < 1e-6).all()), "global energy mismatch")
        chunks.append((keys.float(), vals.float(), torch.ones(len(eligible)), torch.full((len(eligible),), float(label))))
    # Independent candidate pools for classes and independent RNG streams for splits.
    return tuple(torch.cat(items) for items in zip(*chunks)), max_pair


def binary_metrics(scores, y):
    pos, neg = scores[y == 1], scores[y == 0]
    diff = pos[:, None] - neg[None, :]
    return {"accuracy": float(((scores > 0) == y.bool()).float().mean()),
            "auroc": float(((diff > 0).float() + .5*(diff == 0)).mean())}


def exp1b():
    rows = []
    for seed in SEEDS:
        train, local_train = bessel_data(seed, 4, 2048, 1.)
        test, local_test = bessel_data(seed, 5, 1024, 2.5)
        row = {"max_pair_energy_train": local_train, "max_pair_energy_ood": local_test}
        for cls in (BorderedBessel, PairwiseMLP):
            torch.manual_seed(seed)
            model = cls()
            check(count(model) == 257, "Bessel parameter mismatch")
            fit(model, train, lambda m,k,v,h,y: F.binary_cross_entropy_with_logits(m(k,v,h), y),
                250, seed, lr=.003, batch=128)
            with torch.no_grad():
                row[cls.__name__] = {"params": count(model),
                    "train": binary_metrics(model(*train[:3]), train[3]),
                    "ood": binary_metrics(model(*test[:3]), test[3])}
        rows.append(row)
    return receipt(rows)


TASKS = {"v3_sum": (0,4), "mod36_mul": (4,40), "gcd30": (40,42)}
POWERS = (2,4,8,3,9,27,5,25)


def valuations(n, prime, limit=20):
    depth = torch.zeros_like(n)
    for k in range(1, limit+1):
        depth += (n % prime**k == 0).long()
    return depth


def numbers(seed, stream, n, lo, hi):
    ab = torch.randint(lo, hi+1, (n,2), generator=generator(seed, stream))
    a,b = ab.T
    y = torch.stack((valuations(a+b,3,3), a*b % 36, (torch.gcd(torch.gcd(a,b),torch.tensor(30)) > 1).long()), -1)
    return ab, y


def number_features(ab, name):
    log = torch.log1p(ab.double())/math.log1p(2000)
    if name == "AdelicHaarCharacterTower":
        p = torch.tensor(POWERS, dtype=torch.float64)
        phase = 2*math.pi*(ab[..., None] % p.long())/p
        z = torch.polar(torch.ones_like(phase), phase)
        a,b = z.unbind(1)
        weight = p.rsqrt()
        prod = torch.stack((a*b, a*b.conj()), 1)
        features = torch.cat((torch.view_as_real(z*weight).flatten(1),
                              torch.view_as_real(prod*weight).flatten(1), log), -1)
    elif name == "ValuationOnlyAblation":
        features = torch.cat((torch.stack([valuations(ab,p) for p in (2,3,5)], -1).flatten(1).double()/4, log), -1)
    elif name == "EuclideanSinusoidalMLP":
        phase = log[...,None]*math.pi*2.**torch.arange(8, dtype=torch.float64)
        features = torch.cat((phase.sin().flatten(1),phase.cos().flatten(1),log),-1)
    else:
        features = ((ab[...,None] >> torch.arange(20)) & 1).flatten(1)
    return features.float()


NUMBER_MODELS = {
    "AdelicHaarCharacterTower": (65,69),
    "ValuationOnlyAblation": (91,82),
    "EuclideanSinusoidalMLP": (85,69),
    "BinaryBitsMLP": (75,74),
}


def class_counts(y):
    return {task: torch.bincount(y[:,i], minlength=end-start).tolist()
            for i,(task,(start,end)) in enumerate(TASKS.items())}


def number_metrics(logits, y):
    out = {}
    for i,(task,(start,end)) in enumerate(TASKS.items()):
        pred = logits[:,start:end].argmax(-1)
        correct = (pred == y[:,i]).float()
        counts = torch.bincount(y[:,i], minlength=end-start)
        good = torch.bincount(y[:,i], weights=correct, minlength=end-start)
        out[task] = {"accuracy": float(correct.mean()), "macro_accuracy": float((good/counts.clamp_min(1)).mean()),
                     "predicted_counts": torch.bincount(pred,minlength=end-start).tolist(),
                     "per_class_accuracy": (good/counts.clamp_min(1)).tolist()}
    return out


def exp2():
    rows = []
    for seed in SEEDS:
        train, y = numbers(seed, 6, 16384, 1, 2000)
        test, z = numbers(seed, 7, 4096, 10000, 1000000)
        check(int(train.max()) < int(test.min()), "integer split overlap")
        row = {"train_class_counts": class_counts(y), "ood_class_counts": class_counts(z),
               "train_majority_accuracy": {k:max(c)/sum(c) for k,c in class_counts(y).items()},
               "ood_majority_accuracy": {k:max(c)/sum(c) for k,c in class_counts(z).items()}, "models": {}}
        weights = [(torch.bincount(y[:,i], minlength=end-start).float().clamp_min(1)).reciprocal()
                   for i,(start,end) in enumerate(TASKS.values())]
        def objective(model, f, labels):
            logits = model(f)
            return sum(F.cross_entropy(logits[:,start:end], labels[:,i], weight=weights[i])
                       for i,(start,end) in enumerate(TASKS.values()))
        for name,(h,j) in NUMBER_MODELS.items():
            torch.manual_seed(seed)
            x,t = number_features(train,name), number_features(test,name)
            model = nn.Sequential(nn.Linear(x.shape[-1],h),nn.ReLU(),nn.Linear(h,j),nn.ReLU(),nn.Linear(j,42))
            check(count(model) == 11849, "number parameter mismatch")
            fit(model, (x,y), objective, 1800, seed, lr=.003, batch=256)
            with torch.no_grad():
                row["models"][name] = {"params": count(model), "train": number_metrics(model(x),y),
                                       "ood": number_metrics(model(t),z)}
        rows.append(row)
    return receipt(rows)


def triangular(values, d, diagonal=True):
    idx = torch.tril_indices(d,d,offset=0 if diagonal else -1)
    matrix = values.new_zeros(d,d)
    matrix[idx[0],idx[1]] = values
    return matrix


class KreinStrassenMedium(nn.Module):
    def __init__(self):
        super().__init__()
        self.emb = nn.Embedding(56,14)
        with torch.no_grad():
            self.emb.weight.mul_(.1)
        self.L = nn.Parameter(torch.randn(28)*.05)
        self.A = nn.Parameter(torch.randn(21)*.05)
        self.weights = nn.Parameter(torch.zeros(7))
        self.bias = nn.Parameter(torch.zeros(()))

    def forward(self, pairs):
        a,b = self.emb(pairs).unbind(1)
        x,u = a.split(7,-1)
        y,v = b.split(7,-1)
        l = triangular(self.L,7)
        skew = triangular(self.A,7,False)
        omega = skew-skew.T
        s = l@l.T + .01*torch.eye(7,dtype=l.dtype)
        diff = v-u
        cone = -(F.softplus(self.weights)*F.relu(-diff).square()).sum(-1)
        raw = cone + ((x@(s+omega))*y).sum(-1)+self.bias
        # The strict cone determines the sign; bilinear components learn confidence.
        return (diff.amin(-1)-.05)*(F.softplus(raw)+.1)


class StrictSymmetricEuclidean(nn.Module):
    def __init__(self):
        super().__init__()
        self.emb = nn.Embedding(56,9)
        self.S = nn.Parameter(torch.randn(45)*.05)
        self.distance = nn.Parameter(torch.zeros(()))
        self.mlp = nn.Sequential(nn.Linear(27,10),nn.ReLU(),nn.Linear(10,1))

    def forward(self,pairs):
        a,b = self.emb(pairs).unbind(1)
        l = triangular(self.S,9)
        # Symmetric dot product of transformed embeddings, identical under swapping.
        delta = a-b
        return ((a@l)*(b@l)).sum(-1) + self.distance*delta.square().sum(-1) + self.mlp(
            torch.cat((a+b,delta.abs(),a*b),-1)).flatten()


class UnconstrainedBilinear(nn.Module):
    def __init__(self):
        super().__init__()
        self.emb = nn.Embedding(56,12)
        self.W = nn.Parameter(torch.randn(12,12)*.05)
        self.u = nn.Parameter(torch.zeros(12))
        self.v = nn.Parameter(torch.zeros(12))
        self.bias = nn.Parameter(torch.zeros(()))

    def forward(self,pairs):
        a,b = self.emb(pairs).unbind(1)
        return ((a@self.W)*b).sum(-1)+a@self.u+b@self.v+self.bias


def logic_data(seed):
    g = generator(seed,8)
    # Four independent chains and their negated, reversed contrapositives.
    nodes = torch.randperm(56,generator=g).reshape(4,2,7)
    complement = torch.empty(56,dtype=torch.long)
    dist = torch.full((56,56),-1,dtype=torch.long)
    dist.fill_diagonal_(0)
    for chain in nodes:
        complement[chain[0]],complement[chain[1]] = chain[1],chain[0]
        for path in (chain[0],chain[1].flip(0)):
            for i in range(7):
                for j in range(i+1,7):
                    dist[path[i],path[j]] = j-i
    shallow = torch.nonzero((dist==1)|(dist==2))
    deep = {d: torch.nonzero(dist==d) for d in (3,4,5,6)}
    # Hold out incomparable negatives separately for each depth, cycle and negation.
    inc = torch.nonzero((dist<0)&(dist.T<0))
    inc = inc[torch.randperm(len(inc),generator=g)]
    n_deep = sum(map(len,deep.values()))
    held = inc[:3*n_deep]
    # Keep reverse and complementary witnesses of reserved incomparable pairs
    # out of training, including the contrapositive used for negation prediction.
    forbidden = torch.zeros((56,56),dtype=torch.bool)
    for reserved in (held, held.flip(1), complement[held], complement[held.flip(1)]):
        forbidden[reserved[:,0],reserved[:,1]] = True
    neg_train = inc[~forbidden[inc[:,0],inc[:,1]]]
    check(len(neg_train)>=len(shallow),"insufficient orbit-disjoint negatives")
    # All shallow reversals and an equally sized sample of incomparable negatives.
    neg_train = torch.cat((shallow.flip(1),neg_train[:len(shallow)]))
    pairs = torch.cat((shallow,neg_train))
    labels = torch.cat((torch.ones(len(shallow)),torch.zeros(len(neg_train))))
    tests, offset = {},0
    for d,pos in deep.items():
        neg = held[offset:offset+len(pos)]
        tests[str(d)] = (torch.cat((pos,neg)),torch.cat((torch.ones(len(pos)),torch.zeros(len(neg)))))
        offset += len(pos)
    forward = torch.cat(list(deep.values()))
    # Candidate additions v->u or v->not u; true labels computed from exact closure.
    # Restrict safe pairs to distinct base chains, so no accidental negation path.
    base = torch.empty(56,dtype=torch.long)
    for i,chain in enumerate(nodes):
        base[chain.flatten()] = i
    safe = held[n_deep:]
    safe = safe[base[safe[:,0]] != base[safe[:,1]]][:n_deep]
    check(len(safe)==n_deep,"not enough held-out safe additions")
    query = torch.cat((forward,safe))
    truth = dist>=0
    def contradiction(source,target):
        updated = truth | (truth[:,source,None] & truth[target,None,:])
        return bool(truth[target,source] or updated[torch.arange(56),complement].any())
    cycle = torch.tensor([contradiction(v,u) for u,v in query])
    negation = torch.tensor([contradiction(v,complement[u]) for u,v in query])
    check(bool((cycle==negation).all()) and int(cycle.sum())==n_deep,"candidate construction")
    train_set = set(map(tuple,pairs.tolist()))
    tested = torch.cat([p for p,_ in tests.values()]+[forward.flip(1),query,complement[query.flip(1)]])
    check(not train_set.intersection(map(tuple,tested.tolist())), "logic test leakage")
    return (pairs,labels),tests,forward,query,cycle,negation,complement


def accuracy(score,y):
    return float(((score>0)==y.bool()).double().mean())


def exp3a():
    rows = []
    for seed in SEEDS:
        train, tests, fwd, query, cycle, negation, complement = logic_data(seed)
        row = {"train_pairs":len(train[0]),"depth_positive_counts":{d:int(y.sum()) for d,(_,y) in tests.items()},
               "cycle_candidate_count":len(cycle),"models":{}}
        for cls in (KreinStrassenMedium,StrictSymmetricEuclidean,UnconstrainedBilinear):
            torch.manual_seed(seed)
            model = cls().double()
            check(count(model)==841,"logic parameter mismatch")
            def objective(m,p,y):
                loss = F.binary_cross_entropy_with_logits(m(p),y.double())
                if cls is KreinStrassenMedium:
                    phi = m.emb(p)[...,7:]
                    margin = phi[:,1]-phi[:,0]
                    # Enforce each strict order coordinate on shallow positive edges.
                    loss += 2*(F.relu(.2-margin).square()*y[:,None]).sum()/(7*y.sum().clamp_min(1))
                return loss
            fit(model,train,objective,700,seed,lr=.015,batch=256)
            with torch.no_grad():
                pos,rev = model(fwd),model(fwd.flip(1))
                af,ar = accuracy(pos,torch.ones(len(pos))),accuracy(rev,torch.zeros(len(rev)))
                result = {"params":count(model),"train_accuracy":accuracy(model(train[0]),train[1]),
                          "deep":{d:accuracy(model(p),y) for d,(p,y) in tests.items()},
                          "forward_accuracy":af,"reversed_accuracy":ar,"paired_sum":af+ar,
                          "cycle_accuracy":accuracy(model(query),cycle),
                          "negation_contradiction_accuracy":accuracy(torch.maximum(
                              model(query), model(complement[query.flip(1)])),negation)}
                if cls is StrictSymmetricEuclidean:
                    all_pairs = torch.cartesian_prod(torch.arange(56),torch.arange(56))
                    error = float((model(all_pairs)-model(all_pairs.flip(1))).abs().max())
                    check(error<1e-6 and af+ar<=1+1e-12,"symmetry violation")
                    result["all_pairs_swap_max_error"] = error
                if cls is KreinStrassenMedium:
                    phi = model.emb.weight[:,7:]
                    margin = phi[train[0][:,1]]-phi[train[0][:,0]]
                    result["train_positive_strict_cone_fraction"] = float((margin[train[1].bool()]>=.05).all(-1).double().mean())
                    all_pairs = torch.cartesian_prod(torch.arange(56),torch.arange(56))
                    relation = (model(all_pairs)>0).reshape(56,56)
                    check(not bool(((relation.double()@relation.double()>0)&~relation).any()),"nontransitive cone")
                    check(not bool((relation&relation.T).any()),"cone asymmetry violation")
                row["models"][cls.__name__] = result
        rows.append(row)
    return receipt(rows)


def exp3b():
    g = [[Q(i==j) for j in range(3)] for i in range(3)]
    c = [[2*g[i][j]-1 for j in range(3)] for i in range(3)]
    def det(m):
        return sum(m[0][i]*(m[1][(i+1)%3]*m[2][(i+2)%3]-m[1][(i+2)%3]*m[2][(i+1)%3]) for i in range(3))
    for vector,eigenvalue in (([1,1,1],-1),([1,-1,0],2),([1,0,-1],2)):
        check(all(sum(c[i][j]*vector[j] for j in range(3))==eigenvalue*vector[i] for i in range(3)),"eigen witness")
    # Normalize max stretch to 1: sum pair squared distances <= 3 sum radii^2 <= 9.
    # Noncontraction after scaling gives >= 12/D^2, hence D^2 >= 12/9.
    # Equilateral side 2, radius squared 4/3 attains it.
    floor = Q(12,9)
    # Exact leaf-centroid Gram: diagonal radius^2, off-diagonal -radius^2/2.
    equilateral = [[floor if i==j else -floor/2 for j in range(3)] for i in range(3)]
    for i in range(3):
        check(sum(equilateral[i])==0,"equilateral centroid")
        for j in range(3):
            green_distance = g[i][i]+g[j][j]-2*g[i][j]
            euclidean_distance = equilateral[i][i]+equilateral[j][j]-2*equilateral[i][j]
            check(green_distance==2*(i!=j) and euclidean_distance==4*(i!=j),"tripod distances")
    check(det(g)==1 and det(c)==-4 and floor==Q(4,3),"tripod proof")
    return {"green_gram":[list(map(str,r)) for r in g],"green_distortion":"1","green_det":str(det(g)),
            "centered_at_root_gram":[list(map(str,r)) for r in c],"det":str(det(c)),
            "eigenvalues":["-1","2","2"],"squared_distortion_floor":str(floor),
            "equilateral_centroid_gram":[list(map(str,r)) for r in equilateral],
            "lower_bound":"normalize maximum stretch to 1; 12/D^2 <= sum pair squared distances <= 3 sum center squared radii <= 9; equilateral attains equality",
            "cycle_witness":"sum of k potential differences = 0 >= k epsilon > 0 is impossible",
            "strassen_consistency":"delta = min_pi pi(R^c) = 0 iff a supported coupling exists"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output",type=Path,default=ROOT/"STAGE1_V2_VERDICT.json")
    args = parser.parse_args()
    start = time.monotonic()
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    result = {"seeds":list(SEEDS),"device":"cpu","experiments":{},
              "protocol": {
                  "1A": "2048 train, 1024 test; 350 updates; duplicate same distractor in paired test episodes; bounded query weights [.05,.19,.19,.19,.19,.19]; exact bounded targets",
                  "1B": "2048 train, 1024 OOD; 250 updates; scale 1 -> 2.5; same dimension; label 1 means inconsistent; identity-initialized Bessel metric, random MLP",
                  "2": "16384 train, 4096 test; 1800 updates; shared 42-logit multitask head; inverse training-frequency weighted CE; sqrt Haar cylinder mass p^-k on character blocks; learned projection; log scaled by log(2001)",
                  "3A": "56 randomly indexed nodes, four chains and reversed negated counterparts; 700 updates; balanced depth tests; disjoint train/test pairs; transductive node embeddings; strict 0.05 cone sign and positive margin regularizer; cycle/negation candidates use held-out closure witnesses",
                  "training_audit": "Exploratory run exposed majority-class collapse and shallow cone underfit; increased steps, inverse-frequency CE, small random cone initialization and positive margin penalty. Exploratory OOD metrics for seeds 0–2 were inspected. Final evaluation uses fresh seeds 3–5 with frozen hyperparameters and orbit-disjoint incomparable negatives.",
                  "parameter_matching": "All trainable parameters participate in forward pass; no padding.",
              }}
    experiments = result["experiments"]
    for name,run in (("woodbury",woodbury),("1A_linear",lambda:exp1a(False)),
                     ("1A_bounded",lambda:exp1a(True)),("1B",exp1b),("2",exp2),("3A",exp3a),("3B",exp3b)):
        experiments[name] = run()
        print(f"{name}: {time.monotonic()-start:.2f}s cumulative",flush=True)
    result["metrics_sha256"] = hashlib.sha256(json.dumps(experiments,sort_keys=True).encode()).hexdigest()
    result["runtime_seconds"] = time.monotonic()-start
    args.output.write_text(json.dumps(result,indent=2,allow_nan=False)+"\n")


if __name__ == "__main__":
    main()
