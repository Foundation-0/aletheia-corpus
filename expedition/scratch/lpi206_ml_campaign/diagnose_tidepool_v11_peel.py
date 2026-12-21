#!/usr/bin/env python3
"""Read-only SOP-25/27 diagnostics for the frozen seed-23901 receipt.

Receipt-linked artifacts are checksum-verified before use. NumPy independently
evaluates the C++ equations (FP32 storage, FP64 reductions/pressure); numerical
parity tolerances are explicit, while receipt counts and RS identities are exact.
Run with -I -B, -I -O -B and -I -B -W error; stdout is deterministic.
"""
import argparse
import ast
import hashlib
import json
import math
import operator
import os
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
import numpy as np

RECEIPT = "STAGE3B_TIDEPOOL_RECEIPT_S23901_V11.json"
RECEIPT_SHA = "1f5c91e0bbfa26a86b472307023d107c776610c1dd6acdc61ae6c6e6537dd894"
EPS = 2.0 ** -18
KAPPA = 1 + 2.0 ** -17
ARMS = ("tidepool", "ar", "mdlm")
POINTS = ("wall", "compute", "bytes")


def require(condition, label):
    if not condition:
        raise RuntimeError(label)


def close(actual, expected, label, tol=1e-8):
    require(np.allclose(actual, expected, rtol=0, atol=tol),
            f"{label}: numerical parity failed (max abs {np.max(np.abs(np.asarray(actual)-expected)):.8g})")


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def reject_constant(value):
    raise ValueError(f"invalid JSON constant {value}")


def finite_float(value):
    result = float(value)
    require(math.isfinite(result), "nonfinite JSON number")
    return result


def parse(raw):
    return json.loads(raw, object_pairs_hook=unique, parse_constant=reject_constant,
                      parse_float=finite_float)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def linked(receipt, suffix, inputs=False):
    entries = receipt["inputs" if inputs else "artifacts"]
    paths = [name for name in entries if name.endswith("/" + suffix)]
    require(len(paths) == 1, f"ambiguous/missing artifact {suffix}")
    raw = Path(paths[0]).read_bytes()
    require(digest(raw) == entries[paths[0]], f"artifact digest mismatch {suffix}")
    return raw


def find_run(receipt, arm, point, key, precision=None):
    rows = [x for x in receipt["runs"] if x["arm"] == arm and x["point"] == point
            and key in x["metrics"] and (precision is None or x["metrics"].get("precision") == precision)]
    require(len(rows) == 1, f"ambiguous/missing run {arm}/{point}/{key}")
    return rows[0]


def metrics(receipt, arm, point):
    return find_run(receipt, arm, point, "panel1/bpb", "fp32")["metrics"]


def emit(title, **values):
    def form(v):
        if isinstance(v, (float, np.floating)):
            return f"{v:.8g}"
        if isinstance(v, (list, tuple, np.ndarray)):
            return "[" + ",".join(form(x) for x in v) + "]"
        return str(v)
    print(title, " ".join(f"{k}={form(v)}" for k, v in values.items()))


def verify_receipt(r):
    require(r["seed"] == 23901 and r["schema"] == "lpi239.stage3.v1"
            and r["status"] == "FAIL" and not r["errors"], "receipt identity")
    require(len(r["checks"]) == 159
            and all(c["pass"] is True for c in r["checks"]), "final check parity")
    for arm in ARMS:
        row = next(c for c in r["checks"] if c["name"] == arm + ".stride256_replay.max_abs_diff")
        require(row["value"] == 0, "replay parity")
    ops = {"le": operator.le, "lt": operator.lt, "ge": operator.ge, "gt": operator.gt, "eq": operator.eq}
    require(len(r["gates"]) == 17, "gate count")
    for gate in r["gates"]:
        failures = []
        for c in gate["clauses"]:
            # C++ serializes nonfinite numbers as DBL_MAX and forces rejection.
            passed = (max(abs(c["lhs"]), abs(c["rhs"])) < np.finfo(float).max
                      and ops[c["op"]](c["lhs"], c["rhs"]))
            require(passed == c["pass"], f"clause parity {gate['id']}/{c['name']}")
            if not passed:
                failures.append(c["name"])
        require(gate["pass"] == (not failures), "gate conjunction")
        emit("GATE", gate=gate["id"], point=gate["point"], failed=len(failures),
             clauses=sorted(set(failures)))
    require(not any(isinstance(node, ast.Assert) for node in ast.walk(
        ast.parse(Path(__file__).read_text()))), "bare assertion")
    emit("INTEGRITY", checks=159, replay_max_diff=[0, 0, 0], receipt=RECEIPT_SHA)


def timing_and_quality(r):
    for arm in ARMS:
        row = find_run(r, arm, "wall", "optimizer_ratio")
        m = row["metrics"]
        f, o, red, pack, solve = (int(m[k]) for k in ("forward_backward_ns", "optimizer_ns",
                                                      "reduction_ns", "repack_ns", "solve_ns"))
        total = row["ns"]
        ratio = (o + red + pack) / f
        close(ratio, float(m["optimizer_ratio"]), "optimizer ratio")
        scale = row["update"] * 1e6
        emit("G1", arm=arm, ms_step=[f/scale, o/scale, red/scale, pack/scale,
                                    (total-f-o-red-pack)/scale, total/scale],
             ratio=ratio, wall_share=(o+red+pack)/total, solve_ms=solve/scale,
             sites_s=row["sites"]*1e9/total, target_ms=.15*f/scale,
             overhead_reduction=1-.15/ratio)
        if arm == "tidepool":
            emit("G1_MODELS", opt_zero_ratio=(red+pack)/f, pack_zero_ratio=(o+red)/f,
                 opt_pack_zero_ratio=red/f, remove_pack_speed=total/(total-pack),
                 remove_all_overhead_speed=total/(total-o-red-pack),
                 target_overhead_speed=total/(total-o-red-pack+.15*f))
    for point in POINTS:
        rows = [find_run(r, a, point, "supervised_sites") for a in ARMS]
        stats = [metrics(r, a, point) for a in ARMS]
        for key in ("panel1/bpb", "panel2/16/ce"):
            t, a, m = [float(x[key]) for x in stats]
            emit("G2_GAP", point=point, metric=key, tide_ar=t-a, mdlm_ar=m-a, tide_mdlm=t-m)
        for arm, row in zip(ARMS, rows, strict=True):
            m = row["metrics"]
            waves = int(m["wave"])
            text = waves * (448 if arm == "ar" else 225)
            visual = waves*64 if arm == "ar" else ((waves+1)//2)*16+(waves//2)*32
            require(text+visual == int(m["supervised_sites"]) and waves*512 == row["sites"],
                    "supervised-site accounting")
            emit("G2_DENSITY", point=point, arm=arm, steps=row["update"], text=text, image=visual,
                 text_s=text*1e9/row["ns"], density=(text+visual)/row["sites"])
        ab = find_run(r, "tidepool", point, "ablation/mu0/ce/mean_delta")["metrics"]
        emit("G2_ABLATIONS", point=point, **{k: float(ab[f"ablation/{k}/ce/mean_delta"])
              for k in ("lambda0", "mu0", "identity_rope", "ell_identity", "complementary_pressure")})
        q = [find_run(r, a, point, "panel1/w4_delta_bpb")["metrics"] for a in ARMS]
        emit("G4", point=point, bpb=[float(x["panel1/w4_delta_bpb"]) for x in q],
             kl=[float(x["panel1/w4_kl"]) for x in q])
    for arm in ARMS[1:]:
        pilot = [p for p in r["pilot"] if p["arm"] == arm]
        require(len(pilot) == 8, "pilot candidates")
        selected = [p for p in pilot if p["selected"]]
        require(len(selected) == 1 and selected[0]["bpb"] == min(p["bpb"] for p in pilot), "pilot minimum")
        base = next(p for p in pilot if p["multiplier"] == 1 and p["beta2"] == .95)
        emit("G3_PILOT", arm=arm, base=base["bpb"], best=selected[0]["bpb"],
             gain=base["bpb"]-selected[0]["bpb"])


def gf_x(v):
    return ((v << 1) & 15) ^ (3 if v & 8 else 0)


COORDS = np.array([[a, 16+c, 32+(a^c), 48+(a^gf_x(c))]
                   for a in range(16) for c in range(16)])
CODES = np.zeros((256, 64), dtype=np.float32)
CODES[np.arange(256)[:, None], COORDS] = .5


def spectrum(x):
    x = np.asarray(x, dtype=np.float64).reshape(-1, x.shape[-1])
    x = x - x.mean(axis=0)
    h = x.T @ x
    eigen = np.linalg.eigvalsh(h).clip(0)
    p = eigen / eigen.sum()
    positive = p[p > 0]
    corr = np.abs(h / np.sqrt(np.outer(h.diagonal(), h.diagonal())))
    np.fill_diagonal(corr, 0)
    return np.array([2**(-np.sum(positive*np.log2(positive))), 1/(p@p), corr.max(), p[-1]])


def log_probs(logits):
    x = logits.astype(np.float64)
    x -= x.max(axis=-1, keepdims=True)
    return x - np.log(np.exp(x).sum(axis=-1, keepdims=True))


def codec_and_pressure():
    gram = (2*CODES).astype(np.int64) @ (2*CODES).astype(np.int64).T
    require(np.all(gram.diagonal() == 4) and set(np.unique(gram)) == {0, 1, 4}, "RS exact overlaps")
    require(np.all(np.sum(gram == 1, axis=1) == 60), "RS pair multiplicities")
    center = CODES.mean(axis=0)
    close(center, np.full(64, 1/32), "uniform centroid", 0)
    cov = (CODES.astype(float)-center).T @ (CODES.astype(float)-center)/256
    close(np.linalg.eigvalsh(cov), np.r_[np.zeros(4), np.full(60, 1/64)], "RS covariance")
    emit("G3_CODEC", centered_rank=60, uncentered_rank=61, centroid_norm=np.linalg.norm(center),
         code_cov_erank=spectrum(CODES)[0], max_pair_lipschitz=16*math.sqrt(2))
    # One-spike + uniform beliefs, rotated across all 256 possible modes.
    for alpha in (0., .1, .5, .9, 1.):
        p = np.full(256, (1-alpha)/256)
        p[0] += alpha
        mu = p @ CODES
        z = mu/np.linalg.norm(mu)
        positive = p > 0
        ent = -np.sum(p[positive]*np.log2(p[positive]))
        ce = -p @ log_probs(16*z@CODES.T)/math.log(2)
        close(np.linalg.norm(mu)**2, 1/16+15/16*alpha**2, "centroid norm")
        emit("G2_BAYES", alpha=alpha, entropy=ent, centroid_norm=np.linalg.norm(mu),
             centroid_ce=ce, excess=ce-ent, context_centered_rank=(60 if alpha else 0),
             gap=16*(np.sort(z@CODES.T)[-1]-np.sort(z@CODES.T)[-2]))
    # An unseen fifth GF(16) linear projection is independent of all four stored symbols.
    fifth = np.array([a ^ gf_x(gf_x(c)) for a in range(16) for c in range(16)])
    idx = fifth == 0
    require(int(idx.sum()) == 16 and np.array_equal(CODES[idx].mean(axis=0), center),
            "fifth-line identical sufficient statistic")
    emit("G2_CODEC_WALL", fifth_line_entropy=4, best_fixed_family_ce=8, forced_excess=4,
         singleton_max_logit_gap=16*math.sqrt(2), singleton_ce=-log_probs(16*CODES[0]@CODES.T)[0]/math.log(2))
    # Pressure singular map s -> s/(1+lambda*s^2), weighted by sqrt(w/64).
    for lam in (0, 8, 32):
        s = np.array([.8, .2, .05])
        mapped = s/(1+lam*s*s)
        emit("G3_PRESSURE", lam=lam, singular=mapped, leading_ratio=mapped[0]/mapped[1],
             complementary=s-mapped)
    # Shared scalar contribution in the linearized controller under isotropic inputs.
    for width in (64, 128):
        vals = np.r_[width+1, np.ones(width-1)]
        p = vals/vals.sum()
        emit("G3_SHARED_LINEAR", width=width, pr=1/(p@p), erank=2**(-p@np.log2(p)),
             leading=p[0])


class MT64:
    """Vectorized independent std::mt19937_64 streams, config.hpp:196-240."""
    def __init__(self, ordinals, stream):
        self.state = np.empty((312, len(ordinals)), dtype=np.uint64)
        self.state[0] = np.uint64((23901 << 48) ^ (stream << 40)) ^ np.asarray(ordinals, dtype=np.uint64)
        for i in range(1, 312):
            x = self.state[i-1]
            self.state[i] = np.uint64(6364136223846793005)*(x ^ (x >> np.uint64(62)))+np.uint64(i)
        self.index = 312

    def draw(self, count):
        parts = []
        while count:
            if self.index == 312:
                for i in range(312):
                    x = (self.state[i] & np.uint64(0xffffffff80000000)) | (self.state[(i+1)%312] & np.uint64(0x7fffffff))
                    self.state[i] = self.state[(i+156)%312] ^ (x >> np.uint64(1)) ^ (
                        (x & np.uint64(1))*np.uint64(0xb5026f5aa96619e9))
                self.index = 0
            n = min(count, 312-self.index)
            x = self.state[self.index:self.index+n].copy()
            x ^= (x >> np.uint64(29)) & np.uint64(0x5555555555555555)
            x ^= (x << np.uint64(17)) & np.uint64(0x71d67fffeda60000)
            x ^= (x << np.uint64(37)) & np.uint64(0xfff7eee000000000)
            x ^= x >> np.uint64(43)
            parts.append(x)
            self.index += n
            count -= n
        return np.concatenate(parts).T


def mask_random(ordinals, holes):
    n = len(ordinals)
    draws = MT64(ordinals, 10).draw(63)
    order = np.tile(np.arange(64), (n, 1))
    rows = np.arange(n)
    for i in range(63, 0, -1):
        value = draws[:, 63-i]
        # Refuse an exceptionally rare rejection rather than shift the stream.
        rem = (1 << 64) % (i+1)
        require(not rem or np.all(value <= np.uint64((1 << 64)-1-rem)), "RNG rejection")
        j = (value % np.uint64(i+1)).astype(int)
        order[rows, i], order[rows, j] = order[rows, j].copy(), order[rows, i].copy()
    obs = np.ones((n, 64), dtype=bool)
    obs[rows[:, None], order[:, :holes]] = False
    return obs


def initial(labels, obs, ordinals, grid=False):
    draws = MT64(ordinals, 7).draw(4096)
    u = ((draws >> np.uint64(12)).astype(float)+.5)*2**-52
    radius = np.sqrt(-2*np.log(u[:, ::2]))
    theta = 2*np.pi*u[:, 1::2]
    noise = np.empty_like(u, dtype=np.float32)
    noise[:, ::2] = radius*np.cos(theta)
    noise[:, 1::2] = radius*np.sin(theta)
    noise = noise.reshape(-1, 64, 64)
    noise = (noise / length(noise)).astype(np.float32)
    if grid:
        codes = np.zeros_like(noise)
        codes[..., 0] = labels
        codes[..., 1] = np.sqrt(np.maximum(0, 1-labels.astype(float)**2))
    else:
        codes = CODES[labels]
    return np.where(obs[..., None], codes, noise)


def length(x):
    return np.sqrt(np.sum(x.astype(float)**2, axis=-1, keepdims=True))


def activate(x):
    return x/np.sqrt(1+x*x)


def weights(r, point):
    raw = linked(r, f"tidepool/{point}/fp32/weights.f32")
    v = np.frombuffer(raw, dtype="<f4")
    require(v.size == 98688 and np.isfinite(v).all(), "weight dimensions")
    shapes = ([(64,64)]*4+[(128,64)]*2+[(64,128)]+[(1,64)]*2)*2
    shapes += [(64,64)]*4+[(1,64)]*2
    out = []
    cursor = 0
    for o, k in shapes:
        a = v[cursor:cursor+o*k]
        out.append(a.reshape(o//32,k,32).transpose(0,2,1).reshape(o,k) if o>1 else a.reshape(o,k))
        cursor += o*k
    require(cursor == v.size, "layout parity")
    close(np.concatenate([length(a).ravel() for a in out]), 1, "weight shell", 2e-6)
    return out


def neighbors(grid):
    pos = np.arange(64)
    if grid:
        return [np.where(pos%8, pos-1,pos), np.where(pos%8<7,pos+1,pos),
                np.where(pos>=8,pos-8,pos),np.where(pos<56,pos+8,pos)]
    return [np.where((pos+d>=0)&(pos+d<64),pos+d,pos) for d in (-1,1,-2,2)]


def controller(w, idx, x, shared=1., only=False):
    a, b = [(x.astype(float) @ w[idx+j].astype(float).T).astype(np.float32) for j in (3,4)]
    pg, pv = [(np.zeros_like(x[..., :1]) if only else x @ w[idx+j].T)
              for j in (0,1)]
    # Only is a rank-control witness, not a model with the channel projections.
    g = .5+.25*activate(pg+shared*a)
    v = 1+.5*activate(pv+shared*b)
    return g, v, g*v


def encoder(w, z0, obs, grid=False, shared=1., first_only=False):
    x = 8*z0.copy()
    x[...,0] += np.where(obs,1,-1)
    x[...,1] += 1
    fields, inputs = [], []
    nb = neighbors(grid)
    for b in range(2):
        f = x.copy()
        for j,n in enumerate(nb):
            f += .5*(x[:,n] @ w[9*b+j].T)
        y = activate(f)
        _,_,h = controller(w,9*b+4,y,shared)
        fields.append(h)
        inputs.append(y)
        x = activate(h @ w[9*b+6].T+f)
        if first_only:
            break
    return x, fields, inputs


def rope(x, grid, inverse=False):
    pos = np.arange(64)
    angles = (np.c_[pos%8*1.,pos//8*1.] if grid else pos[:,None])
    if grid:
        theta = np.concatenate([angles[:,j:j+1]*10000.**(-np.arange(8)/8) for j in range(2)],axis=1)
    else:
        theta = angles*10000.**(-np.arange(16)/16)
    c,s = np.cos(theta),np.sin(theta)*(-1 if inverse else 1)
    result = np.empty_like(x)
    result[...,::2] = c*x[...,::2]-s*x[...,1::2]
    result[...,1::2] = s*x[...,::2]+c*x[...,1::2]
    return result


def forward(w, z0, obs, grid=False, shared=1., lam=(8,32), mu_gain=1., rotate=True,
            detail=False):
    C, fields, inputs = encoder(w,z0,obs,grid,shared)
    z = z0.copy()
    c = np.where(obs,0.,3.)
    qmotion = np.full(obs.shape,.5)
    nb = neighbors(grid)
    weight = np.where(obs,1.,.5)
    states, motions, mus = [], [], []
    for k in range(6):
        pre = 8*z+C+.25*z0
        u = k/5
        pre[...,2] += 2*(10*u**3-15*u**4+6*u**5)-1
        x = activate(pre)
        q = x @ w[18].T
        p = np.empty_like(q)
        mu = np.empty_like(q)
        for h in range(2):
            sl = slice(h*32,(h+1)*32)
            a = q[...,sl].astype(float)
            a /= np.sqrt(1+np.sum(a*a,axis=-1,keepdims=True))
            if rotate:
                a = rope(a,grid)
            mean = (a*weight[...,None]).sum(axis=1,keepdims=True)/64
            gram = a.transpose(0,2,1) @ (a*weight[...,None])/64
            pressure = np.linalg.solve(np.eye(32)+lam[h]*gram,a.transpose(0,2,1)).transpose(0,2,1)
            mean = np.broadcast_to(mean,a.shape)
            p[...,sl] = rope(pressure,grid,True) if rotate else pressure
            mu[...,sl] = rope(mean,grid,True) if rotate else mean
        ell = np.empty_like(x)
        for j in range(4):
            sl = slice(j,64,4)
            ell[...,sl] = .5*x[...,sl]+.25*x[:,nb[j],sl]+.125*(x[:,nb[(j+1)%4],sl]+x[:,nb[(j+2)%4],sl])
        premu = mu_gain*mu+ell+4*p+C
        m = activate(premu)
        g,v,h = controller(w,19,m,shared)
        y = h @ w[21].T+g*4*p+(1-g)*ell+C
        radial = np.sum(z.astype(float)*y,axis=-1,keepdims=True)/np.sum(z.astype(float)**2,axis=-1,keepdims=True)
        d = (y-radial*z).astype(np.float32)
        beta = .25+v.astype(float).sum(axis=-1)/128
        scale = beta/np.sqrt(1+np.sum(d.astype(float)**2,axis=-1))
        r = (z+(c*scale)[...,None]*d).astype(np.float32)
        nxt = np.where(obs[...,None],z0,(r/length(r)).astype(np.float32))
        delta = length(nxt-z)[...,0]
        if k==1:
            aa = np.clip((delta-.35)/.15,0,1)
            qmotion = .5+.47*aa*aa*(3-2*aa)
        c = (.5 if k==0 else qmotion)*delta
        z = nxt
        states.append(z)
        motions.append(delta)
        if detail:
            fields.append(h)
            # Norms on masked sites and local sensitivity of the pre-controller activation.
            mus.append([np.mean(length(a)[...,0][~obs]) for a in (mu,4*p,ell,C,mu*(1+premu*premu)**-1.5)])
    return states, motions, fields, inputs, mus


def logits(z):
    return 8*z[...,COORDS].astype(float).sum(axis=-1)


def ce(z, labels):
    lp = log_probs(logits(z))
    return -np.take_along_axis(lp,labels[...,None],axis=-1)[...,0]/math.log(2)


def text_data(r):
    raw = np.frombuffer(linked(r,"code_val.bin",True),dtype=np.uint8)
    offsets = np.frombuffer(linked(r,"code_val.windows.u64le",True),dtype="<u8")
    require(len(offsets)==512 and np.all(offsets+64<=len(raw)), "text panel dimensions")
    return raw[offsets[:,None]+np.arange(64,dtype=np.uint64)]


def rank_and_mu(r, labels, models):
    for point in ("init","compute","wall"):
        m = metrics(r,"tidepool",point)
        for holes in (16,32):
            vals = [[float(m[f"panel2/{holes}/layer/{i}/{key}"]) for key in ("erank","pr","corr")] for i in range(8)]
            emit("G3_RECEIPT", point=point, holes=holes, erank=[v[0] for v in vals],
                 pr=[v[1] for v in vals])
    ordinals = 2000000+np.arange(len(labels))
    for holes in (16,32):
        obs = mask_random(ordinals,holes)
        z0 = initial(labels,obs,ordinals)
        for point in ("init","compute","wall"):
            w = models[point]
            _, fields, inputs = encoder(w,z0,obs,first_only=True)
            actual = spectrum(fields[0])
            key = f"panel2/{holes}/layer/0/"
            m = metrics(r,"tidepool",point)
            close(actual[:3],[float(m[key+s]) for s in ("erank","pr","corr")], "encoder spectrum",5e-4)
            h0 = controller(w,4,inputs[0],shared=0)[2]
            ho = controller(w,4,inputs[0],only=True)[2]
            emit("G3_REPLAY", point=point, holes=holes, actual=actual, remove_shared=spectrum(h0),
                 shared_only_erank=spectrum(ho)[0], pre_controller=spectrum(inputs[0]),
                 local_projection_erank=spectrum(inputs[0] @ (w[4]+w[5]).T)[0],
                 row_weight_erank=spectrum(w[4]+w[5])[0])
        if holes != 16:
            continue
        for point in ("wall","compute"):
            w = models[point]
            states,_,fields,_,mus = forward(w,z0,obs,detail=True)
            loss = ce(states[-1][~obs],labels[~obs]).mean()
            m = metrics(r,"tidepool",point)
            close(loss,float(m["panel2/16/ce"]),"denoise CE",2e-5)
            for i,h in enumerate(fields):
                close(spectrum(h)[:3],[float(m[f"panel2/16/layer/{i}/{s}"]) for s in ("erank","pr","corr")],
                      "full spectrum",5e-4)
            acc = np.mean(np.argmax(logits(states[-1][~obs]),axis=-1)==labels[~obs])
            close(acc,float(m["panel2/16/accuracy"]),"denoise accuracy",2e-4)
            # Gain interventions on the exact frozen network. Difference quotients
            # estimate the total CE derivative with respect to shared mu gain.
            mu_states,_,mu_fields,_,_ = forward(w,z0,obs,mu_gain=0,detail=True)
            z = mu_states[-1]
            mu_delta = ce(z[~obs],labels[~obs]).mean()-loss
            lam_states,_,lam_fields,_,_ = forward(w,z0,obs,lam=(0,0),detail=True)
            z = lam_states[-1]
            emit("G3_PRESSURE_REPLAY",point=point, mu0_erank=[spectrum(h)[0] for h in mu_fields],
                 lambda0_erank=[spectrum(h)[0] for h in lam_fields])
            lam_delta = ce(z[~obs],labels[~obs]).mean()-loss
            ab = find_run(r,"tidepool",point,"ablation/mu0/ce/mean_delta")["metrics"]
            close(mu_delta,float(ab["ablation/mu0/ce/mean_delta"]),"mu ablation",2e-5)
            close(lam_delta,float(ab["ablation/lambda0/ce/mean_delta"]),"lambda ablation",2e-5)
            plus = forward(w,z0,obs,mu_gain=1.01)[0][-1]
            minus = forward(w,z0,obs,mu_gain=.99)[0][-1]
            derivative = (ce(plus[~obs],labels[~obs]).mean()-ce(minus[~obs],labels[~obs]).mean())/.02
            emit("G2_MU_REPLAY", point=point, ce=loss, accuracy=acc, mu_delta=mu_delta,
                 lambda_delta=lam_delta, derivative_bits=derivative,
                 norms_by_scan=np.asarray(mus), norm_columns="mu,4p,ell,C,sprime_times_mu")
            # Frozen controller-only intervention, including its effect on downstream quality.
            states,_,fields,_,_ = forward(w,z0,obs,shared=0,detail=True)
            emit("G3_REMOVE_SHARED_FULL", point=point, ce=ce(states[-1][~obs],labels[~obs]).mean(),
                 erank=[spectrum(h)[0] for h in fields], pr=[spectrum(h)[1] for h in fields])


def replay_sieve(r, labels, models):
    for panel in (0,1):
        ordinals = 4000000+1024*panel+np.arange(512)
        obs = np.ones((512,64),bool)
        if panel==0:
            rnd = MT64(ordinals,10).draw(1)[:,0]
            require(np.all(rnd<=np.uint64((1<<64)-1-(1<<64)%62)),"replay RNG rejection")
            obs[np.arange(512),1+(rnd%62).astype(int)] = False
        else:
            obs[:,16:48] = False
        z0 = initial(labels,obs,ordinals)
        for point in POINTS:
            raw = linked(r,f"tidepool/{point}/fp32/replay.jsonl")
            rows = [parse(line) for line in raw.splitlines()]
            require(len(rows)==1024 and [(x["panel"],x["index"]) for x in rows]==
                    [(p,i) for p in range(2) for i in range(512)],"replay row identity")
            rows = rows[panel*512:(panel+1)*512]
            states, motions,_,_,_ = forward(models[point],z0,obs)
            fixed = np.stack(states,axis=1)
            depth = np.array([x["depth"] for x in rows])
            exit_z = fixed[np.arange(512),depth-1]
            logit = logits(exit_z[~obs]).reshape(512,-1,256)
            order = np.argsort(logit,axis=-1)
            gap = np.take_along_axis(logit,order[...,-1:],axis=-1)[...,0]-np.take_along_axis(logit,order[...,-2:-1],axis=-1)[...,0]
            exact_gap = np.array([x["hidden_gaps"] for x in rows])
            close(gap,exact_gap,"replay margin",1e-4)
            distance = length(exit_z-states[-1])[...,0]
            endpoint = np.array([x["endpoint_distance"] for x in rows])
            close(distance.max(axis=1),endpoint,"replay endpoint",1e-5)
            close(np.stack(motions,axis=1).max(axis=2),[x["D"] for x in rows],"replay D",1e-5)
            flipped = np.argmax(logit,axis=-1)!=np.argmax(logits(states[-1][~obs]).reshape(512,-1,256),axis=-1)
            close(flipped.sum(axis=1),[x["flips"] for x in rows],"per-window flips",0)
            radius = np.array([x["R"][x["depth"]-1] for x in rows])
            require(np.all(endpoint<=radius),"radius bound")
            original = exact_gap>32*KAPPA*radius[:,None]
            require(np.array_equal(original,np.array([[x=="CERTIFIED" for x in y["site_labels"]] for y in rows])),
                    "certificate parity")
            require(np.array_equal(original.all(axis=1),[x["window_label"]=="CERTIFIED" for x in rows]),
                    "window certificate parity")
            pct = lambda x: np.quantile(x,[.1,.5,.9])
            emit("G5_DISTRIBUTION", point=point, panel=panel, gap_q=pct(exact_gap),
                 min_gap_q=pct(exact_gap.min(axis=1)), threshold_q=pct(32*KAPPA*radius),
                 radius_endpoint_ratio_q=pct(radius/np.maximum(endpoint,1e-30)),
                 gap_threshold_ratio_q=pct(exact_gap/(32*KAPPA*radius[:,None])),
                 flips=flipped.sum(), total=flipped.size)
            for factor in (1,math.sqrt(2),2,5,10,20,30):
                cert = exact_gap>32*KAPPA*radius[:,None]/factor
                windows = cert.all(axis=1)
                emit("G5_THRESH", point=point,panel=panel, divisor=factor,
                     sites=int(cert.sum()),windows=int(windows.sum()), scan2=int(np.sum(windows&(depth==2))),
                     site_flips=int((flipped&cert).sum()), window_flips=int((flipped.any(axis=1)&windows).sum()),
                     cert_flip_rate=float((flipped&cert).sum()/max(1,cert.sum())))
            # Hindsight endpoint distance: oracle only, not an online exit rule.
            cert = exact_gap>16*math.sqrt(2)*KAPPA*endpoint[:,None]
            emit("G5_ENDPOINT_ORACLE", point=point,panel=panel,sites=int(cert.sum()),
                 windows=int(cert.all(axis=1).sum()),flips=int((cert&flipped).sum()))


def calibration(r, labels, w):
    # Same 1024 conditional scores; fit one temperature to first 64 windows,
    # evaluate on remaining 64. No trainable model parameters or weight writes.
    rows, targets = [], []
    for j in range(56,64):
        obs = np.broadcast_to(np.arange(64)<j,(128,64))
        ordinals = 1000000+1024*(j-56)+np.arange(128)
        z = forward(w,initial(labels[:128],obs,ordinals),obs)[0][-1]
        rows.append(logits(z[:,j]))
        targets.append(labels[:128,j])
    L = np.stack(rows,axis=1)
    y = np.stack(targets,axis=1)
    def nll(a,b,scale):
        return -np.take_along_axis(log_probs(scale*a),b[...,None],axis=-1)[...,0].mean()/math.log(2)
    raw = nll(L,y,1.)
    close(raw,float(metrics(r,"tidepool","wall")["panel1/bpb"]),"conditional BPB",2e-5)
    # Convex in inverse temperature, derivative is E_q[logit]-target logit.
    def optimal(a,b):
        lo,hi = 0.,16.
        gold = np.take_along_axis(a,b[...,None],axis=-1)[...,0]
        for _ in range(60):
            mid = (lo+hi)/2
            grad = (np.sum(np.exp(log_probs(mid*a))*a,axis=-1)-gold).mean()
            if grad>0:
                hi=mid
            else:
                lo=mid
        return (lo+hi)/2
    scale = optimal(L[:64],y[:64])
    oracle = optimal(L,y)
    emit("G2_TEMPERATURE", original=raw, fit_scale=scale, heldout_original=nll(L[64:],y[64:],1),
         heldout_scaled=nll(L[64:],y[64:],scale), oracle_scale=oracle, oracle_ce=nll(L,y,oracle))


def visual(r,w):
    labels = np.frombuffer(linked(r,"vis2d_val.f32",True),dtype="<f4").reshape(-1,64)
    tags = np.repeat(np.frombuffer(linked(r,"vis2d_val_meta.u8",True),dtype=np.uint8),16)
    require(labels.shape==(8192,64) and np.bincount(tags).tolist()==[4096,4096],"visual shape")
    for tag in (0,1):
        x = labels[tags==tag].reshape(-1,8,8).astype(float)
        rough = (np.mean(np.diff(x,axis=1)**2)+np.mean(np.diff(x,axis=2)**2))/2
        emit("G6_ROUGHNESS", tag=tag, variance=x.var(), edge_mse=rough)
    for point in POINTS:
        m = metrics(r,"tidepool",point)
        tiles = find_run(r,"tidepool",point,"visual_tiles/random/easy/mse")["metrics"]
        emit("G6_RECEIPT",point=point,random=[float(m[f"panel5/random/{k}"]) for k in ("mse","null_nearest","null_zero")],
             central=[float(m[f"panel5/central/{k}"]) for k in ("mse","null_nearest")],
             easyhard=[float(tiles[f"visual_tiles/random/{d}/mse"]) for d in ("easy","hard")],
             near=[float(tiles[f"visual_tiles/random/{d}/null_nearest"]) for d in ("easy","hard")])
    # Exact scored first 256 patches, with frozen control and rotation interventions.
    labels=labels[:256]
    ordinals=5000000+np.arange(256)
    for central in (False,True):
        obs=mask_random(ordinals,16)
        if central:
            pos=np.arange(64)
            obs=np.broadcast_to(~((pos//8>=2)&(pos//8<=5)&(pos%8>=2)&(pos%8<=5)),(256,64))
        z0=initial(labels,obs,ordinals,True)
        for variant,shared,rotate in (("full",1,True),("identity_rope",1,False),("no_shared",0,True)):
            z=forward(w,z0,obs,grid=True,shared=shared,rotate=rotate)[0][-1]
            a=z[~obs,:2].astype(float)
            rho=length(a)[:,0]
            pred=a[:,0]/rho
            mse=np.mean((pred-labels[~obs])**2)
            if variant=="full":
                key=f"panel5/{'central' if central else 'random'}/mse"
                close(mse,float(metrics(r,"tidepool","wall")[key]),"visual MSE",2e-5)
            emit("G6_REPLAY", central=central,variant=variant,mse=mse,
                 rho_quantiles=np.quantile(rho,[.1,.5,.9]), min_rho=rho.min())


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt",type=Path,default=Path(__file__).with_name(RECEIPT))
    args=parser.parse_args()
    raw=args.receipt.read_bytes()
    require(digest(raw)==RECEIPT_SHA,"frozen receipt identity")
    receipt=parse(raw)
    verify_receipt(receipt)
    timing_and_quality(receipt)
    codec_and_pressure()
    labels=text_data(receipt)
    models={point:weights(receipt,point) for point in ("init",*POINTS)}
    rank_and_mu(receipt,labels,models)
    replay_sieve(receipt,labels,models)
    calibration(receipt,labels,models["wall"])
    visual(receipt,models["wall"])
    print("PASS all receipt, equation and frozen-forward parity checks; scientific gates remain as recorded")


if __name__=="__main__":
    main()
