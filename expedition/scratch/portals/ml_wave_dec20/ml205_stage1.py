"""Local LPI-205 preregistration targets. No downloads. See SOP27 section 6."""
import argparse
from fractions import Fraction as Q
import itertools
import json
import math
import time
from pathlib import Path
import runpy
import struct

import numpy as np
import torch

ROOT = Path(__file__).resolve().parent
HUB = Path.home() / ".cache/huggingface/hub"
FILE = "model-00001-of-00001.safetensors"
MINI = "models--thinkingmachines--Inkling-2-Mini"
BASE = HUB / (MINI + "-Base") / "snapshots/b733a3f3232b24bf3f8015d80ca16705d972d40a" / FILE
INSTRUCT = HUB / MINI / "snapshots/c9d028302cd0f035fdf8e7e91f089a4ce94d2195" / FILE


def gauge(seed):
    g = torch.Generator().manual_seed(seed)
    def pair():
        return (torch.randint(128, 256, (65536,), generator=g).double() / 128
                * 2.0 ** torch.randint(-4, 5, (65536,), generator=g).double())
    x, y = pair(), pair()
    k = torch.randint(-3, 4, x.shape, generator=g)
    shift = 2.0 ** k.double()
    continuous = shift * 2.0 ** (torch.rand(x.shape, generator=g, dtype=x.dtype) - .5)
    def error(d, dtype):
        return (((x*d).to(dtype).double() * (y/d).to(dtype).double()) / (x*y) - 1).abs()
    dy = int(torch.count_nonzero(error(shift, torch.bfloat16)))
    off = float((error(continuous, torch.bfloat16) > 1e-3).double().mean())
    fp = float(error(continuous, torch.float32).max())
    return dy == 0 and off >= .25 and fp <= 2e-7, dict(dyadic_errors=dy, off_grid=off, fp32_max=fp)


def header(f):
    size, = struct.unpack("<Q", f.read(8))
    if size > 1 << 24:
        raise ValueError("oversized header")
    h = json.loads(f.read(size))
    h.pop("__metadata__", None)
    end = 0
    for v in sorted(h.values(), key=lambda v: v["data_offsets"]):
        i, j = v["data_offsets"]
        width = {"BF16": 2, "F32": 4, "F8_E4M3": 1, "U8": 1}[v["dtype"]]
        if i != end or j-i != width * math.prod(v["shape"]):
            raise ValueError("invalid tensor extent")
        end = j
    if f.tell()+end != Path(f.name).stat().st_size:
        raise ValueError("incomplete file")
    return h, f.tell()


def compare(a, b, device):
    h, start = header(a)
    k, other = header(b)
    if len(h) != 1244 or set(h) != set(k):
        raise ValueError("expected 1244 paired tensor names")
    changes, rel = {}, {}
    for name in sorted(h, key=lambda key: h[key]["data_offsets"][0]):
        left, right = h[name], k[name]
        if any(left[key] != right[key] for key in ("shape", "dtype")):
            raise ValueError(name)
        i, j = left["data_offsets"]
        a.seek(start+i)
        b.seek(other+right["data_offsets"][0])
        score = ".controllers." in name or name.endswith(".mlp.gate.weight")
        count = base = delta = 0
        for pos in range(i, j, 16 << 20):
            size = min(j-pos, 16 << 20)
            x, y = [torch.frombuffer(bytearray(f.read(size)), dtype=torch.uint8).to(device)
                    for f in (a, b)]
            if min(x.numel(), y.numel()) != size:
                raise ValueError("short read")
            count += int(torch.count_nonzero(x != y))
            if score:
                if left["dtype"] != "BF16":
                    raise ValueError(name)
                u, v = (t.view(torch.bfloat16).double() for t in (x, y))
                base += float(u.square().sum())
                delta += float((u-v).square().sum())
        changes[name] = count
        if score:
            rel[name] = math.sqrt(delta / base)
            if not math.isfinite(rel[name]):
                raise ValueError(name)
    return changes, rel


def route(rel, audit):
    gaps = []
    for layer in range(6, 18):
        prefix = f"model.llm.layers.{layer}."
        ctrls = [v for key, v in rel.items() if key.startswith(prefix+"controllers.")]
        if len(ctrls) != 12:
            raise ValueError("incomplete controller panel")
        gaps.append(float(np.median(ctrls)) - rel[prefix+"mlp.gate.weight"])
    signs = np.array(list(itertools.product((-1, 1), repeat=12)))
    p = float((np.mean(signs*gaps, axis=1) >= np.mean(gaps)).mean())
    ok = float(np.mean(gaps)) >= .10 and p <= .05
    return ok, dict(layer_gaps=gaps, p=p, route="SFT-candidate" if ok and audit else "prompt-only")


def muat():
    vs = [(Q(1), Q(0)), (Q(3,5), Q(4,5)), (Q(0), Q(1)), (Q(-3,5), Q(4,5))]
    def dot(u, v):
        return sum(x*y for x, y in zip(u, v))
    def loop(seq):
        return zip(seq, seq[1:] + seq[:1])
    costs = []
    for signs in itertools.product((-1, 1), repeat=4):
        rows = [tuple(s*x for x in v) for s, v in zip(signs, vs)]
        costs.append(max(2-2*dot(u, v) for u, v in loop(rows)))
    # P^2=P. Squared operator norm of P_u-P_v on the plane is 1-<u,v>^2.
    projector = max(1-dot(u, v)**2 for u, v in loop(vs))
    signed = vs + [tuple(-x for x in v) for v in vs]
    lift = max(2-2*dot(u,v) for u,v in loop(signed))
    radius = max(abs(y-Q(1,2)) for y in (0,1))
    ok = min(costs)>1 and max(projector,lift)<=1 and radius==Q(1,2)
    return ok, dict(rank1_sq=str(min(costs)), rank2_sq=str(projector),
                    signed_sq=str(lift), fiber_radius=str(radius))


def fern(seed):
    make = runpy.run_path(str(ROOT / "fern_repo/tests/test_fern_invariants.py"))["_make_tiny_fern"]
    m = make()
    tokens = torch.randint(0, 256, (2, 16), generator=torch.Generator().manual_seed(seed))
    x = m.encode_prelude(tokens)[0]
    scales = [layer.precompute_scales(x.dtype) for layer in m.rec_layers]
    h, kv = m._first_pass_and_build_kvs(x, None, scales)
    def step(z):
        return m._step_rec(z, x, kv, scales)
    report = {}
    ok = True
    for t in range(1, 9):
        ref = step(h)
        if t in (1,2,4,8):
            def err(z):
                return float((step(z)-ref).norm()/ref.norm())
            radial = max(err(h*a) for a in (.5,2,10))
            angle = err(-h)
            near = err(1e-5*h)
            ok &= radial <= 1e-4 and min(angle, near) >= 1e-3
            report[t] = dict(rms=float(h.square().mean().sqrt()), radial=radial,
                             antipode=angle, near_zero=near)
        h = ref
    return ok, report


def ratios():
    def variance(p, q):
        return (p-q)**2 / (q*(1-q))
    def moment(p, q):
        return q*math.log(float(p/q))**2 + (1-q)*math.log(float((1-p)/(1-q)))**2
    report = {}
    ok = True
    for k in range(4, 13):
        s = Q(1, 2**k)
        q = s**3
        v, null = variance(s,q), variance(2*q,q)
        # log(2) < 3/4 and log((1-q)/(1-s)) <= (s-q)/(1-s)
        upper = q*(2*k*Q(3,4))**2 + (1-q)*((s-q)/(1-s))**2
        e, e0 = moment(s,q), moment(2*q,q)
        c = math.log(2)
        ok &= (s*v >= Q(9,10) and upper <= 4*s*s and null <= 2*q
               and (.5/c)**2*e0 <= float(null) <= (1/c)**2*e0 and e <= float(upper))
        report[k] = dict(variance=str(v), squared_log_moment=e, upper=str(upper),
                         null_variance=str(null), null_moment=e0)
    return ok, report


def pte(seed):
    rng = np.random.default_rng(seed)
    report = {}
    ok = True
    for name in ("sql_json", "style_math"):
        blob = (ROOT / "weird_silicon_repo/02-pte-tuning/adapters" / f"adapter_{name}.pte").read_bytes()
        magic, ver, mode, page, n, width, rows = struct.unpack("<8s6I", blob[:32])
        pairs = list(struct.iter_unpack("<II", blob[32:]))
        if ((magic, ver, mode, page, width, rows) != (b"PTEADPT1", 1, 1, 4096, 4096, 12288)
                or len(pairs) != n or len(set(itertools.chain(*pairs))) != 2*n
                or any(i//24576 != j//24576 or i%2 != j%2 or max(i,j)>=8*24576 for i,j in pairs)):
            raise ValueError("invalid swap list")
        # One layer, one half-row parity. Reindex the selected pages in physical order.
        pairs = [(i,j) for i,j in pairs if max(i,j)<24576 and i%2==0][:8]
        if len(pairs) != 8:
            raise ValueError("missing panel")
        ids = sorted(itertools.chain(*pairs))
        pairs = [(ids.index(i),ids.index(j)) for i,j in pairs]
        perms = []
        for subset in itertools.combinations(pairs, 4):
            p = np.arange(16)
            for i,j in subset:
                p[i],p[j] = j,i
            if not np.array_equal(p[p],np.arange(16)):
                raise ValueError("not involutive")
            perms.append(p)
        gains, test = [], []
        for _ in range(32):
            a, b, v = (rng.standard_normal(n) for n in (16,16,2048))
            w = np.outer(a,v) + rng.standard_normal((16,2048))
            w = torch.from_numpy(w).bfloat16().double().numpy()
            target = np.outer(b,v)
            # Squared projection onto the best scalar multiple of a fixed rank-1 direction.
            scores = []
            for sl in (slice(0,1024), slice(1024,None)):
                d = w[:,sl][perms] - w[:,sl]
                t = target[:,sl]
                h = np.where(np.arange(1024)%2, 2., 1.) + .15
                cross = np.einsum('pij,ij,j->p',d,t,h)
                energy = np.einsum('pij,pij,j->p',d,d,h)
                denom = np.sum(t*t*h)
                scores.append(cross**2/(energy*denom))
            score = scores[1][np.argmax(scores[0])]
            gains.append(score-np.median(scores[1]))
            test.append(score)
        med, gain = float(np.median(test)), float(np.median(gains))
        ok &= med >= .10 and gain >= .05
        report[name] = dict(overlap=med, lift=gain, pages=ids)
    return ok, report


def smoke():
    import tempfile
    # Exercise the same streaming comparison and router with artificial headers and bytes.
    names = [f"model.llm.layers.{i}.{k}" for i in range(6,18)
             for k in ["mlp.gate.weight"]+[f"controllers.{j}" for j in range(12)]]
    names += [f"pad.{j}" for j in range(1244-len(names))]
    h = {key:dict(dtype="BF16",shape=[1],data_offsets=[2*i,2*i+2]) for i,key in enumerate(names)}
    raw = json.dumps(h).encode()
    with tempfile.TemporaryDirectory() as tmp:
        files = [Path(tmp)/s for s in ("a","b")]
        for i, path in enumerate(files):
            path.write_bytes(struct.pack("<Q",len(raw))+raw+b"".join(
                struct.pack("<H",0x4000 if i and ".controllers." in k else 0x3f80) for k in names))
        with files[0].open("rb") as a, files[1].open("rb") as b:
            changes, rel = compare(a,b,"cpu")
        ok = (sum(v>0 for v in changes.values())==144 and route(rel,True)[0]
              and route(rel,False)[1]["route"]=="prompt-only"
              and not route(dict.fromkeys(rel,0.),True)[0])
    return ok, {"fixture":"artificial", "other_targets":"check separately"}


@torch.no_grad()
def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("target", choices=["01","02","03","04","05","06","smoke"])
    ap.add_argument("--audit-pass",action="store_true", help="independent data, split and metric review passed")
    ap.add_argument("--cpu", action="store_true", help="stream 02 on CPU instead of CUDA")
    args = ap.parse_args()
    torch.set_num_threads(1)
    start = time.monotonic()
    seed = 205
    if args.target=="02":
        device = "cuda" if not args.cpu and torch.cuda.is_available() else "cpu"
        with BASE.open("rb") as a, INSTRUCT.open("rb") as b:
            counts, rel = compare(a,b,device)
        ok, stats = route(rel,args.audit_pass)
        stats.update(changed_bytes=counts, rel_frob=rel, device=device, audit=args.audit_pass)
    else:
        ok, stats = {"01":lambda:gauge(seed), "03":muat, "04":lambda:fern(seed),
                     "05":ratios, "06":lambda:pte(seed),"smoke":smoke}[args.target]()
    print(json.dumps(dict(target=args.target, gate=bool(ok), metrics=stats,
                          seconds=time.monotonic()-start),allow_nan=False))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
