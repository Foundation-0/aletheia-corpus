"""LPI-300 verifier: exact invariants on a synthetic net, then captured-JSON checks. No model load."""
import base64, copy, hashlib, json, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import warnings
import torch
with warnings.catch_warnings():  # torch lazily imports this on first JVP and trips its OWN torch.jit.script deprecation
    warnings.simplefilter("ignore", FutureWarning)
    import torch._decomp.decompositions_for_jvp  # noqa: F401  (scoped to this third-party import only)
import interp_instruments as I

torch.manual_seed(0)
torch.set_num_threads(1)
torch.set_grad_enabled(False)
torch.set_default_dtype(torch.float64)
N = 0


def check(name, cond):
    global N
    if not bool(cond):
        raise AssertionError(name)
    N += 1
    print("PASS", name)


class Toy:
    """Tiny pre-norm causal/bidirectional transformer; optional rotation Q of the residual basis."""
    L, H, d, k = 3, 4, 24, 6

    def __init__(s, causal=True, Q=None, linear=False):
        g = torch.Generator().manual_seed(5)
        r = lambda *a: torch.randn(*a, generator=g) / s.d ** 0.5
        Q = torch.eye(s.d) if Q is None else Q
        s.p = [dict(q=r(s.H, s.k, s.d) @ Q.T, kk=r(s.H, s.k, s.d) @ Q.T, v=r(s.H, s.k, s.d) @ Q.T, o=Q @ r(s.H, s.d, s.k) * 3,
                    a=r(48, s.d) @ Q.T, b=r(48, s.d) @ Q.T, c=Q @ r(s.d, 48) * 3) for _ in range(s.L)]
        s.causal, s.linear = causal, linear

    def norm(s, h):
        return h / h.pow(2).mean(-1, keepdim=True).sqrt()

    def FA(s, i, h):
        p, x = s.p[i], s.norm(h)
        f = lambda m: torch.einsum("hkd,btd->bhtk", m, x)
        z = f(p["q"]) @ f(p["kk"]).transpose(-1, -2)
        if s.causal:
            z = z.masked_fill(torch.triu(torch.ones(h.shape[1], h.shape[1], dtype=torch.bool), 1), float("-inf"))
        return h + torch.einsum("hdk,bhtk->btd", p["o"], z.softmax(-1) @ f(p["v"]))

    def FM(s, i, h):
        p = s.p[i]
        if s.linear == "const":           # constant write: must have zero reaction
            return h + p["c"][:, 0]
        if s.linear:                      # linear write M: reaction must equal M applied to the attention write
            return h + h @ (p["c"] @ p["a"]).T
        x = s.norm(h)
        return h + (torch.nn.functional.silu(x @ p["a"].T) * (x @ p["b"].T)) @ p["c"].T


G = lambda: torch.Generator().manual_seed(9)
h = torch.randn(1, 7, Toy.d)
Q = torch.linalg.qr(torch.randn(Toy.d, Toy.d))[0]
net, bi, rot = Toy(), Toy(False), Toy(Q=Q)

# 1 bracket
b, seq = I.bracket(net, 0, h, G())
br, _ = I.bracket(rot, 0, h @ Q.T, G())
check("bracket identity FM.FA-FA.FM = R_M-R_A", b["identity_error"].max() < 1e-12)
check("bracket magnitude is rotation invariant", all((b[k] - br[k]).abs().max() < 1e-10 for k in ("bracket", "parallel_error", "mlp_reaction", "attn_reaction")))
check("constant-write MLP has zero reaction", I.bracket(Toy(linear="const"), 0, h, G())[0]["mlp_reaction"].max() < 1e-12)
lin = Toy(linear=True); ML = (lin.p[0]["c"] @ lin.p[0]["a"]).T; da = lin.FA(0, h) - h
check("linear MLP reaction equals M applied to the attention write",
      (I.bracket(lin, 0, h, G())[0]["mlp_reaction"] - I.rms(da @ ML) / I.rms(h @ ML)).abs().max() < 1e-10)
check("nonlinear MLP reaction is nonzero", b["mlp_reaction"].min() > 1e-4)

# 2 cone
v = I.content_tangent(h)
F, Fb, Fq = I.light_cone(net, 0, h, v), I.light_cone(bi, 0, h, v), I.light_cone(rot, 0, h @ Q.T, v @ Q.T)
check("causal cone has exactly zero backward flux", torch.triu(F, 1).abs().max() == 0)
check("bidirectional cone has backward flux", torch.triu(Fb, 1).max() > 1e-8)
check("cone is rotation invariant", (F - Fq).abs().max() < 1e-10)
check("cone is scale free in the tangent", (F - I.light_cone(net, 0, h, 3.7 * v)).abs().max() < 1e-10)
e = 1e-5
fd = torch.stack([(lambda V: ((net.FM(0, net.FA(0, h + e * V)) - net.FM(0, net.FA(0, h - e * V)))[0] / (2 * e)).pow(2).sum(-1) / v[0, s].pow(2).sum())
                  (torch.nn.functional.one_hot(torch.tensor(s), 7)[None, :, None] * v) for s in range(7)], 1)
check("JVP agrees with central differences", (F - fd).abs().max() < 1e-7)
A = lambda x: net.FA(0, x) - x
t = torch.zeros_like(h); t[0, 2] = h[0, 2]
check("Euler identity: attention write is blind to a radial tangent", torch.func.jvp(A, (h,), (t,))[1].abs().max() < 1e-12)

# 3 ledger
W, x = [h[0]], h
for i in range(net.L):
    a = net.FA(i, x); m = net.FM(i, a); W += [(a - x)[0], (m - a)[0]]; x = m
W = torch.stack(W); L = I.ledger(W)
check("ledger sums to final energy", (L["gram"].sum((0, 1)) - x[0].pow(2).sum(-1)).abs().max() < 1e-10)
check("ledger telescopes to final state", (W.sum(0) - x[0]).abs().max() < 1e-12)
check("ledger is rotation invariant", (L["gram"] - I.ledger(W @ Q.T)["gram"]).abs().max() < 1e-10)
w = torch.randn(1, 5, 24)
D = I.ledger(torch.cat([torch.randn(1, 5, 24), w, -w]))
check("planted full erasure gives survival 0", D["survival"][1].abs().max() < 1e-12)
check("planted token-specific erasure is absent in swapped null", D["survival_swapped"][1].mean() > 0.5)
c, noise = torch.randn(2, 1, 24), torch.randn(2, 400, 24)
mu = I.static_fit(c + 0.1 * noise)
check("planted constant write is recovered held out", I.static_r2(c + 0.1 * torch.randn(2, 400, 24), mu).min() > 0.95)
check("static R2 of pure noise is not positive", I.static_r2(noise, I.static_fit(torch.randn(2, 400, 24))).max() < 0.01)

# 4 coupling
O = torch.randn(12, 9, 24); P = torch.rand(12, 9, 9).tril(); P = P / P.sum(-1, keepdim=True)
base = torch.randn(4, 9, 24); O2 = base.repeat_interleave(3, 0) + 0.3 * O
g = [i // 3 for i in range(12)]
check("planted group coupling separates from relabel null", I.coupling(O2, P, g, G())[0]["write_z"] > 4)
check("unplanted heads stay inside relabel null", abs(I.coupling(O, P, g, G())[0]["write_z"]) < 3)
q, s = I.quantize(O)
check("int8 error is at most half a step", (q.double() * s - O).abs().max() <= s / 2 + 1e-12)


# captured JSON
def seal(d):
    return hashlib.sha256(json.dumps({k: v for k, v in d.items() if k != "sha256_body"}, sort_keys=True).encode()).hexdigest() == d["sha256_body"]


J = json.loads((ROOT / "multi_model_findings.json").read_text())
S = json.loads((ROOT / "showcase_gui_stream.json").read_text())
check("findings digest", seal(J))
check("showcase digest", seal(S))
bad = copy.deepcopy(J); bad["models"]["smollm2-360m"]["prompts"][0]["layers"][3]["bracket"] += 1e-6
check("findings tamper rejected by digest", not seal(bad))
bad = copy.deepcopy(S); z = bad["frames"][0]["flux"]["b64"]; bad["frames"][0]["flux"]["b64"] = ("A" if z[0] != "A" else "B") + z[1:]
check("showcase tamper rejected by digest", not seal(bad))
check("at least 3 models, weights digest unchanged", len(J["models"]) >= 3 and all(m["weights_unchanged"] for m in J["models"].values()))


def gram_ok(p):
    g = torch.tensor(p["gram_mean"])
    return abs(float(g.sum()) - p["ledger"]["final_energy"]) <= 1e-6 * abs(p["ledger"]["final_energy"])


for name, m in J["models"].items():
    ps = m["prompts"]
    check(f"{name}: manual replay equals model forward", max(p["replay_error"] for p in ps) < 1e-4)
    check(f"{name}: bracket identity in captures", max(l["identity_error"] for p in ps for l in p["layers"]) < 1e-3)
    gp = [p for p in ps if "gram_mean" in p]
    check(f"{name}: stored ledger closes on stored final energy", gp and all(gram_ok(p) for p in gp))
    t = copy.deepcopy(gp[0]); t["gram_mean"][1][1] += 1e-3 * abs(t["ledger"]["final_energy"])
    check(f"{name}: ledger tamper breaks closure", not gram_ok(t))
    if m["kind"] == "causal" and "causal_leak" in ps[0]["layers"][0]:
        check(f"{name}: zero acausal flux", max(l.get("causal_leak", 0) for p in ps for l in p["layers"]) == 0)
    r, wr = m["static"]["r2"], m["static"]["r2_wrong_layer"]
    check(f"{name}: static write beats wrong-layer null in total", sum(r) > sum(wr))
for k in ("ledger_cos", "write_energy", "ribbons_xyz"):
    n = 1
    for a in S[k]["shape"]: n *= a
    check(f"showcase {k} byte length matches shape", len(base64.b64decode(S[k]["b64"])) == n)
print("ALL", N, "CHECKS PASSED")
