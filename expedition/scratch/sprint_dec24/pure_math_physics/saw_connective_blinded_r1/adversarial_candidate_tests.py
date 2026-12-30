"""Fault injection against the candidate verifier (this script DOES load the candidate; the
independent rechecker does not).  Files are altered only in memory."""
import sys, json
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
SNAP = "[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/saw_connective_blinded_r1/"
SRC = open(SNAP + "verify_saw_bounds.py").read()

def load(old=None, new=None, count=1):
    s = SRC
    if old is not None:
        if s.count(old) != count: raise RuntimeError("anchor %r x%d" % (old, s.count(old)))
        s = s.replace(old, new)
    env = {"__file__": SNAP + "verify_saw_bounds.py", "__name__": "cand"}
    exec(compile(s, "cand", "exec"), env)
    return env

def patched(alter):
    """Candidate whose file reads pass through alter(filename, bytes)."""
    e = load(); real = e["read_bytes"]
    e["read_bytes"] = lambda n, s: alter(n + s, real(n, s))
    return e

def direct(e, name, **kw):
    d = e["spec"](); row = dict(d[name], **kw)
    return e["memory"](name, row, e["vector"](name, row), e["read_bytes"](name, ".keep"))

def spine(e, hk={}, tk={}):
    d = e["spec"](); h = dict(d["honeycomb"], **hk); t = dict(d["kagome"], **tk)
    return e["honey"](h, t, e["vector"]("honeycomb", h), e["vector"]("kagome", t))

def on(fn, f): return patched(lambda n, b: f(b) if n == fn else b)
def poke(i, val):
    def f(b):
        b = bytearray(b); b[i:i+len(val)] = val; return bytes(b)
    return f

TIGHT = {"triangular": (116786552436, 27576711517), "cubic": (23671332324837, 5000000000000),
         "square": (6566638282, 2451530117)}

def json_case(text):
    e = load(); import io
    e["open"] = lambda *a, **k: io.StringIO(text)
    e["spec"]()

J = open(SNAP + "certificates/bounds.json").read()
T = "triangular"
# (label, expected 'reject'/'accept', thunk)
CASES = {
 # certificate-level
 "keep trailing byte": ("reject", lambda: direct(on(T+".keep", lambda b: b+b"\x01"), T)),
 "keep last byte cut": ("reject", lambda: direct(on(T+".keep", lambda b: b[:-1]), T)),
 "v trailing byte": ("reject", lambda: direct(on(T+".v", lambda b: b+b"\0"), T)),
 "v extra whole weight": ("reject", lambda: direct(on(T+".v", lambda b: b+b"\1\0\0\0\0\0"), T)),
 "v extra weight + states+1": ("reject", lambda: direct(on(T+".v", lambda b: b+b"\1\0\0\0\0\0"), T, states=1176561)),
 "v cut + states-1": ("reject", lambda: direct(on(T+".v", lambda b: b[:-6]), T, states=1176559)),
 "v zero in last entry": ("reject", lambda: direct(on(T+".v", lambda b: b[:-6]+bytes(6)), T)),
 "edges+1": ("reject", lambda: direct(load(), T, edges=4023878)),
 "k-1 (capacity)": ("reject", lambda: direct(load(), T, k=13)),
 "last weight halved upstream": ("reject", lambda: direct(on(T+".v", poke(6*1001393, b"\1\0\0\0\0\0")), T)),
 "honeycomb v trailing": ("reject", lambda: spine(on("honeycomb.v", lambda b: b+b"\0"))),
 "spine k-1": ("reject", lambda: spine(load(), {"k": 27}, {"k": 27})),
 "spine k+1": ("reject", lambda: spine(load(), {"k": 29}, {"k": 29})),
 "spine edges+1": ("reject", lambda: spine(load(), {"edges": 913740}, {"edges": 913740})),
 # JSON-level
 "json float": ("reject", lambda: json_case(J.replace('"k": 20', '"k": 20.0'))),
 "json bool": ("reject", lambda: json_case(J.replace('"k": 20', '"k": true'))),
 "json string": ("reject", lambda: json_case(J.replace('"k": 20', '"k": "20"'))),
 "json duplicate": ("reject", lambda: json_case(J.replace('"k": 20', '"k": 20, "k": 20'))),
 "json extra field": ("reject", lambda: json_case(J.replace('"k": 20', '"k": 20, "z": 1'))),
 "json k=33": ("reject", lambda: json_case(J.replace('"k": 20', '"k": 33'))),
 "json trailing": ("reject", lambda: json_case(J + "{}")),
 "json p negative": ("reject", lambda: json_case(J.replace('2678587644700', '-2678587644700'))),
 # source mutants run on the genuine certificates
 "src floor instead of ceil b^2/B": ("reject", lambda: spine(load("(b*b+B-1)//B", "(b*b)//B"))),
 "src factor[2]=b": ("reject", lambda: spine(load("factor = (B, b, (b*b+B-1)//B)", "factor = (B, b, b)"))),
 "src factor[2]=0": ("reject", lambda: spine(load("factor = (B, b, (b*b+B-1)//B)", "factor = (B, b, 0)"))),
 "src factor[1]=0": ("reject", lambda: spine(load("factor = (B, b, (b*b+B-1)//B)", "factor = (B, 0, (b*b+B-1)//B)"))),
 "src contacts capped at 1": ("reject", lambda: spine(load("contacts = (others[0] in pos) + (others[1] in pos)", "contacts = min(1, (others[0] in pos) + (others[1] in pos))"))),
 "src contacts + 1 (overcount)": ("reject", lambda: spine(load("(others[0] in pos) + (others[1] in pos)", "2*(others[0] in pos or others[1] in pos)"))),
 "src old tip counted as contact": ("reject", lambda: spine(load("for x in honey_neighbors(d) if x)", "for x in honey_neighbors(d))"))),
 "src contacts after shortening": ("reject", lambda: spine(load("            contacts = (others[0] in pos) + (others[1] in pos)\n            frequencies[contacts] += 1\n            m = len(word)\n            while m+1+dist[d-pos[m]] > k:\n                m -= 1\n",
   "            m = len(word)\n            while m+1+dist[d-pos[m]] > k:\n                m -= 1\n            contacts = (others[0] in pos[:m+1]) + (others[1] in pos[:m+1])\n            frequencies[contacts] += 1\n"))),
 "src retention off by one": ("reject", lambda: spine(load("while m+1+dist[d-pos[m]] > k:", "while m+2+dist[d-pos[m]] > k:"))),
 "src kagome test uses v for w": ("reject", lambda: spine(load("tilted += factor[contacts]*w[j]", "tilted += factor[contacts]*v[j]"))),
 "src first-map canonical": ("reject", lambda: direct(load("return min(word.translate(m) for m in maps)", "return word.translate(maps[0])"), "cubic")),
 "src drop last total term": ("reject", lambda: direct(load("total += v[j]\n            targets.append(j)", "total = v[j]\n            targets.append(j)"), T)),
 "src chord symbol reversed": ("reject", lambda: direct(load("delta = pos[j]-pos[i]", "delta = pos[i]-pos[j]"), T)),
}
for nm, (P, Q) in TIGHT.items():
    CASES["tight exact ratio " + nm] = ("accept", lambda nm=nm, P=P, Q=Q: direct(load(), nm, p=P, q=Q))
    CASES["tight ratio - 1e-20 " + nm] = ("reject", lambda nm=nm, P=P, Q=Q: direct(load(), nm, p=P*10**20-Q, q=Q*10**20))
CASES["tight exact ratio honeycomb+weighted"] = ("accept", lambda: spine(load(), {"p": 3920013443, "q": 2095581501}, {"P": 4945950549, "Q": 2709537083}))
CASES["tight - 1e-20 honeycomb"] = ("reject", lambda: spine(load(), {"p": 3920013443*10**20-2095581501, "q": 2095581501*10**20}))
CASES["tight - 1e-20 weighted"] = ("reject", lambda: spine(load(), {}, {"P": 4945950549*10**20-2709537083, "Q": 2709537083*10**20}))

def illegal(kind):
    """Replace the first k-byte mask by one whose first jump is not a lattice chord / drops the tip."""
    e = load(); d = e["spec"](); row = d[T]
    policy = e["read_bytes"](T, ".keep")
    real = e["shorten"]; hit = []
    def spy(h, pos, mask, code, cache):
        if not hit and len(pos) >= 4:
            for j in range(2, len(pos)):
                if pos[j] - pos[0] not in code:
                    hit.append(1); mask = {"chord": 1 | 1 << j, "tip": 2, "range": mask | 1 << len(pos), "prefix": 7}[kind]; break
        return real(h, pos, mask, code, cache)
    e["shorten"] = spy
    e["memory"](T, row, e["vector"](T, row), policy)
for kd in ("chord", "tip", "range", "prefix"):
    CASES["policy mask fault: " + kd] = ("reject", lambda kd=kd: illegal(kd))

def go(label):
    try:
        CASES[label][1]()
        return "accept", ""
    except Exception as ex:
        return "reject", type(ex).__name__ + ": " + str(ex)[:60]

if __name__ == "__main__":
    labels = list(CASES)
    with ProcessPoolExecutor(5) as ex:
        res = list(ex.map(go, labels))
    odd = 0
    for l, (got, why) in zip(labels, res):
        ok = got == CASES[l][0]; odd += not ok
        print("ok  " if ok else "ODD ", l.ljust(42), got, why)
    print("cases", len(labels), "unexpected", odd)
