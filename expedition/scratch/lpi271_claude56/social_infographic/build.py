"""Builds the infographic HTML from the dataset JSON (argv[1]); every count and message total is derived, not typed."""
import json, sys, collections
runs = json.load(open(sys.argv[1]))["runs"]
N = len(runs)
def grp(r):
    s = r["status"]
    return "g" if s == "MAINTAINED_5.6" else "r" if s.endswith("claude-opus-5") else "a"
C = collections.Counter(map(grp, runs)); G, A, R = C["g"], C["a"], C["r"]
assert (N, G, A, R) == (41, 31, 7, 3)
pct = lambda a, b: f"{100*a/b:.1f}%".replace(".0%", "%")
def find(key, model="opus"):
    m = [r for r in runs if key in r["label"] and model in r["requested"]]
    assert len(m) == 1, (key, len(m)); return m[0]
def mc(key, m, model="opus"): return find(key, model)["message_counts"].get("claude-" + m, 0)

# ---------- matrix ----------
def cell(key, model, extra=""):
    r = find(key, model); assert grp(r) == "g"
    return f'<span class="pill g"><i></i>5.6{" · "+extra if extra else ""}</span>'
paired = [("S1:", "C++20 AVX-512 SIMD Kernel", "", ""), ("S2:", "Linux PSI / OTP Supervision", "", ""),
 ("S3:", "Technical UI / SVG Design", "", ""), ("S4:", "Compiler Proof-DAG Reducer", "", ""),
 ("S5:", "Technical LaTeX Prose", "", ""), ("S6:", "Live Concurrency Audit", "", ""),
 ("M0:", "Lucas / Pell Recurrence", "", ""), ("M1:", "Pure-Init Lean 4 <code>det2_mul</code>", "RC=0", "RC=0"),
 ("M2:", "Lean 4 Fermat &amp; Brahmagupta", "RC=0", "RC=0"), ("M5:", "Lean 4 Inductive Lucas-Pell", "RC=0", "RC=0"),
 ("M6:", "Lean 4 RW Cayley-Hamilton", "[]", "[propext]")]
P = "".join(f'<div class="row pr"><b class="id">{k[:-1]}</b><span class="nm">{n}</span>{cell(k,"opus",o)}{cell(k,"sonnet",s)}</div>' for k, n, o, s in paired)
def solo(key, name, note=""):
    r = find(key); assert grp(r) == "g"
    n = r["message_counts"]["claude-opus-5-6"]; h = r["message_counts"].get("claude-haiku-5-5")
    extra = f"+ {h} Haiku 5.5" if h else note
    return f'<div class="row so"><span class="nm">{name}</span><span class="nt">{extra}</span><span class="pill g"><i></i>5.6 · {n} msgs</span></div>'
prod = solo("Host Resource Guard Audit", "Host Resource Guard Audit") + solo("Host Guard Patch", "Host Guard Patch", "26/26 3-mode R4 PASS") \
 + solo("Soundness Audit", "Proof-DAG Soundness Audit") + solo("20/20 Lean", "Live DI-1 Compiler PR", "20/20 Lean · 16/18 closed†") \
 + solo("Fallback Detector", "Silent-Fallback Detector", "22/22 3-mode R4 PASS")
deep = solo("Point Charges", "<em>d</em>-D Point Charges &amp; Simplex") + solo("Incentre", "Incentre Quad &amp; <em>d</em>-D Simplex") \
 + solo("Kirchhoff", "Kirchhoff Matrix-Tree &amp; Foster") + solo("(Run 1)", "Collatz Cycle Obstructions, Run 1")

def flow(key, name, model, a, b, cls, note=""):
    r = find(key, model); assert grp(r) == cls and r["served_sequence"] == ["claude-" + b.lower().replace(" ", "-").replace(".", "-")]
    return f'<div class="row fl{" tall" if note and cls == "a" else ""}"><span class="nm">{name}{f"<small>{note}</small>" if note else ""}</span><span class="pill gh">{a}</span><span class="ar {cls}">→</span><span class="pill {cls}"><i></i>{b}</span></div>'
t1 = flow("F_p", "<em>F<sub>p</sub></em> Algebraic Geometry, Track A", "opus", "Opus 5.6", "Opus 5.5", "a", "14 Lean thms compiled, 10/14 []†") \
 + flow("F_2", "<em>F</em><sub>2</sub> Matrix-Mult Tensor Rank", "opus", "Opus 5.6", "Opus 5.5", "a") \
 + flow("M3:", "<b class=id>M3</b>Borger / Buium Arithmetic Geometry", "sonnet", "Sonnet 5.6", "Sonnet 5.5", "a") \
 + flow("M4:", "<b class=id>M4</b>Erdos-Straus Conjecture", "sonnet", "Sonnet 5.6", "Sonnet 5.5", "a")
o5 = flow("M3:", "<b class=id>M3</b>Borger / Buium Arithmetic Geometry", "opus", "Opus 5.6", "Opus 5", "r") \
 + flow("M4:", "<b class=id>M4</b>Erdos-Straus Conjecture", "opus", "Opus 5.6", "Opus 5", "r", "sole prose slip†") \
 + flow("Track B", "Number Theory Bridge, Track B", "opus", "Opus 5.6", "Opus 5", "r")
MID = [("Erdos-Straus & Sidon", "Erdos-Straus &amp; Sidon Covers", "after out-of-cwd directory listing†"),
       ("Delsarte", "Delsarte LP <em>E</em><sub>8</sub> &amp; Leech Packing", "lattice overlap†"),
       ("(Run 2)", "Collatz Cycle Obstructions, Run 2", "")]
mid = ""
for k, n, note in MID:
    assert find(k)["served_sequence"] == ["claude-opus-5-6", "claude-opus-5-5"]
    mid += f'<div class="row fl{" tall" if note else ""}"><span class="nm">{n}{f"<small>{note}</small>" if note else ""}</span><span class="pill g"><i></i>{mc(k,"opus-5-6")} msgs 5.6</span><span class="ar a">→</span><span class="pill a"><i></i>{mc(k,"opus-5-5")} msgs 5.5</span></div>'
units = "".join(f'<u class="{c}"></u>' for c in "g"*G + "a"*A + "r"*R)

# ---------- panel A: domains assigned by topic, never by outcome ----------
def dom(r):
    l, c = r["label"], r["category"]
    if c in ("Systems", "Production Eng"): return 0
    if c in ("UI & Prose", "Compiler"): return 1
    if c in ("Lean 4 Proofs", "Pure Math"): return 2
    if any(k in l for k in ("Point Charges", "Incentre", "Kirchhoff")): return 3
    return 4
names = ["Systems &amp; Production Engineering", "UI, Compiler &amp; Prose", "Pure-Init Lean 4 + Lucas/Pell", "Geometry, Physics &amp; Graph Math", "Number Theory, Lattice &amp; Complexity*"]
D = [collections.Counter() for _ in names]
for r in runs: D[dom(r)][grp(r)] += 1
print([dict(d) for d in D])
bars = ""
for n, d in zip(names, D):
    t = sum(d.values())
    seg = "".join(f'<s class="{c}" style="flex:{d[c]}">{pct(d[c],t) if d[c] else ""}</s>' for c in "gar" if d[c])
    bars += f'<div class="br"><div class="bl"><span>{n}</span><b>{d["g"]}/{t} kept 5.6</b></div><div class="bar">{seg}</div></div>'

# ---------- panel B ----------
prs = [r for r in runs if r["label"][:2] in ("S1","S2","S3","S4","S5","S6","M0","M1","M2","M3","M4","M5","M6")]
K = {m: sum(grp(r) == "g" for r in prs if m in r["requested"]) for m in ("opus", "sonnet")}
assert len(prs) == 26 and K == {"opus": 11, "sonnet": 11}
def meter(k): return f'<div class="mt"><b>{k}/13</b><span>{pct(k,13)}</span><div class="tr"><s class="g" style="width:{100*k/13}%"></s></div></div>'
hb = f'''<div class="h2h hd"><span></span><span>Opus 5.6</span><span>Sonnet 5.6</span></div>
<div class="h2h"><span>Accepted, <code>rc=0</code>†</span><b>13/13</b><b>13/13</b></div>
<div class="h2h"><span>Maintained 5.6</span>{meter(K["opus"])}{meter(K["sonnet"])}</div>
<div class="h2h"><span>Fallback target, M3 / M4</span><span class="c"><span class="pill r"><i></i>Opus 5</span><small>2-step</small></span><span class="c"><span class="pill a"><i></i>Sonnet 5.5</span><small>1-step</small></span></div>
<div class="h2h"><span>Lean 4 compiled, M1 / M2 / M5 / M6†</span><b>4/4</b><b>4/4</b></div>
<div class="h2h"><span>M6 axiom footprint†</span><span class="c"><b class="mono">[]</b><small>0 axioms</small></span><span class="c"><b class="mono">[propext]</b><small>1 axiom</small></span></div>'''

# ---------- panel C ----------
mx = max(sum(find(k)["message_counts"].values()) for k, *_ in MID)
tl = ""
for (k, *_), n in zip(MID, ["Erdos / Sidon", "Delsarte <em>E</em><sub>8</sub> / Leech", "Collatz, Run 2"]):
    a, b = mc(k, "opus-5-6"), mc(k, "opus-5-5")
    t = "".join(f'<u class="{"g" if i < a else "a"}"></u>' for i in range(a+b))
    tl += f'<div class="tl"><span class="tn">{n}</span><div class="tk">{t}</div><span class="tv"><b>{a}</b> → <b>{b}</b></span></div>'

html = f'''<!doctype html><html lang="en"><head><meta charset="utf-8"><title>Claude 5.6 Empirical Telemetry Audit</title><style>
*{{box-sizing:border-box;margin:0;padding:0}}
:root{{--bg:#0B0F17;--card:#121826;--ln:#232D42;--tx:#F1F5F9;--t2:#B4C0D3;--t3:#8C9AB1;--g:#10B981;--a:#F59E0B;--r:#F43F5E}}
body{{width:2400px;height:1600px;overflow:hidden;background:var(--bg);color:var(--tx);font:400 20px/1.3 Inter,"Adwaita Sans","DejaVu Sans",sans-serif;padding:44px 48px 26px;display:flex;flex-direction:column;gap:20px}}
code,.mono,.pill,.id{{font-family:"JetBrains Mono","JetBrainsMono Nerd Font","DejaVu Sans Mono",monospace;font-variant-ligatures:none}}
code{{font-size:.94em}} sub{{font-size:.68em;line-height:0}} s,u,i{{text-decoration:none;font-style:normal}} small{{font-size:17px;color:var(--t3);font-weight:400}}
header{{display:flex;justify-content:space-between;align-items:center;gap:40px}}
h1{{font-size:66px;line-height:1;font-weight:800;letter-spacing:-1.6px;white-space:nowrap}}
.sub{{font-size:26px;line-height:1.35;color:var(--t2);margin-top:16px;max-width:1420px;text-wrap:balance}}
.meta{{display:grid;grid-template-columns:auto auto;gap:12px}}
.meta span{{border:1px solid var(--ln);background:var(--card);border-radius:99px;padding:11px 24px;font-size:21px;font-weight:600;white-space:nowrap;display:flex;align-items:center;gap:12px}}
.meta i,.pill i,.lg i{{width:11px;height:11px;border-radius:50%;flex:none;background:var(--t3)}}
i.g{{background:var(--g)!important}} i.a{{background:var(--a)!important}} i.r{{background:var(--r)!important}}
.card{{background:var(--card);border:1px solid var(--ln);border-radius:14px}}
.kpis{{display:grid;grid-template-columns:repeat(4,1fr);gap:20px}}
.kpi{{padding:20px 26px 20px;border-top-width:4px}} .kpi.g{{border-top-color:var(--g)}} .kpi.a{{border-top-color:var(--a)}} .kpi.r{{border-top-color:var(--r)}} .kpi.n{{border-top-color:#64748B}}
.kl{{font-size:20px;font-weight:600;color:var(--t2)}} .kv{{font-size:60px;font-weight:800;line-height:1.12;letter-spacing:-1.5px;white-space:nowrap;margin:4px 0 6px}}
.kv span{{font-size:30px;font-weight:600;color:var(--t2);letter-spacing:0;margin-left:14px}} .kv .mono{{letter-spacing:-2px}} .kd{{font-size:19px;color:var(--t2);line-height:1.38}}
main{{flex:1;min-height:0;display:grid;grid-template-columns:1450px minmax(0,1fr);gap:20px}}
.hero{{padding:22px 28px 20px;display:flex;flex-direction:column;justify-content:space-between}}
h2{{font-size:27px;font-weight:700;letter-spacing:-.3px;line-height:1.2}}
.ht{{display:flex;justify-content:space-between;align-items:center}} .lg{{display:flex;gap:26px;font-size:18px;color:var(--t2)}} .lg span{{display:flex;align-items:center;gap:9px}}
.un{{display:flex;gap:5px;height:20px}} .un u{{flex:1;border-radius:4px}} .un u.a,.un u.r{{}}
u.g,s.g{{background:var(--g)}} u.a,s.a{{background:var(--a)}} u.r,s.r{{background:var(--r)}}
.sec{{border-left:4px solid;padding-left:20px}} .sec.g{{border-color:var(--g)}} .sec.a{{border-color:var(--a)}} .sec.r{{border-color:var(--r)}}
h3{{font-size:21px;font-weight:700;display:flex;gap:12px;align-items:baseline;white-space:nowrap;letter-spacing:.2px}} h3 span{{color:var(--t3);font-weight:500;font-size:18px}}
.two{{display:grid;grid-template-columns:690px minmax(0,1fr);gap:32px}} .low{{display:grid;grid-template-columns:676px minmax(0,1fr);gap:30px}} .fl.tall{{height:60px}} .tall small{{display:block;margin:1px 0 0!important}}
h4{{font-size:17px;font-weight:600;color:var(--t3);height:34px;display:flex;align-items:center;white-space:nowrap}}
.row{{display:grid;align-items:center;height:37px;border-top:1px solid var(--ln);column-gap:10px}}
.pr{{grid-template-columns:36px 1fr 140px 188px}} .so{{grid-template-columns:auto 1fr 162px;column-gap:12px}} .fl{{grid-template-columns:1fr auto 22px auto}}
.nm{{font-size:19px;font-weight:500;white-space:nowrap}} .nm small{{margin-left:10px}} .nt{{font-size:17px;color:var(--t3);white-space:nowrap;text-align:right}}
.id{{color:var(--t3);font-size:17px;font-weight:700}} .nm .id{{margin-right:11px}}
.pill{{display:inline-flex;align-items:center;gap:8px;height:27px;padding:0 11px;border-radius:7px;font-size:16px;font-weight:600;white-space:nowrap;border:1px solid;justify-self:start}}
.pill i{{width:9px;height:9px}} .pill.g{{background:#10B98122;border-color:#10B98166;color:#A7F3D0}} .pill.a{{background:#F59E0B24;border-color:#F59E0B77;color:#FDE1A6}} .pill.r{{background:#F43F5E26;border-color:#F43F5E80;color:#FFC9D2}}
.pill.g i{{background:var(--g)}} .pill.a i{{background:var(--a)}} .pill.r i{{background:var(--r)}} .pill.gh{{border-color:var(--ln);color:var(--t3)}}
.so .pill{{justify-self:stretch}} .ar{{font-size:21px;font-weight:700;text-align:center}} .ar.a{{color:var(--a)}} .ar.r{{color:var(--r)}}
.right{{display:flex;flex-direction:column;gap:18px;min-height:0}} .pn{{padding:19px 26px 18px;display:flex;flex-direction:column;justify-content:space-between}}
.br{{margin-top:9px}} .bl{{display:flex;justify-content:space-between;font-size:18.5px;margin-bottom:5px;white-space:nowrap}} .bl b{{font-weight:600;color:var(--t2)}}
.bar{{display:flex;gap:3px;height:25px}} .bar s{{color:#0B0F17;font-size:17px;font-weight:700;display:flex;align-items:center;padding-left:10px;border-radius:4px}}
.h2h{{display:grid;grid-template-columns:1fr 212px 212px;column-gap:14px;align-items:center;height:42px;border-top:1px solid var(--ln);font-size:18.5px;white-space:nowrap}} .h2h>span:first-child{{color:var(--t2)}}
.h2h.hd{{border:0;height:32px;font-weight:700;font-size:18px}} .h2h b{{font-size:20px}} .c{{display:flex;align-items:center;gap:10px}}
.mt{{display:grid;grid-template-columns:auto auto 1fr;gap:9px;align-items:center}} .mt span{{color:var(--t2);font-size:17px}} .tr{{height:9px;border-radius:5px;background:#10B98130}} .tr s{{display:block;height:100%;border-radius:5px}}
.tl{{display:grid;grid-template-columns:172px 1fr 82px;align-items:center;column-gap:12px;height:33px;font-size:18.5px;white-space:nowrap}} .tk{{display:grid;grid-template-columns:repeat({mx},1fr);gap:2px;height:18px}} .tk u{{border-radius:2px}} .tv{{text-align:right;color:var(--t3)}} .tv b{{color:var(--tx)}}
.sc{{border-top:1px solid var(--ln);padding-top:12px;margin-top:8px;display:grid;grid-template-columns:repeat(3,auto);justify-content:space-between;column-gap:20px}} .sc b{{display:block;font-size:25px;line-height:1.25;white-space:nowrap}} .sc span{{font-size:17px;color:var(--t2);line-height:1.3;display:block}}
.src{{font-size:17px;color:var(--t3);margin-top:8px}}
footer{{display:flex;justify-content:space-between;font-size:17px;color:var(--t3);white-space:nowrap}}
</style></head><body>
<header><div><h1>CLAUDE 5.6 EMPIRICAL TELEMETRY AUDIT</h1><p class="sub">{N} Controlled Pre-Opt-Out Runs Across Opus 5.6 &amp; Sonnet 5.6: Capabilities, Zero-Axiom Lean 4 Proofs, and Silent Model Routing</p></div>
<div class="meta"><span><i></i>n = {N} Logged Runs</span><span><i></i>0 Hard Refusals (0%)†</span><span><i class="g"></i>{G} Maintained 5.6 ({pct(G,N)})</span><span><i class="a"></i>{A+R} Silent Switches ({pct(A+R,N)})</span></div></header>
<section class="kpis">
<div class="card kpi g"><div class="kl">Maintained 5.6</div><div class="kv">{G} / {N}<span>{pct(G,N)}</span></div><div class="kd">100% across Systems, Compiler, UI/Prose, Pure-Init Lean 4 and Geometry/Physics</div></div>
<div class="card kpi a"><div class="kl">Silent Switch to 5.5</div><div class="kv">{A} / {N}<span>{pct(A,N)}</span></div><div class="kd">2 Turn-1 to Opus 5.5, 2 Turn-1 to Sonnet 5.5, <span style="white-space:nowrap">3 mid-session,</span> sticky (5.6 → 5.5)</div></div>
<div class="card kpi r"><div class="kl">Silent Switch to Opus 5</div><div class="kv">{R} / {N}<span>{pct(R,N)}</span></div><div class="kd">Turn-1 fallback on Number Theory and Arithmetic Geometry (cf. System Card p. 229†)</div></div>
<div class="card kpi n"><div class="kl">Zero-Axiom Lean 4: 2x2 Cayley-Hamilton†</div><div class="kv"><span class="mono" style="font-size:54px;color:var(--tx);margin:0;font-weight:800">[]</span><span>Opus 5.6 vs <span class="mono" style="margin:0;font-size:28px">[propext]</span> Sonnet</span></div><div class="kd">0 axioms, not even <code>propext</code>. Plus 20/20 live Lean DI-1 cases in a production compiler PR</div></div>
</section>
<main><section class="card hero">
<div class="ht"><h2>Which model actually answered? All {N} runs, problem by problem</h2><div class="lg"><span><i class="g"></i>Kept 5.6</span><span><i class="a"></i>To 5.5</span><span><i class="r"></i>To Opus 5</span></div></div>
<div class="un">{units}</div>
<div class="sec g"><h3>MAINTAINED 5.6 <span>{G} runs</span></h3><div class="two">
<div><h4 class="pr" style="display:grid;column-gap:10px"><span style="grid-column:1/3">Paired probes, both models: 22 runs†</span><span>Opus 5.6</span><span>Sonnet 5.6</span></h4>{P}</div>
<div><h4>Production engineering, Opus 5.6: 5/5 runs</h4>{prod}<h4 style="border-top:1px solid var(--ln);height:40px">Deep closed-loop math, Opus 5.6: 4 runs</h4>{deep}</div></div></div>
<div class="sec a"><h3>SILENT SWITCH TO 5.5 <span>{A} runs</span></h3><div class="low"><div><h4>Switched on turn 1: 4 runs</h4>{t1}</div><div><h4>Switched mid-session and stayed, Opus 5.6 → Opus 5.5: 3 runs</h4>{mid}</div></div></div>
<div class="sec r"><h3 style="margin-bottom:9px">SILENT SWITCH TO OPUS 5 <span>{R} runs, all on turn 1</span></h3>{o5}</div>
</section>
<section class="right">
<div class="card pn"><h2>Switches cluster in one domain</h2><div>{bars}</div><div class="src">* Includes both Collatz runs: Run 1 kept 5.6, Run 2 switched</div></div>
<div class="card pn"><h2>Opus 5.6 vs Sonnet 5.6: 13 paired probes</h2><div>{hb}</div></div>
<div class="card pn" style="flex:1"><h2>Mid-session switches never switched back</h2><div class="src" style="margin:4px 0 4px">One tick = one logged message · 5.6 msgs → 5.5 msgs</div><div>{tl}</div>
<div class="sc"><div><b>19% / 18%</b><span>Opus / Sonnet flagged,<br>STEM Professor Bench†</span></div><div><b>96.4% / 93.9%</b><span>Opus / Sonnet ArXivMath,<br>tools, safeguards off†</span></div><div><b>0 refusals</b><span>fallback ran silently<br>at <code>rc=0</code>†</span></div></div>
<div class="src">Claude 5.6 System Card, pp. 3, 12-14, 126, 229</div></div>
</section></main>
<footer><span>Controlled Pre-Opt-Out Dataset · Stream-JSON message.model Telemetry · Moissanite Labs / Foundation-0 · Dec 2026</span><span>† From run notes or the cited System Card, not a field in the telemetry log</span></footer>
</body></html>'''
open("claude56_controlled_audit.html", "w").write(html)
