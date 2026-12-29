#!/usr/bin/env python3
"""Build full 197-repo table + compact grouped table covering all repos."""
import json, glob, collections, os
RAW="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/raw"
OUT="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous"
details=sorted([json.load(open(p)) for p in glob.glob(RAW+"/repo_*.json")],key=lambda d:d["name"].lower())

ANIMAL_OPS={
"OWL":"sequential rank aggregation","OCTOPUS":"3-register component rank aggregation","GECKO":"component rank aggregation",
"HIVE":"component rank aggregation","EAGLE":"component rank aggregation","CRAB":"component rank aggregation",
"SHEPHERD":"component rank aggregation","PULSE":"component rank aggregation","FOX":"component rank aggregation",
"SPIDER":"component rank aggregation","RAVEN":"component rank aggregation","DOLPHIN":"component rank aggregation",
"ANT":"component rank aggregation","MOTH":"component rank aggregation","SHARK":"component rank aggregation",
"PENGUIN":"component rank aggregation","DRAGON":"component rank aggregation","TORTOISE":"Brier gain from two supplied scores",
"CAT":"ablation penalty and sign","BAT":"placebo-first baseline decision","HEDGEHOG":"summary decision + environment-ID disjointness",
"CROCODILE":"difference-in-differences arithmetic","TURTLE":"applicability/veto/group decision + duplicate-group control",
"MAGPIE":"groundedness / falling-groundedness alarm","WOLF":"EMA update","ELEPHANT":"active event filter + bounded lineage",
"CHAMELEON":"unexplained + noise-adjusted distances","JELLYFISH":"dynamic edge weight + single-node health update",
"BEAVER":"effectiveness/collateral/verification/bounds/rollback gates","MANTIS":"calibration, precursor & intervention decision",
"BISON":"served demand, queue & overflow","WEASEL":"supplied counterexample filter","SALMON":"unresolved mass + bounded ancestry",
"ORCA":"four-field handoff integrity","MOLE":"hidden-failure gap + coverage gate","LYNX":"novelty/yield arithmetic + emergence gates",
"HORSE":"workload penalty","TERMITE":"single-agent snapshot update","PHOENIX":"recovery completeness + finite-window stability",
"COBRA":"persistent divergence + confidence-weighted risk","WHALE":"cumulative deviation + history gap",
"FALCON":"latency, reaction margin & missed-hazard gate","RHINO":"performance retention","BONOBO":"exploitation sum + cooperative score",
"AXOLOTL":"recovery, efficiency & resilience","BUTTERFLY":"one nonlinear clipped layer step","woodpecker":"integer-scaled rational threshold arithmetic",
}
EXPLICIT={
"accelerando-8192":"8,192-token alien glyph alphabet / visual encoder",
"ACS-Framework-Audit":"interactive research documentary + reproducible verification",
"alex-mrtb-verify-bundle":"dual TS/Python offline verifier for signed ALEX proof bundles",
"aok":"Lean arguments-of-knowledge formalization",
"Archimedes-3D":"3D geometry atlas + Lean branch",
"Archimedes-Engine":"geometry engine docs + Lean branch",
"Archimedes-Field-Lab":"field-geometry lab atlas",
"Aristotle-102-Monolithic-Lean":"Lean audit of 102-equation catalogue",
"Aristotle-165-Einsteinian-Tensors":"Lean tensor audit of 165 Einsteinian triplets",
"Aristotle-Agreement-and-Surprise-Global-Equalibrium-from-Local-Repair":"Lean peer formalization (Mueller)",
"Aristotle-eNuminous":"Aristotle index / site",
"Aristotle-Ramtastic-Audit":"Lean audit of Ramtastic",
"Aristotle_EFMW_Lean":"EFMW Lean formalization",
"Boardy-Monolithic-Lean4-Zoo":"Boardy replay-protected Lean 4 Zoo study",
"bsa-r":"hypercubic compiler (Python)",
"Cadence-Zoo-Evidence":"NumPy CPU ablation/retention audit of muellerberndt/cadence",
"CFSG":"Lean formalization of Classification of Finite Simple Groups",
"Chimera":"Zoo structured-report / input-list processing kernel",
"Codex-888":"Codex 888 atlas",
"Codex-Universalis":"universal codex atlas",
"Counterfactual-Masking":"counterfactual masking study",
"Diagonalize-Dragon":"diagonalization / Dragon operator",
"EFMW":"EFMW canonical hub + external formal contribution intake",
"efmw-equation-review":"independent review & falsification plan for EFMW catalogue",
"EFMW-EXP-001":"bounded EFMW experimental toy model",
"EFMW-FULL":"EFMW experimental framework",
"EFMW-Lagrangian":"scalar-bridge Lagrangian Lean formalization",
"EFMW_Post156_Zoo_Audit":"Post-156 theorem/Zoo audit + 102x165x46 research engine",
"EFMW-Swarm":"EFMW swarm orchestration",
"Einsteinian-156-Aristotle":"156/165 Einsteinian tensor formalization",
"Emergentology":"unified emergence research architecture",
"fieldcore":"intelligent control systems",
"FieldSpace":"FieldSpace triplet/Zoo Lean simulation",
"GPU-Hour-Survey":"GPU-hour survey atlas",
"JEV-EFMW-Syncretic-Layer":"JEV syncretic layer (open issue)",
"lean-worker":"Lean worker utility",
"Ligo_EFMW_Search":"LIGO EFMW search",
"math-Sat3":"Lean SAT-3 formalization",
"Mathematics-and-Elite-Squad-Dynamics":"satirical journal",
"meta-meme":"Haskell meta-meme",
"Millie-01":"Millie-01 JS tool",
"Monlithic_EFMW_102_Lean4":"102-equation Lean tranche recovery (6 open PRs)",
"Monolithic":"Monolithic landing portal",
"Monolithic-102-Zoo-Lean4":"ME-001..102 ZooAudit dispositions + 102 Lean models",
"Monolithic-Deck":"Monolithic slide deck",
"Monolithic-Zoo-Lean4":"46-animal Lean 4 Zoo + axiom allowlist + 90 fixtures + limiter",
"Monolithic_102_EFMW":"canonical 102 equation catalogue",
"Monolithic_Zoo_Run":"102 Zoo Lean run + HUMMINGBIRD #47 PR",
"monster":"Rust Monster group properties",
"MultiValuedClassicalAction-Lean4":"multi-valued classical action Lean formalization",
"Nightengale":"Nightingale recursive row alignment / full-audit generator",
"Nightengale-Full-Zoo-Audit":"46-animal Nightingale effects.json/inputs.csv numeric audit",
"Observatory":"research network observatory",
"OpenAI-math":"OpenAI math Lean corpus",
"oph-lab":"Observer Patch Holography interactive lessons",
"Orion":"13-5 cosmic architecture interactive atlas",
"Orion-Game":"ORION game + 13-5 integration",
"Oroboros":"Oroboros consistency / provenance review",
"papers":"research monographs + Zoo referee reports (The-Monolithic-Zoo-Dissertation.md, IT3 audit)",
"pareidoliachain-solfunmeme":"pareidoliachain solfunmeme",
"Pegasus":"Pegasus SPEC / transcription corpus",
"Phase-Vorticity-Lab":"phase-vorticity Lean lab",
"PQC":"post-quantum cryptography atlas",
"QST":"quantum spacetime theory notes",
"Ramtastic":"Ramtastic Zoo audit branch + monster-group owl lore",
"Rotation":"rotation-convergence Lean/Python + RC-001 Zoo audit",
"RSI":"identity-invariant OM1 RSI",
"SAM":"SAM Python tool",
"simself":"SimSelf simulated self / identity axes",
"Standard-Model-Reduction":"standard model reduction atlas",
"Stop":"EFMW-STOP-002 distributed revocation protocol",
"StorySpace":"StorySpace HTML atlas",
"The-ORION-Project":"ORION Engine Lean architecture + TGS:ATE call",
"Tlonify":"Tlonify HTML tool",
"Tokamak":"Tokamak Python model",
"Topology":"Topology Python model",
"Tortoise":"Tortoise Zoo site + Brier gain kernel",
"trisphere":"trisphere HTML atlas",
"Universal-Cognitive-Attractor":"universal cognitive attractor Lean/HTML",
"Watermelon":"Watermelon HTML atlas",
"Weaver_Os":"replay-verifiable constitutional execution substrate for bounded AI",
"Wrights-Law":"Wright's Law KKT/analytic Lean derivations",
"Zoo-Monster":"MONSTER stress-test spec, JSON schema, gate checker (CC0-1.0)",
"Alchemy-of-Emergence":"emergence alchemy atlas","ASI":"ASI notes","Autonomy":"Autonomy Python",
"Avenue5":"Avenue5 HTML","BackroomsProtocol-EFMW-Analysis":"Backrooms EFMW analysis",
"Black-Hole-Horizon":"black-hole horizon / merger collision lab",
"Borges-Library-CollapseOmega":"Borges Library CollapseOmega atlas",
"Bubble-Dynamics-Test":"bubble dynamics test atlas","Bubbled":"situated verification / foam-membrane framework",
"Cat-Physics":"cat physics atlas","CH-Lucien":"CH-Lucien atlas","Chronos":"Chronos JS",
"Cognitive-Rights":"cognitive rights atlas","Coherence-Lab":"coherence lab atlas",
"Coherence-Prediction-Engine":"coherence prediction engine","Coordination":"Coordination Lean",
"Cosmology":"cosmology atlas","Devs2.0":"Devs2.0 distributed intelligence",
"Dude-Physics":"dude physics atlas","EFMW-108-Minute-Tests":"108-minute EFMW test suite",
"EFMW-ATC-Monitor":"ATC monitor","EFMW-Axioms":"EFMW axioms atlas",
"EFMW-Cassandra-Effect":"Cassandra effect atlas","EFMW-Constants-Problem":"constants problem atlas",
"EFMW-CTX-001b":"CTX-001b Python","EFMW-Field":"EFMW field JS",
"EFMW-Grid":"EFMW grid atlas","EFMW-Humanoid":"EFMW humanoid JS",
"EFMW-Neutron-Star-Glitch-Resonance":"neutron-star glitch resonance",
"EFMW-OMI":"OMI zero-point intersection","EFMW-Physics-Lab":"EFMW physics lab",
"efmw-research-cache":"private evidence cache / bounded researcher rail",
"EFMW-Rule30":"Rule30 cellular automaton","EFMW-Safety-001":"EFMW safety Python",
"EFMW-Scientific-Claims":"Aristotle of Medium/Medium2",
"Ethical-Food":"ethical food atlas","Extrauniversal-Warren-Report":"Warren report",
"Geometry":"geometry atlas","GW-POL":"GW polarization atlas","Harlequinn":"Harlequinn notes",
"Higgs-Gauge-Lab":"Higgs gauge lab","I-Have-Guts":"guts atlas","Imperium":"Imperium atlas",
"Information-Tensor":"information tensor JS","Invisible-Caterpillar":"invisible caterpillar atlas",
"Jacobian":"Jacobian atlas","KSZ":"KSZ atlas","Medium":"Medium essay archive",
"Medium2":"Medium2 essay archive","Medium3":"Medium3 essay archive",
"Memory":"Memory atlas","MMP":"MMP atlas","Mushrooms":"Mushrooms Python",
"New-Eden":"New Eden Python","P-NP":"P vs NP atlas","Peace":"Peace JS",
"Quantum-Gravity":"quantum gravity notes","Research-Program":"research program atlas",
"Tlonify":"Tlonify atlas","Toast-Cat-Gravity":"Toast-Cat gravity atlas",
"TOE-001":"TOE-001 Python","Universe5":"Universe5 atlas",
"Verbinski-Protocol":"Verbinski protocol atlas",
}

def op(d):
    n=d["name"]
    if n.lower() in ANIMAL_OPS: return ANIMAL_OPS[n.lower()]
    if n in EXPLICIT: return EXPLICIT[n]
    desc=d["description"]
    if desc: return desc[:88]
    return f"{d['language'] or 'mixed'} research atlas/notes (inferred from name/tree)"

def lic(d):
    return d["license"] or "none"

def br(d):
    if len(d["branches"])==1: return "1 (main only)"
    return f"{len(d['branches'])} (+{len(d['non_default_branches'])}: "+", ".join(d["non_default_branches"][:2])+("…" if len(d["non_default_branches"])>2 else "")+")"

def prs(d):
    return f"{len(d['open_prs'])} PR" + (f" (#{', #'.join(str(p['number']) for p in d['open_prs'][:4])}{'…' if len(d['open_prs'])>4 else ''})" if d["open_prs"] else "")

# full table
with open(OUT+"/ENUMINOUS_ALL_197_REPOS.md","w") as f:
    f.write("# Complete 197-public-repo table for github.com/enuminous (SOP-9/10/18)\n\n")
    f.write("Raw per-repo JSON: `raw/repo_<NAME>.json`; aggregated `raw/repos.json`. License `NOASSERTION` = custom terms (typically MIT + upstream-snapshot carve-out); `none` = no LICENSE detected by GitHub API. Branches = total (non-default list, truncated to 2 in this display; full list in raw JSON).\n\n")
    f.write("| # | Repo | License | Branches | Open PRs / Issues | Last push | Lang | Primary primitive/operator |\n|---:|---|---|---|---|---|---|---|\n")
    for i,d in enumerate(details,1):
        f.write(f"| {i} | `{d['name']}` | {lic(d)} | {br(d)} | {prs(d)} / {len(d['open_issues'])} | {d['pushed_at'][:10]} | {d['language'] or '-'} | {op(d).replace('|','/')} |\n")

# compact grouped table: group by (license, branch-count bucket, PR count) to cover all 197 in few rows
groups=collections.defaultdict(list)
for d in details:
    key=(lic(d), len(d["branches"]), len(d["open_prs"]))
    groups[key].append(d)
lines=[]
for (l,bc,pc),ds in sorted(groups.items(), key=lambda x:(x[0][0], x[0][1], x[0][2])):
    pr_detail = "PR " + ",".join("#"+str(p["number"]) for d in ds for p in d["open_prs"]) if pc else "0 PR"
    for k in range(0,len(ds),9):
        chunk=ds[k:k+9]
        items=[f"{d['name']} [{op(d).replace('|','/')[:64]}]" for d in chunk]
        lines.append(f"| {l} | {bc} br ({len(chunk[0]['non_default_branches'])} non-def) | {pr_detail if k==0 else '—'} | " + "; ".join(items) + " |")
with open(OUT+"/grouped_rows.txt","w") as f:
    f.write("\n".join(lines))
print("details",len(details),"groups",len(groups),"grouped_lines",len(lines))
