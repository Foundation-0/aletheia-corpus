#!/usr/bin/env python3
"""LPI-298 Pass 3: compile already-harvested data into final sweep inventory.
ZERO network. Works strictly from local files + frontier_portals.md."""
import json, re, hashlib
from pathlib import Path

WD = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi298_recent_math_solves")
PORTALS = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md")

# ---------- 1. Build portalled baseline ----------
baseline = json.load(open(WD / "raw2/dedup_baseline.json"))
portalled_arxiv = {a.lower().rstrip("v0123456789") for a in baseline["arxiv"]}
portalled_arxiv |= {a.lower() for a in baseline["arxiv"]}
portalled_repos = {r.lower() for r in baseline["repos"]}
portalled_erdos = {str(e) for e in baseline["erdos"]}

ptext = PORTALS.read_text(errors="replace")
# arXiv IDs mentioned anywhere in portals (case-insensitive, strip version)
for m in re.finditer(r"(?i)(?:arxiv[:/\s]*)?(\d{4}\.\d{4,5})(?:v\d+)?", ptext):
    portalled_arxiv.add(m.group(1).lower())
# GitHub owner/repo pairs
for m in re.finditer(r"(?i)github\.com/([A-Za-z0-9_.-]+)/([A-Za-z0-9_.-]+)", ptext):
    portalled_repos.add(f"{m.group(1)}/{m.group(2)}".lower())
# Erdos problem numbers referenced in portals
for m in re.finditer(r"(?i)erd[oö]s?\s*(?:problem|#|no\.?|number)?\s*#?\s*(\d{1,5})", ptext):
    portalled_erdos.add(m.group(1))

ACTIVE_TARGETS = {"49","147","223","308","361","465","478","579","616","642","724","908","1060","1094"}

def arxiv_portalled(aid):
    return aid.lower() in portalled_arxiv

def repo_portalled(repo):
    return repo.lower() in portalled_repos

def erdos_portalled(num):
    return str(num) in portalled_erdos

items = []  # each: dict(id, source, date, title, url, tier, status_tag, erdos_collision, pillar_bridge)
seen = set()

def add(id_, source, date, title, url, tier, status, erdos_col, bridge, key=None):
    k = key or (id_.lower(), source)
    if k in seen:
        return False
    seen.add(k)
    items.append(dict(id=id_, source=source, date=date, title=title, url=url,
                      tier=tier, status_tag=status, erdos_collision=erdos_col,
                      pillar_bridge=bridge))
    return True

# ---------- 2. Parse synth_out.txt (48 arXiv strong-match) ----------
P0_ARXIV = {
    "2612.33126": ("P0", "Vojta geometric height inequality curvature proof — direct height/GCD pillar convergence", "pure_math_formal"),
    "2612.27652": ("P0", "Classical proof of Vojta for blowups of abelian surfaces + Silverman GCD conjecture for elliptic divisibility sequences", "pure_math_formal"),
    "2612.32282": ("P0", "Certified proof of Kalai's 3^d conjecture in dimension five", "pure_math_formal"),
    "2612.33470": ("P0", "Proof of the Borodin-Kostochka conjecture (graph coloring)", "pure_math_formal"),
    "2612.34365": ("P0", "Short proof of Erdos Problem #550", "pure_math_formal"),
    "2612.33441": ("P0", "Erdos-Nesetril conjecture for max degree four", "pure_math_formal"),
    "2612.35433": ("P0", "Simple proof of the fractal uncertainty principle over R^d — bridges to fractals/DSI portal", "physical_engineering"),
    "2612.34910": ("P0", "Proof of Frankl's k-Sperner conjectures with bounded unions", "pure_math_formal"),
    "2612.33393": ("P0", "Proof of Lev's conjecture on distinct partial sums of random orderings", "pure_math_formal"),
    "2612.33339": ("P0", "Proof of the Bollobas-Leader conjecture on subsequence sums", "pure_math_formal"),
    "2612.32313": ("P0", "Proof of Graver's maximality conjecture", "pure_math_formal"),
    "2612.28601": ("P0", "Analytic proof of Iitaka subadditivity via Hodge line bundle positivity", "pure_math_formal"),
    "2612.31285": ("P0", "Counterexample: stable rank conjecture of Rognes is false", "pure_math_formal"),
}
P1_ARXIV = {
    "2612.34546": "Counterexample to the mass-Hom bound conjecture",
    "2612.33754": "Counterexamples to the Artinian Berger conjecture in char zero",
    "2612.28467": "Two counterexamples to Exel's Effros-Hahn conjecture",
    "2612.26560": "Kuznetsov's conjecture on jumping lines for V5: counterexamples",
    "2612.25632": "Proof of Loewner-Titus conjecture for real homogeneous binary forms",
    "2612.34732": "Sharp bound on palindromic length of factors and binary extremal words",
    "2612.33488": "Odd prime labelings of Cartesian products; proof of Carter-Fox conjecture",
    "2612.33471": "Proof of refined decomposition conjecture for alternating sign matrices",
    "2612.32930": "Regular bipartite counterexamples to Zaker's Grundy number conjecture",
    "2612.32679": "Proof of an Alder-type partition conjecture of Andrews",
    "2612.35520": "New lower bounds for the parity of multipartitions",
    "2612.31205": "Counterexamples to the girth conjecture for stepwise transmission irregular graphs",
    "2612.30944": "Proof of the Weak Roberson Conjecture (oddomorphing a vortex)",
    "2612.30807": "Short proof of the cycle-clique Ramsey conjecture",
    "2612.30228": "Counterexample to the Fomin-Kirillov nonnegativity conjecture",
    "2612.30023": "Fixed point proof of the Directed Grid Theorem",
    "2612.29989": "Erdos-Nesetril conjecture for graphs of large maximum degree",
    "2612.34634": "The Elementary Type Conjecture is True",
    "2612.27021": "A solution to the Haar measure problem",
    "2612.24539": "An odd-order counterexample to supermonomiality",
    "2612.24914": "Resolution of two conjectures of Babai (strongly regular graphs)",
    "2612.32525": "Convex counterexample to the Barker-Larman problem in dimension 4",
    "2612.29265": "A solution to Dar's conjecture",
    "2612.27953": "Complete resolution of Winter's flag-volume equality conjecture",
    "2612.23622": "Proof of the Codenotti-Santos conjecture on the 3D flatness constant",
    "2612.33466": "Lean proofs of two generalizations of the Brocard-Ramanujan conjecture",
    "2612.32204": "Proofs of two conjectural q-generalizations of Van Hamme's supercongruence",
    "2612.26449": "A Lean proof of the Brocard-Ramanujan conjecture",
    "2612.26206": "A conjecture of Erdos on products of terms in arithmetic progression",
    "2612.35135": "Untwisting Dotsenko's twisted de Rham proof of the rational hit conjecture",
    "2612.32849": "Entropy functions on 2D faces of polymatroidal region of degree four, Part III",
}
P2_ARXIV = {
    "2612.25640": ("UNVERIFIED_CLAIM/NEEDS_SCREEN", "Claimed proof of the Twin Prime Conjecture — crackpot-pattern preprint, unverified (Law 4)"),
    "2612.28537": ("UNVERIFIED_CLAIM/NEEDS_SCREEN", "Claimed 'proof of DAO' — unverified preprint claim"),
    "2612.28560": ("UNVERIFIED_CLAIM/NEEDS_SCREEN", "Claimed alternative proofs of Artin holomorphy and extended RH — extraordinary claim, unverified"),
    "2612.23930": ("UNVERIFIED_CLAIM/NEEDS_SCREEN", "Claimed optical resolution of Bartnik's cosmological splitting conjecture — unverified"),
}

synth = (WD / "synth_out.txt").read_text()
for line in synth.splitlines():
    m = re.match(r"\s+(2612\.\d{4,5}) \| math \| (\d+ \w+ \d+) \| (.+)", line)
    if not m:
        continue
    aid, date, title = m.group(1), m.group(2), m.group(3).strip()
    if arxiv_portalled(aid):
        continue  # already portalled
    url = f"https://arxiv.org/abs/{aid}"
    if aid in P0_ARXIV:
        tier, desc, bridge = P0_ARXIV[aid]
        erdos_col = "#550" if aid == "2612.34365" else ("#550-adjacent (Erdos-Nesetril)" if "33441" in aid or "29989" in aid else "")
        add(aid, "arxiv", date, title, url, "P0", "PREPRINT_SOLVE", erdos_col, f"{bridge}: {desc}")
    elif aid in P1_ARXIV:
        add(aid, "arxiv", date, title, url, "P1", "PREPRINT_SOLVE", "", P1_ARXIV[aid])
    elif aid in P2_ARXIV:
        tag, desc = P2_ARXIV[aid]
        add(aid, "arxiv", date, title, url, "P2", tag, "", desc)
    else:
        add(aid, "arxiv", date, title, url, "P2", "PREPRINT_TRACKED", "", "Tracked; lower priority")

# ---------- 3. Parse sweep2_out.txt GitHub repos ----------
sweep2 = (WD / "sweep2_out.txt").read_text()

# High-signal GitHub repos -> tier mapping
GH_TIERS = {
    "methuku-git-hub/erdos-nesetril-lean": ("P0", "Lean formalization of Erdos-Nesetril for large Delta (Garcia-Lidicky-Methuku) — pairs with arXiv 2612.29989/2612.33441", "pure_math_formal"),
    "n33levo/big-line-big-clique-lean": ("P0", "Neel Sarkar's Lean 4 proof solving the big-line-big-clique conjecture via projective rigidity", "pure_math_formal"),
    "theckl/nagataconjecture": ("P0", "Lean formalization of OpenAI's proof of Nagata's conjecture", "pure_math_formal"),
    "fireflysentinel/bost-conjecture": ("P0", "Claimed proof of the Bost conjecture with Lean formalization — needs verification screen", "verification_swarm"),
    "xiaruizhan/bellissard": ("P1", "Lean 4 formalization accompanying proof of Bellissard's dimension conjecture", "pure_math_formal"),
    "methuku-git-hub/vu-list-coloring": ("P1", "Lean formalization of proof of Vu's conjecture (2002) on list coloring", "pure_math_formal"),
    "ico-nle/weighted-bernoulli-sums": ("P1", "Proof of the Milojevic-Sudakov conjecture on weighted Bernoulli sums", "pure_math_formal"),
    "silverdavi/lonely-runner": ("P1", "Proofs + Lean formalizations for lonely runner conjecture up to 18 runners", "pure_math_formal"),
    "clnudt/a_leaf_condition_for_bukh_conlon_conjecture": ("P1", "Proof of Bukh-Conlon conjecture for balanced leaf-rooted trees", "pure_math_formal"),
    "jsli-xili/matching-mimicking-networks": ("P1", "Proof of polynomial-size existence conjecture for matching-mimicking networks", "pure_math_formal"),
    "ctnyanya/invariant-spanning-trees": ("P1", "Settles 2026 conjecture on invariant spanning trees (false n=5, true n>=6)", "pure_math_formal"),
    "spicytrading/poincare-core": ("P2", "Claimed Lean 4 proof of topological Poincare conjecture (498 files) — extraordinary claim, UNVERIFIED", "verification_swarm"),
    "lsernau/abc-lean": ("P2", "Claimed Lean 4 proof of ABC conjecture — already flagged DUP in sweep; UNVERIFIED_CLAIM", "verification_swarm"),
    "lsernau/grh-lean": ("P2", "Claimed short Lean 4 proof of GRH — UNVERIFIED_CLAIM/NEEDS_SCREEN", "verification_swarm"),
    "0thernes/erdos-142-battlespace-campaign-v65": ("P2", "Zero-Mathlib Lean certification suite for Erdos #142 (high-volume automated campaign; track, low trust)", "verification_swarm"),
    "0thernes/erdos-142-battlespace-campaign-v64": ("P2", "Earlier v64 of Erdos #142 campaign", "verification_swarm"),
    "javilop/erdos-616-local-transversals": ("P0", "PARTIAL results on ACTIVE TARGET Erdos #616: transversal bound + dense-core theorem with Lean proof — direct collision with active target!", "pure_math_formal"),
    "javilop/erdos-1154-hausdorff-dimension": ("P1", "Erdos #1154: model with no real subring of intermediate Hausdorff dimension", "pure_math_formal"),
    "javilop/erdos-739-chromatic-interpolation": ("P2", "Erdos #739: proposed relative consistency proof (conditional, partial)", "pure_math_formal"),
    "javilop/erdos-719-packing-bound": ("P2", "Erdos #719 partial result: sqrt(k log k) saving for integral face covers", "pure_math_formal"),
    "javilop/erdos-503-isosceles": ("P2", "Erdos #503 partial: quadratic obstruction for two-distance sets", "pure_math_formal"),
    "jrusakie/erdos-1073": ("P1", "Erdos #1073: x/log x upper bound for A(x), exact values to 10^14, Lean 4", "pure_math_formal"),
    "jrusakie/erdos-278": ("P1", "Erdos #278: covered densities for prescribed moduli, Lean 4 proofs", "pure_math_formal"),
    "ivaj1/erdos-629-lower-bounds": ("P1", "Erdos #629: explicit lower bounds for least non-k-choosable bipartite graph, Lean 4", "pure_math_formal"),
    "ivaj1/erdos-876-reciprocal-sum": ("P1", "Erdos #876: infinite sum-free set with reciprocal sum > 2.0665, Lean 4 verified", "pure_math_formal"),
    "mmayasaurus/erdos-287-lean": ("P2", "Lean-checked partial results for Erdos #287", "pure_math_formal"),
    "theodoreliu/erdos-1172-lean": ("P1", "Lean 4 proof of Erdos-Rado instance GCH -> omega_2 -> (omega_1+1)^2 (Erdos #1172)", "pure_math_formal"),
    "theodoreliu/erdos-603-lean": ("P1", "Lean 4 proof of Erdos Problem #603 (formal-conjectures statement)", "pure_math_formal"),
    "theodoreliu/erdos-216-lean": ("P1", "Lean 4 proofs of Erdos #216 (Horton 1983) and variants", "pure_math_formal"),
    "nicogarrr/erdos-64-j29-m9": ("P2", "Lean proof excluding nine-edge alternate geodesic in J29 torso (Erdos #64)", "pure_math_formal"),
    "sproutseeds/sunflower-857-verification": ("P2", "Palomar verification of published Lean companion for Erdos #857", "verification_swarm"),
    "ethan-prog-netizen/erdos-404-progress": ("P1", "Lean 4 formalization of Erdos #404 Parts I-III: unconditional zero measure", "pure_math_formal"),
    "rolottr/erdos-394-factorial-gap": ("P2", "Erdos #394: factorial-gap property decided for n <= 17", "pure_math_formal"),
    "nik190799/math-proofs": ("P2", "Erdos #336: exact values h(r) for r=4..11, Lean", "pure_math_formal"),
    "danielp-clario/erdos-1052-h4": ("P2", "Independently replayed Lean certificate for H4 subcase of Erdos #1052", "verification_swarm"),
    "jboss925/erdos-problems": ("P2", "Lean 4 formalizations and frontier research on open Erdos problems (aggregate)", "pure_math_formal"),
    "projectthreefold/es34-independent-build": ("P1", "Independent build of Trybushnyi's Lean proof of exponent 3/4 for Erdos-Straus exceptional sets", "verification_swarm"),
    "toskelcalcetin/erdos-lean": ("P2", "Erdos Lean repo (empty description)", "pure_math_formal"),
    "palomararchive/ethn-y--erdos-1153-lean--bbd468916ea4": ("P2", "Palomar archive copy of ethn-y/erdos-1153-lean", "verification_swarm"),
    "alpalbayrak91-boop/erdos-kucuk-degerler": ("P2", "Exact small values + Lean 4 verifications for Erdos problems", "pure_math_formal"),
    "alpargarib/solved-conjectures": ("P2", "Machine-checked Lean 4 proofs of open conjectures (spider 0-rotatability)", "pure_math_formal"),
    "vincentkoc/solved-conjectures": ("P2", "Contributions to Open Math Agents / formal-conjectures / Left to Solve", "pure_math_formal"),
    "frostbyrne/erdos-lean": ("P2", "Machine-checked Lean 4 proofs of solved Erdos problems", "pure_math_formal"),
    "efekamak/solved-conjectures-lean": ("P2", "Lean 4 proofs of four number-theory results", "pure_math_formal"),
    "aarushvan/math-conjectures": ("P2", "Proofs, counterexamples, zero-dependency Lean 4 formalizations (aggregate)", "pure_math_formal"),
    "redlydi/erdos-hajnal-research": ("P2", "Erdos-Hajnal conjecture research: induced C6 proof attempts, counterexamples", "pure_math_formal"),
    "dsillman2000/offendedvotermodelconjectures": ("P2", "Lean formalization of conditional proof of Eichhorn-Hermann-Seiler conjectures", "pure_math_formal"),
    "nijingxing/minimal-triangulations-of-lens-spaces": ("P2", "AI-assisted proposed proof of Matveev-Jaco-Rubinstein conjecture — needs screen", "verification_swarm"),
    "burnycoder/exact-denominator-for-two-rajchgot-statistics": ("P2", "Proof of Conjecture 5.11 (Dugan-Park-Selover) on Rajchgot index permutations", "pure_math_formal"),
    "dumbjack/oeis-conjecture-equivalences-lean4": ("P2", "Zero-sorry Lean 4 equivalences for OEIS A215926/A017...", "pure_math_formal"),
    "jacobalansussman/al-khawwam-lean": ("P2", "Lean 4 decision procedures for Ibn al-Khawwam's problems 26-27 (1277 CE) — historical_heritage bridge", "historical_heritage"),
    "haoruilee/jsp-000328-lean": ("P1", "Lean formalization + proof of JSP-000328 (Brocard-Ramanujan / Erdos #398)", "pure_math_formal"),
    "joshwright22/tcs-conjectures": ("P2", "Proofs/counterexamples/partial results in TCS and learning theory", "pure_math_formal"),
    "wybwyb-0709/erdos-turan-additive-basis": ("P2", "Erdos-Turan additive basis conjecture: Lean formalization, proof attempts", "pure_math_formal"),
    "caferxxx24/ecc-rho-lean": ("P2", "Lean formalization of proposed proof of Aouchiche-Hansen conjecture", "pure_math_formal"),
    "mathdiscoveries/arxiv-1504-06239-corrales-valencia-conj-4-11": ("P2", "Lean formalization: Conjecture 4.11 on reduced universal Grobner bases", "pure_math_formal"),
    "mathdiscoveries/arxiv-1506-04406-smith-conjecture-35": ("P2", "Lean formalization: Smith's Conjecture 35 via two-block cancellation", "pure_math_formal"),
    "mathdiscoveries/arxiv-1708-06959-rosnes-helmling-spc-facets": ("P2", "Lean formalization: Rosnes-Helmling Conjecture 1 on facet-defining classes", "pure_math_formal"),
    "apoorvlathey/oeis-proofs": ("P2", "Combinatorial proofs for OEIS conjectures with Lean 4", "pure_math_formal"),
    "dawncx0825/jsp000894-hypergraph-jump-palomar": ("P2", "Lean 4 formalization of Erdos #1075 for Palomar verification", "verification_swarm"),
    "dawncx0825/jsp000396-sieved-gaps-palomar": ("P2", "Lean 4 formalization of Erdos #489 for Palomar verification", "verification_swarm"),
    "dawncx0825/mathematics": ("P2", "Manuscripts + Lean formalizations + verification records for Erdos problems", "pure_math_formal"),
    "yaeldillies/apap": ("P2", "Formalization of the Kelley-Meka bound on Roth numbers", "pure_math_formal"),
}

for line in sweep2.splitlines():
    m = re.match(r"\s+\[(NEW|DUP)\] ([\w.-]+/[\w.-]+) pushed=(\S+) stars=(\d+) :: (.*)", line)
    if not m:
        continue
    status, repo, pushed, stars, desc = m.groups()
    repo_l = repo.lower()
    if repo_portalled(repo_l):
        continue
    date = pushed[:10]
    url = f"https://github.com/{repo}"
    if repo_l in GH_TIERS:
        tier, desc2, bridge = GH_TIERS[repo_l]
        tag = "LEAN_FORMALIZATION" if "lean" in repo_l or "lean" in desc.lower() else "GITHUB_SOLVE"
        if "UNVERIFIED" in desc2 or "needs" in desc2.lower() or "campaign" in desc2.lower():
            tag = "UNVERIFIED_CLAIM/NEEDS_SCREEN" if "UNVERIFIED" in desc2 else "TRACKED_LOW_TRUST"
        erdos_col = ""
        em = re.search(r"erdos[- ]?(\d{1,4})", repo_l)
        if em:
            num = em.group(1)
            erdos_col = f"#{num}" + (" **ACTIVE TARGET COLLISION**" if num in ACTIVE_TARGETS else "")
        add(repo, "github", date, desc[:120], url, tier, tag, erdos_col, f"{bridge}: {desc2}", key=("repo", repo_l))
    else:
        em = re.search(r"erdos[- ]?(\d{1,4})", repo_l)
        erdos_col = ""
        if em:
            num = em.group(1)
            erdos_col = f"#{num}" + (" **ACTIVE TARGET COLLISION**" if num in ACTIVE_TARGETS else "")
        add(repo, "github", date, desc[:120], url, "P2", "TRACKED_LOW_TRUST", erdos_col, "Aggregate/unspecified Erdos Lean repo", key=("repo", repo_l))

# ---------- 4. PASS1 unique finds not in sweep2/synth ----------
PASS1_Finds = [
    ("2612.28629", "arxiv", "2026-12-22", "Xiaolin Wang: claimed DISPROOF of Erdos #642 (active target), formalized in Lean (dumbjack/erdos-642-lean, JSP-000522)", "https://arxiv.org/abs/2612.28629", "P0", "UNVERIFIED_CLAIM/NEEDS_SCREEN", "#642 **ACTIVE TARGET COLLISION**", "pure_math_formal: Disproof of active target #642 would close a pillar target; verify primary source before excavation"),
    ("dumbjack/erdos-642-lean", "github", "2026-12-22", "Lean formalization of claimed disproof of Erdos #642 (Xiaolin Wang, JSP-000522)", "https://github.com/dumbjack/erdos-642-lean", "P0", "UNVERIFIED_CLAIM/NEEDS_SCREEN", "#642 **ACTIVE TARGET COLLISION**", "verification_swarm: Lean certificate for #642 disproof claim"),
    ("lispc/kepler-lean4", "github", "2026-12-22", "Potential major Lean claim: Kepler conjecture formalization (flagged in Pass 1 notes, not yet deduped)", "https://github.com/lispc/kepler-lean4", "P1", "UNVERIFIED_CLAIM/NEEDS_SCREEN", "", "verification_swarm: Flagship Lean claim; screen before excavation"),
    ("siqiliu-tsinghua/jc2", "github", "2026-12-22", "Potential major Lean claim flagged in Pass 1 (jc2)", "https://github.com/siqiliu-tsinghua/jc2", "P2", "UNVERIFIED_CLAIM/NEEDS_SCREEN", "", "verification_swarm: Flagged Lean claim; screen"),
    ("brainsandmolecules/shannon-c7-9a-lean", "github", "2026-12-22", "Potential major Lean claim: Shannon capacity C7/C9 formalization (flagged in Pass 1)", "https://github.com/brainsandmolecules/shannon-c7-9a-lean", "P1", "UNVERIFIED_CLAIM/NEEDS_SCREEN", "", "verification_swarm: Shannon capacity Lean claim; screen"),
    ("openai/math (ETH disproof artifacts)", "github", "2026-12-21", "Quanta (Dec 21): OpenAI and Anthropic separately refuting Exponential Time Hypothesis; ETH primary artifacts in openai/math", "https://github.com/openai/math", "P0", "PREPRINT_SOLVE", "", "pure_math_formal + verification_swarm: ETH refutation is flagship complexity result absent from portals"),
    ("quanta ETH/RH story", "web", "2026-12-21", "Quanta Dec 21 'Disproof of a Flagship Hypothesis': ETH refuted by OpenAI and Anthropic separately; mentions November RH proof claim", "https://www.quantamagazine.org/", "P1", "UNVERIFIED_CLAIM/NEEDS_SCREEN", "", "verification_swarm: Secondary reporting; locate primary papers"),
]
for f in PASS1_Finds:
    id_, source, date, title, url, tier, tag, ecol, bridge = f
    if source == "arxiv" and arxiv_portalled(id_):
        continue
    if source == "github" and repo_portalled(id_):
        continue
    add(id_, source, date, title, url, tier, tag, ecol, bridge, key=(id_.lower(), source))

# ---------- 5. Palomar entries from synth_out ----------
for line in synth.splitlines():
    m = re.match(r"\s+PAL: (PALOMAR-\S+) (\S+) (.+?) \| (.+)", line)
    if not m:
        continue
    pid, date, title, author = m.groups()
    em = re.search(r"(?i)erd[oö]s?\s*(?:problem\s*)?#?\s*(\d{1,4})", title)
    ecol = ""
    tier = "P2"
    if em:
        num = em.group(1)
        ecol = f"#{num}" + (" **ACTIVE TARGET COLLISION**" if num in ACTIVE_TARGETS else "")
        tier = "P1"
    add(pid, "palomar", date, f"{title} — {author}", f"https://data.palomar-registry.org/{pid}", tier,
        "PALOMAR_REGISTERED", ecol, "Palomar-registered result; verification registry", key=(pid, "palomar"))

# ---------- 6. teorth/erdosproblems formalization delta ----------
TEORTH = [
    ("teorth/erdosproblems PR-791", "Problem 833: record Palomar-registered Lean 4 formalization", "P2", "#833"),
    ("teorth/erdosproblems PR-790", "Problem 800: record Palomar-registered Lean 4 formalization", "P2", "#800"),
    ("teorth/erdosproblems PR-787", "Record Lean formalization of Erdos Problem #1152", "P2", "#1152"),
    ("teorth/erdosproblems PR-778", "Record Lean proof of Erdos problem #708", "P2", "#708"),
    ("teorth/erdosproblems PR-783", "Problem 1012: Palomar-registered Lean 4 formalization", "P2", "#1012"),
    ("teorth/erdosproblems PR-782", "Problem 916: Palomar-registered Lean 4 formalization", "P2", "#916"),
    ("teorth/erdosproblems PR-781", "Problem 320: Palomar-registered Lean 4 formalization", "P2", "#320"),
    ("teorth/erdosproblems PR-780", "Formal_status Lean for problem 1198", "P2", "#1198"),
]
for id_, title, tier, ecol in TEORTH:
    num = ecol.lstrip("#")
    if erdos_portalled(num):
        continue
    add(id_, "erdosproblems", "2026-12-22", title, "https://github.com/teorth/erdosproblems", tier,
        "LEAN_FORMALIZATION", ecol + (" **ACTIVE TARGET COLLISION**" if num in ACTIVE_TARGETS else ""),
        "pure_math_formal: teorth/erdosproblems formalization delta", key=(id_, "teorth"))

# ---------- 7. Sort & emit ----------
TIER_ORDER = {"P0": 0, "P1": 1, "P2": 2}
items.sort(key=lambda x: (TIER_ORDER.get(x["tier"], 3), x["id"]))

out = WD / "RECENT_MATH_SOLVES_INVENTORY.json"
out.write_text(json.dumps(items, indent=1, ensure_ascii=False))

p0 = [i for i in items if i["tier"] == "P0"]
p1 = [i for i in items if i["tier"] == "P1"]
p2 = [i for i in items if i["tier"] == "P2"]
collisions = [i for i in items if "ACTIVE TARGET" in i["erdos_collision"]]
print(f"new_unportalled_total={len(items)} p0={len(p0)} p1={len(p1)} p2={len(p2)} erdos_collisions={len(collisions)}")
print("P0 ids:", [i["id"] for i in p0])
print("Collisions:", [(i["id"], i["erdos_collision"]) for i in collisions])
for f in ["RECENT_MATH_SOLVES_INVENTORY.json"]:
    print(f, hashlib.sha256((WD / f).read_bytes()).hexdigest()[:16])
