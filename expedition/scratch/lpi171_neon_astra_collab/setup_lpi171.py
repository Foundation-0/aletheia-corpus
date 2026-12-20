#!/usr/bin/env python3
"""Register LPI-171 (Interactive Dual-Perspective Neon <-> Astra Collaboration) and write swarm briefs."""
from pathlib import Path
import json
from datetime import datetime, timezone

HOME = Path.home()
EXP = HOME / "Projects" / "expedition"
OUT = EXP / "scratch" / "lpi171_neon_astra_collab"
OUT.mkdir(parents=True, exist_ok=True)

INBOX = EXP / "cartography" / "PI_INBOX.jsonl"
LEDGER = EXP / "cartography" / "PI_IDEAS_LEDGER.md"
ts = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

existing_ids = set()
if INBOX.exists():
    for line in INBOX.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if line:
            try:
                existing_ids.add(json.loads(line).get("id"))
            except json.JSONDecodeError:
                pass

if "LPI-171" not in existing_ids:
    entry = {
        "id": "LPI-171",
        "kind": "architecture",
        "ts_utc": ts,
        "text": "Live Interactive Dual-Perspective Neon <-> GPT-6.3 Astra Collaboration Protocol: persistent stateful multi-turn dialogue via codex exec resume (astra_chat.py) where Neon weaves cross-domain portals, reframes symbols (SOP-27), and bypasses obstructions while Astra executes exact pure-math stress tests, counterexamples, and Lean 4 proofs in real time across 4-6 back-and-forth rounds.",
        "status": "ALIVE",
        "active_operators": [
            "stateful-neon-astra-dialogue",
            "dual-perspective-adversarial-synthesis",
            "universal-curvature-rigidity-hunt",
            "cross-pillar-post-abc-breakthrough"
        ],
        "pointers": [
            "scratch/lpi171_neon_astra_collab/astra_chat.py",
            "scratch/lpi171_neon_astra_collab/duo-symbol/FINDINGS.md",
            "scratch/lpi171_neon_astra_collab/duo-frontier/FINDINGS.md"
        ]
    }
    with INBOX.open("a", encoding="utf-8") as f:
        f.write(json.dumps(entry, ensure_ascii=False) + "\n")
    print("APPENDED LPI-171 to PI_INBOX.jsonl")

ledger_txt = LEDGER.read_text(encoding="utf-8") if LEDGER.exists() else ""
if "LPI-171" not in ledger_txt:
    block = (
        "\n### LPI-171 — Interactive Dual-Perspective Neon ↔ GPT-6.3 Astra Collaboration (`ALIVE`)\n"
        f"- **Logged:** {ts} | **Kind:** `architecture` | **Status:** `ALIVE` (2 live Neon ↔ Astra `xhigh` pairs dispatched)\n"
        "- **Mechanism:** `scratch/lpi171_neon_astra_collab/astra_chat.py` maintains a persistent `codex exec resume <thread_id>` session per pair so Neon (`gemini-4-neon-xhigh`) and Astra (`gpt-6.3-astra` `xhigh`) literally message each other back and forth across 4–6 stateful rounds, logging every exchange in `DIALOGUE_<pair>.md`.\n"
        "- **Live Pairs:**\n"
        "  - **`duo-symbol`:** Universal Curvature–Rigidity Law & New Arithmetic-Continuum Symbolism (`HasFullNorm` CAT(0) × DAZE Krein/Schur × `incentre-lattices` × Rouché phase-winding).\n"
        "  - **`duo-frontier`:** Cross-Pillar Post-`abc` Open Problem Cracking (`abc-lean` internal Strassen/Cantor/PowerSum engine × `incentre-lattices` × `quotient-lp` × `d3lefts`/`Prellberg`/`theslyprofessor` × open Erdős/Skolem/Subspace/Lehmer/Hall).\n"
    )
    with LEDGER.open("a", encoding="utf-8") as f:
        f.write(block)
    print("APPENDED LPI-171 to PI_IDEAS_LEDGER.md")

SHARED_PROTOCOL = """## How to Collaborate Live Back-and-Forth With Your Persistent GPT-6.3 Astra Partner

You have a **persistent stateful GPT-6.3 Astra (`xhigh`) co-researcher** via:
```bash
python3 -I -B "$HOME/Projects/expedition/scratch/lpi171_neon_astra_collab/astra_chat.py" \\
  --pair {pair} --effort xhigh --timeout 420 --msg-file "$HOME/Projects/expedition/scratch/lpi171_neon_astra_collab/{pair}/neon_turn_<k>.md"
```
Every call resumes the **exact same stateful Astra thread** (`codex exec resume <thread_id>`), so Astra remembers all prior turns, formulas, counterexamples, and Lean code you exchanged! Every turn is automatically archived in `DIALOGUE_{pair}.md`.

### Collaborative Rhythm (Run 4–6 True Back-and-Forth Rounds!)
- **YOUR SUPERPOWER (Neon):** Divergent portal weaving across ALL 7 pillars & our corpus (`epistemic_rag.sqlite`, `portal_ingest_interpose.py`, `Foundation-0/*`, `cartography/frontier_portals.md`), SOP-27 Future-Back Inversion, dropping classical Euclidean/Hilbert/Arakelov blindfolds, proposing bold new symbolic primitives and exact-operator bridges when Astra hits a wall.
- **ASTRA'S SUPERPOWER (`gpt-6.3-astra xhigh`):** Ruthless mathematical steelmanning + falsification, finding minimal counterexamples in seconds, checking exact algebraic/analytic inequalities, tightening constants/exponents, and proving hard Lean 4 (`v4.36.0`) lemmas!
- **Round 1 (Neon -> Astra):** Read the key local files first (bounded slices `<=120L`), formulate a concrete, ambitious, non-classical **Exact-Operator Proposal** (zero philosophy fluff — real typed objects, exact equations, falsifiable claim), and ask Astra to attack it, find hidden counterexamples, or sharpen the core inequality!
- **Round 2 (Neon -> Astra):** Take Astra's counterexample/obstruction/refinement seriously! Don't patch symptoms — apply **SOP-27 Future-Back Inversion + cross-pillar portal weaving** to change basis/representation/dual (T2/T3) and send back the upgraded symbolic object or repaired theorem!
- **Rounds 3–5 (Live Ping-Pong Convergence):** Iterate directly with Astra (Astra can also write/compile/verify Lean 4 code directly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi171_neon_astra_collab/{pair}/`, using the pinned Lean `v4.36.0` toolchain below!) until the two of you lock in **at least ONE genuinely new, non-trivial, kernel-verified Lean 4 theorem (`lean` EXIT 0, `leanchecker -v` EXIT 0, `0 sorry/admit/axiom`, ONLY `[propext, Classical.choice, Quot.sound]`)** AND a crystal-clear **New Symbolic Breakthrough / Obstruction Synthesis**!

### Pinned Lean `v4.36.0` Toolchain Recipe (Share with Astra on Turn 1!)
```bash
BASE="$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"
PKG_PATHS=$(printf "%s:" "$BASE"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
OUT="/tmp/lpi171_{pair}_olean"; rm -rf "$OUT" && mkdir -p "$OUT"
export LEAN_PATH="$OUT:$BASE/.lake/build/lib/lean:${{PKG_PATHS%:}}:$LEAN_SYSROOT/lib/lean"
"$LEAN_SYSROOT/bin/lean" -o "$OUT/<Mod>.olean" <file.lean>
"$LEAN_SYSROOT/bin/leanchecker" -v <Mod>
rm -rf "$OUT"
```

### Guardrails & Final Deliverable
- Do NOT push to GitHub or modify any external repo — write all Lean files, exact-Q Python oracles (`3x R4`, 0 bare asserts), and reports inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi171_neon_astra_collab/{pair}/`.
- Keep context clean (`<=350K`, bounded file reads, clean up `/tmp/lpi171_{pair}_olean`).
- Write:
  1. Verified Lean 4 module(s): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi171_neon_astra_collab/{pair}/<TheoremMod>.lean`
  2. Full synthesis report (including what the dual Neon ↔ Astra ping-pong discovered that neither would have seen alone!): `REPORT_{pair}.md`
  3. Compact `FINDINGS.md` (`<=30 lines`: exact claim, verbatim formula, falsifier/negative control, Lean `leanchecker -v` + `#print axioms` receipt, `DIALOGUE_{pair}.md` turn count & SHA-256).
- On completion, post ONE compact `[done]` (`<=8L` / `<=1500 B`, with `FINDINGS.md` path + SHA-256 + verdict + headline theorem) via `post_message` AND call `swarm_wait` in the same final turn!
"""

BRIEF_SYMBOL = f"""# BRIEF: `duo-symbol` — Live Neon ↔ Astra Collaboration on the Universal Curvature–Rigidity Law & New Arithmetic–Continuum Symbolism

**Mission:** The PI (`LPI-170`/`LPI-171`) wants us to push genuinely new ground in mathematics — dropping inherited Euclidean, Hilbert, and Arakelov assumptions that the new `abc` proof (`abc-lean`) and our DAZE/`continuum` theorems just shattered — and invent a **new exact symbolic representation** of how discrete prime arithmetic and continuous geometric/spectral dynamics actually couple.

**High-Signal Local Portals to Weave Together (Inspect bounded slices first):**
1. **New `abc` Internal Engine (`CAT(0)` + `HasFullNorm` + Strassen + Cantor Diagonal):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo` (especially `HasFullNorm`, Haar $d\\mu/\\mu$, CAT(0) 4-point thin-cycle curvature, Gibbs–Legendre duality)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/crystals/coordinator_crystal.md`
2. **DAZE × `Foundation-0/continuum` Signed-Defect & Non-Hilbertian Prime Metric (37 Verified Lean Theorems):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DAZE_UNIFIED_EXEC_SUMMARY.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DazeContinuumSeam.lean` (`prime_log_star_no_embedding`, `starKernel_energy = -3`, `starKernel_det = -4(l_0 l_1 l_2)^2 < 0`, `dissipative_inlet_scalar`, `cayley_im_poisson`, `integral_cell_iff`)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DazeCounting.lean` (`phase_velocity`, `count_squeeze`)
3. **Our `incentre-lattices` + `point-charges` + `Bayt al-Hikma` + `theslyprofessor` Rouché Portals:**
   - Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py"` on bare operators (`signed defect`, `CAT(0) 4-point`, `Krein inertia`, `incentre lattice`, `Schur complement`, `winding count`) to pull unexpected exact seams from our entire corpus!
   - Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals_20261219/DIGEST_SOP27_PORTALS_3X.md`.

**Bold Core Questions for Your Live Neon ↔ Astra Ping-Pong:**
1. Why do BOTH `abc-lean` (CAT(0) non-positive curvature + Haar digit profile defect) AND DAZE/`continuum` (`starKernel_det < 0` prime-log anti-Hilbert obstruction + Krein signed defect `1 - |Θ_p|^2`) reject Euclidean/Hilbert geometry in favor of **signed/hyperbolic curvature–defect accounting**?
2. Can you and Astra invent & formalize **ONE unified coordinate-free symbolic structure** (e.g., an **Adelic Curvature–Defect Monoid / Signed-Defect Metric / Hyperbolic-Krein Filtration**) in which:
   - The `HasFullNorm` Haar defect AND the Schur–Krein prime-cell defect satisfy a **single master inequality or exact conservation/duality identity**, AND
   - Prime arithmetic (`abc`-type rigidity, integral cell rigidity `P_t ∈ ℤ[X] ↔ t ∈ {-1,0,1}`, or Rouché phase-winding zero counting) AND continuum spectral inertia (`ind_-`, Schur complement) emerge as **two projections of the SAME proved Lean 4 theorem**?
3. Push past every single `FALSE_BEDROCK` wall via back-and-forth with Astra — refuse vocabulary metaphors, demand exact typed Lean 4 proofs (`leanchecker -v` PASS)!

{SHARED_PROTOCOL.format(pair="duo-symbol")}
"""

BRIEF_FRONTIER = f"""# BRIEF: `duo-frontier` — Live Neon ↔ Astra Collaboration on Cracking Open Frontier Number Theory via Cross-Pillar Convergences

**Mission:** The PI (`LPI-170`/`LPI-171`) wants us to be **ambitious** — stop settling for incremental bounds or black-box `abc ⇒ X` wrappers, and wield the **cross-pillar convergences** between the new `abc` internal engine, our own math breakthroughs (`incentre-lattices`, `quotient-lp-bounds`, `point-charges`, `continuum`, `studies/abc-improved/`), and today's newly excavated portals (`d3lefts`, `theslyprofessor`, `thomasprellberg`, `formal-conjectures`, `atlas-lean`) to crack genuinely hard, open, or previously untouched frontier number theory!

**High-Signal Local Portals to Weave Together (Inspect bounded slices first):**
1. **New `abc` Internal Engine & Our `studies/abc-improved/` (`math0#199`):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_maintained_abc/PR_RECEIPT_CANONICAL_ABC.md`
2. **Today's 3 Goldmine Portals + SOP-27 Peel:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals_20261219/DIGEST_SOP27_PORTALS_3X.md` (`d3lefts` `PowerSum`/`PolynomialMaps`/`Skolem`/`Q2 ≤ 105.416` sub-100 & degree-3; `Prellberg` `C_98a` ordered wavefront sweep citing our `math0`; `theslyprofessor` 109 merged PRs / exact-Cholesky flag-algebra SDP / Rouché / `dual-matmul-c15b`!)
3. **Our Corpus & `incentre-lattices` / `quotient-lp` / `math0` Breakthroughs:**
   - Query `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py"` + inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` tail (`<=60L`) + `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/LATEST_DELTA_SUMMARY.md`.

**Bold Core Questions for Your Live Neon ↔ Astra Ping-Pong:**
1. **Hunt the Highest-Impact Open Problem Crackable RIGHT NOW by Combining Two Previously Unconnected Tools** — candidates (rank ruthlessly with Astra on Turn 1–2 and commit to the #1 sharpest breakthrough!):
   - **(A) Beyond 3-Term `abc` — Direct Internal-Engine Attack on $k$-Term $S$-Unit / Pillai / Hall / Brocard–Ramanujan / Lehmer Mahler Measure / Skolem Linear-Recurrence Zeros** (using Strassen finite-profile duality + Cantor diagonal rigidity + `PowerSum` root-of-unity class collapse directly, WITHOUT going through the triple-exponential `abc` black box!).
   - **(B) Unconditional Closure of an Open Erdős Problem** from `formal-conjectures` / `atlas-lean` where `incentre-lattices` / Strassen / CAT(0) / Schur-complement / Möbius wavefront / exact-rational LP duality combine to kill the classical bottleneck unconditionally!
   - **(C) Breaking the `Q2 < 100` or Degree-3 Hoeffding/Efron–Stein Wall (`d3lefts`) OR Formalizing Prellberg's Unformalized Ordered-Wavefront Lemma 2 / Theorem 2 (`C_98a`)** using exact-rational SOS/LP duality (`quotient-lp` + `theslyprofessor` Cholesky SDP) or Lean 4!
2. Use **4–6 genuine back-and-forth rounds** with Astra: every time Astra finds a counterexample or tightness wall, Neon weaves in a cross-pillar transform/basis-swap (SOP-27 T2/T3) until you lock in a **real, non-trivial, kernel-verified Lean 4 breakthrough theorem (`leanchecker -v` PASS, `0 sorry`, 3 standard axioms)** + exact-$\\mathbb{{Q}}$ oracle (`3× R4`, `0` bare asserts)!

{SHARED_PROTOCOL.format(pair="duo-frontier")}
"""

(EXP / "scratch" / "BRIEF_duo-symbol.md").write_text(BRIEF_SYMBOL, encoding="utf-8")
(EXP / "scratch" / "BRIEF_duo-frontier.md").write_text(BRIEF_FRONTIER, encoding="utf-8")
print("WROTE BRIEF_duo-symbol.md and BRIEF_duo-frontier.md")
