#!/usr/bin/env python3
"""Register LPI-170, inspect exact frontier CLI/model IDs, and generate 5 frontier strike prompts."""
from pathlib import Path
import json
import subprocess
from datetime import datetime, timezone

HOME = Path.home()
EXP = HOME / "Projects" / "expedition"
OUT = EXP / "scratch" / "lpi170_post_abc_frontier"
OUT.mkdir(parents=True, exist_ok=True)

# 1. Inspect exact model IDs from model_pareto_db.json and ext_worker_run.py --help
db_path = HOME / ".gemini" / "config" / "plugins" / "aletheia-research" / "data" / "model_pareto_db.json"
if db_path.exists():
    db = json.loads(db_path.read_text(encoding="utf-8"))
    raw = json.dumps(db)
    print("=== MODEL MATCHES IN PARETO DB ===")
    models = db.get("models", db) if isinstance(db, dict) else db
    if isinstance(models, dict):
        items = list(models.items())
    elif isinstance(models, list):
        items = [(m.get("id") or m.get("model") or str(i), m) for i, m in enumerate(models)]
    else:
        items = []
    for k, v in items:
        s = f"{k} {json.dumps(v)}".lower()
        if any(w in s for w in ("fable", "ergo", "qwen4", "astra", "mistral-5")):
            cli = v.get("cli", "?") if isinstance(v, dict) else "?"
            mid = v.get("model", v.get("id", k)) if isinstance(v, dict) else k
            print(f"  key={k} cli={cli} model={mid}")

help_out = subprocess.check_output(
    ["python3", "-I", "-B", str(HOME / ".gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py"), "--help"],
    text=True,
)
print("=== EXT_WORKER_RUN FLAGS ===")
for line in help_out.splitlines():
    if any(tok in line for tok in ("--cli", "--model", "--scope", "--thinking", "--effort")):
        print(" ", line.strip())

# 2. Register LPI-170 in PI_INBOX.jsonl and PI_IDEAS_LEDGER.md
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

if "LPI-170" not in existing_ids:
    entry = {
        "id": "LPI-170",
        "kind": "direction",
        "ts_utc": ts,
        "text": "Ambitious post-abc frontier number-theory & new symbolic representation program: bypass black-box abc to wield the internal Strassen/Cantor-diagonal/HasFullNorm/CAT(0) engine directly, drop classical Euclidean/Hilbert/Arakelov blindfolds, construct the exact Signed-Defect Curvature-Rigidity Calculus bridging HasFullNorm + DAZE + continuum, attack triple-exp tower collapse & k-term Subspace/Vojta/Skolem/headline open conjectures, and harvest d3lefts PowerSum/Skolem + Prellberg/Rouche braids.",
        "status": "ALIVE",
        "active_operators": [
            "internal-abc-engine-bypass",
            "tower-height-collapse-analysis",
            "k-term-subspace-vojta-lift",
            "signed-defect-curvature-rigidity-calculus",
            "cat0-krein-interposition",
            "powersum-skolem-harvest",
            "rouche-phase-winding-braid"
        ],
        "pointers": [
            "scratch/lpi170_post_abc_frontier/S1_SUMMARY.md",
            "scratch/lpi170_post_abc_frontier/S2_SUMMARY.md",
            "scratch/lpi170_post_abc_frontier/S3_SUMMARY.md",
            "scratch/lpi170_post_abc_frontier/S4_SUMMARY.md",
            "scratch/lpi170_post_abc_frontier/S5_SUMMARY.md"
        ]
    }
    with INBOX.open("a", encoding="utf-8") as f:
        f.write(json.dumps(entry, ensure_ascii=False) + "\n")
    print("APPENDED LPI-170 to PI_INBOX.jsonl")
else:
    print("LPI-170 already in PI_INBOX.jsonl")

ledger_txt = LEDGER.read_text(encoding="utf-8") if LEDGER.exists() else ""
if "LPI-170" not in ledger_txt:
    block = (
        "\n### LPI-170 — Post-`abc` New Symbolic Representation & Ambitious Frontier Number Theory (`ALIVE`)\n"
        f"- **Logged:** {ts} | **Kind:** `direction` | **Status:** `ALIVE` (5 parallel cross-family frontier strikes dispatched)\n"
        "- **Core Mandate:** Drop inherited Euclidean/Hilbert/Arakelov assumptions challenged by the new `abc` proof and our DAZE/`continuum` discoveries; invent and formally test the exact new symbolic operators that emerge.\n"
        "- **5 Parallel Strikes (`scratch/lpi170_post_abc_frontier/`):**\n"
        "  - **S1 (`codex/gpt-6.3-astra`):** Bypass black-box `abc` -> triple-exp tower-collapse analysis + direct $k$-term Subspace/Vojta/Skolem lift of `HasFullNorm` + Strassen + Cantor-diagonal engine in Lean 4.\n"
        "  - **S2 (`claude/fable-5-2` pure-math/physics):** Construct the exact **Signed-Defect Curvature–Rigidity Calculus** bridging `HasFullNorm` CAT(0) Haar defect and DAZE/`continuum` Krein/Schur prime-cell defect + conservation law (Lean 4 proof or minimal obstruction cert).\n"
        "  - **S3 (`qwen/qwen4-max`):** Unconditional headline open-problem attack (Skolem / Hall / Lehmer / Pillai / Grimm / open Erdős) using the unconditional internal primitives of `abc-lean` (exact-Q oracle + Lean 4 theorem).\n"
        "  - **S4 (`vibe/mistral-5-0-flash`):** Pinned Lean `v4.36.0` compile & audit of `d3lefts @ 6b1a33c` (`PowerSum.LowerBound`, `PolynomialMaps`, `Skolem`) + integration delta into `studies/abc-improved/`.\n"
        "  - **S5 (Amazon Ergo / `hermes`):** Independent replay of Prellberg `prime-tail/verify.py @ c6e3a845` (`C_98a`) + `theslyprofessor` `C_21c` Rouché zero-counting × `DazeCounting.lean` exact seam.\n"
    )
    with LEDGER.open("a", encoding="utf-8") as f:
        f.write(block)
    print("APPENDED LPI-170 to PI_IDEAS_LEDGER.md")

# 3. Write the 5 frontier prompts
LEAN_ENV = (
    'Lean v4.36.0 toolchain recipe (if compiling Lean):\n'
    '  BASE="$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"\n'
    '  PKG_PATHS=$(printf "%s:" "$BASE"/.lake/packages/*/.lake/build/lib/lean)\n'
    '  export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"\n'
    '  OUT="/tmp/lpi170_{tag}_olean"; rm -rf "$OUT" && mkdir -p "$OUT"\n'
    '  export LEAN_PATH="$OUT:$BASE/.lake/build/lib/lean:${{PKG_PATHS%:}}:$LEAN_SYSROOT/lib/lean"\n'
    '  Compile via "$LEAN_SYSROOT/bin/lean" -o "$OUT/<Mod>.olean" <file.lean> and verify via "$LEAN_SYSROOT/bin/leanchecker" -v <Mod>.\n'
    '  Clean up "$OUT" when finished. ZERO sorry/admit/axiom/native_decide/unsafe; ONLY [propext, Classical.choice, Quot.sound].'
)

S1 = f"""# S1 — Bypassing Black-Box `abc`: Triple-Exponential Tower Collapse & Direct $k$-Term / Subspace / Skolem Lift of the Internal Engine

We have already verified and improved `lsernau/abc-lean` to $\\exp(2^{{2^{{\\lfloor 23n/2\\rfloor + 84}}}})$ in `Foundation-0/math0#199` (`studies/abc-improved/`). Now stop treating `abc` as a black box.

**Primary Sources to Inspect Locally:**
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo` (full upstream Lean sources + compiled Mathlib `v4.36.0` `.olean`s)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_maintained_abc/` (our sharpened `studies/abc-improved/` work)

**Ambitious Two-Part Mandate (Drop Classical Blindfolds + Strict Formal Rigor):**
1. **Part A — Exact Dissection of the Triple-Exponential Tower (SOP-27 T1–T4 Peel):**
   - Trace the exact line-by-line exponent growth in `abc-lean` / `studies/abc-improved/` that forces $\\exp(2^{{2^{{O(n)}}}})$ (Strassen finite-profile duality `rel_of_forall_lt` + Cantor `+1/4 mod 1` diagonal sorting + `HasFullNorm` Haar digit filtration).
   - Separate **prototype/proof-engineering bloat** (T1) from **structural necessity** (T4):
     - Can we **collapse the tower by a full exponential level** (triple-exp → double-exp, or dramatically tighten the tower exponent/base beyond `23n/2 + 84`), OR prove an exact mathematical obstruction showing precisely which step forces double/triple-exponential growth?
     - If a genuine tightening or level-collapse holds, write and verify the exact Lean 4 proof (or tight explicit arithmetic lemma) immediately!
2. **Part B — Direct Application of the Internal Engine Beyond 3-Term `abc` ($k$-Term Subspace / Vojta / S-Unit / Effective Diophantine):**
   - Classical number theory treats $a+b=c$ (`abc`), $a_1+\\dots+a_k=0$ ($k$-term $S$-unit / Subspace Theorem), and linear recurrences (Skolem) as distinct heavy towers (Arakelov / Schmidt / Baker).
   - Test directly whether `HasFullNorm.inner_digitPoint_info` + finite-profile Strassen duality + Cantor diagonal rigidity lift **without going through the black-box `abc` statement** to:
     - **(i) $k$-Term Generalized $abc$ / Effective $S$-Unit Equations** ($a_1 + \\dots + a_k = 0$, no vanishing subsums), OR
     - **(ii) Direct Effective Power-Sum / Pillai / Hall / Brocard–Ramanujan Rigidities** bypassing the triple-exponential `abc` wrapper!
   - **Hard Deliverable:** Formalize and kernel-verify (`lean` + `leanchecker -v` + `#print axioms`) at least ONE genuinely new Lean 4 theorem in `{OUT}/InternalEngineBeyondAbc.lean` — either a new tower-sharpening / level-collapse theorem, a direct $k$-term / Subspace-style lift of the internal engine, OR a sharp minimal formal obstruction theorem isolating the exact missing axiom!

{LEAN_ENV.format(tag="s1")}

**Outputs (MUST WRITE BOTH):**
- Full report: `{OUT}/S1_INTERNAL_ENGINE_REPORT.md`
- Compact summary (`<= 25 lines`!): `{OUT}/S1_SUMMARY.md`
- Verified Lean file (if compiled): `{OUT}/InternalEngineBeyondAbc.lean`
Do NOT push or modify any git repository.
"""

S2 = f"""# S2 — New Symbolic Representation: The Signed-Defect Curvature–Rigidity Calculus (`HasFullNorm` × DAZE × `continuum`)

The PI has issued a foundational research mandate (`LPI-170`): the new `abc` proof (`abc-lean`: Strassen duality + Cantor diagonalization + CAT(0) non-positive curvature + `HasFullNorm` isometric prime-power digit readout) AND our 37-theorem DAZE/`continuum` Lean verification (non-Hilbertian prime-log metric `starKernel_energy = -3`, `starKernel_det = -4(l_0 l_1 l_2)^2 < 0`, dissipative Schur–Krein signed prime-cell defect `1 - |Θ_p|^2 = (1 - p^{{-1}})(1 - p^{{1-2\\sigma}})/|1 - p^{{-s}}|^2`, conserved current `\\sum_p (1 - p^{{1-2\\sigma}})|\\eta_p|^2 = 0`, integral rigidity `P_t \\in \\mathbb{{Z}}[X] \\iff t \\in \\{{-1,0,1\\}}`, and winding-Krein identity `N - N_0 = 2\\cdot\\mathrm{{ind}}_- K_{{1/B_T}}`) both point to the SAME shattered classical assumption:

> **Shattered Classical Assumption:** Prime arithmetic and continuum dynamics do NOT live naturally inside a positive-definite Euclidean/Hilbert inner-product space; forcing them into Euclidean/Hilbert geometry creates artificial obstructions (`prime_log_star_no_embedding`, universal Selberg failure via Henriksson/Davenport–Heilbronn, and the artificial Archimedean vs. non-Archimedean split).

**Primary Sources to Inspect Locally:**
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/` (`DAZE_UNIFIED_EXEC_SUMMARY.md`, `SOP27_WHY_PEEL_DAZE_UNIFIED.md`, `DazeContinuumSeam.lean`, `DazeSchurDichotomy.lean`, `DazeCounting.lean`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/` (specifically the `HasFullNorm` / CAT(0) / Haar-defect files)

**Ambitious Frontier Mandate (Zero Philosophy Fluff — Exact Typed Operators & Lean 4 Verification!):**
1. **Invent & Formalize the New Symbolic Primitive — "Signed-Defect Arithmetic Space" (Law 5 Exact-Operator Discipline):**
   - Strip away classical Hilbert/Arakelov labels and define the minimal exact algebraic/geometric structure `(X, \\delta, \\kappa)` where:
     - Additive-multiplicative coupling is measured by a **signed defect functional** rather than a positive-definite metric;
     - Both the **`HasFullNorm` profile-inner defect** (`d^2 + 2\\delta_{{\\mathrm{{Haar}}}} = \\mathrm{{Haar}}^2 + \\|z\\|^2 - 2(\\langle x,z\\rangle - \\langle y,z\\rangle)`) and the **DAZE prime-cell defect** (`1 - |\\Theta_p|^2 = (1 - p^{{-1}})(1 - p^{{1-2\\sigma}})/|1 - p^{{-s}}|^2`) appear as exact concrete instances (or explicitly test the exact map between them!).
2. **Test the Previously `CONDITIONAL` Bridge Under a Falsifiable Kill Gate:**
   - Can we upgrade the `CONDITIONAL` seam between `HasFullNorm` Haar/CAT(0) defect and DAZE/Krein prime-cell defect to an **EXACT Lean 4 theorem** (e.g., an exact duality/pushforward identity, a shared master curvature–rigidity inequality, or a unified Cayley/hyperbolic-metric realization), OR prove the **exact minimal mathematical obstruction** showing precisely why one extra arithmetic invariant (missing in Henriksson/Davenport–Heilbronn!) separates them?
3. **Physical / Continuum Implications (Strict Mathematical Physics, Zero Hand-Waving):**
   - What exact physical conservation / RG-flow / scattering-matrix law drops out when scale transformations $p \\mapsto p^s$ act on a signed-defect / Krein-CAT(0) medium rather than a unitary Hilbert space? Express it as an exact theorem (not a metaphor!).
4. **Hard Formal Deliverable:**
   - Write and kernel-verify (`lean` + `leanchecker -v` + `#print axioms`) a self-contained Lean 4 module `{OUT}/SignedDefectCalculus.lean` proving the new symbolic framework's core axioms, instances, unification theorem(s), and/or minimal obstruction theorem(s)!

{LEAN_ENV.format(tag="s2")}

**Outputs (MUST WRITE BOTH):**
- Full report: `{OUT}/S2_SIGNED_DEFECT_REPORT.md`
- Compact summary (`<= 25 lines`!): `{OUT}/S2_SUMMARY.md`
- Verified Lean file: `{OUT}/SignedDefectCalculus.lean`
Do NOT push or modify any git repository.
"""

S3 = f"""# S3 — Unconditional Frontier Number-Theory Attacks Directly from the Internal Post-`abc` Engine

Stop treating `abc` as an external black box that only gives *conditional* corollaries. Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo` (and our `studies/abc-improved/`), there is an **UNCONDITIONAL** machine built from:
- Prime-power Haar digit filtrations (`HasFullNorm.inner_digitPoint_info`, $d\\mu/\\mu$),
- Finite-profile Strassen duality (`rel_of_forall_lt`),
- Cantor diagonalization (`+1/4 mod 1` + sorting network / diagonal rigidity),
- CAT(0) 4-point thin-cycle curvature → Gaussian log-volume scaling & Gibbs–Legendre duality.

**Ambitious Mandate (SOP-27 Future-Back Inversion + Exact Verification):**
1. **Survey What Classical Number Theory Assumed Needed Heavy Machinery:**
   Inspect the unconditional core lemmas in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo` (keep file reads bounded `<=500L` per slice!). Map which **currently OPEN** headline problems in number theory / Diophantine geometry / additive-multiplicative combinatorics can be attacked **UNCONDITIONALLY** (or given completely new effective structural reductions!) directly by this internal engine:
   - Candidate targets to evaluate honestly & ruthlessly:
     (a) **Skolem Problem / Linear Recurrence Zeros** (effective zero-multiplicity / decidability beyond order 4),
     (b) **Lehmer's Conjecture on Mahler Measure** (digit-profile / log-volume rigidity on cyclotomic vs non-cyclotomic algebraic integers),
     (c) **Grimm's Conjecture / Brocard–Ramanujan ($n!+1=m^2$) / Pillai's Conjecture / Hall's Conjecture ($|x^3-y^2| \\gg x^{{1/2-\\varepsilon}}$)**,
     (d) **Open Erdős Problems** (e.g., from `formal-conjectures` / `atlas-lean` — radical/smooth/powerful/prime-gap problems that don't require the full `abc` conjecture, only the Strassen+diagonal filtration engine!),
     (e) **Effective $S$-unit / Thue / Catalan-type equations** with dramatically simpler symbolic proofs.
2. **Select the #1 Highest-Leverage Target & Execute a Real Proof Strike:**
   - Do NOT settle for a wishlist! Pick the single strongest open or deep target where the internal engine actually bites.
   - Build an exact-arithmetic Python oracle (`fractions.Fraction` / `int` / `math.isqrt`, ZERO bare `assert`s, `3× R4` compatible: `-I -B`, `-I -O -B`, `-I -B -W error`) at `{OUT}/s3_exact_oracle.py` to test the exact mechanism + matched negative controls + counterexample search.
   - Formalize the resulting **new theorem** (unconditional breakthrough, sharp unconditional sub-case, or exact structural reduction theorem) in Lean 4 at `{OUT}/S3_HeadlineAttack.lean` and kernel-verify (`lean` + `leanchecker -v` + `#print axioms`)!

{LEAN_ENV.format(tag="s3")}

**Outputs (MUST WRITE ALL):**
- Full report: `{OUT}/S3_HEADLINE_REPORT.md`
- Compact summary (`<= 25 lines`!): `{OUT}/S3_SUMMARY.md`
- Exact-Q oracle: `{OUT}/s3_exact_oracle.py`
- Verified Lean file: `{OUT}/S3_HeadlineAttack.lean`
Do NOT push or modify any git repository.
"""

S4 = f"""# S4 — Pinned Lean `v4.36.0` Harvest & Deep Audit of `d3lefts/d3lefts @ 6b1a33c` (`PowerSum.LowerBound`, `PolynomialMaps`, `Skolem`)

In our excavation of `d3lefts` (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals_20261219/EXCAVATION_d3lefts.md` and `SOP27_WHY_PEEL_PORTALS_3X.md`), we discovered that `d3lefts/d3lefts` ingested `lsernau/abc-lean` (`@6b1a33c` or latest public commit) and added `PowerSum.LowerBound`, `PolynomialMaps`, and `Skolem` (root-of-unity class collapse, base-height-independent thresholds, finite-alphabet weighted injection) — which even `d3lefts`'s own audit noted had NOT been independently compiled!

**Concrete Mandate (READ-ONLY on GitHub; local `/tmp` staging only):**
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals_20261219/EXCAVATION_d3lefts.md` for the exact branch/commit/file paths of `PowerSum`, `PolynomialMaps`, `Skolem`, and `abc-lean` inside `d3lefts/d3lefts`.
2. Fetch those specific public Lean files (via `gh api` or shallow read-only checkout into `/tmp/d3lefts_audit` — clean up `/tmp/d3lefts_audit` afterwards!) and inspect every theorem, axiom, and `sorry`.
3. **Pinned Lean `v4.36.0` Compilation Test:** Attempt to compile `PowerSum.LowerBound`, `PolynomialMaps`, and `Skolem` against our local cached Lean `v4.36.0` + Mathlib `fc4f59e` (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo`)! Record exact compile outcome (PASS / exact error lines / `leanchecker -v` / `#print axioms`).
4. **Delta vs `Foundation-0/math0#199` (`studies/abc-improved/`) & Unconditional Unlock Check:**
   - Separate genuinely NEW verified lemmas (root-of-unity class collapse, base-height-independent thresholds, finite-alphabet injection, Skolem zero bounds) from broken/uncompiled stubs (`T1` friction vs `T4` mathematical gold).
   - Check license compatibility (`EXCAVATION_d3lefts.md`) and outline the exact clean-room or properly-attributed integration path into `Foundation-0/math0` `studies/abc-improved/` `v2`!

{LEAN_ENV.format(tag="s4")}

**Outputs (MUST WRITE BOTH):**
- Full audit & harvest report: `{OUT}/S4_D3LEFTS_HARVEST_REPORT.md`
- Compact summary (`<= 25 lines`!): `{OUT}/S4_SUMMARY.md`
Do NOT modify any git repo or post anything to GitHub.
"""

S5 = f"""# S5 — Cross-Portal Verification Braids: Prellberg `C_98a` Replay + `theslyprofessor` Rouché `C_21c` × `DazeCounting.lean`

Execute two high-signal falsifiable cross-portal braids identified in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals_20261219/SOP27_WHY_PEEL_PORTALS_3X.md` (READ-ONLY on GitHub; clean up any `/tmp` clone afterwards):

1. **Braid 1 — Independent Replay of Prof. Thomas Prellberg's `C_98a ≥ 1.568320049862615` Prime-Tail Certificate:**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals_20261219/EXCAVATION_thomasprellberg.md` to locate the exact repo/commit (`c6e3a845`, `prime-tail/verify.py`, and his `peeling/README.md` citation of our `Foundation-0/math0/tree/46ddfa8/teorth_c98a`).
   - Shallow-clone read-only into `/tmp/prellberg_replay`, verify SHA-256 of pinned inputs, and execute the exact-rational verifier cleanly (bounded runtime; check for zero floats, verify the exact rational lower bound `C_98 ≥ 1.568320049862615`).
   - Map the exact minimal Lean 4 specification needed to formalize his unformalized **Theorem 2 / Lemma 2** (`bounded-variation + Möbius ζ(2)` + 40×40/41×41 exact rational arrays) in `Foundation-0/math0`.

2. **Braid 2 — Exact Monotone-Phase Winding Seam: `theslyprofessor` `C_21c @ 2e53142457cf` Rouché de Bruijn–Newman × Our `DazeCounting.lean`:**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals_20261219/EXCAVATION_theslyprofessor.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DazeCounting.lean`.
   - Fetch `theslyprofessor`'s `C_21c` verifier (`davenport-heilbronn-dbn-c21c` @ `2e53142457cf`) read-only into `/tmp/tsp_c21c_audit`.
   - Test our falsifiable kill gate:
     (a) Independently replay his zero-float Rouché zero-counting enclosure (confirm exact certified digits on Davenport–Heilbronn / de Bruijn–Newman — note that our DAZE peel ALSO independently certified a Davenport–Heilbronn off-line zero near `0.80851718 + 85.69934849i`!).
     (b) Determine at the exact operator level whether his Rouché winding-number enclosure instantiates the exact abstract phase-monotonicity + `count_squeeze` API of `DazeCounting.lean` (upgrading it to a reusable Lean 4 Rouché/winding certificate template for `Foundation-0/continuum`!) OR where it diverges (`EXACT` vs `CONDITIONAL` vs `NO-TRANSFER`).

Clean up `/tmp/prellberg_replay` and `/tmp/tsp_c21c_audit` before finishing.

**Outputs (MUST WRITE BOTH):**
- Full braid verification report: `{OUT}/S5_PORTAL_BRAID_REPORT.md`
- Compact summary (`<= 25 lines`!): `{OUT}/S5_SUMMARY.md`
Do NOT push or post anything to GitHub.
"""

for fname, text in [
    ("PROMPT_S1_INTERNAL_ENGINE_BEYOND_ABC.md", S1),
    ("PROMPT_S2_SIGNED_DEFECT_CURVATURE_CALCULUS.md", S2),
    ("PROMPT_S3_UNCONDITIONAL_HEADLINE_ATTACKS.md", S3),
    ("PROMPT_S4_D3LEFTS_POWERSUM_SKOLEM_HARVEST.md", S4),
    ("PROMPT_S5_PRELLBERG_AND_ROUCHE_BRAID.md", S5),
]:
    (OUT / fname).write_text(text, encoding="utf-8")
    print(f"WROTE {fname}")
