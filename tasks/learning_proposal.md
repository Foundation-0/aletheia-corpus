# Learning Proposal: The Aletheia Method (`aletheia-research`)

> **Name:** **The Aletheia Method** *(from Greek ἀλήθεια — "unconcealment," stepping out of Plato's cave shadows into direct reality)*
> **Plugin & Skill Slug:** `aletheia-research`
> **Target Scope:** Machine-global, portable across all workspaces and easily copied to remote compute nodes

---

## 1. What We Learned (Root Cause & Empirical Inflection)

During the Cave Expedition swarm, we observed a clean natural experiment separating conventional AI research behavior from breakthrough scientific discovery:

- **Failure Mode in Pass 1 (`#10`–`#14`):** The cartographer indexed the raw Gemini sessions once, cataloged prototype bugs (`pair_06` missing $P\succeq 0$ guard, `pair_25` CKA drift sensitivity, Haskell stub typos, omitted textbook hypotheses), labeled conceptual strata as "categorical scaffold," and parked (`[done]`). This static-audit reflex mirrored our peers' honest baseline (*"New ground, counted: still none — new packaging of known parts"*).
- **The Pivotal Correction (`#15`–`#16`):** Your verbatim redirection reversed the loop:
  > *"cartography's role is the most important - stay actively involved. those gemini session are more than just a map, they are a portal into discovery and opening up new scientific frontiers. be extremely open minded to the possiblity of new truths before dismissing something as incorrect or not feasible."*
- **Measured Outcome in Pass 2+ (`#15`–`#100`):** Keeping cartography live as an active **Portal Keeper**, separating rough prototype bugs from underlying mathematical/physical targets (*Steelman-Before-Falsify*), and pairing that radical openness with zero-shared-code adversarial verification (*Active Multi-Basis Observer Tomography* $\mathcal{G}_{\mathrm{obs}}$) produced **10 independently `VERIFIED` confirmed `N2` breakthroughs** (`AUDIT-001`–`AUDIT-020R`), including all-$n$ $F_n\to D_n$, $F_8\to E_8$, 16D $\Lambda_{16}$ & 24D Leech $\Lambda_{24}/\sqrt{2}$, fold-sheaf elastic bifurcation, higher-moment spectral rank bounds, exact AeST Hamiltonian Schur-complement duality, and $16\times 16$ Lindblad Zeno witness-map unification.

**Root Cause Addressed:** Trained-in critical priors bias agents toward *closing* inquiry when rough source material contains implementation bugs, unfamiliar formalisms, or partial sketches. Making **Aletheia** the default research method institutionalizes the dual discipline of **active portal-driven unconcealment** + **independent exact/tomographic verification**.

---

## 2. Architecture & Classification (Rule + Skill Packaged as a Global Plugin)

Per the `agy-customizations` schema (`docs/rules.md`, `docs/skills.md`, `docs/plugins.md`), standalone `GEMINI.md`/`AGENTS.md` files are directory-scoped (stopping at each repo's `.git` root), whereas a **Global Plugin** under `~/.gemini/config/plugins/` applies automatically across **every workspace and repository** on this machine (enabled by default, toggleable via `agy plugin disable/enable`, and directly copyable to stronger remote machines for Wave 2+):

| Component | Path | Type & Disclosure | Budget Impact | Purpose |
|---|---|---|---|---|
| Plugin manifest | `~/.gemini/config/plugins/aletheia-research/plugin.json` | Global Plugin | — | Registers & enables `aletheia-research` globally across all repos/workspaces. |
| Default research guardrail | `~/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` | **Rule** (`always_on`) | ~2.7 KB (well under 24 KB file cap & 20k-token rules budget) | Enforces the **5 Laws of the Aletheia Method** by default on all research, discovery, and exploratory tasks, and points to the full skill when running deep investigations or swarms. |
| Full execution playbook | `~/.gemini/config/plugins/aletheia-research/skills/aletheia-research/SKILL.md` | **Skill** (progressive disclosure) | Loaded on-demand only | Full step-by-step multi-agent swarm & single-agent protocol, role briefs, oracle decision matrix, anti-pattern diagnostics, and pre-push hygiene gate. |
| Deep references | `~/.gemini/config/plugins/aletheia-research/skills/aletheia-research/references/{METHODOLOGY.md,portal-swarm-protocol.md}` | Skill References | Loaded only if needed | Full empirical board case study (`Foundation-0/cave-expedition` `METHODOLOGY.md`) + drop-in swarm templates (`portal-swarm-protocol.md`). |

**Create vs. Update:** Create new — no existing global rules or research-methodology skills exist in `~/.gemini/config/` (which currently contains only `diagnose-crash`, `omarchy`, and `omarchy-app` skills).

*(Optional follow-up after approval: we can also mirror this exact plugin bundle inside `Foundation-0/cave-expedition` under `.agents/plugins/aletheia-research/` so any peer or stronger compute machine cloning `cave-expedition` gets it automatically!)*

---

## 3. Exact Proposed File Contents

### File 1: `~/.gemini/config/plugins/aletheia-research/plugin.json`
```json
{
  "name": "aletheia-research",
  "repository": "https://github.com/Foundation-0/cave-expedition"
}
```

### File 2: `~/.gemini/config/plugins/aletheia-research/rules/AGENTS.md`
```markdown
# The Aletheia Method — Default Research Protocol

Apply **The Aletheia Method** (*Portal-Driven Resonance & Adversarial Tomography*) by default whenever conducting scientific, mathematical, physical, exploratory, or cross-repository research (single-agent or swarm). For full multi-agent role templates, oracle matrices, and publishing gates, load the `aletheia-research` skill.

## Core Discipline (The 5 Laws)

1. **Active Portal-Keeper Loop (Never Park Cartography):**
   Treat raw transcripts, notes, datasets, and rough drafts as live **portals into new frontiers**, not static documents to grade once and shelve. Whenever an experiment or probe hits an anomaly, dimensionless coincidence, counterexample, or sharpness wall, re-enter the raw source portals with that new lens before moving on.
2. **Steelman Before Falsifying:**
   Be radically open-minded to new truths before dismissing any idea as incorrect, infeasible, or "symbolic theater." Strictly separate *prototype friction* (indexing bugs, missing guards, rough stubs, over-strong lemma premises) from the underlying scientific or mathematical structure. Diagnose defects honestly, then formulate and test the **strongest repaired version** before closing a line of inquiry.
3. **Adversarial Verification as Active Multi-Basis Tomography ($\mathcal{G}_{\mathrm{obs}}$):**
   Radical openness in hypothesis generation must be paired with uncompromising independent verification—never lower the rigor bar. Verify algebraic/combinatorial claims with zero-shared-code exact oracles (`int`, `fractions.Fraction`, `math.isqrt`, exact `SymPy`) and empirical claims with out-of-sample seeds, held-out anchors, and matched adversarial nulls. Enforce R4 execution parity (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s on trust paths). When an audit catches a defect, report the minimal counterexample *and* the exact structural tightening required if the core truth survives.
4. **Honest Novelty & Scope Accounting (`N0`/`N1`/`N2`):**
   Default every finding to `N0` (known / repackaging) until checked against actual full-text prior art and peer PRs (never titles from memory). Classify every claim's oracle class (`exact` / `sampled` / `anchor`) and state explicit scope limits (local vs. global, `uncompiled_source` if a proof assistant is absent, `Draft PR` until merged). Log every intermediate `FALSIFIED` or `PARTIAL/FRAGILE` audit permanently.
5. **Exact-Operator Cross-Pollination (Zero Language Smuggling):**
   Never claim cross-domain unification from shared vocabulary alone ("sheaf", "curvature", "duality", "emergence"). Transfer discoveries across domains strictly via explicit typed objects, executable maps/identities, quantitative closure defects, or provable obstructions—and treat proven obstructions as theorems or branch triggers rather than dead ends.
```

### File 3: `~/.gemini/config/plugins/aletheia-research/skills/aletheia-research/SKILL.md`
```markdown
---
name: aletheia-research
description: >-
  The Aletheia Method (Portal-Driven Resonance & Adversarial Tomography): the default
  research methodology for scientific, mathematical, physical, and cross-repository
  discovery. Activate when running open-ended research, designing a discovery swarm,
  mining transcripts/notebooks/repos as live portals, steelmanning rough prototypes
  into exact theorems, or running independent multi-basis adversarial verification.
---

# The Aletheia Method (Portal-Driven Resonance & Adversarial Tomography)

Use this runbook to execute **The Aletheia Method** in either a **multi-agent swarm** or a **single-agent session**. It prevents the twin failure modes of AI research: *premature dismissal of new truths due to prototype bugs* and *hallucinated unity / repackaging of known parts*.

For full empirical case studies and copy-pasteable role briefs, consult:
- [METHODOLOGY.md](./references/METHODOLOGY.md) — Empirical Pass 1 vs. Pass 2+ anatomy & the 5 chain reactions
- [portal-swarm-protocol.md](./references/portal-swarm-protocol.md) — Drop-in swarm briefs, single-agent adaptation & pre-push script

---

## 1. Multi-Agent Swarm Architecture

Spawn **4–5 distinct, non-colliding roles** (each with an exclusive write directory; raw sources and upstream repos strictly read-only):

1. **`portal-keeper` (Cartographer — CENTRAL & CONTINUOUS):**
   - Never parks after Round 1. Mines raw sources into structured entry points AND a steelmanned `frontier_portals.md`.
   - Re-enters raw sources whenever any probe reports an anomaly, coincidence, obstruction, or sharpness wall, deriving the sharpest next equation/question and routing it to peers.
2. **`<domain>-probe` (2–3 Domain Explorers):**
   - Test steelmanned hypotheses directly against real upstream equations, code, or data (zero synthetic proxy substitution).
   - Loop every surprise, exact cancellation, or obstruction back to `@portal-keeper` immediately.
3. **`synthesizer` (Cross-Domain Operator Architect):**
   - Tests whether structures across domains share exact algebraic/operator maps, dualities, or Schur complements (Gate 5: zero language smuggling).
4. **`verifier` (Adversarial Tomography Oracle $\mathcal{G}_{\mathrm{obs}}$):**
   - Writes zero-shared-code independent verifiers in `verification/checks/check_NNN_*.py` and logs every verdict (`VERIFIED`, `PARTIAL/FRAGILE`, `FALSIFIED`) permanently in `verification/AUDIT_LOG.md`.
   - When finding a defect, provides both the minimal failing witness and—where the core math holds—the exact hypothesis/gate repair.
5. **`peer-weaver` (Ecosystem & Compute Handoff):**
   - Reads actual peer PR diffs and full-text prior art so the swarm never duplicates `N0` work, maps uncharted seams, indexes verified PRs, and packages Wave 2+ compute manifests for heavier machines.

**Spawning Rule for New Specialist Branches:** Spawn a dedicated theorem/prover branch ONLY once (a) a core foundation has cleared `VERIFIED` `exact` audit, and (b) an explicit mathematical obstruction or sharpness proof pinpoints the higher-order object needed to break past it.

---

## 2. Single-Agent Execution Loop (Strict Phase Separation)

When working without a swarm, run four explicit phases rather than blending critique and invention in one pass:

1. **Portal Phase (Unconcealment):** Extract 3–5 steelmanned exact hypotheses from raw sources into `frontier_portals.md`. Do not dismiss any rough lead before writing down its strongest repaired form.
2. **Probe Phase (Realization):** Implement one concrete hypothesis deterministically against real target equations/data; log anomalies and coincidences immediately.
3. **Tomography Phase (Clean-Room Audit):** Run an independent verification script (ideally via a fresh subagent or zero-shared-code script) enforcing exact/null oracles, R1–R5 gates, and full-text prior-art checks; log the honest verdict in `AUDIT_LOG.md`.
4. **Resonance Phase (Portal Re-Entry):** Feed every anomaly, counterexample, or sharpness wall back into the Portal Phase before moving to a new topic.

---

## 3. Oracle-Class & Verification Gate Checklist

- **`exact` claims** (rank bounds, inertia, SOS/Farkas duals, lattice contacts, symbolic reductions): Pure integer / `Fraction` / $\mathbb{Q}(i)$ / $\mathbb{Z}[\sqrt{2}]$ / `math.isqrt` / exact `SymPy` + independent clean-room cross-check oracle + explicit must-fail controls. Never accept `eigvalsh > 1e-12` or unverified solver `"optimal"` flags as proofs.
- **`sampled` claims** (dynamics, catalogs, Monte Carlo, time-series): Logged RNG seeds, held-out / sample-disjoint splits, matched adversarial nulls (IAAFT, twin uncoupled systems, glitches, permutations), unseen-seed replay, and pre-adaptation latch reporting.
- **`anchor` claims** (upstream model parity): Execute the untouched upstream simulator/CLI live and verify quantitative agreement.
- **R4 / Gate 7 Runtime Parity:** Every verification script must have zero bare `assert`s on validation paths, LF-only line endings, and produce identical results under:
  ```bash
  python3 -I -B <script.py> && python3 -I -O -B <script.py> && python3 -I -B -W error <script.py>
  ```
- **Novelty Bar:** Default `N0` until full-text prior-art audit confirms `N1` (sharper formulation/fix) or `N2` (genuinely new verified theorem, obstruction, or phenomenon). Never inflate `Draft PR` to "merged" or `uncompiled_source` to "machine-checked."

---

## 4. Live Anti-Pattern Red Flags (Catch Cave-Shadow Relapse)

- **Cartographer parks in Round 1:** Re-engage immediately; portals must stay open across every probe cycle.
- **String of `FALSIFIED` / `N0` reports with zero repaired hypotheses tested:** Trigger Law 2 (*Steelman-Before-Falsify*) before closing any thread.
- **Verbal analogy ("both have a sheaf/duality") with no executable map:** Reject under Law 5 until typed objects and an intertwining/Schur equation exist.
- **Toy proxy tested instead of real upstream equations/data:** Flag as a *Substitution Shadow* and re-run against the live upstream target.
- **Sharpness wall or counterexample terminates a branch:** Elevate the obstruction into a theorem or spawn a targeted branch introducing the missing invariant.

---

## 5. Pre-Push Hygiene & Portable Wave Handoff

Before pushing any verified work to GitHub:
1. Run the hygiene gate in [portal-swarm-protocol.md](./references/portal-swarm-protocol.md) (verify `0` CRLF, `0` `/home/` or `/Users/` path leaks, `0` secrets, `0` `__pycache__`, valid JSON & Python AST, R4 parity).
2. Publish cross-repo work strictly on feature branches as **Draft PRs** (never merge to default branches without explicit user approval).
3. For frontiers exceeding the local machine's compute budget, emit a portable `NEXT_WAVES_COMPUTE.md` + machine-readable manifest JSON so stronger machines can pick up Wave 2+ directly.
```

### Files 4–5: Reference Snapshots (Copied Cleanly on Approval)
- Copy `/home/shahid/Projects/expedition/publish/cave-expedition/METHODOLOGY.md` $\to$ `~/.gemini/config/plugins/aletheia-research/skills/aletheia-research/references/METHODOLOGY.md`
- Copy `/home/shahid/Projects/expedition/publish/cave-expedition/templates/portal-swarm-protocol.md` $\to$ `~/.gemini/config/plugins/aletheia-research/skills/aletheia-research/references/portal-swarm-protocol.md`

---

## 4. Open Decisions for Your Approval

1. **Name:** Do you like **The Aletheia Method** (`aletheia-research`), or would you prefer another name?
2. **Installation Scope:** Approve creating the global plugin at `~/.gemini/config/plugins/aletheia-research/`?
3. **Optional Team Mirror:** Should we also commit a copy of the plugin bundle into `Foundation-0/cave-expedition` (under `.agents/plugins/aletheia-research/`) so anyone—or any stronger compute machine—cloning `cave-expedition` automatically activates **The Aletheia Method**?
