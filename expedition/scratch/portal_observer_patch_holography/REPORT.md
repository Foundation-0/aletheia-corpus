# Portal Excavation Report: FloatingPragma/observer-patch-holography
**Date:** 2026-12-18 · **Track:** Portal 2 full-repo excavation & Turn-0 interposition (SOP-9, SOP-10, SOP-16, SOP-18, SOP-19, SOP-23; Anti-Skim K-11; Laws 1–5)
**Excavator:** Command Code session, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/`

---

## 1. Portal identity

**Observer Patch Holography (OPH)** — "a formal, rigorous mathematical description of a Universe that reads itself into existence. Observers are fundamental, objectivity is the quotient of observer consensus."

- **Owner:** FloatingPragma org (single public repo) = **Bernhard Mueller / Pragma Research Inc.** (github: muellerberndt). Contact: info@floatingpragma.ai.
- **Vitals:** 780★, 106 forks, 5.22 GB git size (1.67 GB blobs at HEAD; 6,113 tree entries), created 2026-01-18, last push 2026-12-18 (same day as excavation). 4 open issues, 1374+ PRs lifetime, 20 releases (r2061→r2083, Dec 2026 cadence ~2–4 days).
- **Content mix:** 1,646 Python, 1,190 JSON, 793 Markdown, 458 Lean, 133 LaTeX, 43 PDF, 1,041 npy/npz binary records (~1.5 GB), 70 OpenTimestamps `.ots` proofs, 24-chapter book.
- **The defining equation (closure principle):**
  > **T(𝔘) = R(D(𝔘)) ≅ 𝔘**
  >
  > 𝔘 = complete history (observers and records included); D(𝔘) = account of rules/size observers recover from their own records; R = build the machine inside and run it. "Anything that can consistently account for its own existence exists."
- **Mission stance (from README):** prove (1) no contradiction (explicit model, machine-checked), (2) fully closed (nothing outside, EPR-completeness), (3) indistinguishable in every detail (frozen predictions before data). Explicitly **no uniqueness claim**: "Construction before uniqueness" (AGENTS.md).
- **Working method:** AI-agent research swarm (AGENTS.md is a binding agent contract; PR authors MarioPoneder, brieuc-dlf, docxology at 10+ merged PRs/day; human owner reviews and files upstream). Issues #1134–1148 form a "Completion CP-00..CP-13" milestone program; #1078 = standing "search for programme-wide OPH obstructions and stopping criteria."
- **Red-flag-adjacent:** an official TEO memecoin on Base whose fees route to Mueller; repo states the token "has no role in the theory." Everything else about the repo is aggressively anti-hype (see §5).

## 2. Census (SOP-9, anti-skim)

- **Branches (100):** `main` plus research/experiment codenames — `research/charged-*`, `frame-transport-*`, `codex/oph-*` (13th–16th publication/science/joint replays), `fix/*-audit-20261005`, `maintainer/*`, `integration/pr*`, `dependabot/*`. No hidden physics on branches: they are worktree lanes of the same program (spot-checked via API tree).
- **Open PRs (#1374, #1373):** "Unison Arc: recover hidden write intervals from local observations…" (brieuc-dlf), "Test independent clocks and five echoes on Unison Arc with 20 Collider settlements" (MarioPoneder). Recent merged: paired-seam clocks, v5 gravity clock vs field spectrum, charged motion/spectra, OW-13 phase discrimination, charge-weighing, inertial-mass limits — a daily drumbeat of small, titled, tested experiments.
- **Issues:** nightly-CI failures (bot); substantive: #1216 "[Physics] Identify the correct repair and memory law", #1148 CP-12 stopping rules, #1090/#1089/#1088/#1087 (docxology audit lane of #1078): "Configuration Gibbs equilibrium alone does not select inertia", "Exact CPTP feedback escape lies outside every single-product exponential", "no same-action intertwiner", "Whole native M66/M78 cannot serve as the twelve-central-port A1 carrier" — an internal obstruction-audit lane with teeth.
- **Author graph (SOP-10/18):** `link_dag.json` — FloatingPragma org (1 repo) → muellerberndt (50 public repos: OPH ecosystem + **cadence** 679★ "no-backprop settling neural networks" + large-defect-collider simulator + OPH-FEP-Synergetics) → openwave-labs/openwave (53★, the 31-criteria open physics-simulator standard OPH must meet). Co-authors: Alexander Osika (EtherWorks), **Daniel Ari Friedman (Active Inference Institute / FractiAI — Friston-FEP lineage)**, Brieuc de La Fournière (brieuc-dlf). Outbound: floatingpragma.ai (FAQ/experiments), oph-book site, PhilPapers MUEFOC synthesis paper, Zenodo DOI 10.5281/zenodo.24191882, in-browser Large Defect Collider, 6 Bitcoin blocks as custody anchors.

## 3. What OPH claims (steelman-first, Law 2)

The stack (each paper states premises; Lean files machine-check the steps):

1. **Layer 1 — the machine.** A sphere subdivided from an icosahedron 202 times: 20×4²⁰² ≈ 8.26×10¹²² cells, each an "echosahedron" (icosahedral cell, 12 ports, 30 seams, 20 faces). Cells hold loads {0,1,2}, pairwise **repair**: compare, even out, spare unit allocated by a fair coin made of two noisy readings of a corner-shared memory; transfer kicks the memory (waves). Reference law: **Unison Arc**. The screen capacity 4.86×10¹²² bits.
2. **One history from many observers.** Confluence: every legal repair order ends in one agreed state (Consensus paper Thm 4.1; Lean AbstractRewriting). Journal after k rounds = contact-ball radius k (Thm 7.1; ObserverReceiptShells) → news moves 1 contact/round = light cone. No-signalling (DependencyCone, NoSignalling). Causal order = read-order partial order, least shared linear extension (Thm 8.2; ObserverProtocol). Agreement defined as r_O(x_P) = τ(r_O(x_Q)); **"What a loop returns when it does not close is what physics calls a gauge field."**
3. **Quantum theory in the records.** Additive effect valuations ⇒ Born rule Tr(ρE) for exactly one ρ (finite **Busch–Gleason**, Lean-checked); Lüders update uniquely preserves certainty; Tsirelson 2√2 for two rooms, 2 for commuting notebooks; patch readings converge to a 2+1-D quantum field (Thm 4.4).
4. **Forces.** **Twelve faithful, reversible, commutator-closed port answers with every icosahedral turn an answer ⇒ 𝔤 ≅ 𝔲(1)⊕𝔰𝔲(2)⊕𝔰𝔲(3)** (Gauge paper Thm 4.2; Lean A5OPH). Colour-neutral patterns carry whole charges; global group **S(U(3)×U(2)) = (SU(3)×SU(2)×U(1))/Z₆** (Z6Descent). Anomaly freedom selects one generation and fixes hypercharges up to one factor.
5. **Space/time/gravity.** Three slow directions; causal-order = journal-containment; 4-volume = event count; proper-time clocks; Lorentz group from sky-circle maps; **given a ruler and a clock, the observer's ball is the static de Sitter patch**; **Λ = 12π/A**; fixed cell count ⇒ w = −1 exactly at every epoch; **entropy+area budget at fixed volume ⇒ Einstein's equation** in ten boosted frames (Jacobson-style; diamond-kernel coefficient 4πℓ⁴/15, ×2π = 8π²ℓ⁴/15, Lean-checked; continuum identification is an explicit premise in the theorem type). Dark matter = shared records: full boundary counts them, luminous inventory doesn't ⇒ extra source at ordinary strength.
6. **The numbers.** Cell area P = 1.6309682414 l_P² from the α fixed point ⇒ Λ = 1.0708×10⁻⁵² m⁻² (1.7% below Planck), H₀ = 66.79 km/s/Mpc (Planck 67.4±0.5), age 13.92 Gyr, n_s = 1−P/48 = 0.96602, level 201/203 would change Λ by ×4. SPARC: 0.151 dex with one fitted a₀.
7. **Self-reference.** "The Universe reads itself into existence" via T(𝔘)=R(D(𝔘))≅𝔘; observers are future humans who build the machine. Hypothesis, not theorem.

## 4. Local verification performed (SOP-19 discipline; read-only, `python3 -I -B`, zero `__pycache__`)

Sparse blob-filtered clone (all text files; binary npz excluded, then lazily fetched only where needed — 30 MB of records).

| Check | Command (isolated venv python) | Result |
| --- | --- | --- |
| Cosmology postdiction | `python -I -B -m model cosmology` | ✅ reproduces exactly: Λ = 1.0708×10⁻⁵² m⁻², H₀ = 66.7912, age 13.918 Gyr, horizon 17.692 Gly, nats 3.369×10¹²² — closed-form Decimal arithmetic from (level 202, P, Ω_m, CODATA) |
| Fixed carrier checks | `python -I -B -m model carrier` | ✅ exit 0: 12 ports / 30 seams / 20 faces / 120 automorphisms; levels 0–2 = 20/80/320 cells, seam digests match registered SHA256 |
| Settlement replay, byte-exact | `python -I -B -m model` | ✅ 3 spheres (20/80/320 homes, seeds 1801/2/3) re-settled from seed → **records identical byte-for-byte**; first+last home agree on shared active-history digest |
| Unison tests | `pytest -q test_unison.py test_enclosure.py test_record_law.py` | ✅ 25 passed |
| Lean static gate | `check_lean_library.py` | ✅ "no admission [sorry/admit], no axiom, every module built" (137,025 Lean lines, 335 files; native_decide forbidden) |
| FZ-11 dispersion identity (my check) | numpy Taylor fit over 12 icosahedral vertex directions | ✅ Σ(k·uᵢ)²/k² = 4 and Σ(k·uᵢ)⁴/k⁴ = 12/5 **exactly** ⇒ **C4 = −a²/20 verified to 4+ digits**; B0 within anisotropic contamination of a⁴/840; ratios consistent with B0/C4² = 10/21 |
| Not run locally | `lake build` (Mathlib build, hours/GB — CI badge + static gate + file-level reading accepted); `check_custody.py` (needs opentimestamps RPC/bitcoin libs; block headers checked via explorers per docs) | ⚠️ deferred, low risk |

## 5. Rigorous audit (Law 3/5): what is real, what is declared, what is circular

**Genuine exact content (steelman):**
- **Gauge classification theorem is real mathematics.** A 12-dim faithful commutator-closed compact Lie algebra with A5 acting by inner automorphisms and exactly a 1-dim fixed space is u(1)⊕su(2)⊕su(3). Proof: compact ⇒ centre⊕simple ideals; dims ≤12 compact simple = {3,8,10}; centre-zero forces 3+3+3+3, excluded because A5-fixed dimensions per su(2)-ideal ∈ {0,3} (trivial vs injective icosahedral action; A5 ⊄ SO(3)-axis stabilizers) but total fixed = 1; hence centre = 1, semisimple = 11 = 3+8. Counterexamples (u(1)¹², su(2)²⊕u(1)⁶, u(1)) show each of the four conditions is load-bearing. The A5 core (fixed line, no Z6 in A5, Z6 in SL(2,5), module-iso ≠ bracket, A5 ⊄ SU(2)) is Lean-checked; the Killing–Cartan classification is cited (Knapp) and **not** formalized (their docstring says so).
- **Busch–Gleason finite form, Lüders selection, Tsirelson, no-broadcasting, Robertson** — Lean formalizations of known theorems, correctly stated (I read the statements).
- **Jacobson-chain coefficient algebra** — ∫₀^ℓ 4πr²(ℓ²−r²)/(2ℓ)dr = 4πℓ⁴/15 proved exactly in Lean; premises (continuum kernel ID, ten frames, conserved stress) visible in theorem types — honest.
- **Koide circulant** — eigenvalues a+2ρcos(δ+2πk/3); Q = 1/3+(2/3)(ρ/a)²; Q = 2/3 ⟺ ρ/a = 1/√2 ⟺ equal Hilbert–Schmidt split; positive chamber |δ| ≤ π/3−arccos(1/2r), balance ⇒ |δ| ≤ π/12 = 15°. Clean, machine-checked, correct.
- **Icosahedral dispersion** (FZ-11/12): ω² = (1/2a²)Σᵢ[1−cos(a k·uᵢ)] with C4 = −a²/20, B0 = a⁴/840, B6 = ±2a⁴/7875 (vertex) / −a⁴/12600 (edge), ranks 1–5 vanish, rank-6 unique I6, orientation in SO(3)/A5 — I verified C4 exactly; genuine combinatorics.
- **Yang–Mills module is brutally honest**: proves only "commuting projections ⇒ Loewner domination ⇒ finite representation gap"; states "pairwise commutation is discharged **nowhere**"; the continuum certificate (OS reconstruction) is "the genuine open problem and is **untouched**"; Δ_YM = Δ_rep is Assumption 9.2. **The Clay problem is not solved and the repo says so explicitly.**
- **Evidence discipline is real and unusual:** predictions frozen on Bitcoin (OTS, 6 blocks) *before* data, with per-target kill rules at stated σ; "a miss is published as prominently as a hit"; FZ-01's registered Λ band (2.84618–2.84878×10⁻¹²²) **excludes their own 202-split value (2.797×10⁻¹²²)** — they pre-registered their own likely miss. Byte-exact replays; premise tables; refutation criteria per claim; internal audit issue lane (#1078/1090).

**Vacuity/circularity findings (the important part):**
1. **The α "fixed point" is declared-with-knowledge, not derived.** Both readings are `\tagSupplied`: α_out = (P−φ)/√π (golden-ratio area rule) and A(P) built from MSSM one-loop slopes (33/5, 1, −3), 8 declared thresholds, an SU(2)/SU(3) area rule ℓ̄_SU2(4π²α₂)+ℓ̄_SU3(4π²α₃) = P/4, and a colour factor S = 1−3α₃/π that "stands in for the strong force … and has no derivation." The paper says it plainly: "the chains were written down when the measured value was known, so **no prediction is claimed**." Solutions 136.9948 / 137.0356601 vs measured 137.035999 (2.5 ppm). With measured hadronic screening the chain gives **136.383, which excludes the measured value** — the missing link is admitted. **Consequence: every downstream "postdiction" (Λ, H₀, age, n_s, a₀, τ window) inherits P from this declared chain.** What IS proved: uniqueness per chain (Banach, |g′| ≤ 0.0725, interval-enclosed), pure-number lemma, and a genuine impossibility theorem (no count of states fixes screening).
2. **Level-202 selection is calibration, not prediction.** Levels 201/202/203 give H_Λ = 110.53/55.27/27.63; the observed band admits 202 only because the spacing is ×4. The 1.7% Λ agreement is then arithmetic on the same observation. The **discrete ×4 spacing is** a rigid, falsifiable structure (and FZ-13/DESI is genuinely being watched: 4.3σ tension already declared).
3. **The physical bridge is open at every rung above the math.** Their own premise tables say: no record of the reference law shows a gauge field travelling between cells ("every record comes out the same as with a plain two-level clock"), the measured particle spectrum is **not** detected among the records, no observer has read the areas/clocks/ten frames that turn the entropy ceiling into the gravity balance, the third direction is a supplied calculation, and the quantum-vs-classical Gaussian ambiguity is open (a Bell test would settle it). The closure principle T(𝔘)=R(D(𝔘))≅𝔘 and "every consistent solution exists" are **philosophy, not theorems** (no Lean file touches them).
4. **Koide ancestry is declared** ("the balance was first abstracted from the measured triple") — agreement says little, miss would kill; they say exactly this (FZ-10).
5. **Dark-matter fit is MOND-shaped**: two composition rules + one fitted a₀ ⇒ Tully–Fisher and 0.151 dex on 115 held-out SPARC galaxies, but 6 diffuse dwarfs overshoot ~2×, 6/7 lensing bins underpredicted, 10/115 galaxies admit no common scale — the standard shared-record failure modes, honestly tabulated.
6. **Simulations are tiny** (20–5,120 homes) versus 8.3×10¹²² claimed cells; all big-scale claims are theorems-plus-premises, not runs.

**Domain classification:** theoretical physics / quantum-gravity-adjacent / holography-in-the-observer-sense, with a substantial exact-math core (Lie classification, finite quantum foundations, icosahedral combinatorics, interval fixed points). **H4 status: heterodox foundations.** The empirical layer is postdiction + calibration with falsifiable frozen targets; the grand claim (our Universe is the level-202 sphere) is unfalsified but unsupported at the rungs above. Methodological hygiene is top-decile for the genre; the memecoin is a hygiene outlier.

## 6. Turn-0 interposition (SOP-16/19) — `sop19_interpose.json`

Tool: `tools/portal_ingest_interpose.py --title "FloatingPragma/observer-patch-holography" --file <stripped summary>` → 5/7 pillars hit, 8 RAG hits, gate status EXACT_OPERATOR_VERIFIED on top hits.

| Pillar | Score | Assessment (exact vs vocabulary) |
| --- | --- | --- |
| Architecture & Silicon (HoloSphere/Cayley/loops) | 8 | **Exact**: non-closing-loop gauge field = nonabelian Čeck 1-cocycle ⇔ our Cayley loop transport (S131/S132), braid Hodge 1-cocycles; Z6-descent ⇔ our 600-cell/H4-Paley-Hadamard lineage (S224/S225) since 2·A5 ⊂ unit quaternions |
| Pure Math & Formal (math0, interval, Lean) | 8 | **Exact**: Banach + interval-enclosed fixed point ⇔ our interval-arithmetic/Krawczyk anchors; Lean 4 certificate culture ⇔ core-init/S48/S70; "no count fixes screening" ⇔ Farkas-style impossibility (quotient-lp-bounds) |
| Physical & Manufacturing (gravity/mechanics) | 6 | **Exact**: Jacobson entropy-area chain ⇔ Foundation-0/{gravity,continuum}; Λ=12π/A, diamond kernel 4πℓ⁴/15 |
| Optimization & Quantization (SiliQuant/Weft) | 2 | **Exact at the operator level**: fair-coin spare allocation = dithered/stochastic rounding (Schuchman condition), entropy ceiling = max-entropy dither; balanced-ternary-like loads |
| Verification & Swarm (Aletheia/CS) | 1 | Process convergence: Bitcoin-anchored frozen claims ⇔ ground0 cryptographically anchored theorem index; agent-swarm audit lanes ⇔ our formal-claims-audit |
| Bio/Connectome | 0 | no hit (correct) |
| Historical/Bayt al-Hikma | 0 | no hit (correct — vocabulary only elsewhere) |

RAG archive hits: Foundation-0/cave-expedition, tracks S138/S139 (wave-17 exact-operator interposition), S149 (Gate-5 congruence boundaries), Foundation-0/fractals, ramanujan, S90 (Z/Q exact-operator tomography + Lean 4.36), S130 (LoopCD Strang Pure-Init), S89 (heritage corpus). Law-5 guard recorded: candidates require exact operator or obstruction — satisfied by the four exact links above; "holography/entropy/lattice" as vocabulary **not** counted.

Live open-PR cross-check (SOP-9): Foundation-0 open PRs are math0/incentre-lattices exact-bound work (Erdős 311 rate, Cayley scattering backbone #180 — loop vocabulary, no collision); Moissanite-Labs/holosphere #29 "Certify finite-shell defects and **Golay–Hamming codebooks**" (nearest exact collision: codebook certification ↔ Strike 2 dither/quantization); Moissanite-Labs/weft #389/#391 state-parity exact-distance checks (parity/budget discipline — process only); aska-physical/works #44–47 (barrier solves, voltage Jacobian signs, photonic-mesh passivity) and aska-physical/optifab #41–42 (SSH edge norm in Lean, Mecanum nullspace) — no exact collision with OPH content; the gravity/continuum convergence (row 3) remains the physics-side link. No open PR in our portfolio requires retraction or amendment in light of this portal.

## 7. High-leverage frontier strikes (falsifiable, kill-gated)

**Strike 1 — Nonabelian descent on the icosahedral seam net (physics0 + math0 + S224/600-cell braid).**
Enumerate all closed loops of the seam/face graph on levels 0–2 (20/80/320 cells — carriers already fetched and verified) and compute the port-action monodromy class; test whether the Z₆ descent to S(U(3)×U(2)) is forced by loop closure or needs an unstated assumption. Uses the exact 2·A5 ⊂ SU(2) quaternion structure shared with our 600-cell work. **Falsifiable:** if >1 of the 4 candidate global forms survives loop closure on reachable levels, or descent needs extra data, the Z6Descent premise chain is underdetermined → upstream obstruction report (SOP-23). **Kill gate:** loop-monodromy is trivial on all reachable levels (premise untestable at our scale) or enumeration exceeds bounded budget. **Model: qwen4-max** (combinatorial enumeration + code).

**Strike 2 — Schuchman-dither theorem for the Unison Arc fair gate (SiliQuant/Weft braid).**
Prove in Lean 4: the two-noisy-readings contrast allocation is exactly fair ⟺ the noises are independent of the measured difference and of each other (classical dither theorem), and the 0.003-nat entropy-ceiling identity is the max-entropy property of uniform dither; then independently recompute the fair-gate statistic (390,964 kept / 391,294 reversed / 39,903,840 comparisons) on the fetched records, including the correlated-noise cases their QUIET.md flags. **Falsifiable:** identity must hold within claimed tolerance on all records; if any reachable correlated configuration breaks the entropy ceiling, the gravity premise "each fair coin sits at the ceiling" has an obstruction → upstream issue. **Kill gate:** theorem strictly weaker than Schuchman AND all records pass → nothing to report, kill. **Model: gpt-6.3-astra** (pure math + Lean).

**Strike 3 — Close the last unformalized input of their headline theorem (formal-claims-audit + math0, upstream PR opportunity).**
Formalize in Lean 4 (Pure-Init style, our core-init/barba-dyadic discipline): every compact simple real Lie algebra of dimension ≤ 12 is isomorphic to su(2), su(3) or so(5) — the one classical citation (Knapp) inside the "twelve ports force the SM algebra" theorem that their own docstring flags as not in Mathlib. Braid with our E8/A5/H4 lineage (S15c/S15d). If it compiles: an independent certificate of their strongest result **plus** an upstream PR (SOP-23). **Falsifiable:** the classification is a fixed, checkable claim. **Kill gate:** if Mathlib's Lie structure theory cannot carry it within bounded effort, downgrade to the corollary actually needed (dimension exclusion 11 = 3+8, 12 = 3+3+3+3 via root-system dimension arithmetic only); if even that stalls, kill. **Model: gpt-6.3-astra.**

**Strike 4 — Finite-witness obstruction search for the entropy-area stationarity premise (Foundation-0/{gravity,continuum} braid).**
Their own premise table says stationarity (record entropy + area/4G at fixed volume) "has not been read on the records of the reference law" — the rung the whole gravity chain rests on. Run an exact finite search: on levels 0–1 (20/80 homes) enumerate reachable record configurations with exact rational arithmetic and decide whether entropy+area stationarity at fixed volume can FAIL (boundary non-empty and non-stationary). **Falsifiable:** a single failing witness configuration = an obstruction requiring an extra condition in their gravity theorems → upstream issue #1078 material; failure-to-fail across a complete search = positive finite evidence + a Lean-checkable finite theorem. **Kill gate:** complete search infeasible at level 1, or boundary always empty/vacuous on all reachable configurations → kill. **Model: claude-fable-5-2** (extreme frontier non-RL physics/foundations).

## 8. Outputs & provenance

- `REPORT.md` (this file), `FINDINGS.md` (≤35 lines), `sop19_interpose.json`, `link_dag.json` — all in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/`.
- `repo/` = sparse blob-filtered clone (readable tree + lazily fetched carriers/records, ~200 MB incl. .git); venv with numpy/scipy/pytest/sympy for re-verification (recreate: `python3 -m venv venv && venv/bin/pip install -r repo/requirements.txt` minus OTS deps).
- Zero `__pycache__` written; all repo code executed read-only under `-I -B` with a throwaway venv; no pushes, no PRs, no GitHub writes.
