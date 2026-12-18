# Portal 3 Excavation Report — hexagon:2612.02490v1

Working dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_hexagon_2612_02490/`
All artifacts: `raw_paper.txt`, `raw_paper_meta.json`, `link_dag.json`, `sop19_interpose.json`, `FINDINGS.md`, this report. No GitHub pushes, no PRs opened.

## 1. Acquisition (Anti-Skim K-11)

- Landing page: `https://hexagonmath.org/2612.02490v1` (127 KB HTML, saved as `page.html`).
- PDF: `https://hexagonmath.org/pdf/2612.02490v1` (412,789 bytes, 37 pages, PDF 1.7, saved as `paper.pdf`); full text extracted with `pdftotext -layout` into `raw_paper.txt` (2,236 lines) — read end-to-end, all 10 sections + Appendix A + 27 references.
- TeX source: 14 files enumerated at `/src/2612.02490v1/files` and downloaded to `src/*.tex` (115 KB total): abstract, arithmetic, cost, formal, gaussian, introduction, lifting, main, nets, references, search, shells, tate, windows.
- Metadata (id, ORCID, license, subjects, MSC, provenance, hashes) in `raw_paper_meta.json`.

## 2. What hexagonmath.org is

"Hexagon" — a public-beta arXiv-style preprint repository for math/TS run by the "Hexagon Mathematics Foundation". Automatic compile screen plus human moderation within ~48h; acceptance means dissemination/preservation, **not** correctness ("incorrect proofs of famous conjectures will often be rejected without comment"); permanent versioned identifiers (no DOI yet); depositor-chosen CC license; AI systems cannot be contributors, but AI-generated text is admitted with mandatory provenance labels. The record here is labeled **"Primarily AI-generated text / Human understanding: no parts."**

## 3. The paper, read end-to-end

**Title:** Elliptic Curve Discrete Logarithms in L[1/2] Time. **Author:** Kaiyi Zhang (Tsinghua; ORCID 0000-0002-2294-3523). v1, 15 Dec 2026 (PDF header 16 Dec), 37 pp., CC BY 4.0. Subjects math.NT, cs.CC, cs.SC, cs.LO; MSC 11Y16, 11G20, 14H52, 68Q25.

**Claim.** A deterministic classical single-tape Turing machine solves ECDLP on *arbitrary* elliptic curves over any explicitly presented F_q in worst-case bit time `L_q[1/2, √12] = exp((√12+o(1)) ln q ln ln q)`.

- **Theorem 1.1** (machine-checked existence): for some absolute c>0 a fixed deterministic single-tape machine solves it in `L_q[1/2,c]` — proved in Lean 4.30.0-rc2 in release `ec-dlog-lean-v1` (508 local modules; axiom audit allows only propext, classical choice, quotient). This is a *different algorithm* from Theorem 1.2 and carries no explicit constant.
- **Theorem 1.2** (explicit √12): a different deterministic single-tape machine in `L_q[1/2, √12]` — argued by hand in Sections 3–10; the paper itself states "The explicit bound has no end-to-end formal verification."

**Architecture of the argument.** (i) Elliptic nets (Stange) build a weight `W_v` with `W_v = 0 ⟺ R_v = O`; Prop 3.2 telescopes a chain 0=A_0<…<A_t=M (M odd, prime to p) into `Ω(v) = Σ_{j<t} C_{b_j,v} W_{(A_{j+1}+A_j)v+2e} ∏_{h≠j,j+1} W_{A_h v+e}²` with **Ω(v) ≠ 0 exactly when R_v = O**. (ii) Candidate logarithms are digit vectors base B=A_rad²+1, Y=B^g, summed over spheres `‖x‖₂=J`; Lemma 4.1 gives a unique balanced shortest representation per sphere (squared-norm gap ≥ 2), so a nonzero subsum isolates the solution and digits are recovered successively. (iii) Each sphere sum is evaluated by degenerating all points to the nodal curve y²+xy=x³ (Section 5, Tate equation, integral theta formulas (5.6)–(5.8)), reducing to lattice Gaussian sums with affine interval constraints. (iv) Theorem 9.1 evaluates `Σ_{z∈Z^s} e^{−πG(z)} e(Q(z)) ∏ 1[intervals]` to error 2^{−M} in time `2^{O(s + d log log n)} poly`; Theorem A.1 does the unrestricted s-dim lattice Gaussian in `2^{O(s)}(N+P)^{O(1)}` via Voronoi-cell CVP (Micciancio–Voulgaris). (v) Lemma 10.4 simulates the two-region schedule on one tape; final cost `T ≤ D* Y^10 + Y^6 n^{d/2}` with `d ~ √12 n/log₂n`, `log₂ Y = (1/√12+o(1)) X_n`, `X_n = n log₂ n`; `limsup log₂T/X_n ≤ max(10/α, 6/α+α/2)` minimized at α=√12 → **√12**, excess `(α−√12)²/(2α)`; space `D* Y²` bits.

**Context the paper itself cites:** Shoup's generic-group lower bound is inapplicable only because coordinates are used; Diem's subexponential applies to extension-field families; Semaev's 2^{O(b log b)} for F_{2^b} is heuristic; Akshima et al. (ePrint 2026/3187) give 2^{O(b^{1/4}/(log b)^{1/4})} expected for prime fields given the order; Kaarelson claims p^{2/h+o(1)}.

## 4. Credibility assessment — H4 flag

Classify as **H4 (extraordinary, unverified, likely-invalid claim; treat all bounds as unproven)**:

1. A uniform L[1/2] for *general* ECDLP would break all elliptic-curve cryptography — the most extraordinary claim possible in this area — and the record itself declares **zero human understanding** of any part; tools: OpenAI Codex + Lean 4.30.0-rc2.
2. The only machine-checked component (Thm 1.1) is an *existential* constant for a *different* algorithm; the explicit √12 (Thm 1.2) is expressly not end-to-end verified, and the two supplementary Lean proofs "take tape locality and the clock calculation as hypotheses."
3. The sister claim in the same ecosystem (Liu–Zhang–Ren, ePrint 2026/3020; companion hexagon:2612.01628v1) was **refuted as specified** by Saroha (ePrint 2026/3145): slower than exhaustive search for every prime below 2^{2^{2^{524279}}} due to a parameter (ε=2^{−17}, ρ≥2^{17}) that prevents the recursion from starting. Same "lattice Gaussian sum certification" pattern.
4. Independent verifier (kzoacn/math issue #3, enkynakamura) validated only Sections 3–5 on 12 small instances; Sections 6–10 (where the cost bounds live) untouched.
5. Open PR #6 proposes strengthening to L[1/2, √6] for j=0,1728 — escalation pattern typical of the account, which hosts ~100 public repos including goldbach-proofs, NP-intersect-coNP, graph-isomorphism, knapsack, Shor.

Domain: **pure math / computational complexity** (number theory + algorithms). Not physics/bio/materials; not ML/RL.

## 5. Author graph & nested links (`link_dag.json`)

- ORCID 0000-0002-2294-3523 (Kaiyi Zhang, public, created 2021-01-01).
- GitHub `kzoacn`: ~100 public repos, all `private==false`; `kzoacn/math` (public, 172★, 43 forks, 8 open issues): branches = [main] only; 13 releases (ec-dlog-lean-v1, ec-dlog-sqrt12-v1, dlog-v1…v2.4, binary-dlog-v1…v1.3); PRs: #1 open (binary-dlog comparator challenge), #4 open (√12 cost model in Lean 4.37), #6 open (√6 for j=0,1728), #7 closed (unconditional single-tape TM0 formalization of Thm 1.2); issue #3 = independent verifier report (gist link).
- Companion: hexagon:2612.01628v1 (finite-field DLOG via lattice Gaussian sums, same provenance label); GitHub preprint trees at commits c2c6968… and branch dlog-v2.2.
- Cited attack/companion records: ePrint 2026/3145 (Saroha refutation), 2026/3020 (refuted), 2026/3187 (Akshima et al.); arXiv 0803.0728, 1504.01175, 2505.22382, math/0504570, 0710.1316, 1812.04425; kaarelkaarelson/fast-ecdlp (public, Apache-2.0, Lean 4 ECDLP formalization, 6★).
- Our orgs checked per SOP-9 (public only, open PRs enumerated): Foundation-0 (194 public repos incl. math0, incentre-lattices, point-charges, continuum, gravity, fractals, physics0, bayt-al-hikma, aletheia, cave-expedition), Moissanite-Labs (siliquant >40 open PRs, holosphere 6, silikernels 8, weft >60), aska-physical (works: 7 open PRs). No overlap with this paper's claims found in any of them.

## 6. Domain-stripped operator extraction (Law 5, verbatim)

- `L_q[1/2,c] = exp((c+o(1)) ln q ln ln q)`; with `b=⌈log₂q⌉` this is `2^{O(b log b)}`; Thm 1.2 constant **c = √12**.
- Parameters (4.1): `a=⌈√n⌉, d=⌈√12·n/⌈log₂n⌉⌉, g=⌈a/d⌉, A_rad=2^{⌈n/2a⌉}, B=A_rad²+1, Y=B^g`; `log₂Y=(1/√12+o(1))X_n`, `X_n=n log₂ n`.
- Final clock (10.5): `T ≤ D*·Y^10 + Y^6·n^{d/2}`; `limsup_{q→∞} log₂T/X_n ≤ max(10/α, 6/α+α/2)`, min at `α=√12`, excess `(α−√12)²/(2α)`; space `D*·Y²`.
- Prop 3.2: `Ω(v)=Σ_{j<t} C_{b_j,v} W_{(A_{j+1}+A_j)v+2e} ∏_{h≠j,j+1,0≤h≤t} W_{A_h v+e}²`, `Ω(v)≠0 ⟺ R_v=O`.
- Lemma 4.1: unique balanced rep on a sphere, `|x_j|≤(B−1)/2`, squared-norm gap ≥ 2.
- Lemma 6.1 (common weights): `H_h=⌊hN₀²/12⌋, N₀=4B`, ∃ rational `c₀…c_{H_h}` with `Σ c_j a_j(z)=1 ∀z`, computable in `(B+h)^{O(1)}` bit ops. Example 6.2: A=2,B=5,h=2,H=66: `c₀=1, c₂=−15, c₆₆=1/3` (denominator divisible by 3 — needs the Section 7 p-adic lift).
- Thm 9.1: constrained lattice Gaussian, d intervals, dim s → error 2^{−M} in `2^{O(s+d log log(n+4))}·(1+log₂(2L)+log₂(n+2))^d·n^{O(1)}`.
- Thm A.1: unrestricted `Σ_{z∈Z^s} exp(−π‖z−a‖²_A)e(Q(z))` to error 2^{−P} in deterministic time/space `2^{O(s)}(N+P)^{O(1)}` (vs Elkies–Kieffer `2^{O(s log s)}` for reduced-argument theta).
- Lemma 10.4 (single-tape): `(1+R₀)^{O(1)}[(G+N₀+1)(1+S+S₀)+N₀(L₀+1)(1+S₀)]` transitions.
- Obstructions/sharpness walls: Shoup generic-group Ω lower bound evaded only via coordinate use; no known general-ECDLP subexponential; √12 constant unverified; sister-claim parameter wall `ρ ≥ 2^{17}` (Saroha).

## 7. Turn-0 interposition (`sop19_interpose.json`) + cross-check

Tool run: `portal_ingest_interpose.py --title … --text <stripped operators> --json` → `pillars_hit 3/7`, `rag_available: true`, gate `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`.

| Pillar | Hit | Exact-operator transfer or obstruction |
|---|---|---|
| optimization_quantization | yes (lattice, voronoi) | **Transfer (partial):** sphere-sum isolation (Lemma 4.1) + common-weight identities (Lemma 6.1) are covering/rounding operators → braid into SiliQuant covering-radius distortion (track-s165, s249, `op:lattice_sphere_packing`). **Obstruction:** Lemma 6.1 weights are rational with denominators divisible by p (Example 6.2); transfer to finite-precision quantizers blocked exactly there unless a p-free variant exists. |
| pure_math_formal | yes (lean 4, lower bound) | **Transfer:** Thm A.1's `2^{O(s)}` lattice-Gaussian claim vs Elkies–Kieffer `2^{O(s log s)}` is a checkable exact operator; elliptic-net weight `W_v=0⟺R_v=O` ports to Foundation-0/point-charges-style energy-minimization certificates (PRs #22/#34/#38). **Obstruction:** no end-to-end Lean proof of √12; Thm 1.1 covers a different algorithm. |
| verification_swarm | yes (verifier, worst-case) | **Transfer (strongest):** the claim's own gaps — unverified √12, hypothesis-only supplementary Lean proofs, untouched Sections 6–10, Saroha-style parameter walls — are exactly the audit-check/mutate patterns of Foundation-0/aletheia and track-s160/s224 (pure-Init Lean audits). |
| architecture_silicon | no | No genuine operator (single-tape simulation is generic TM accounting, not a silicon operator). |
| bio_connectome | no | No hit. |
| historical_heritage | no | No hit (bayt-al-hikma: no Islamic-heritage operator in the paper). |
| physical_engineering | no | No hit (gravity/continuum/physics0/aska-physical: nothing physical in the paper). |

RAG top hits (gate EXACT_OPERATOR_VERIFIED): track-s224 (pure-Init Lean 4.36 audits), Foundation-0/cave-expedition, track-s17 (Sylvester inertia), track-s21a (conformal/log-radial shells), track-s165/s249 family — consistent with the transfers above.

## 8. High-leverage next strikes (falsifiable, with kill gates)

1. **Lean audit of `ec-dlog-lean-v1` (Thm 1.1).** Rebuild the 508-module Lean 4.30.0-rc2 archive; audit every declaration in namespace ECSolve against the allowed axioms (propext, Choice, Quotient) and check the machine-compiler step actually discharges the prefix-cost premise of AlgorithmBits.lean. **Kill gate:** any extra axiom/`sorry`, or a definitional gap between the simulated TM and the `SearchAt(c)` clock — either kills the only machine-checked leg. If it survives clean, Thm 1.1 stands as a formally verified subexponential ECDLP (still world-shaking). Model: `gpt-6.3-astra`.
2. **Saroha-style parameter audit of Sections 6–10 (Thm 1.2).** Hunt for a parameter whose required minimum (ε, ρ, precision P₀, or the `2^{O(s)}` CVP recursion depth) exceeds `log log q` for all q below an explicit astronomical bound — i.e., prove the √12 machine is slower than exhaustive search below `2↑↑k` for explicit k. **Kill gate:** exhibit such a parameter with explicit threshold; if none exists after checking (4.1), (5.2), (7.4), (8.2)–(8.3), (10.4), the cost analysis survives this class of attack. Model: `gpt-6.3-astra`.
3. **Generic-group disproof attempt via Prop 3.2.** Test whether the weight `Ω(v)` can be evaluated using only black-box group operations on P, Q (no coordinates). If yes, Shoup's Ω(√r) lower bound applies and the claim is false outright. **Kill gate:** a clean reduction of (4.6) to a generic-group oracle kills the paper decisively; if coordinate access is essential and irreducible, the evasion is at least consistent. Model: `gpt-6.3-astra`.
4. **Cross-pollination braid: common-weight identities → SiliQuant.** Port Lemma 6.1 / (6.3)–(6.4) as a deterministic residue-class weighting scheme for lattice quantizer rounding, targeting provable per-residue weight-1 covering in the spirit of track-s165/s249. **Kill gate:** the p-divisible denominators (Example 6.2, Section 7 lift) block any p-free finite-precision realization — strike succeeds only if a denominator-free variant is found. Model: `gpt-6.3-astra` (math), `qwen4-max` (implementation).

## 9. Files

`REPORT.md` (this file), `FINDINGS.md` (≤35 lines), `raw_paper.txt`, `raw_paper_meta.json`, `link_dag.json`, `sop19_interpose.json`, plus working artifacts `page.html`, `paper.pdf`, `src/*.tex`, `about.html`, `companion.html`, `eprint3145.html`.
