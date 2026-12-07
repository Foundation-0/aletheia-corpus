# Portal Excavation, Interposition & Convergence Report — Teamwork + BMS (Dec 05)

- **Date (UTC):** `2026-12-05`
- **Method Compliance:** Aletheia Method Laws `1–5`, `SOP-7/9/12/16/18/19/20/22b`; `$0.00` CPU-only verification; `0` secrets; `0` host-path leaks; `0` unlicensed code copied.
- **Companion Artifacts:**
  - Nested-Link DAG & `SOP-9` Repo Audit: `scratch/PORTAL_DEC05_TEAMWORK_BMS_DAG.md`
  - Zero-Shared-Code Exact-$\mathbb{Q}$ / Pure-Integer Verifier (`3x -I` bit-exact): `scratch/verify_portal_teamwork_bms.py` (output SHA-256 `40c9f81e825f396b35e422d17bd32a55bbbb2670ed3e828e70f9348c1f59eeec`, payload SHA-256 `b7b029ad89d44f011c8b6d6ef1f1853e33a02b7cccdc5db1f519331f6c58038a`, AST purity `asserts=0, divs=0, floats=0`)
  - Updated Convergence Store: `cartography/operator_cards.json` (`59 -> 63` cards, `deterministic_payload_sha256: c26c91de331b0af5...`)

---

## 1. Executive Summary & Novelty Verdict (`Law 4`)

All `5/5` root public portals fetched cleanly (`HTTP 200 OK`) and were triaged to Depth `1 -> 2` across `11` public GitHub repositories (`6` OSI `Apache-2.0`, `2` `NOASSERTION`, `2` `license: NONE` strictly quarantined — including `apgoucher/z2_eq_bm4` — and `1` dual-licensed).

| Cluster | Root Portal(s) | Core Extracted Mechanism | Law-4 Novelty & Scope | Key Obstruction / Negative Finding |
|---|---|---|---|---|
| **1. Teamwork / Autonomous Codebase Optimization** | P2 (`research.google`), P3 (`antigravity.google`) | Bottom-up branched worker fleet + isolated sole-writer clean-room Evaluator ledger + independent Victory Auditor (revoke/resume) + dependency-ordered leaf-module rewrite + search-volume economics (`Hydrogen` `4.93x` calls, `85.7%` cache hit, `2.10x` vs `1.97x` `Carbon` at `0.72x` cost) | **`N1`** architectural upgrade for Aletheia `/swarm` + `SOP-20/21/22b` (empirical numbers upstream-reported on TPU/Borg/Zircon/libgav1/DPC4) | Cheaper-model search-volume advantage **holds ONLY under a validated fast yardstick + clean-room verifier**; fails catastrophically on unverified open-ended math/audits. |
| **2. DuoDiscover** | P1 (`arXiv:2610.17184v1`) | Joint target $T$ + cheap proxy yardstick $g_T$ co-discovery (`22x–53x` faster, screening `81%–84%` edits) gated by continuous noise-filtered Kendall-$\tau$ fidelity test ($\tau \ge 0.5$, $m \ge 6$ pairs outside $2\hat{\sigma}\bar{f}_{ij}$, `95%` UCB on $\log f$ residuals, $\alpha=0.05$ permutation test) | **`N1`** exact statistical operator; Eq. (1) & Appendix E.1 Amdahl obstruction independently verified in exact-$\mathbb{Q}$ (`3x -I` PASS) | **`41%` repo / `45%` kernel validated yardsticks drift** after `~15–19` edits (Goodhart rank inversion); single task-wide proxy fails (`21%`/`33%` val) due to Amdahl share distortion. |
| **3. AI Mathematician** | P4 (`arXiv:2403.04571v2`) | Conceptual essay proposing MDL compression of global theorem basis $T(S) \subseteq S$ over provable statements $\mathcal{M}$, active epistemic-uncertainty entropy, and GFlowNet reward-proportional sampling ($P(t)\propto R(t)$) | **`N0`** conceptual essay (`0` theorems proved, `0` experiments, `0` code); exact-$\mathbb{Z}$ sanity bounds verified only for toy MDL/Hi-Lo model | Global MDL compression over $\mathcal{M}$ is **uncomputable** (undecidability + Kolmogorov complexity); finite $k$-step surrogates inherit Goodhart drift unless Lean-kernel + fidelity-gated. |
| **4. BMS Proof-Theoretic Ordinal of $Z_2$** | P5 (`MO 518288/518402`), Hunter `2307.04606`, `apgoucher/z2_eq_bm4` (`D1`), `EgoFakeFantasy/BMS-Well-Ordering-Lean` (`D2`) | Formalized claim `Z2BM4.z2_eq_bm4 : z2Ordinal = bm4Ordinal` (`46,027` LoC, `217` Lean `v4.33.0-rc1` files, `0` `sorry`, `0` custom `axiom` decls): compiles $Z_2$ Hilbert proofs into abstract machine `{call, alloc, allocBatch, fresh, pack, unpack}` with **generative opaque capability-sealed impredicative comprehension** ranked by BM4 ancestor-edge expansion | **`N1`** forensic extraction of impredicative-comprehension compiler & statement-adequacy audit; remote proof tagged **`uncompiled_remote_source`** & **`license: NONE` quarantined** | Modus-ponens recurrence $h(B)=h(A)+h(A{\to}B)+\mathrm{rk}(A)+\mathrm{rk}(A{\to}B)+4$ yields **zero tight fragment bounds** ($p_2 = |\Pi^1_2\text{-}\mathsf{CA}_0|_{\mathrm{WO}} \stackrel{?}{=} \alpha_3$ remains **OPEN**); `z2_eq_bm4` not locally kernel-checked on Lean `4.36.0` and lacks top-level OSI license. |

---

## 2. Turn-0 Domain-Stripped Interposition (`SOP-19` + `SOP-16`)

Executed live via `python3 -I -B tools/portal_ingest_interpose.py --title "<cluster>" --text "<domain-stripped primitives>" --json` across all `7` expedition pillars (including `Bayt al-Ḥikma` `SOP-16`):

| Cluster | Raw `SOP-19` Hits | Automated Pillar Hits & Matched Primitives | Law-5 Forensic Calibration & `SOP-16` (`Bayt al-Ḥikma`) Ruling |
|---|---:|---|---|
| **Cluster 1: Teamwork / Codebase Opt** | `2/7` | `verification_swarm` (`audit, cache, harness, multi-agent, self-improving`), `architecture_silicon` (`kernel, cache, roofline`) | **GENUINE:** `verification_swarm`, `architecture_silicon`, `optimization_quantization` (kernel/LoRA-ES/serving opt). **HONEST `NO_FORCED_BRIDGE`:** `Bayt al-Ḥikma` (`SOP-16`), `bio_connectome`, `physical_engineering`. |
| **Cluster 2: DuoDiscover (`2610.17184v1`)** | `2/7` | `architecture_silicon` (`loop, cuda, hbm, vllm`), `verification_swarm` (`harness, goodhart, reward hacking`) | **GENUINE:** `verification_swarm`, `architecture_silicon` (`sili-vertical`/`sm_86`/FreeToken MoE), `optimization_quantization` (`Track S175d` Pass@1 + `SiliQuant`). **HONEST `NO_FORCED_BRIDGE`:** `Bayt al-Ḥikma`, `bio_connectome`, `physical_engineering`. |
| **Cluster 3: AI Mathematician (`2403.04571v2`)** | `1/7` | `bio_connectome` (`planning` — **REGEX FALSE POSITIVE!**) | **CS-03 CATCH:** `"planning"` triggered `bio_connectome` spuriously (`NO_FORCED_BRIDGE`). **GENUINE:** `pure_math_formal` (`SiliGoedel-V3`, `math0`, Curry-Howard MDL DAG) + `verification_swarm` (active uncertainty query selection). **HONEST `NO_FORCED_BRIDGE`:** `Bayt al-Ḥikma` (classical compendia share zero exact MDL/GFlowNet operator identity), `architecture_silicon`, `bio_connectome`, `physical_engineering`, `optimization_quantization`. |
| **Cluster 4: BMS / $Z_2$ Ordinal (`518288/518402`)** | `2/7` | `pure_math_formal` (`formalization, lean 4, lower bound`), `optimization_quantization` (`pack` — **REGEX FALSE POSITIVE!**) | **CS-03 CATCH:** abstract-machine `.pack` instruction triggered `convex_covering_packing` spuriously (`NO_FORCED_BRIDGE`). **GENUINE:** `pure_math_formal` (`aletheia-frontier-specs`, `SiliGoedel-V3`, `math0` termination/certificate checkers). **HONEST `NO_FORCED_BRIDGE`:** `Bayt al-Ḥikma`, `optimization_quantization`, `architecture_silicon`, `bio_connectome`, `physical_engineering`. |

---

## 3. Deep Steelman & Exact-Operator Transfer (`Laws 2, 4, 5`)

### 3A. Cluster 1 & 2 (`#cluster-1-teamwork`, `#cluster-2-duodiscover`): Teamwork & DuoDiscover vs. Aletheia `/swarm` + `SOP-20/21/22b` + `tools/braid_matcher.py`

#### Typed Mathematical & Systems Operators Extracted
1. **Target $\times$ Yardstick Co-Discovery Map (`2610.17184v1` §2.1–2.2):**
   - Program state space $\mathcal{X}$, true objective $f : \mathcal{X} \to \mathbb{R} \cup \{\bot\}$ with cost $c_f$ (minutes to `28 h`).
   - Worker jointly picks mutable code region $T \subseteq \mathcal{X}$ with estimated Amdahl score share $w_T \in [0, 1]$ (ceiling $1/(1-w_T)$) and cheap local proxy $g_T : \mathcal{X}_T \to \mathbb{R} \cup \{\bot\}$ with speedup $r = c_f / c_g \in [20, 53]$.
   - **4 Empirical Yardstick Classes (`Table 15`):**
     1. *Reduced inputs* (`33%` kernel / `42%` repo; `63x`/`20x` faster; `75%`/`67%` validated)
     2. *Isolated hot-loop profiling harness* (`42%`/`29%`; `28x`/`11x`; `81%`/`58%` validated — highest validation!)
     3. *Filtered test subsuite* (`14%`/`24%`; `78x`/`31x`; `69%`/`51%` validated)
     4. *Static HBM-byte / instruction cost model* (`11%`/`5%`; `89x`/`52x`; `32%`/`18%` validated — caught FreeToken FP8 dispatch misroute no runtime test caught!)
2. **Noise-Filtered Restricted Kendall-$\tau$ Fidelity Operator (`2610.17184v1` §2.4, App. A.1 Eq. 1):**
   - Relative noise $\hat{\sigma}$ = `95%` upper confidence bound on pooled $\log f$ residuals across content-hash-identical re-evaluated snapshots (minimum separation `1%`).
   - Resolved pairs: $P_{\hat{\sigma}}(S) = \{(i,j) : |f(x_i) - f(x_j)| > \max(2\hat{\sigma}, 0.01)\bar{f}_{ij}\}$.
   - Restricted rank correlation $\tau(g_T, f) = (n_c - n_d)/(n_c + n_d)$ (yardstick ties excluded).
   - **Validation rule:** noise measured $\land$ $m \ge 6$ resolved distinct states $\land$ $\tau \ge 0.5$ $\land$ one-sided permutation test $p \le 0.05$. Re-tested after **every** true eval (zero extra true-eval overhead); invalidates `41%` (repo) / `45%` (kernel) of initially valid yardsticks after `~15–19` edits.
   - **Final candidate selection:** median of repeated re-evaluations chosen by Student-$t$ lower confidence bound (never raw peak).
3. **Amdahl Single-Proxy Obstruction (`2610.17184v1` App. E.1):**
   - Replacing per-target $g_T$ with a single trimmed task-wide evaluator collapses validation (`58% -> 21%` repo; `73% -> 33%` kernel), raises cost (`4% -> 29%`; `2% -> 18%`), and loses `-1.95x` repo / `-9.44` SOL points.
   - *Exact-$\mathbb{Q}$ proof (`verify_portal_teamwork_bms.py`):* With true shares $(w_A, w_B) = (4/5, 1/5)$ vs trimmed $(1/5, 4/5)$, edit $E_A$ (`2x` on $A$) beats $E_B$ (`4x` on $B$) truly ($5/3 > 20/17$), but the trimmed proxy inverts ($10/9 < 5/2$). Within-region ordering stays invariant for any $w_A > 0$.
4. **Trust-Boundary Authority Split (`P3` Fig. 3):**
   - `Sentinel` (contract + allowlist + baseline/noise spread) $\to$ `Orchestrator` (never edits source; `spawn`, `terminate`, `brief`, `transfer`, `combine`, progress-weighted allocation; holds target overlap to `5–15%` vs `40–60%` uncoordinated) $\to$ `Branched Workers + Combiner` $\to$ `Clean-Room Evaluator` (stages allowlisted diff on pristine baseline, anti-gaming audit, **sole writer** to append-only Eval Ledger) $\to$ `Victory Auditor` (independent clean-room re-run from scratch with **revoke-and-resume**). Read-only `Critic` (correctness-cheat / dominance probes) & `Analyst` (whole-fleet plateau diagnosis).
5. **Search-Volume Economics (`P3` Table 1) & Dependency-Ordered Leaf Rewrite (`P2`):**
   - `Gemini Hydrogen` vs `Gemini Carbon` across 5 DeepSeek-V4 TPU Pallas kernels: `4.93x` LLM calls (`163,797` vs `33,195`), `85.7%` vs `48.4%` prompt cache hit, `$8,826` vs `$12,305` (`0.72x` cost), achieving **`2.10x` vs `1.97x` geo-mean speedup** (`+6.6%`).
   - *Leaf-module rewrite:* schedule each module only after dependencies compile, linking every leaf against original **unmodified** conformance tests (Zircon `800k` LoC Rust; `libgav1` `170k` LoC Rust `100%` bit-exact and `20%–30%` faster than C++/hand-asm).
   - *FreeToken PR `#619` (`Apache-2.0`, merged):* `+75/-14` LoC (`2` files) spin-waiting the CPU MoE pool between layers -> direct systems transfer to `Moissanite-Labs/sili-vertical` (`8 GiB` RTX 3080 host-offloaded MoE decode).

#### Honest Architectural Diff: Teamwork / DuoDiscover vs. Current Aletheia Stack

| Dimension | Aletheia `/swarm` + `SOP-20/21/22b` + `braid_matcher.py` (Current) | Teamwork / DuoDiscover (`P1–P3`) | Exact Upgradeable Mechanism (Zero Buzzwords) |
|---|---|---|---|
| **Role & Context Isolation** | `SOP-20` thin coordinator + ephemeral workers (`share`/`branch` workspaces) + `SOP-11` external-CLI blind council (`qwen4-max`, `vibe/mistral-large-4-0`, `grok-4.7`) — **STRONGER** cross-architecture anti-monoculture than Google's same-family Gemini/Claude critics! | Context partitioned by construction; Sentinel / Orchestrator / Workers / Combiner / Evaluator / Victory Auditor / Read-only Critic & Analyst. | **Keep Aletheia's multi-family blind council (`SOP-11`), ADD explicit `Combiner` worker role + read-only whole-fleet `Analyst` on stagnation plateaus.** |
| **Proxy Evaluation & Goodhart Drift** | **MISSING!** Current tracks run full benchmarks or ad-hoc local probes with no continuous statistical rank-fidelity re-test between proxy and true objective. | Per-target `22x–53x` yardstick + continuous noise-filtered Kendall-$\tau$ ($\tau \ge 0.5$, $2\hat{\sigma}$ filter, $\alpha=0.05$ perm test) catching `41%–45%` drift automatically. | **ADD `tools/yardstick_fidelity_gate.py` (exact-$\mathbb{Q}$ Eq. 1 + `95%` UCB noise floor + exact/Monte-Carlo perm test) gating `sili-vertical`, `Track S175d` LoRA-ES, and HALO `$500` API budget.** |
| **Clean-Room Trust Boundary** | `AUDIT_LOG.md` + `aletheia audit-check` + `R5` controls + blinded external audits, but worker branches write results directly before audit. | Isolated `Evaluator` is **sole writer** to append-only ledger; stages **allowlisted diff** onto pristine baseline; `Victory Auditor` re-runs from scratch with revoke-and-resume. | **UPGRADE optimization loops to enforce allowlisted-diff staging onto a pristine read-only baseline + sole-writer append-only JSONL eval ledger.** |
| **Cross-Domain Operator Algebra** | **`braid_matcher.py` (`OPERATOR_CARD_V2`, exact-$\mathbb{Q}$ Smith `EV/cost`, State-Space Firewall, `DI` hazard wiring, Dead-End Resurrection) — STRICTLY BEYOND Teamwork/DuoDiscover!** | Operates strictly within one repository/kernel objective; zero cross-pillar algebraic lock/key matching or negative-space resurrection. | **DO NOT dilute `braid_matcher.py`; FEED DuoDiscover's verified proxy/drift telemetry back into `operator_cards.json` (`SOP-22b` closed loop).** |
| **Model-Tier Allocation** | Runbook bans `hydrogen` except trivial speed tasks (`neon`/`carbon` default). | `Hydrogen` beats `Carbon` (`2.10x` vs `1.97x` at `0.72x` cost) via `4.93x` calls + `85.7%` prompt cache hit **when gated by validated yardstick + clean-room verifier**. | **REFINE `SOP-20` policy (scoped):** allow high-volume cheaper/faster workers (`hydrogen` / `opencode-go/glm-5.3`) **strictly inside verified inner yardstick loops** backed by a clean-room true evaluator; retain `neon`/`carbon` + multi-family external council for unverified theory/audits. |
| **Stagnation / Dedup Control** | `SOP-21` cursor-watermarked Kaizen scanner (`kaizen_session_scanner.py`) catches process drift post-hoc. | Active target-overlap deduplication (`5–15%` vs `40–60%`), progress-weighted true-eval allocation (`-2.57` SOL if removed), early termination (`<=20%` eval spend on dead targets). | **ADD target-hash deduplication & progress-weighted eval quota to `SOP-21`/swarm briefs during parallel kernel/hyperparameter sweeps.** |

---

### 3B. Cluster 3 & 4 (`#cluster-3-ai-mathematician`, `#cluster-4-bms-ordinal`): AI Mathematician (`2403.04571v2`) & BMS Proof-Theoretic Ordinal (`518288/518402`)

#### 1. `arXiv:2403.04571v2` (Bengio & Whitammer, Oct 2026) — Exact Primitives & Obstructions
- **Typed Objects:**
  - Formal language $\mathcal{L}$, provable subset $\mathcal{M} \subset \mathcal{L}$, derivation DAG state $S = (V, E)$ with distinguished **global theorem basis** $T(S) \subseteq V$ (pruning local proof intermediates to control branching factor and enforce a working-memory arity bottleneck).
  - **MDL Theorem Utility:** maximize compression of $\mathcal{M}$ via small bit description length $L(T(S) \cup \{t\})$ paired with short $\le k$-step derivation reachability to unseen $s' \in \mathcal{M} \setminus S$, plus reusable symbol/lemma abstraction via Curry-Howard.
  - **Active Epistemic Exploration:** select conjectures maximizing ex-ante truth-value entropy $\mathbb{E}_{P(t\mid T(S))}[-\log P(t\mid T(S))]$ (analogous to Hi-Lo binary search: $\lceil \log_2 N \rceil$ vs $\Omega(N)$ passive queries); sample diverse high-$R(t)$ conjectures via **GFlowNet** ($P(t) \propto R(t)$) instead of single-argmax RL collapse.
- **Honest Obstruction (`Law 4` / `Law 5`):**
  - Strictly **`N0` conceptual essay** (zero theorems proved, zero empirical runs, zero Lean/Coq code).
  - **Uncomputability Wall:** Exact MDL compression over $\mathcal{M}$ is undecidable (halting/provability reduction + Kolmogorov complexity uncomputability). Practical finite-$k$ / held-out `mathlib` citation surrogates are **proxy objectives** that immediately suffer Goodhart drift unless gated by Lean `4.36.0` kernel verification (`aletheia-frontier-specs` / `SiliGoedel-V3`) + DuoDiscover-style fidelity checks!

#### 2. BMS Proof-Theoretic Ordinal (`MO 518288/518402` + Hunter `2307.04606` + `apgoucher/z2_eq_bm4`) — Forensic Audit
- **Mathematical Core:**
  - Bashicu Matrix System (BM4): matrices of nonnegative integers generated from height-$h$ seeds $S_h = ((0)^h, (1)^h)$ via ancestor-chain bad-root block copying `expand(M, n)` (independently verified in pure integers via `verify_portal_teamwork_bms.py`: `expand(seed(2), 3) == ((0,), (1,), (2,), (3,))`, `20/20` strict descent & $n$-monotonicity checks across $r \in \{1,2,3\}$).
  - Known exact fragment ordinals: $\alpha_1 = \varepsilon_0 = |\mathsf{ACA}_0|_{\mathrm{WO}}$, $\alpha_2 = \psi_0(\Omega_\omega) = |\Pi^1_1\text{-}\mathsf{CA}_0|_{\mathrm{WO}}$. Open conjecture: $p_n = |\Pi^1_n\text{-}\mathsf{CA}_0|_{\mathrm{WO}} \stackrel{?}{=} \alpha_{n+1}$, starting at $p_2 \stackrel{?}{=} \alpha_3$.
  - Rachel Hunter (`arXiv:2307.04606`) proved BM4 is well-ordered; `EgoFakeFantasy/BMS-Well-Ordering-Lean` (`Apache-2.0`) formalized Stages 0–4 and fixed-height $Z_2$ well-ordering in Lean 4 (`116,371` LoC).
- **Forensic Audit of `apgoucher/z2_eq_bm4` (`c48c241`, `46,027` LoC, `217` Lean `v4.33.0-rc1` files, `license: NONE` quarantined, `uncompiled_remote_source`):**
  - **Axiom & `sorry` Hygiene Check (via GitHub API search):** `0` occurrences of `sorry` and `0` custom Lean `axiom` declarations across all `217` files; root `Z2BM4.lean` calls `#print axioms Z2BM4.z2_eq_bm4` (Mathlib classical axioms only expected, **not locally compiled**).
  - **Answering Emil Jeřábek's Statement-Adequacy Question (`Z2BM4/Comparison.lean`, `Z2BM4/Source/SchemaChallenge.lean`):**
    - `Z2` (`SchemaChallenge.lean`) genuinely includes full two-sorted PA (`nonzero`, `injective`, `predecessor`, `addZero`, `addSucc`, `mulZero`, `mulSucc`), `extensionality`, set `induction`, and **unrestricted impredicative `comprehension {F} (a : OpenFormula sig (N::F))`** (allowing arbitrary set/number parameters and set quantifiers).
    - `z2Ordinal := ⨆ p : Presentation, Ordinal.type p.lt`, where `Presentation` requires `arithmetic : Arithmetic formula`, `recursive : ComputablePred (interprets formula)`, `transitive`, `comparable`, and `derivation : HilbertDerivation Z2 [] (sentence formula)` (minimum principle).
    - *Subtlety audited:* `Presentation` allows any arithmetic formula whose interpretation on standard $\mathbb{N}$ is computable (not syntactically restricted to $\Delta^0_1$ inside $Z_2$), which makes the upper bound `z2_le_bm4` **at least as strong** as the $\Delta^0_1$/PR definition; for the lower bound `bm4_le_z2`, `fixedHeightPresentation h` explicitly constructs a computable arithmetic presentation (`Comparison.Padded h`) covering every seed segment. `bm4Ordinal` orders generated arrays by **strict expansion descent** (`GeneratedStrictDescent`, nonempty paths of strict expansions).
  - **Answering Hanul Jeon's Impredicative-Comprehension Question (`Z2BM4/Source/IntrinsicZ2Compiler.lean`, `IntrinsicComprehensionLeaf.lean`, `IntrinsicFuelUnpack.lean`):**
    1. `extensionality` is eliminated first by `SetTransportTranslation` (`Item1PeirceSetEquality.prepareRestricted`), leaving the arithmetic minimum-principle conclusion unchanged.
    2. Each **impredicative comprehension** instance $\exists Y \forall n (n \in Y \leftrightarrow \varphi(n))$ is compiled into **generative opaque capability sealing**:
       - `.fresh r D` allocates a fresh set descriptor $Y$ at row $r$ bound to a private `authority D Y` marker.
       - `.pack` seals a witness of `family D n` under `authority D Y` into an opaque `mem n Y` token.
       - `.unpack` (`IntrinsicFuelUnpack.lean`) unseals `mem n Y` using `authority D Y`. Crucially, `token.col` has `key.col` (`authority D Y`) as a BM4 ancestor at row $r+2$ (`isAncestor ... (r+2) key.col token.col = true`). Executing `.unpack` triggers a **BM4 expansion move (`Item1IntrinsicUnpackGeometry.fromEdge`)** anchored at `(key.col, token.col)`, copying the stored payload + captured environment into the expanded matrix (`copyColumn ... 1`, `copyNames`) while **strictly descending** the global BM4 ordinal fuel budget!
    3. **Converse (`|BMS| <= |Z_2|`):** For externally fixed height $H$, builds a recursive certified presentation via model-internal reflecting pairs (`HullClosure` + `DirectSeed` first-gap theorem), finite positive-rule expansion certificates (`ExpansionCertificate`), and nonstandard-length checker soundness (`CertificateSyntaxChecker` + `CertificateTraceSound`) in every Henkin model, then applies two-sorted completeness (`18,021` LoC — `84.5%` smaller than upstream `116,371` LoC).
  - **Exact Obstructions (`Law 5`):**
    1. **Modus-Ponens Height Blowup:** $h(B) = h(A) + h(A \to B) + \mathrm{rank}(A) + \mathrm{rank}(A \to B) + 4$ destroys fragment tightness — gives only $|F| \le |\mathrm{BMS}|$ for fragments $F \subset Z_2$, leaving **$p_2 = |\Pi^1_2\text{-}\mathsf{CA}_0|_{\mathrm{WO}} \stackrel{?}{=} \alpha_3$ completely OPEN**.
    2. **Pure-`Init` Lean `4.36.0` Termination Boundary:** Full BMS well-foundedness exceeds $\Pi^1_1\text{-}\mathsf{CA}_0$ and cannot be proved via elementary structural recursion in Pure-`Init` Lean without impredicative/transfinite induction. **Exact transferable bridge to `SiliGoedel-V3` / `aletheia-frontier-specs` / `math0`:** transfer **bounded-height finite positive-rule expansion certificate checkers** (and OSI-licensed `Apache-2.0` `EgoFakeFantasy/BMS-Well-Ordering-Lean` + `sorrachai/SplayTree-Deque-Ordinal-Inverse-Ackermann-Bound` ordinal-potential proofs) as checkable termination certificates for proof-search guards, never untrusted prose!

---

## 4. Live Convergence Integration (`braid_matcher.py` + `3x -I` Verification)

### 4.1 Zero-Shared-Code Verification (`scratch/verify_portal_teamwork_bms.py`)
- **`3x -I` Bit-Exact Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `PASS` (`sha256: 40c9f81e825f396b35e422d17bd32a55bbbb2670ed3e828e70f9348c1f59eeec`; `asserts=0, divs=0, floats=0`):
  - DuoDiscover Eq. (1): Faithful proxy with 2 within-noise jitter swaps gets restricted $\tau = 1$ ($p = 1/180 \le 0.05$, vs unfiltered $\tau = 11/15$); Goodhart-inverted proxy gets $\tau = -1$ ($p = 1$); `R5` all-jitter negative control yields `0` resolved pairs (fail-closed `None`).
  - DuoDiscover App. E.1 Amdahl obstruction: exact-$\mathbb{Q}$ proof that trimmed shares invert $E_A$ vs $E_B$ (`5/3 > 20/17` true vs `10/9 < 5/2` trimmed) while preserving within-region order.
  - BMS pure-integer checks: `expand(seed(2), 3) == [[0],[1],[2],[3]]`, `20/20` strict descent & $n$-monotonicity checks, `3`-step chain verified, `5`-step MP linear height bound `= 41`.
  - AI Mathematician toy MDL/Hi-Lo bounds: `16/7` basis compression ratio, `10` active binary queries for $N=1024$.

### 4.2 `cartography/operator_cards.json` Ingestion & `braid_matcher.py` `3x -I` Receipts
Ingested `4` strictly validated `OPERATOR_CARD_V2` cards via `tools/braid_matcher.py --ingest-card` (`59 -> 63` cards, `store_sha256: c26c91de331b0af5...`; `129 -> 153` pairwise matches, `+19` triples, `+20` 2-hop chains, `5` firewall rejections intact):

| Verification Command | `3x -I` Status | Output SHA-256 (prefix) | Payload SHA-256 (prefix) | Key Metrics |
|---|---|---|---|---|
| `braid_matcher.py --selftest --json` | **`PASS`** | `4eebdc5102cddde5` | `99d3cb3b84677f09` | `63` cards, `14/14` R5 controls `PASS`, `7/7` pillars |
| `braid_matcher.py --match-all --json` | **`PASS`** | `39d49385dbd3dcc9` | `061ef72dccfe34f9` | `153` pairs (`+24`), `50` top triples (`19` new `P443..446`), `50` 2-hop (`20` new) |
| `braid_matcher.py --resurrect-kills --json` | **`PASS`** | `17235aad4eabf13f` | `37343849e88c8488` | `45` resurrectable (`6` new direct + `12` transitive), `3` honest open walls, `4` firewall-blocked |
| `braid_matcher.py --emit-top-braids 10 --json` | **`PASS`** | `c720dbcabd4f7521` | `07ae8e443de516f0` | **`#1` overall expedition probe is now `P443 -> Track S175d`!** |

#### Top Newly Unlocked `LOCK x KEY` Pairs, Triples & Dead-End Resurrections
1. **Top Unexplored Expedition Probe (`#1` overall, Cross-Pillar Dead-End Resurrection, `EV/cost = 3013/100 = 30.1300`):**
   `portal:P443_duodiscover_yardstick_fidelity[KEY_DUODISCOVER_YARDSTICK_KENDALL_GATE] -> frontier:track_s175d_midstack_lora_es[PASS1_SAMPLE_POWER_AND_DYADIC_BIAS]` (`verification_swarm -> optimization_quantization`).
2. **Highest-EV Pairs (`EV/cost = 1679/50 = 33.5800`):**
   `P443[KEY_DUODISCOVER_YARDSTICK_KENDALL_GATE] -> thread:14_halo_dec13_competition[EXPONENTIAL_API_BUDGET_BURN & PASS1_SAMPLE_POWER_AND_DYADIC_BIAS]` (cutting rate-limited `$500` outer evals via validated fast local yardsticks!).
3. **Top Newly Unlocked Triplewise Co-Locks (`19` total):**
   - `P443 + audit:exp_braid_tournament_w1 -> (EXPONENTIAL_API_BUDGET_BURN + PASS1_SAMPLE_POWER_AND_DYADIC_BIAS) @ thread:14_halo_dec13_competition`
   - `P443 + thread:10_p440_cmopd_band_l1_dyadic_ci -> (EXPONENTIAL_API_BUDGET_BURN + PASS1_SAMPLE_POWER_AND_DYADIC_BIAS) @ thread:14_halo_dec13_competition`
   - `P443 + P444 -> (EXPONENTIAL_API_BUDGET_BURN + SYCOPHANTIC_COUNCIL) @ thread:14_halo_dec13_competition`
4. **Top Cross-Pillar Dead-End Resurrections (`6` direct, `12` transitive):**
   - `P443 -> frontier:track_s175d_midstack_lora_es` (`30.1300`)
   - `P444[KEY_TEAMWORK_CLEANROOM_LEDGER_AUDITOR] -> portal:P433_lluiseriksson_lean_audit[PROSE_VS_KERNEL_VERIFICATION_GAP]` (`5589/200 = 27.9450`)
   - `P444 -> rag:track_s163_ternary_a16_carving` (`17043/700 = 24.3471`), `P444 -> portal:P446_bms_z2_ordinal_compiler` (`24.3471`), `P444 -> portal:P445_ai_math_mdl_gflownet` (`24.2650`), `P444 -> rag:track_s158_sop_gap_curator` (`23.6708`).
   - `P444[KEY_TEAMWORK_DEPENDENCY_LEAF_REWRITE] -> thread:01_siliqwen4_b2pro[PURE_PY_DISPATCH_015TPS]` (`759/32 = 23.7188`, `verification_swarm -> architecture_silicon`).
5. **Honest `UNRESOLVED_OPEN_WALL`s Preserved (`3`):** `UNCOMPUTABLE_MDL_THEOREM_OBJECTIVE` (`P445`), `BMS_FRAGMENT_MP_HEIGHT_BLOWUP` (`P446`), and `REMOTE_LEAN_UNVERIFIED_UNLICENSED` (`P446`).

---

## 5. Preregistered Stage-1 Experiments (`SOP-12`, Appended to `EXPERIMENTATION_QUEUE.md`)

1. **`EXP-DUODISCOVER-YARDSTICK-GATE` (`$0` CPU -> Guarded `sm_86`):** Build `tools/yardstick_fidelity_gate.py` (exact-$\mathbb{Q}$ Eq. 1 noise-filtered Kendall-$\tau$ + `95%` UCB $\log f$ residual floor + exact/stratified permutation test + sole-writer append-only clean-room ledger) and run a 15-seed blind benchmark against `Track S175d` LoRA-ES / `sili-vertical` kernel candidates and HALO `PacedWhiteCircleGate`. **Kill Gates:** `KG-1`: `>= 70%` outer true-eval reduction at matched/better true score; `KG-2`: `>= 95%` detection within `<= 5` true evals on planted Goodhart drift; `KG-3`: `0%` false promotion under `2%–5%` injected jitter; `KG-4`: `3x -I` bit-exact, `0` floats/`ast.Div`/bare `assert`s.
2. **`EXP-BMS-CERT-EXPANSION-AUDIT` (`$0` CPU, Pure-`Init` Lean `4.36.0`, Clean-Room Apache-2.0 Only):** Implement a clean-room Pure-`Init` Lean `4.36.0` (`[]` axioms) bounded-height (`h <= 3`) finite positive-rule BMS expansion certificate checker (strictly avoiding unlicensed `apgoucher/z2_eq_bm4` code; referencing only public mathematics & `Apache-2.0` `EgoFakeFantasy/BMS-Well-Ordering-Lean` / `sorrachai/SplayTree-Deque-Ordinal-Inverse-Ackermann-Bound`) and test it as a termination-certificate verifier inside `SiliGoedel-V3` / `aletheia-frontier-specs`. **Kill Gates:** `KG-1`: `lake build` `0` warnings + `leanchecker --fresh RC=0` + `[]` axioms; `KG-2`: rejects `100%` of `>= 10` R5 forged/cyclic expansion certificates fail-closed; `KG-3`: zero code derived from unlicensed repos (`LICENSE_AUDIT=PASS`).
