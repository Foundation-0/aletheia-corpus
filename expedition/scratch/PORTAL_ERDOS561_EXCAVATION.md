# Deep Portal Excavation & Formal Audit — `rleshner/erdos-561`

**Portal:** [`https://github.com/rleshner/erdos-561`](https://github.com/rleshner/erdos-561)  
**Excavator:** `portal-erdos561`  
**Audit Date (UTC):** `2026-12-04`  
**Interposition Receipt:** [`INTERPOSE_ERDOS561.json`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/INTERPOSE_ERDOS561.json) (`aletheia.turn0_interpose.v1`, `4/7` pillars hit, `8` `EXACT_OPERATOR_VERIFIED` RAG hits)  
**Protocol:** Full Aletheia Laws 1–5 + `SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`/`CS-28`, `SOP-22`, `SOP-23`.

---

## Executive Verdict

| Audit Dimension | Status | Exact Evidence |
|---|---|---|
| **Visibility & License (`SOP-9`)** | **PASS (Public MIT)** | `private == false`, `MIT`, default branch `main`, `2`★ / `0` forks, `0` PRs / `0` issues. |
| **Mathematical Scope (`Law 2 / OWN_TERMS_FIRST`)** | **FULL FORMULA** | Exact two-graph size Ramsey formula $\hat{R}(F_1, F_2) = \sum_{k=2}^{s+t} \max_{i+j=k}(n_i + m_j - 1)$ for all $s, t \ge 1$ and antitone $n_i, m_j \ge 1$ (including single-edge stars $K_{1,1}$). |
| **Statement Fidelity (`Law 2b`)** | **FAITHFUL / ZERO VACUITY** | Matches `google-deepmind/formal-conjectures@9097e2f` (`FormalConjectures/ErdosProblems/561.lean`) verbatim; verified non-vacuous across `fromRel`, `sizeRamsey`, `IsContained`, `F \ R`, `Antitone`, `Finset.sup`, `ℕ`-sub. |
| **Static Lean Hygiene (`383` files / `156,571` LOC)** | **CLEAN** | `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `opaque`, `0` `native_decide`, `0` `grind`, `0` `unsafe`, `0` `implemented_by`, `0` `extern`, `0` `partial`, `0` `ofReduceBool`; `379/379` lib modules reachable (`0` orphans, `0` missing imports); `102` `set_option` all benign (`maxHeartbeats`/`maxRecDepth`/`linter.unused*`). |
| **External Kernel Replay (`e295aeb88d`, Commit 1)** | **VERIFIED** | `plasma-ai/erdos` rebuilt `e295aeb88d` offline in sandbox on Lean `v4.33.1`, passed `Comparator` + empty-env kernel replay of **`45,087`** constants (`1,295` statement constants), axioms strictly `[propext, Classical.choice, Quot.sound]`, plus fresh-context graded fidelity review. |
| **CI & Replay Status on `HEAD` (`db0a8793c1`, Commit 2)** | **UNVERIFIED GAP** | Commit 2 (`db0a8793c1`, `"Proof cleanup"`, `221` files changed, `+8,398 / -41,742` LOC) has **NO green CI run** (sole run `#47255729709` **cancelled** after `71s` by `rleshner`) and **NO external replay receipt** yet (`plasma-ai/erdos` & `open-math-agents#188562` still pin `e295aeb88d`). |
| **Local Live Checks (Zero Multi-GB Downloads)** | **ALL PASS** | `proof-search/Gap2OverflowArithmetic.lean` compiled exit `0` on **both Lean `4.33.1` and Lean `4.36.0`**; `scripts/AuditAxioms.lean` compiled exit `0` at both `e295aeb88d` & `db0a8793c1` on Lean `4.33.1`; `tools/gen_api_index.py --check` passed (`2,164` decls / `379` mods). |
| **Pure-`Init` Lean `4.36.0` (`literal-[]`) Feasibility** | **TIERED YES** | **Immediate (`~250–400` LOC):** constructive `[BEFRS78]` upper bound, base cases ($D \le 2, s=1$), Ferrers duality, pure-`ℕ` derandomized domination (`sum_pow_convex_le`), `Gap2OverflowArithmetic`. **Full theorem (`156k` LOC):** mathematically 100% finitary/Choice-eliminable (via `Bool`-matrix `SimpleGraph` + decidable `Nat.find` + constructive Edmonds blossom replacing `SimpleGraph.tutte`), high engineering lift. |

---

## 1. Repository & GitHub Deep Excavation (`SOP-9`, `SOP-10`, `SOP-18`)

### 1.1 Repository Metadata, Branches, PRs, Issues, Commits, & CI (`SOP-9`)
- **Repository:** `rleshner/erdos-561` (`private: false`, `license: MIT`, `size: 2906` KB git pack, `stargazers_count: 2`, `forks_count: 0`, `open_issues_count: 0`).
- **Timestamps:** Created `2026-11-28T23:33:37Z`, pushed `2026-12-04T02:59:04Z`, updated `2026-12-04T10:07:12Z`.
- **Branches (`1` total):** `main` (`db0a8793c1fef38c3173b83218e08b50ced299a1`).
- **PRs / Issues:** `0` open PRs, `0` closed PRs, `0` open issues, `0` closed issues.
- **Commit History (`2` commits total):**
  1. `e295aeb88d59b15a0eeb2036712ea7d074a001fc` (`2026-12-03T23:48:10Z`, Robert Leshner): `"Formalize Erdős problem 561 in Lean"` — `400` `.lean` files (`396` library modules, `11,527,624` bytes reported in `open-math-agents#188562`).
  2. `db0a8793c1fef38c3173b83218e08b50ced299a1` (`2026-12-04T02:58:58Z`, Robert Leshner): `"Proof cleanup"` — `221` files changed (`6` added, `23` deleted, `192` modified), `+8,398 / -41,742` lines (`-33,344` net LOC; `383` `.lean` files / `379` library modules remaining). Added `BaseCases/SingleStar.lean`, `Engine/LayerWidths.lean`, `Engine/MaxCut.lean`; deleted 23 redundant arithmetic/peel files; made `m!"..."` and `: Nat` explicit in `scripts/AuditAxioms.lean`; updated README line anchors (`Erdos561.lean#L104` $\to$ `#L76`).
- **CI Workflows (`1` workflow, `0` green runs):**
  - `.github/workflows/verify.yml` (`Verify the proof`, triggers on `push`, `pull_request`, `workflow_dispatch`; `ubuntu-24.04`, `timeout-minutes: 180`; runs `python3 scripts/verify.py --fetch-cache`).
  - **Sole recorded run:** `#47255729709` on `db0a8793c1` (`push`, actor `rleshner`, `2026-12-04T02:59:10Z` $\to$ `03:00:21Z`, duration `71s`) — **`conclusion: cancelled`** during step `"Build and verify all Lean sources and API catalogs"` after `checkout` and `leanprover/lean-action` succeeded. Neither commit `e295aeb88d` nor `HEAD` (`db0a8793c1`) has a green GitHub Actions run in `rleshner/erdos-561`.

### 1.2 Full Cloned Directory & Source Census (`/tmp/portal_erdos561`, `HEAD = db0a8793c1`)

| Subtree | `.lean` Files | Lean Lines | Bytes | Role |
|---|---:|---:|---:|---|
| `Erdos561.lean` | `1` | `102` | `5,419` | Top-level `shiftFam_step3_k0` dispatcher & exported `Erdos561.erdos_561` |
| `Erdos561/Core/` | `11` | `4,850` | `246,550` | `Defs`, `UpperBound`, `Reductions`, `EdgeColoring`, `LovaszFactor`, `LovaszConverse`, `GallaiEdmonds`, `MatchingCore`, `CompSubgraph`, `ExactCases`, `LovaszBound` |
| `Erdos561/BaseCases/` | `9` | `5,365` | `340,435` | `UniversalD2` (`139.6 KB`), `GeneralLovaszParity`, `GeneralLovaszPeel`, `MaxBounded`, `UniversalMatching`, `SmallD`, `MultiLovasz`, `SingleStar`, `StarsVsOne` |
| `Erdos561/Engine/` | `13` | `14,607` | `888,151` | `IteratedLovasz` (`278.4 KB`), `DominationD4` (`160.9 KB`), `SurplusDomination` (`128.4 KB`), `SimFamily`, `Domination`, `ShiftFam`, `ShiftFamExtract`, `VDTutteBerge*`, `StarForestBridge`, `LayerWidths`, `MaxCut` |
| `Erdos561/Step3/` | `8` | `7,242` | `454,167` | `Step3Branch1`, `Step3ClosedForm`, `Step3NonShift`, `NonShiftTools`, `Step3Branch1Resid`, `Step3Closure`, `ComponentBounds`, `LayerBounds` |
| `Erdos561/Gap2.lean` + `Gap2/` | `228` | `76,625` | `4,713,568` | Pure Branch I (`a_1, b_1 \ge 3, D \ge 5`): `CaseIK0`, `CaseII` (`FitBdry`, `NoTrig`, `Triggered`, `SwapRem`), `Arith`, `Core` |
| `Erdos561/Gap3.lean` + `Gap3/` | `109` | `46,925` | `2,967,529` | Non-Shift (`\min(a_1, b_1) = 2, D \ge 3`): `Core/ShiftFamK0`, `CaseIK0`, `Leaf2` (singleton $K_*$), `Leaf3` ($|Ks| \ge 2$ + `PrefixCount` Fibonacci budget) |
| `proof-search/` | `3` | `826` | `42,736` | `Gap2OverflowArithmetic.lean` (`import Std` counterexample), `Gap2SingletonOverflow.lean`, `GapCombinedResidual.lean` |
| `scripts/AuditAxioms.lean` | `1` | `29` | `1,228` | Lean 4 `module`/`import all` all-declaration axiom auditor (`#audit_project_axioms`) |
| **Total Lean** | **`383`** | **`156,571`** | **`9,659,783`** | **`379` lib modules (`379/379` reachable from `Erdos561.lean`, `0` orphans, `0` missing imports)** |

- **Non-Lean artifacts:** `README.md` (`42L`), `CITATION.cff`, `LICENSE` (MIT), `lean-toolchain` (`leanprover/lean4:v4.33.1`), `lakefile.toml`, `lake-manifest.json` (`10` locked packages), `scripts/verify.py` (`107L`), `tools/gen_api_index.py`, `3` generated API catalogs (`Engine/API_ENGINE.md` `676` decls / `42` mods; `Gap2/API_CASEII.md` `1,070` decls / `228` mods; `Gap3/API_LEAF2_3.md` `418` decls / `109` mods — total `2,164` decls verified via `gen_api_index.py --check`), `Erdos561/Gap2/TRIG_NOTRIG_API.md`, and `7` historical research memos in `docs/history/` (`PAPER_PROOF_GAP2.md`, `PAPER_PROOF_UNIFIED_NONSHIFT.md`, `PROOF_LEAD_GENERAL_ST.md`, `SEAMB_REGIME3_HANDOFF_PROOF.md`, `SEAM_B_REGIME3_PROOF_PLAN.md`, `SEAM_B_SMALL_HANDOFF_MEMO.md`, `WORKING_PAPER_PROOF_GAPS23.md`).
- **AI Attribution Recorded by Author:** `README.md` credits Robert Leshner as author and Google Neon + OpenAI Astra for completing the mathematical proofs; `docs/history/` notes also credit Antigravity for adversarial counterexample testing and proof verification; `open-math-agents#188562` credits `Agent: antigravity / Model: Gemini 4 Neon`.

### 1.3 Author `rleshner` Public Portfolio Scan (`SOP-10`, All Verified `private == false`)
- **Profile:** Robert Leshner (`@rleshner`, New York, NY, `@superstateinc`, `https://superstate.com/`, `31` followers, `6` public GitHub repos; Hugging Face `rleshner`: `0` models, `0` datasets).

| Repo (`private == false`) | Fork? | License | Lang | Stars | Updated (UTC) | Scope & Cross-Portal Relevance |
|---|---|---|---|---:|---|---|
| [`rleshner/erdos-561`](https://github.com/rleshner/erdos-561) | No | MIT | Lean `4.33.1` | `2` | `2026-12-04` | **Target portal:** full size Ramsey formula for star forests (`Erdos561.erdos_561`). |
| [`rleshner/erdos-51`](https://github.com/rleshner/erdos-51) | No | `null` | Lean `4.33.1` + Py + LaTeX | `0` | `2026-11-28` | Exact inverse-totient fibers ($L(a)/a \approx 2.0449755\dots$), `Erdos51Progress.lean` + `verify_fibers.py` (`python3 -IB`), partial progress on Erdős #51. |
| [`rleshner/graph-state-false-approvals`](https://github.com/rleshner/graph-state-false-approvals) | No | MIT | Lean + LaTeX | `2` | `2026-11-27` | Sharp false-approval supremum ($p$ for $p \le 1/2$, $1$ for $p > 1/2$) in Ganguly (`arXiv:2611.27300v2`) matroid-circuit graph-state quantum secret sharing; includes `Challenge.lean`/`Solution.lean`/`comparator.json` and `5,134`-player finite Lean witness (`\ge 99.0028\%` at $p=0.6$). |
| [`rleshner/three-check-qutrit-codes`](https://github.com/rleshner/three-check-qutrit-codes) | No | `null` | Lean `4.24.0` + Py + LaTeX | `0` | `2026-11-26` | Exact classification (`8` classes at $n=5$, `22` at $n=6$, `12,888` at $n=12$) & all-length counting identity for distance-2 three-check qutrit ($\mathbb{F}_3$) symplectic stabilizer codes; verified vs Danielsen catalog. **Direct sibling to `Foundation-0/gfq-codes`.** |
| [`rleshner/erdos`](https://github.com/rleshner/erdos) | Yes (`plasma-ai/erdos`) | — | — | `0` | `2026-12-04` | Used to submit `plasma-ai/erdos#71` & merged PR `#72` recording E0561 claim. |
| [`rleshner/open-math-agents`](https://github.com/rleshner/open-math-agents) | Yes (`lefttosolve2/open-math-agents`) | — | — | `0` | `2026-11-28` | Used for `open-math-agents#188562` (Erdős 561 review request) and ~30+ OEIS proof PRs (`2026-11-29`). |

### 1.4 Outbound Nested Link DAG (Depth `1 -> 2`, Public-Only, `SOP-18`)
```text
rleshner/erdos-561 (HEAD: db0a8793c1; Verified C1: e295aeb88d)
 ├──[D1: formal statement pin] google-deepmind/formal-conjectures@9097e2f90e66d2f6244209cb1c07f7120d17ec53
 │    ├──[D2: statement file] FormalConjectures/ErdosProblems/561.lean (PR #7124 by AItoBit; issue #791 by mo271)
 │    ├──[D2: sizeRamsey def] FormalConjecturesForMathlib/Combinatorics/SimpleGraph/SizeRamsey.lean
 │    ├──[D2: active upstream PR] formal-conjectures#9232 (yingchen066, 2026-12-04): BEFRS78 upper-bound variant -> Palomar PALOMAR-2026-12-04-000016 (yingchen066/lhd-extremal-graphs-lean@c5d87a4)
 │    └──[D2: primary source] https://www.erdosproblems.com/561 & [BEFRS78] Burr-Erdős-Faudree-Rousseau-Schelp, Indag. Math. (1978), 187-195
 ├──[D1: lake-manifest.json] leanprover-community/mathlib4@0df444a360 (v4.33.1) + batteries, aesop, Qq, proofwidgets, importGraph, LeanSearchClient, plausible, Cli (v4.33.0)
 ├──[D1: author claim PR/issue] plasma-ai/erdos#71 (closed) & #72 (merged 2026-12-04T02:26Z)
 │    ├──[D2: problem record] wiki/problems/ramsey_theory/E0561/_index.md (status: solved, 7 claims: BEFRS78, GySc02, DJKR25, FLN26 arXiv:2606.04439 withdrawn v1, Cipollini 2026-08, tienxion 2026-09, Leshner 2026-12)
 │    ├──[D2: kernel replay receipt] library/.../leshner_2026_size_ramsey_numbers_star_forests/evidence/verify/replay_receipt.md (Comparator + empty-env replay of 45,087 constants on e295aeb88d)
 │    └──[D2: statement fidelity grade] library/.../evidence/verify/statement_fidelity/grade.md (fresh-context Claude Opus 5.5 reviewer + separate grader: PASS, full scope)
 └──[D1: review request] lefttosolve2/open-math-agents#188562 (open, 2026-12-04T00:08Z)
      ├──[D2: problem tracker] https://lefttosolve.com/p/Erdos561.erdos_561
      └──[D2: checker limit] lefttosolve2/open-math-agents@f821b6a/tools/large_proofs.txt (512 KiB default / 4 MiB exception vs 11.5 MB C1 / 9.66 MB C2)
```

---

## 2. Rigorous Formal & Mathematical Audit (`Laws 2, 3, 4, 5` — `A -> B` Polymerized Lens)

### 2.1 Stage A (`OWN_TERMS_FIRST`): Exact Problem & Literature Baseline
- **Exact Statement (Erdős Problem #561 / `[BEFRS78]` Conjecture, p. 194):** For integers $s, t \ge 1$ and weakly decreasing sequences $n_1 \ge \cdots \ge n_s \ge 1$, $m_1 \ge \cdots \ge m_t \ge 1$, let $F_1 = \bigsqcup_{i=1}^s K_{1, n_i}$ and $F_2 = \bigsqcup_{j=1}^t K_{1, m_j}$ be vertex-disjoint star forests. Let $\hat{R}(F_1, F_2) = \min \{ e(H) : H \to (F_1, F_2) \}$ be the two-graph size Ramsey number (minimum edge count of a finite simple host graph $H$ whose every red/blue 2-edge-coloring contains a red copy of $F_1$ or a blue copy of $F_2$). Then:
  $$\hat{R}(F_1, F_2) = \sum_{k=2}^{s+t} \ell_k, \qquad \ell_k := \max_{\substack{1 \le i \le s,\; 1 \le j \le t \\ i+j = k}} (n_i + m_j - 1).$$
- **Editorial Clarification (`plasma-ai/erdos`):** The text on `erdosproblems.com/561` defines only the 1-graph $\hat{R}(G)$ in sentence 1 before asking for $\hat{R}(F_1, F_2)$ in sentence 2; `[BEFRS78]` p. 187 and `FormalConjectures/ErdosProblems/561.lean` use the canonical 2-graph definition.
- **Prior Refereed Boundary:** `[BEFRS78]` Thm 1 (1978) proved uniform forests ($sK_{1,n}$ vs $tK_{1,m}$); `[GySc02]` Thm 2 (2002) proved sparse rapid-drop cases $\binom{\ell_k}{2} > \sum_{i \ge k} \ell_i$; `[DJKR25]` (*Ars Math. Contemp.* 25, 2025) proved $s=1$, $s=2$ with $n_1=n_2$ (both requiring $m_t \ge 2$), all odd star sizes, and uniform odd vs $m_1$ odd, $m_t \ge 2$. `[FLN26]` (`arXiv:2606.04439`) withdrew its full v1 claim after 1 day. Thus $s=2$ ($n_1 > n_2$), arbitrary mixed/even forests, and single-edge-star ($n_s = 1$ or $m_t = 1$) cases were open in refereed literature prior to Leshner's Lean formalization.

### 2.2 Stage B (Domain-Stripped Mathematical Architecture of `rleshner/erdos-561`)
1. **Constructive Upper Bound (`Erdos561/Core/UpperBound.lean:220-345`):**
   - Host graph $H_0 = \bigsqcup_{k=2}^{s+t} K_{1, \ell_k}$ has exact edge count $\sum_{k=2}^{s+t} \ell_k$.
   - For any coloring $(R, H_0 \setminus R)$, define threshold index sets $A_i = \{\text{idx} : \deg_R(c_{\text{idx}}) \ge n_i\}$ and $B_j = \{\text{idx} : \deg_B(c_{\text{idx}}) \ge m_j\}$. Failure of greedy injective embedding on both sides yields $(i, j)$ with $|A_i| \le i$ and $|B_j| \le j$, yet every $\text{idx} < i + j + 1$ satisfies $\ell_{\text{idx}+2} \ge n_i + m_j - 1$ (by antitonicity), forcing $\text{idx} \in A_i \cup B_j$ and contradicting $i + j + 1 \le |A_i \cup B_j| \le i + j$.
2. **Young / Ferrers Conjugation & Tropical Max-Plus Layer Widths (`Engine/LayerWidths.lean`, `Engine/ShiftFam.lean`):**
   - The antidiagonal maximum $\ell_k = \max_{i+j=k}(n_i + m_j - 1)$ is a shifted tropical (max-plus) convolution of two monotone integer partitions. Conjugating the partition profile gives `targetLFam_eq_sum_layerW`:
     $$L(F) = \sum_{k=2}^{\text{len}(F)+1} \ell_k(F) = \sum_{h=1}^{\ell_2(F)} W_h(F), \qquad W_h(F) := |\{k \in [2, \text{len}(F)+1] : \ell_k(F) \ge h\}|.$$
3. **Zero-Offset Shift-Family Strong Induction (`Gap3/Core/ShiftFamK0.lean:38-102`):**
   - Generalizes $\{(n, m)\}$ to shifted families `shiftFam n m d S 0 = {(n.drop x, m.drop (d - x)) | x ∈ S} \ {empty}` ($S \subseteq [0, d]$), inducting strongly on $L(F)$ while holding $k = 0$ identically:
     - **Base cases:** $\ell_2 \le 1$; $\ell_2 = 2$ ($\Delta(G) \le 1$, impossible); $\ell_2 = 3$ ($\Delta(G) \le 2$, `UniversalD2.lean`, `139.6 KB`).
     - **Step 1 (High-degree peel):** $\exists v, \deg_G(v) \ge \ell_2(F) \implies$ delete $v$'s incident edges; $S \mapsto S \cup (S+1)$, $d \mapsto d+1$, $L$ drops by $\ell_2(F) \le \deg_G(v)$.
     - **Step 2 (Matching-number closure):** Now $D := \ell_2(F) - 1 \ge 3$ and $\Delta(G) \le D$. If $\nu(G) \ge \text{len}(F) = W_1(F)$, then `step2_close_of_nu_ge_lenFam` closes directly via $e(G) \ge \nu(G) + \sum_{h=2}^{D+1} W_h(F) \ge L(F)$ — eliminating the $k \mapsto k+1$ shift completely.
     - **Step 3 (`Erdos561.lean:16-72`, $\Delta(G) \le D$, $\nu(G) \le \text{len}(F)-1$):** Extract top-layer achiever $(a_{\text{top}}, b_{\text{top}}) \in F$ with $a_1 + b_1 = D + 2$ and $W_{D+1}(F) \le \tau_{a_1-1, b_1-1}(G)$ (minimum vertex-deletion set leaving an $(a_1-1, b_1-1)$-degree-bounded 2-coloring):
       - **Gap 2 (`PureBranchI`, `a_1 \ge 3 \land b_1 \ge 3`, forcing $D \ge 5$):** Uses `LovaszFactor.lean` + `LovaszConverse.lean` (proving Lovász's $(\alpha, \beta)$-factor criterion from Mathlib's `SimpleGraph.tutte` via a half-edge/flex/parity gadget graph `GadgetVert` + 1-vertex removal lemma `oddCompCount_erase_ge`), `IteratedLovasz.lean` (iterated edge-minimal odd-$V_D$-component extraction `Ks` deleting only internal edges `delIntEdgesList`), `Domination.lean` + `SurplusDomination.lean` (pure-`ℕ` derandomized weighted-powerset domination $m^{D+1}\gamma(G[K]) \le |K| a m^D + \sum_{v \in K}(m-a)^{\deg_K v + 1} m^{D - \deg_K v}$ + convex inequality `sum_pow_convex_le` + Universal Surplus-Domination `usd_general`/`usd_D4`), `MaxCut.lean` (half-degree MaxCut bipartition), and `Gap2/CaseII.lean` (ComponentReserve $\to$ ExtractionCost $\to$ ComponentCut $\to$ DegreeCut $\to$ FittingWitness $\to$ `FitBdry` $\to$ Zero-Offset $\to$ `NoTrig` $\to$ `Triggered`).
       - **Gap 3 (`NonShift`, $\min(a_1, b_1) = 2$, WLOG $a_1 = D, b_1 = 2$ by swap symmetry):** Uses `GallaiEdmonds.lean` (Tutte–Berge barrier $2\nu(G) + o(G - A) = N + |A|$ from `SimpleGraph.tutte`) and `VDTutteBergeCore.lean`/`Nu`/`SaturatedBarrier` (disjoint odd $V_D$-components `Ks` satisfying exact edge identity $e(G) = D w_{\text{tot}} + e_{\text{const}} + e(G_{\text{rem}})$ and $D \cdot \tau_{1, D-1}(G) \le 2 e_{\text{const}}$), followed by greedy degree-$D$ extraction $X$, trap-budget / component-reserve / Gap-1 shift closure, `CaseIK0` (no achievable subset-sum hit), `Leaf3` ($|Ks| \ge 2$, using Minkowski subset-sum covering `cover_subset_sums` and Fibonacci prefix-count growth `exists_paying_sublist_of_fibonacci_budget` requiring $D + 1 < F_{t+3}$), and `Leaf2` (singleton $K_*$, forcing boundary defect $b_{K_*} = 0$ and $D$ even).

### 2.3 Formal Verification, `Law 2b` Statement Fidelity, & Static/Live Audit

#### A. Exact Static Source Audit (`383` `.lean` files, `HEAD = db0a8793c1`)
- **Zero Forbidden / Unsound Constructs:** `sorry = 0`, `admit = 0`, `axiom = 0`, `opaque = 0`, `native_decide = 0`, `grind = 0`, `unsafe = 0`, `implemented_by = 0`, `@[extern] = 0`, `partial = 0`, `sorryAx = 0`, `ofReduceBool / trustCompiler = 0`.
- **Kernel `decide`:** `1,404` occurrences across `159` files (kernel-checked decidability, zero `Lean.ofReduceBool`).
- **Classical Usage:** `open scoped Classical` / `classical` / `Classical.` appears in `330/383` files (`529` hits); `noncomputable` appears `76` times across `46` files.
- **Complete `set_option` Census (`102` occurrences across `61` files — 100% benign):**
  - `maxHeartbeats`: `94` total (`350000` × 2, `400000` × 41, `600000` × 18, `800000` × 18, `1000000` × 1, `1200000` × 6, `1600000` × 1, `2000000` × 7).
  - `maxRecDepth 4096`: `1`.
  - Linter suppressions: `linter.unusedVariables false` (`6`), `linter.unusedSectionVars false` (`1`).
  - **Zero** kernel-weakening options (`debug.skipKernelTC`, etc.).
- **External Dependency Footprint (`27` unique non-`Erdos561` imports):** Only `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SizeRamsey` + `26` Mathlib finite-combinatorics/arithmetic modules (deepest theorems: `SimpleGraph.Tutte`, `Hall.Basic`, `SimpleGraph.Acyclic`, `SimpleGraph.CycleGraph`, `DoubleCounting`, `Nat.Fib.Basic`, `Nat.Log`, `Nat.Choose.Sum`; **zero** `Real`, `MeasureTheory`, `Analysis`, or `Topology`).
- **Standalone Exported Corollaries Not on Critical Path of `erdos_561`:** `Gap2.lean` exports `gap2_close_of_fibonacci_width`, `gap2_close_of_wide_top`, `gap2_close_of_source_intervals`, `gap2_close_of_terminal_source_runs`, and `StarForestBridge.lean` exports `dkFam_edge_lower_bound_of_step3` / `erdos_561_of_dkFam_lower_bound`; these are documented structural corollaries/legacy bridges not invoked by `Erdos561.erdos_561` (`Erdos561.lean` calls `sizeRamsey_eq_of_dkFam_zero` $\to$ `shiftFam_k0_edge_lower_bound_of_step3` $\to$ `pureBranchI_residual_shift` / `gap3_nonshift_k0`).

#### B. `Law 2b` Statement Fidelity & Vacuity Check
Checked line-by-line against `google-deepmind/formal-conjectures@9097e2f` (`561.lean` & `SizeRamsey.lean`):
1. **`starForest` encoding (`fromRel` on `Σ i : Fin s, Fin (n i + 1)`):** `fromRel r` sets `Adj u v ↔ u ≠ v ∧ (r u v ∨ r v u)`. Since `u.1 = v.1 ∧ (u.2.val = 0 ∨ v.2.val = 0)` and `u ≠ v`, component `i` is exact $K_{1, n_i}$ with center `(i, 0)` and `n i ≥ 1` leaves; distinct components have no cross edges. Zero self-loop or collapsed-center bugs.
2. **`sizeRamsey` encoding (`sInf { m | ∃ n (F : SimpleGraph (Fin n)), F.edgeSet.ncard = m ∧ ∀ R ≤ F, G.IsContained R ∨ H.IsContained (F \ R) }`):**
   - `F.edgeSet.ncard`: exact finite edge count on `Fin n`.
   - `Fin n` host quantification: lossless for finite simple graphs (any finite graph embeds isomorphically onto `Fin n`; isolated vertices do not alter `edgeSet.ncard` or containment of graphs without isolated vertices).
   - `R ≤ F` and `F \ R`: exact 2-edge-partition of `F.edgeSet` (`sdiff_adj`).
   - `IsContained`: Mathlib `SimpleGraph.Copy` (injective graph homomorphism = non-induced subgraph containment, matching Ramsey theory).
   - `sInf` non-vacuity: the star-forest upper-bound host proves the set is always nonempty (`exists_host_arrows`), so `sInf` never vacuously collapses to `0`.
3. **RHS arithmetic:** `1 ≤ s`, `1 ≤ t`, `Antitone n`, `Antitone m`, `∀ i, 1 ≤ n i`, `∀ j, 1 ≤ m j` guarantee `n p.1 + m p.2 ≥ 2` (zero `ℕ`-subtraction underflow on `- 1`) and nonempty filter `{ p | (p.1.val + 1) + (p.2.val + 1) = k }` for every `k ∈ Icc 2 (s + t)` (zero empty-`Finset.sup` vacuity).
4. **External Graded Review Confirmation:** `plasma-ai/erdos` independently ran a fresh-context statement-fidelity review + separate grader (`Claude Opus 5.5`) on `e295aeb88d` (`grade.md`, `2026-12-04T04:56Z`): verdict `PASS`, refutation-failed, full scope.

#### C. Replay & Live Verification Status (Highlighting the Commit-1 vs `HEAD` Gap)
- **Commit 1 (`e295aeb88d`):** Independently rebuilt offline in a macOS sandbox by `plasma-ai/erdos` (`2026-12-04T03:03Z–04:15Z`) on Lean `v4.33.1` + Mathlib `v4.33.1` (`0df444a360`, `8,689` cached files):
  - `Comparator` (`v4.33.0` built on `v4.33.1`, `enable_nanoda: false`): compiled `396` modules (`1,921` jobs, `0` errors, `44` linter warnings), default Lean kernel accepted `Erdos561.erdos_561`.
  - Empty-environment kernel replay (`Replay.lean`): **`45,087`** constants replayed in `379.3s` (`0` unsafe/partial constants), `1,295` statement-closure constants byte-identical to `Challenge.lean`, axioms strictly **`[propext, Classical.choice, Quot.sound]`**.
- **Commit 2 (`db0a8793c1`, current `HEAD`):** Refactored `221` files (`-33,344` net LOC) 3 hours after Commit 1, **cancelled its sole GitHub Actions run (`#47255729709`) after `71s`**, and has **not yet been re-replayed** by `plasma-ai/erdos` or CI.
- **Our Local Live Verification (Zero Multi-GB Downloads):**
  - `[REDACTED_SECRET:unix_home_path]/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean proof-search/Gap2OverflowArithmetic.lean` $\to$ **PASS (exit 0)**!
  - `[REDACTED_SECRET:unix_home_path]/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean proof-search/Gap2OverflowArithmetic.lean` $\to$ **PASS (exit 0)**!
  - `lean v4.33.1` on `scripts/AuditAxioms.lean` at **both** `e295aeb88d` and `db0a8793c1` $\to$ **PASS (exit 0)**!
  - `python3 -I -B tools/gen_api_index.py --check` $\to$ **PASS (exit 0)** (`2,164` decls across `379` mods).

#### D. Adversarial Counterexample Preserved in `proof-search/Gap2OverflowArithmetic.lean` (`Law 2 / Law 4` Gold)
`proof-search/Gap2OverflowArithmetic.lean` (`69` lines, `import Std`, `#guard`-verified on both Lean `4.33.1` and `4.36.0`) encodes an explicit numerical witness ($D = 10, w = 100, e = 222, \text{bonus} = 5$, $a = [8, 1^{89}]$, $b = [4, 3^{29}, 2^{72}, 1^{16}]$) that satisfies all intermediate bounds (`EB1`, `SI-B`, `MEGA-2`, `MIRACLE` with overflow) from §§2 & 4 of `docs/history/PAPER_PROOF_GAP2.md` **yet refutes the paper's proposed final sum bound**:
$$D \cdot w + e + \text{bonus} = 1227 \;<\; 1239 = \sum_{h=1}^{10} W_h.$$
Line 67 (`#guard ¬ (excess b < a.length ∨ 2*excess b + 1 < b.length)`) certifies *why* the full Lean proof survives: this isolated pair violates the independent source-matching constraint enforced in `Gap2CaseIIFitBdryOpenMatchingObstruction.lean` and `Gap2SingletonOverflow.lean`. This is exemplary Law-2 adversarial falsification hygiene.

### 2.4 Pure-`Init` Lean `4.36.0` (`0` Choice / `0` Mathlib / `literal-[]`) Feasibility Assessment
Why `Erdos561.erdos_561` currently uses `[propext, Classical.choice, Quot.sound]`:
1. The pinned statement itself imports `SimpleGraph.sizeRamsey` (`Set.sInf` + `Set.ncard` + `SimpleGraph`), which inherently invokes `Classical.choice` (`Nat.sInf` via `Classical.decPred`) and `Quot.sound` (`Sym2` / `Finset` / `Multiset`).
2. `330/383` modules open `Classical`, and `LovaszFactor`/`GallaiEdmonds` rely on Mathlib's nonconstructive `SimpleGraph.tutte` and `Hall.Basic`.

**Mathematical reality:** Every object in Erdős #561 (`Fin N` graphs, 2-colorings, matchings, components, Lovász factors, Tutte–Berge barriers, shift families) is **100% finite and decidable** — Choice is an ergonomic Mathlib artifact, not a mathematical necessity.

| Tier | Target Scope in Pure-`Init` Lean `4.36.0` (`0` Choice / `0` Mathlib / `literal-[]`) | Effort | Feasibility |
|---|---|---|---|
| **Tier 1 (Immediate)** | Constructive `[BEFRS78]` upper bound (`Bool`-matrix `SimpleGraph`, explicit star-forest host + constructive coloring extractor), Ferrers conjugation (`∑ l_k = ∑ W_h`), pure-`ℕ` derandomized domination (`sum_pow_convex_le`), base cases ($D \le 2$, $s = 1$), & `Gap2OverflowArithmetic` (`#guard` $\to$ `theorem ... := rfl`). | `~250–450` LOC | **IMMEDIATELY FEASIBLE (`literal-[]`)** |
| **Tier 2 (Medium)** | Exact finite-instance lower-bound certificates (e.g. small $(s,t,n,m)$ sharp instances via exhaustive/pruned search witnesses) + Choice-free `sizeRamsey_eq` specification (`Nat.find` on decidable `HasArrowingHost`). | `~1–2k` LOC | **FEASIBLE (`literal-[]`)** |
| **Tier 3 (Full Lift)** | Choice-free universal theorem (`156k` LOC): requires constructive Edmonds blossom / Tutte–Berge witness algorithm + constructive Hall augmenting-path algorithm + computable `SimpleGraph` API replacing `379` Mathlib-based modules. | Multi-week | **THEORETICALLY 100% POSSIBLE; NOT COST-EFFECTIVE TO PORT ALL 156k LOC** |

---

## 3. Turn-0 Domain-Stripped Interposition (`SOP-19` / `CS-28` + `SOP-16`)

Executed `portal_ingest_interpose.py` on domain-stripped primitives (`INTERPOSE_ERDOS561.json`): **`4 / 7` pillars hit**, **`8` `EXACT_OPERATOR_VERIFIED` RAG hits**, supplemented by targeted `epistemic_rag_graph.py` queries (`track:track-s237-f0-ramsey-psd`, `tradition:T3_south_asian_prosody_grammar_kerala`, `repo:Foundation-0/gfq-codes`).

### 3.1 Full 7-Pillar Cross-Check Matrix (Separating Exact-Operator Bridges vs Law-5 False-Bridge Rejects)

| Pillar | Interpose Score | Verdict | Exact Operator / Obstruction Analysis |
|---|---:|---|---|
| **1. Pure Math & Formal Proofs** (`math0`, `quotient-lp-bounds`, `formal-claims-audit`, `Track S237`, `gfq-codes`) | `4` (`hit`) | **EXACT-OPERATOR BRIDGE (Strong)** | **(a) Ramsey Formal Certification (`Track S237` $\leftrightarrow$ `math0`):** `Track S237` (`f0-ramsey-psd-s237`) certifies Ramsey bounds (`R(5,6) <= 81`, `R(6,6) <= 144`) in Lean `4.36.0` with **`Classical.choice = 0`**; Tier-1 `Erdos561` constructive upper bound + Ferrers conjugation + pure-`ℕ` derandomized domination (`sum_pow_convex_le`) transfer directly into `math0` as `literal-[]` certificates. **(b) Pure-`ℕ` Derandomized Probabilistic Domination (`Domination.lean`/`SurplusDomination.lean`):** Exact integer power clearing $m^{D+1}\gamma \le |K|am^D + \sum(m-a)^{d_v+1}m^{D-d_v}$ transfers cleanly to Choice-free extremal combinatorics without `Real`/`MeasureTheory`. **(c) `SOP-10` Sibling Bridge:** `rleshner/three-check-qutrit-codes` ($\mathbb{F}_3$ distance-2 stabilizer classification) directly bridges to `Foundation-0/gfq-codes`. |
| **1b. `incentre-lattices` & `fractals`** (Sub-pillars of Pure Math) | `0` | **LAW-5 FALSE-BRIDGE REJECT** | `Nat.fib (t+3)` in `Gap3Leaf3PrefixCount.lean` / `Gap2.lean` is a discrete subset-sum failure lower bound on finite odd-$V_D$-component erasures, **NOT** golden-ratio fractal renormalization (`fractals`) or Euclidean lattice incentre geometry (`incentre-lattices`). Superficial lexical collision rejected. |
| **2. Verification, Governance & Swarm** (`Foundation-0/aletheia`, `CS-01..28`, `Track S160/S168/S201`) | `1` (`hit`) | **EXACT-OPERATOR BRIDGE (Strong)** | **(a) `Gap2OverflowArithmetic.lean` (`CS-09` / Law 2):** Preserving a Lean-checked `#guard` counterexample (`1227 < 1239`) that refuted an earlier AI paper inequality alongside the missing-hypothesis guard is an exact Aletheia falsification template. **(b) `scripts/AuditAxioms.lean` (`import all` + `setExporting false`):** Reusable Lean `4.33+` module-system pattern auditing *all* private+public declarations, not only the exported theorem's cone. **(c) Commit-Pin Drift Catch (`Track S201`):** `plasma-ai/erdos` verified `e295aeb88d` while `HEAD` (`db0a8793c1`) refactored `221` files with a cancelled CI run — textbook provenance-drift case study. |
| **3. Historical & Foundational Corpora** (`Bayt al-Hikma` / `SOP-16`) | `1` (`hit`) | **PARTIAL ARITHMETIC OVERLAP / LAW-5 REJECT ON CORE** | Narrow elementary overlap: `exists_paying_sublist_of_fibonacci_budget` uses the exact Fibonacci recurrence $F_{n+2}=F_{n+1}+F_n$ (`tradition:T3_south_asian_prosody_grammar_kerala`, Piṅgala/Virahaṅka/Hemacandra), and `layerW` duality is discrete Fubini / Ferrers conjugation. **LAW-5 REJECT for `Bayt al-Hikma` (`Al-Kāshī`, `Ibn Sīnā`, `Ibn al-Nafīs`, `Al-Ṭūsī`):** zero historical operator precedent for size Ramsey numbers, Tutte–Berge barriers, or Lovász $(a,b)$-factors. |
| **4. Architecture & Silicon** (`HoloSphere`, `SiliKernels`, `HoloEmit`, `SiliSense`) | `3` (`hit`) | **LAW-5 FALSE-BRIDGE REJECT** | Interposition hit (`score = 3`) is a **pure lexical collision**: `"kernel"` = Lean proof kernel ($\neq$ CUDA/PTX kernel), `"convolution"` = tropical max-plus antidiagonal $\max_{i+j=k}(n_i+m_j-1)$ ($\neq$ `FWHT_256`/`Monarch` orthogonal linear transform), `"recurrence"` = `Nat.fib` ($\neq$ SSM state recurrence). Explicitly rejected under Law 5. |
| **5. Optimization & Quantization** (`SiliQuant` / `Weft`) | `0` (`miss`) | **LAW-5 FALSE-BRIDGE REJECT** | Zero operator overlap with low-bit quantization codebooks, BlockH4 lattices, or continuous Farkas LP peeling. |
| **6. Physical & Manufacturing** (`OptiFab` / `point-charges` / `gravity`) | `0` (`miss`) | **LAW-5 FALSE-BRIDGE REJECT** | Zero mechanics, Hamiltonian, truss, or electrostatic operator overlap. |
| **7. Biological & Connectome** (`Track S102` MaleCNS / `Track S20c`) | `0` (`miss`) | **LAW-5 FALSE-BRIDGE REJECT** | Undirected unweighted extremal 2-edge-coloring forcing of star forests shares no exact operator with directed signed biological connectomes (`166.7k` neurons, Dale's law) or biosignals. |

---

## 4. Forward-Unlock (`SOP-22`) & Upstream Contribution (`SOP-23`) Roadmap

### 4.1 Concrete `SOP-23` Upstream PR / Issue Opportunities
1. **[P0 — `rleshner/erdos-561` CI & Provenance Closure]:** Re-trigger and land a green `Verify the proof` CI run on `HEAD` (`db0a8793c1`) so the `-33,344`-LOC cleanup refactor has a verified build receipt; optionally add a `Comparator` + empty-environment kernel replay step to `.github/workflows/verify.yml` (matching `plasma-ai/erdos` natively), then update `plasma-ai/erdos` and `lefttosolve2/open-math-agents#188562` commit pins from `e295aeb88d` to `db0a8793c1`.
2. **[P1 — `google-deepmind/formal-conjectures`]:** While open PR `#9232` (`yingchen066` / Palomar) only adds the classical `[BEFRS78]` upper bound (`erdos_561.variants.upper`), `rleshner/erdos-561` already settles the full conjecture (`Erdos561.erdos_561`) with independent kernel replay — link/cite `rleshner/erdos-561` once `HEAD` CI is green (or propose an ultra-compact Pure-`Init` / Choice-free upper-bound proof).
3. **[P2 — `rleshner/erdos-561` Hygiene]:** Add a `Lean 4.36.0` compatibility check for `proof-search/Gap2OverflowArithmetic.lean` (already green on `4.36.0`) and clearly mark the `6` standalone exported corollaries in `Gap2.lean` / `StarForestBridge.lean` not on the critical path of `Erdos561.erdos_561`.

### 4.2 Concrete `SOP-22` Forward-Unlocks
1. **[P0 — `Foundation-0/math0` Pure-`Init` Lean `4.36.0` (`literal-[]`) Star-Forest & Derandomized-Domination Benchmark]:** Build a `~300`-LOC `0`-Choice / `0`-Mathlib Lean `4.36.0` module certifying (i) the universal `[BEFRS78]` star-forest size Ramsey upper bound with explicit constructive 2-coloring extractor, (ii) Ferrers layer-width conjugation (`∑ l_k = ∑ W_h`), (iii) the pure-`ℕ` derandomized probabilistic domination inequality `sum_pow_convex_le` (reusable across extremal graph theory in `math0`), and (iv) the `Gap2OverflowArithmetic` exact refutation witness as a kernel `rfl` theorem.
2. **[P1 — `SOP-10` Sibling Portal Excavations]:** Queue immediate excavations of **`rleshner/three-check-qutrit-codes`** (direct exact-operator bridge to `Foundation-0/gfq-codes` on $\mathbb{F}_3$ symplectic stabilizer enumeration) and **`rleshner/graph-state-false-approvals`** (sharp matroid-circuit percolation threshold + `5,134`-player finite Lean witness + `Comparator` setup), plus `rleshner/erdos-51` (exact inverse-totient fibers).
3. **[P2 — Adjacent Erdős & `HALO`/`math0` Formal Targets]:** Extend the `shiftFam` + `IteratedLovasz` + $V_D$-Tutte–Berge methodology to open adjacent problems: $r$-color ($r \ge 3$) star-forest size Ramsey numbers, connected size Ramsey numbers $\hat{r}_c(F_1, F_2)$ of star forests, and uniform star hypergraphs; adopt `AuditAxioms.lean` (`module` + `import all`) into `Foundation-0/aletheia` / `formal-claims-audit`.
