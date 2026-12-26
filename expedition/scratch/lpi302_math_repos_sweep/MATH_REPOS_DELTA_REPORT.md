# LPI-302B — Frontier Math Repos Progress & New Solves Delta Sweep

**Sweep timestamp:** 2026-12-23T00:32–00:45Z (UTC) · **Window:** since 2026-12-14 · **Watermark baselines:** `fc_atlas_watermark.json` @ 2026-12-22T21:59:32Z; `1337isnot1337/solved-conjectures` @ `28328e858` (LPI-297); dedup vs `cartography/frontier_portals.md` (6,668 lines)
**Method:** `gh api` bounded pagination (`per_page=30`), zero `?recursive=1` tree dumps; shallow clones ONLY of the two small audit-target repos (+ `lsernau/abc-lean`) for full-text Law-4 grep. All repos referenced are public.

## 1. Executive Summary Table

| Repo | Latest Commit / Date | Branches / Open PRs | New Solves Since Watermark | Collision w/ Our 14 Targets | Law-4 Verdict |
|---|---|---|---|---|---|
| `openai/math` (PRIMARY) | `25d68c071b` · 2026-12-20T01:19Z | `main` only / 0 open | Dec 14 drop (PR #9, Family 385: Beal/EMW) + Dec 19 drop (PR #10, Family 386: BSD/Sha/elliptic-RH/Tate) — **both already portalled** (Portal 667, Portal 718) | None | N0 external; Portal 718 spec audit already found gaps (BSD leading coefficient unproved, CONTENTS.md overstatement, Picard/Kummer vacuity risk) |
| `openai/jillclimb` | `e5474ac912` · 2026-12-22T21:00Z | `main` only / 0 open | None — **not a math repo** (JS engine in safe Rust); active but zero math content | None | Exclude from math watch (name-only match) |
| `dumbjack/erdos-642-lean` | `308a758bd4` · 2026-12-21T09:55Z | `main` only / 0 open | Claims **full disproof of Erdős #642** (Wang arXiv:2612.28629 §5) | **YES — #642 (direct)** | **STATICALLY CLEAN** full-text: 0 `sorry`/`axiom`/`native_decide` etc. across 7 files (~7.7k lines); SHA256SUMS 15/15 OK; statement byte-aligned with formal-conjectures `642.lean`. Caveats: AI-generated proofs, maintainer disclaims review, kernel reproduction NOT independently done here |
| `Javilop/erdos-616-local-transversals` | `07da9a8fb6` · 2026-12-22T23:09Z | `main` only / 0 open | Partial results: bound `τ ≤ ⌈(r+2)/(5+10⁻⁵)⌉` (vs Davis `10⁻⁸`) + dense-core `3r ≥ 16t` | **YES — #616 (direct)** | **PARTIAL**: 0 forbidden tokens in `formal/`, but `nearCore` is explicitly conditional — source comment: *"Existence of K in the unrestricted case is a written proof"*. Headline general bound NOT fully formalized |
| `dawncx0825/JSP-000546` + user repos | `42df82f64f` · 2026-12-17 (JSP-000546) | 1 branch / 0 open | Erdős #672 negative answer — **already portalled** (Portal 759/782, `FALSE_BEDROCK_SUSPECT`). ~15 new Palomar repos Dec 15–22 (Erdős 1075, 489, 521, 701, 654, 267, 1155, 66, 939, 137, 366, 364, 931, 212, 621) | None (no overlap with our 14; **no `JSP-000522` repo exists** under `dawncx0825`) | JSP-000546 depends on 810 locked unrefereed `openai/math` modules (shared trust root, per Portal 782) |
| `google-deepmind/formal-conjectures` | `0c764cae15` · 2026-12-22T21:02Z | n/a / 1,825 open (watermark) | **10 PRs merged 2026-12-23T00:07–00:08Z** (after watermark): #11065 Brauer–Feit, #11066 Erdős 822 proof, #11067 Erdős 635 two proofs, #11085 Thomassen/Zhan, #11239 WallSunSun, #11240 LangtonsAnt + 4 Palomar chore links (986, 1149, 877, 1127) | None (635, 822, 986, 1149, 877, 1127 ∉ our 14) | Proof-link merges only; no statement changes to our targets |
| `facebookresearch/atlas-lean` | `c9d567d5bb` · 2026-12-22T13:11Z (= watermark sha) | n/a / 23,486 open (watermark) | **NO DELTA** — main unchanged; no merges after 2026-12-22T21:59:32Z baseline | None | No activity since watermark |
| `teorth/erdosproblems` | `704768c7cd` · 2026-12-23T00:10Z | n/a / PR #787 open | **New batch Dec 22–23:** #381 Lean formalization (PR #769), #985 marked proved (PR #553), #593 Lean (PR #366), #935 all three parts (PR #741), #833 + #800 Palomar Lean (PRs #791/#790), #1152 Lean (open PR #787); data links for 872, 1017 | None (381, 985, 593, 935, 833, 800, 1152, 872, 1017 ∉ our 14) | Tracker records only; formalizations are third-party claims |
| `lsernau/abc-lean` | `6b1a33c1a3` "Initial release" · 2026-12-18T20:35Z | 1 branch / 0 open | ABC + RH/GRH + Vojta + Mordell + Szpiro etc. one-tree claims — **already portalled** (Portal 758); LPI-164 already kernel-verified `Theorems.Abc` | None | Independent grep confirms: `src/` 2,511 files / 553k lines, **0 `sorry`/`axiom`/`native_decide`** (only English-word "admit" in comments); `Check.lean` enforces 3-axiom allowlist via `#guard_msgs #print axioms`. `sorry` appears only in `Challenge.lean` comparator interface (by design) |
| `lsernau/grh-lean` | last push 2026-11-25 | — | **NO DELTA** (outside window) | None | Previously portalled (Portal 134) |
| `1337isnot1337/solved-conjectures` | `28328e8583` · 2026-12-22T22:20Z (= LPI-297 watermark sha) | n/a / **PR #2804 OPEN** | Main: no new commits. **PR #2804** "Prove the sparse Freiman lemma and remove the hypothesis from Matijasevick's odd-target theorem" — updated **2026-12-23T00:26:06Z** (minutes before sweep). Issues #2026 (Meyniel audit), #1643 (Kelly–Ulam), #1663 (Sullivan) recently active | **Potential — #361** (sparse Freiman hypothesis was previously closed via `FreimanSparse.lean` per LPI-297) | PR unmerged; impact on #361 undetermined — watch item |

**Our 14 active targets:** #49, #147, #223, #308, #361, #465, #478, #579, #616, #642, #724, #908, #1060, #1094. **Direct collisions found: #642 and #616. Potential: #361 (PR #2804).**

---

## 2. Deep Section — `openai/math` (and `openai` public math repos)

**Repo state:** `main` only (sole branch `main @ 25d68c071b`), **0 open PRs**, 0 open issues, ~21,966 stars, all 10 PRs merged. Latest push 2026-12-20T01:19:38Z. No non-`main` branches exist — SOP-9 full-branch excavation returns empty by construction.

**Drops inside the window (both already in `frontier_portals.md`, so NOT new portals):**

- **Dec 14 drop** — PR #9 (merge `d8a83e95f2`, content `b114a055ef`, merged 2026-12-15T07:46Z): **Family 385 — Beal's conjecture & powerful progressions.** 4 manuscripts (Beal's conjecture and primes of order three; Erdős–Mollin–Walsh conjecture and gaps in powerful progressions; simultaneous adelic comparison / arithmetic tensor geometry; absolute spectral height inequalities on ℙ¹) + large Lean tree (`lean/OAI/NumberTheory/Beal/*` ~40+ modules, `FermatLastTheorem.lean` + `.json` comparator challenge, `WeakComposition.lean`, `ABC/Witt/Shape.lean`, Zilber–Pink touch-ups). Commit API reports 300 files (pagination-capped). **Already portalled as Portal 667 (N0).**
- **Dec 19 drop** — PR #10 (merge `25d68c071b`, content `da599f2cec`, merged 2026-12-20T01:19Z): **Family 386 — BSD rank conjecture & Tate–Shafarevich.** 4 manuscripts (BSD for elliptic curves over ℚ; finiteness of Sha for abelian varieties over number fields; RH for elliptic curves over ℚ and symmetric powers; Tate conjecture for divisors in positive characteristic → full function-field BSD) + huge Lean tree (`FunctionFieldBSD/AbelianVarieties/*` ~40+ modules, `Blowup/*` 11 modules, comparator challenges `BSD`, `FunctionFieldBSD`, `ShaAV`, `ShaFiniteness`, `TateDivisorsSurface`). **Already portalled as Portal 718 (N0 external / N1 local spec audit)** — which already found: weak BSD only (leading coefficient undetermined), CONTENTS.md "resolves BSD in its Millennium Prize formulation" overstatement (FALSE), elliptic-RH Lean covers only m=1 vs paper's all Symᵐ, Tate divisors Lean dim ≤ 2 only, and `∃ P : Picard, ∃ T : Kummer` quantifier-over-infrastructure vacuity risk. 23,659 files / +3.76M lines per Portal 718.

**Collision check vs our 14:** neither drop touches Erdős combinatorics problems on our target list (Beal/EMW is additive number theory; BSD/Sha/Tate is arithmetic geometry). **No collision.**

**Other `openai` public repos:** `gh repo list openai --limit 40` shows no other math/formal repos besides `math` and `jillclimb`. **`openai/jillclimb`** (pushed 2026-12-22T21:35Z) is an experimental **JavaScript engine written in 100% safe Rust** — commits are GC/REPL/Wasm buffer work, issues are JS-engine bugs. **Zero math content; exclude from the math watch** (name-only match).

---

## 3. Full-Text Law-4 Audit — `dumbjack/erdos-642-lean`

**Verdict: STATICALLY CLEAN, STATEMENT-FAITHFUL disproof candidate of Erdős #642 — but NOT independently kernel-reproduced in this audit. Direct collision with our #642 target.**

**Provenance:** created 2026-12-20T02:16Z by Hong Haomiao (@dumbjack); 3 commits, latest `308a758bd4` (2026-12-21T09:55Z, docs distinguishing human direction from AI-generated proofs). License file is **Apache-2.0** (GitHub API reports `NOASSERTION`, but the LICENSE text is standard Apache License 2.0). Lean `v4.36.0`, Mathlib `fc4f59e577fe`. Mathematical content: formalization of **Section 5 of Xiaolin Wang, *Cycles with many chords: an inverse Ackermann bound*, arXiv:2612.28629**.

**Full-text checks performed (shallow clone, all files read):**

1. **Forbidden-token grep** across all 7 `.lean` files (`Targets.lean` 109 L, `Erdos642/Sparsity.lean` 263 L, `Erdos642/RandomMatching.lean` 1,641 L, `Erdos642/PathCoverStep.lean` 2,300 L, `Erdos642/Construction.lean` 3,317 L, `Erdos642.lean`, `Main.lean`): **zero** matches for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`.
2. **SHA256SUMS.txt:** `sha256sum -c` → **15/15 OK** (all Lean files, lakefile, manifest, toolchain, audit.py, reproduce.sh, README, PROOF.md, LICENSE).
3. **Statement alignment (full-text both sides):** `Targets.lean` definitions `CyclesHaveMoreVerticesThanChords` and `maxEdges` are **byte-identical** to `google-deepmind/formal-conjectures` `FormalConjectures/ErdosProblems/642.lean` (fetched and compared). `TargetStatement := ¬ ((fun n : ℕ => (maxEdges n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)))` is the **exact negation** of the formal-conjectures `erdos_642` statement ("Is f(n) ≪ n?", a Hamburger–Szegedy problem). The problem statement matches erdosproblems.com/642: max edges in an n-vertex graph where every cycle has strictly more vertices than chords (`{e : Sym2 V | c.IsChord e}.ncard < c.length`).
4. **Proof architecture:** `Main.lean` does `#check` + `#print axioms Erdos642.erdos_642_disproof`. Construction: `targetStatement_of_unbounded_density` (sufficient criterion: ∀C ∃ admissible G with |E| > C·n) ← `prop_5_1` (Construction.lean, induction on k) ← `lemma_5_2` (RandomMatching.lean, local-sparsity preservation under random bijection matching) + `lemma_5_3` (PathCoverStep.lean, path-cover decomposition) ← `fastGrow` Ackermann-type hierarchy (Sparsity.lean). ~146 declarations total.

**Law-4 caveats (material):**
- README states proofs are **AI-generated** and the maintainer *"has not independently reviewed the mathematical argument and does not claim to understand the full proof."*
- The claimed axiom set `[propext, Classical.choice, Quot.sound]` and `leanchecker --fresh` pass (commit `2aec3ed661`) are **the author's own audit claims** (`audit.py`); this sweep did **not** run `lake build` — no Lean toolchain invoked here. Static cleanliness ≠ kernel-verified.
- A **prior independent formalization** of a #642 disproof exists: `shubhamphal/erdos-642` (Dec 5, 2026) — cited in the README itself.
- Validity of the underlying mathematics (Wang's inverse-Ackermann construction, arXiv:2612.28629) is a separate question from formalization fidelity; PROOF.md maps §5 to modules but that mapping was not independently verified against the paper.

**Collision assessment:** if this reproduces under kernel check with only the 3 standard axioms, **Erdős #642 is externally disproved** (f(n) ≠ O(n), inverse-Ackermann-type growth) — our #642 target would be closed by a third party. Recommended: independent `lake build` + `#print axioms` + `leanchecker --fresh` reproduction, and cross-check against `shubhamphal/erdos-642`.

---

## 4. Full-Text Law-4 Audit — `Javilop/erdos-616-local-transversals`

**Verdict: PARTIAL formalization. Placeholder-clean where formalized, but the headline general bound is explicitly NOT fully machine-checked — the key existence step is paper-only. Direct collision with our #616 target.**

**Provenance:** created 2026-12-22T10:19Z by Javi Lopez; 2 commits, latest `07da9a8fb6` (2026-12-22T23:09Z, worked near-core examples). **MIT license** (+ LICENSE-DATA). Lean/Lake 4.36.0. README discloses extensive AI (Codex/Claude) use.

**Claims (from README + paper.tex):** for families of r-sets (r ≥ 3) where every nonempty subfamily with union ≤ 3r−3 has a common point, and τ = least transversal size:
- **General bound:** τ > t ⟹ r+2 > (5+10⁻⁵)t, i.e. **τ ≤ ⌈(r+2)/(5+10⁻⁵)⌉** — changes the denominator correction in Cinna Davis's (1337isnot1337) bound from **10⁻⁸ to 10⁻⁵**.
- **Dense-core theorem:** under a trace hypothesis (3|E∩K| ≥ |K|+3t+2 for every edge E), **3r ≥ 16t**.

**Full-text checks performed (shallow clone):**
1. **Forbidden-token grep** on `formal/Core.lean`, `formal/Audit.lean`: **zero** `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`extern`/`implemented_by`.
2. **What IS formalized** (`Core.lean`): `minimumPair` (minimum-pair bound, regime 2r ≤ 11t+1), `denseCore` (Theorem 2 for finite families: `16*t ≤ 3*r` from the dense hypothesis), `core`, `toLocal`, and `nearCore`.
3. **What is NOT formalized — confirmed in source:** `nearCore`'s own doc comment states: *"Endgame of Theorem 1… Existence of K in the unrestricted case is a written proof."* The theorem signature takes the dense set `K` as an **explicit hypothesis** (`K.card = 3*t`, `r+2 = 5*t+z`, `100000*z ≤ t`, `dense : ∀ X ∈ F, 2*t ≤ (X ∩ K).card + 8550*z`) and derives `False`. README confirms: *"The general theorem is not fully formalized… The finite reduction and the construction of this set are written proofs."* So the headline `τ ≤ ⌈(r+2)/(5+10⁻⁵)⌉` rests on a **paper proof** for the existence of K; only the conditional endgame and the finite dense-core theorem are kernel-checked. `verify.py` checks 7 axiom reports against the 3 standard axioms; `constants.py` cross-checks margins on 323,847 small inputs (finite checks, not proofs).

**Comparison vs our targets:** our `Foundation-0/math0#188` bound is **5t ≤ r+4** (i.e. r ≥ 5t−4); Davis/1337isnot1337's is **1/(5+10⁻⁸)**; Javilop claims **r+2 > (5+10⁻⁵)t** (i.e. r > 5t + 10⁻⁵t − 2) — a **stronger lower bound on r for large t** than both, but with a *larger* denominator correction (10⁻⁵ vs 10⁻⁸, a weaker constant in that specific term) and only partial formalization. If the paper proof of K-existence is valid, it beats our #616 bound asymptotically; the constant trade-off (10⁻⁵ vs 10⁻⁸) and the unformalized gap both need expert review.

---

## 5. Delta Across the Remaining Repos

**`dawncx0825/*`:** `JSP-000546` = Erdős #672 (perfect powers in products of primitive AP terms; negative answer for progressions of length ≥ 4), latest `42df82f64f` 2026-12-17 — **already portalled** (Portal 759; Portal 782/LPI-278 judged `FALSE_BEDROCK_SUSPECT`: 232 Lean files depending on 810 locked unrefereed `openai/math` modules). **No `JSP-000522` repo exists** under this user (the #642/JSP-000522 formalization is `dumbjack`'s). ~15 new repos Dec 15–22, mostly Palomar-verification ports: Erdős **1075, 489, 521, 701, 654, 267, 1155, 66, 939, 137, 366, 364, 931, 212**, plus `JSP-000621-Lean`, `Mathematics` (index of 18 problems, updated Dec 22), `awards` (Justin Sun Prize registry). **None intersect our 14 targets.**

**`google-deepmind/formal-conjectures`:** latest main `0c764cae15` (2026-12-22T21:02:41Z). Since the 2026-12-22T21:59:32Z watermark: **10 PRs merged 2026-12-23T00:07–00:08Z** — proof links for Erdős **635** (two formal proofs, #11067) and **822** (positive lower density, #11066), Thomassen line-graph Zhan 7-connected case (#11085), Brauer–Feit (#11065), WallSunSun (#11239), LangtonsAnt (#11240), plus Palomar chore links for 986/1149/877/1127 (#11312/#11282/#11280/#11144). **No collision with our 14.**

**`facebookresearch/atlas-lean`:** **NO DELTA.** Main still at watermark sha `c9d567d5bb` (2026-12-22T13:11:51Z); most recent merges (#59791 et al.) all before the 21:59:32Z baseline.

**`teorth/erdosproblems`:** very active through 2026-12-23T00:10:30Z. Newly recorded since Dec 19–23 window: **#381** Lean formalization (PR #769 merged), **#985 marked proved** (PR #553), **#593** Lean solution (PR #366), **#935** all three parts linked (PR #741), **#833** and **#800** Palomar-registered Lean (PRs #791/#790), **#1152** Lean formalization (**PR #787 still open**), data-commit Lean links for **872** and **1017**, OEIS link for 1008. **None of these numbers intersect our 14 targets** (#1017 was already portalled via LPI-276/plasma-ai).

**`lsernau/*`:** `abc-lean` initial release `6b1a33c1a3` (2026-12-18) — **already portalled** (Portal 758; LPI-164 kernel-verified `Theorems.Abc`). Independent full-text grep this sweep: `src/` = 2,511 Lean files / 553,201 lines with **zero** `sorry`/`admit`/`axiom`/`native_decide` (only English-word "admit" in doc comments); `Check.lean` uses `#guard_msgs` + `#print axioms` to fail compilation unless every theorem uses exactly `[propext, Classical.choice, Quot.sound]`; `sorry` appears only in `Challenge.lean`, the deliberate comparator interface. Claims one tree proving abc (explicit constant), RH/GRH/Dedekind, Vojta, strong Bombieri–Lang, Mordell, Szpiro, Fermat–Catalan, Beal-finiteness, etc. — AI-written (Claude), simplification of the Alpöge et al. release. `grh-lean`: last push 2026-11-25 — **no delta**.

**`1337isnot1337/solved-conjectures`:** main unchanged at `28328e8583` (2026-12-22T22:20:19Z) = LPI-297 watermark sha → **no new main commits**. **PR #2804 OPEN** — "Prove the sparse Freiman lemma and remove the hypothesis from Matijasevick's odd-target theorem", updated **2026-12-23T00:26:06Z** (6 minutes before this sweep). Given LPI-297 recorded `FreimanSparse.lean` closing a **#361** hypothesis, this PR is a **potential #361 collision** — unmerged, impact undetermined. Recently active issues: #2026 (Meyniel audit: weak bound claimed, √-conjecture unproved), #1643 (Kelly–Ulam reconstruction), #1663 (Sullivan second-neighborhood).

---

## 6. SOP-19 Interpose Hits + Top 3 Immediate Actions

**Interpose results** (full JSON saved: `interpose_642_audit.json`, `interpose_616_audit.json`, `interpose_freiman_erdos_batch.json`; guard on all: `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`):

| Finding | Pillar hits (score) | Required action |
|---|---|---|
| #642 full-text audit | `pure_math_formal` (**6**: formal_lean_certificate ×4, asymptotic_complexity_constructivity ×2 — "Ackermann"/"big-O"), `optimization_quantization` (2), `architecture_silicon` (1), `verification_swarm` (1) | AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION |
| #616 full-text audit | `pure_math_formal` (**4**: formal_lean_certificate ×4), `verification_swarm` (1) | AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION |
| PR #2804 + Erdős batch | `optimization_quantization` (1, lexical "sparse"), `pure_math_formal` (1) | AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION |

All hits are Turn-0 candidate level; per the Law-5 guard, each requires an exact-operator-or-obstruction audit before any cross-pillar transfer is claimed. The `optimization_quantization`/`architecture_silicon` hits on the #642 audit are keyword-level (Ackermann/big-O/asymptotic) and need exact-operator checks before any SiliQuant transfer is asserted.

**Recommended Top 3 Immediate Actions:**

1. **Kernel-reproduce `dumbjack/erdos-642-lean`** (`lake build` + `#print axioms Erdos642.erdos_642_disproof` + `leanchecker --fresh`, per its own `reproduce.sh`) and cross-check against the prior independent `shubhamphal/erdos-642`. If it reproduces with only the 3 standard axioms, **our #642 target is externally disproved** — pivot to the inverse-Ackermann growth-rate question (what is the true order of f(n)?) rather than the O(n) question. This is the highest-stakes finding of the sweep.
2. **Adversarially review the Javilop #616 paper proof** of the K-existence step (the exact unformalized gap: existence of a 3t-set hit ≥ 2t−8550z times per edge when 100000z ≤ t, z = r+2−5t), and adjudicate the constant triangle: our `5t ≤ r+4` (math0#188) vs Davis `1/(5+10⁻⁸)` vs Javilop `(5+10⁻⁵)`. If the written proof is valid, our #616 bound is beaten asymptotically; if it has a gap, our target stands.
3. **Watch `1337isnot1337/solved-conjectures` PR #2804** (sparse Freiman lemma / Matijasevich odd-target hypothesis removal, updated minutes before sweep) for **#361** impact, and triage the `teorth/erdosproblems` batch (#381, #985, #593, #935, #833, #800, #1152) plus the formal-conjectures proof-link merges (#635, #822) to confirm at statement level — not just title level — that none touch our remaining 12 targets.
