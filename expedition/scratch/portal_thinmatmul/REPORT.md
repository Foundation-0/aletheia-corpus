# Portal Excavation Report — `izulin/thinmatmul` (P709 / LPI-139)

**Date:** 2026-12-18 · **Method:** Aletheia Method Laws 1–5, SOP-9 (full branches & open PRs), SOP-10 (author graph), SOP-18 (nested links), SOP-19 (Turn-0 domain-stripped interposition), SOP-27 (Why-Peel). All work confined to `scratch/portal_thinmatmul/`; `expedition/` git untouched.

---

## 1. Repo facts (verbatim, via `gh`)

| Field | Value |
|---|---|
| URL | https://github.com/izulin/thinmatmul |
| Description | "Repo for the paper on thin matrix multiplication." |
| Created / pushed | 2026-12-17T00:39:33Z / 2026-12-17T03:48:44Z (updated 2026-12-18T17:00:30Z) |
| Stars / forks / watchers | 30 / 1 / 1 |
| Languages | Lean 12,052,845 B; TeX 151,509 B; Shell 3,868 B |
| License | **none** (licenseInfo: null) |
| Branches | `main` only @ `e922bf6c181bb0025560e58036aafc817cf1a327` |
| PRs / issues / releases / tags | **none, none, none, none** (SOP-9 full-branch sweep: single branch, zero open PRs) |
| Commits | 7, all 2026-12-17, author Przemek Uznański `<przemek@pathway.com>` / Przemysław Uznański `<izulin@gmail.com>`: `f3dc50c` Initial → `5788262` paper + lean formalization → `c04c801` next revision → `2048142` refactor → `c553949` lean almost done → `fabb945` lean → `e922bf6` lean finally |
| Size | 5,692 KB disk; 282,297 lines of Lean across **2,908 files** (`lean/` 693 core stdlib-only, `lean-real/` 2,132 Mathlib, `section-three/` 94 polynomial proof, `audit/` 4); `main.tex` 3,227 lines single-file; `main.pdf` 354,751 B |
| Pinned toolchain | Lean 4.35.0-rc2 (both projects), elan + Bash ≥ 4 required by `formalization/verify.sh` |

**Author:** Przemysław Uznański, Pathway (affiliation context: University of Wrocław lecture-notes repo). **AI disclosure (verbatim, main.tex):** "The author obtained the results of this paper in cooperation with frontier AI models. The models also assisted in preparing the manuscript. The author takes full responsibility for its contents."
**Patent footer (verbatim):** "A draft of this preprint was originally submitted on December 11, 2026, as an appendix to U.S. Pat. App. No. 64/218,085 and to U.S. Pat. App. No. 64/219,851. It is being republished to a preprint repository for improved visibility, without implied license."

## 2. What the paper claims (read from `main.tex`, not title-skimmed)

Background asserted from cited 2026 literature: ω(1,1,β) = 2 for 0≤β≤1/2 and = 1+β+1/(4β) for β>1/2 (upper bounds: author's own [Uzn26] char-0, then [AVZ26] every field; matching lower bounds [VW26]) — "Thus ω=9/4 and α=1/2." This paper's own contributions:

- **Theorem 1.1 (`th:fixed` → Lean `ThinMatmul.fixed_width`, `formalization/lean-real/Theorem11.lean`):** for every fixed 0≤β<1/2, δ=1/2−β, there is λ_δ>0 such that for **every field** and every N≥2 one circuit computes ⟨N,N,N^β⟩ with O_δ(N²) field operations, of which ≤ N²(1+O_δ(N^{−λ_δ})) are bilinear products. Quantifier order (per `audit/README.md`): fix β → Lean chooses constants → any field K, any N → one program C correct on all inputs.
- **Corollary 1.2 (`Aspect.above`):** N^{1+β+1/(4β)+O_B(h^{2/5})} work for 1/2≤β≤B, h=(log log N)/log N.
- **Theorem 1.3 (`Border.Grow.border_threshold`):** border rank R̲_F(⟨N,N,√N⟩) ≤ (2+o(1))N² over every field, error O(x^{−1/2} log³x), x=log N; more generally R̲_F(⟨N^{p₁},N^{p₂},N^κ⟩) ≤ (2+o(1))N² for p₁+p₂=2, κ=p₁p₂/2.
- **Theorem 1.4 (`Border.all_shapes`):** log R̲_F(⟨2^a,2^b,2^c⟩) ≤ ω(a,b,c)+O(log²b) with absolute constant; in particular R̲_F(⟨N,N,N⟩) ≤ N^{9/4}·2^{O((log log N)²)}.
- **Theorem 1.5-ish (`Cascade.universal_thin`, `th:integral`):** one signed circuit per dimension choice works over **every ring including noncommutative** (biadditive products).
- **Word RAM (`WordRAM.charged_times`, `th:ram`):** deterministic algorithm over presented finite fields Q≤N^C in O(N² log Q / log N) time **including preprocessing**, input-optimal up to constants (`WordRAM.Input.optimal`); exact fixed-point real/complex products with O(log N) bits/component.
- **Lower bound (`RankLower.lean`, proven in Lean):** one output column forces |I|·|J| ≤ R products (surjective linear decoder argument) — so the N² leading constant in Thm 1.1 is optimal.

**Proof architecture (Sec. 2–4 + Appendices A–G):** (i) Example 2.1 two-column circuit — symmetric identity p_ij=M_ij(a_j+b_i) (Solomonik–Bläser Eq. 11) + 3 shared calls per block row, 6(s²+2s) products, leading constant 3/2 matching Hopcroft–Kerr; formalized as `TwoColumns.circuit` with `exact_products: products = 6*(side²+2*side)`, `products_bound: 2*products ≤ 3n²+33n`, `work_bound: work ≤ 76n²`, correctness over every `CommRing`, and `Universal.two_columns` lifting to every biadditive map. (ii) Lemma 2.2 narrow panels: ⟨u₁,u₂,u^θ⟩ in u₁u₂(1+O(u^{−θ})) products, sums/differences only; grouping bound Σ⌈D_i/v⌉ ≤ g+R/v. (iii) Lemma 3.1/3.2 short list: polynomial formula first-nonzero-coefficient (border rank seed), tensor power, Vandermonde perturbation A_ij+u^D(u^i)^{j−1}, most-frequent-letters basis, triangular factorization QA=C_S T₂ T₁ over F[u], grade-band stopping (Kivva Kronecker rigidity), shared scans. (iv) Factor 2 at threshold: Littlewood–Offord anticoncentration O(1/√x) on symmetric run-length sums → success probability α≥1/2−o(1) at k=√N → R̲ ≤ (1+o(1))N²/α. (v) Theorem 1.4 uses a Poisson spacing coupling (only place Poisson is used). (vi) Integer construction (App. F, `LinearConstruction.lean`) gives the quantitative/uniform-over-rings version via digit agreement tests instead of powers of u.

**Formalization audit culture:** `audit/claims.tsv` maps every manuscript label to Lean statements; `InterfaceAudit.lean`/`ProofAudit.lean` follow proof-term dependencies transitively and accept **only** `propext`, `Classical.choice`, `Quot.sound`. Honest limitation stated in `audit/README.md` (verbatim): "A dependency check establishes which proof terms were used. It cannot bound the runtime of program extraction."

## 3. SOP-10 author graph (izulin public repos)

| Repo | Description | Stars | Fit |
|---|---|---|---|
| `izulin/rectmatmul` | "New bounds on rectangular matrix multiplication exponent" — author's prior note: ω(1,k,1)≤2 for k≤1/2 in char 0 (α≥1/2), APSP exponent 2.5→2.4999; own Lean formalization; = cited [Uzn26] arXiv:2610.10494v2 | 4 | **Direct sibling** — thinmatmul extends it to every field and removes the N^{o(1)} |
| `izulin/uwrbigdata` | Lecture notes, U. Wrocław | 4 | context only |
| `izulin/poppropsimul` | Population protocol simulator (Lua, 2019) | 0 | non-fit |
| `izulin/stunning-robot` | C++ (2019) | 0 | non-fit |

No other math/tensor-rank/Strassen/kernel siblings under `izulin`.

## 4. SOP-18 link DAG (depth 1→2)

Saved to `link_dag.json`: 12 internal targets, 4 author-graph repos, 25 bibliography entries (all URLs extracted verbatim from `main.tex`), 5 depth-2 targets **verified live** via `gh` (openai/math — 21,434 stars, active 2026 preprints listing; SECQUOIA/finite-extraction-matrix-multiplication; Hugin-Hilbert/rectangular-matmul-rings — "exponent 9/4, dual exponent ≥ 1/2, shared-leg entropy, Lean 4 formal proofs" over arbitrary/noncommutative rings; izulin/rectmatmul; leanprover-community/mathlib4 as declared dependency). Remaining arXiv/DOI/MIT/ECCC targets enumerated but not fetched. Notable: the bibliography is a who's-who of the 2026 ω≤9/4 landscape (OpenAI ×2, Pass, Navot, Shpilka ECCC TR26-281, Gusev–Bernal Neira, Vassilevska Williams tight lower bounds, R. Williams quasi-linear rectangular, Zhou–Wang rings, Lee thin-rectangular, Lü shared-leg separation, Solomonik–Bläser simultaneous contraction).

## 5. SOP-19 Turn-0 domain-stripped interposition

Stage-A stripped text (bare operators only: bilinear rank of ⟨m,n,p⟩, ω(a,b,c), dual exponent α, rank lower bound via surjective decoder, symmetric identity p_ij=M_ij(a_j+b_i), panel grouping g+R/v, narrow panel lemma, inclusion-exclusion disjoint recoveries over binary digits with shear (a,b)↦(a+b,b) and Hamming grade, border rank u^h T+O(u^{h+1}), Vandermonde perturbation, triangular factorization over F[u], shared prefix scans, Littlewood–Offord O(1/√x), Poisson coupling, Word RAM packed finite fields, fixed-point exact products, biadditive/IntModule ring uniformity) → `sop19_interpose.json` (schema `aletheia.turn0_interpose.v1`, guard `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`).

**Result: 3/7 pillars hit.**

| Pillar | Hit | Score | Matched primitives | Honest assessment |
|---|---|---|---|---|
| pure_math_formal (Foundation-0/math0, quotient-lp, incentre-lattices) | yes | 1 | asymptotic_complexity_constructivity | **Real fit** for math0/Strassen-tensor-rank line (bilinear/border rank, tensor powers; cf. expedition `track-s247-strassen-spectrum-dsi-bath`). quotient-lp/incentre-lattices: **non-fit** (no LP/lattice content). |
| optimization_quantization (SiliQuant/Weft) | yes | 2 | convex_covering_packing ("packed"), zeroth_order_evolution_perturbation ("perturbation") | Lexical hits are weak; **real** fit is panel-sharing as exact data-reuse for grouped/batched GEMV (Proposal 4 below) — partial. |
| architecture_silicon (HoloSphere/SiliKernels/HoloEmit) | yes | 1 | recurrent_loop_state_transport | Weak lexical; **real** fit is the Word-RAM packed-input + exact fixed-point integer kernel line (cf. `track-s126-holoemit-lean436-ptx-avx512`) — partial. |
| verification_swarm (Aletheia) | no (regex) | 0 | — | **Methodological fit is real despite score 0**: the repo's claims.tsv + axiom-dependency audits (only propext/Classical.choice/Quot.sound) mirror Aletheia audit-check culture, and §6 below is an Aletheia-style independent exact verification. |
| bio_connectome | no | 0 | — | non-fit |
| physical_engineering | no | 0 | — | non-fit |
| historical_heritage (Bayt al-Hikma) | no | 0 | — | non-fit |

Top RAG archive hits (all gate_status `EXACT_OPERATOR_VERIFIED`): **`track-s93-openai-omega94-vs-vpvnp-forensics`** (the expedition's own forensic tomography of OpenAI's ω_F=9/4 — the exact background landscape this paper refines), `Foundation-0/info-theory-certs`, `track-s241-eshkol-taylor-ad`, `track-s201-research-dag`, `track-s90-heritage-exact-operators-lean4`, `track-s138-heritage-fractals-interposition`, `track-s176-vixhal-math-stage1`, `repo:Foundation-0/ramanujan`.

## 6. Live exact-algebra check (Law 4 / K-11 — concrete artifact, 0 floats)

`exact_check.py` (int/`Fraction`/mod-2 only; log: `exact_check.log`): **2002/2002 PASS** over ℤ, 𝔽₂, ℚ.

- **A.** Symmetric identity (Example 2.1 core): p_ij=M_ij(a_j+b_i) recovers Ma and Mᵀb exactly, product count s²+2s — 600 randomized trials × 3 fields.
- **B.** Full 6-call two-column circuit (= Lean `TwoColumns.circuit`): output equals direct M·V exactly; products = 6(s²+2s); Lean's `2*products ≤ 3N²+33N` bound holds — 300 trials × 3 fields, N=2s up to 10.
- **C.** Two disjoint recoveries via binary-digit inclusion-exclusion (X_000 = X_{**0}−X_{1*0}−X_{*10}+X_{110} = X_{*0*}−X_{10*}−X_{*01}+X_{101}) — 600 trials × 3 fields.
- **D.** Panel grouping bound Σ⌈D_i/v⌉ ≤ g+R/v (eq. 1) — 500 randomized trials (exact Fraction comparison).
- **E.** Brute-force rank lower bound: **rank_𝔽₂(⟨2,2,1⟩) = 4 = N² exactly** — exhaustive over all C(135,3) 3-term rank-1 decompositions over 𝔽₂ (none exists), trivial 4-term decomposition verified. Independently confirms the paper's "one column requires N² products" at N=2 over 𝔽₂.

Scope honesty: this verifies the **finite, concrete** artifacts (Example 2.1 scale). The asymptotic theorems (Thm 1.1/1.3/1.4) were **not** re-proven here; the full Lean build (`formalization/verify.sh`, elan + Mathlib cache download) was **not** run in this pass — flagged as the open verification gap, together with the repo's own admitted limit that dependency audits "cannot bound the runtime of program extraction" (Word RAM claims).

## 7. SOP-27 Future-Back Inversion & Recursive Why-Peel

Endpoint: O(N²) **exact** work (no N^{o(1)}) for ⟨N,N,N^β⟩, β<1/2, every field, leading constant optimal.

- **Why is O(N²) the floor?** Input is N²+N^{1+β} field elements; rank ⟨N,N,1⟩=N² (dimension-count lower bound, proven in `RankLower.lean`). → **Bedrock 1: input-reading + rank dimension count.**
- **Why can many columns share one matrix's cost?** A block applied to a panel of v=u^θ vectors costs (1+o(1)) per entry (Lemma 2.2); each array serves two layouts (M, Mᵀ) and each block has two disjoint recoveries via digit inclusion-exclusion, so ≤1 vector per layout per array. → generalizes Example 2.1's sharing.
- **Why does the short list of first forms stay short?** Vandermonde perturbation makes any m rows a basis over F(u); most-frequent-letters basis + triangular factorization confines backward expansion; grade-band stopping (Kivva rigidity) saves only M·e^{−Ω(d)} rows; shared scans evaluate them in linear work.
- **Why factor 2 at the √N threshold?** Run-length sums T_* are symmetric about half the time; Littlewood–Offord bounds any unit interval's mass by O(1/√x); success probability α≥1/2−o(1); R̲ ≤ (1+o(1))N²/α → 2N². → **Bedrock 2: anticoncentration of symmetric random sums (Erdős 1945).**
- **Why uniform over all fields/rings?** Integer construction verifies coefficient patterns over ℤ once; `Universal.transfer` lifts to any biadditive map. → **Bedrock 3: biadditivity + integer coefficients.**
- Peel stops at bedrock (information-theoretic input bound, dimension count, anticoncentration); further why-iteration has zero marginal yield.

## 8. Concrete falsifiable proposals (with kill gates)

1. **Finite-size panel-lemma re-verification (exact-ℤ).** Extract the concrete panel circuit + θ from the Lean `Panel.*` modules for small u (2..16); re-derive product counts with our own exact checker (extend `exact_check.py`) over ℤ/𝔽₂/ℚ. **Kill gate:** any small-u instance where the circuit fails exact equality, or products exceed u₁u₂(1+c·u^{−θ}) at the paper's θ → Lemma 2.2 false at finite size; log upstream (SOP-23), no PR without sign-off.
2. **Field-lifting test 𝔽₂→ℤ→ℚ on the border-rank seed (Lemma 3.1).** Instantiate the smallest computable `Border.border_seed` witness; extract the polynomial formula over 𝔽₂[u], lift coefficients to ℤ, verify first-nonzero-coefficient extraction equals ⟨b,b,k⟩ exactly over ℚ (Fractions). **Kill gate:** lifted formula's first nonzero coefficient ≠ ⟨b,b,k⟩ over ℚ, or term count > (1+ε)b² at claimed k=b^{1/2−o(1)} → uniformity-over-fields fails at finite b.
3. **Finite-N border-rank witness vs track-s93 (cross-framework constant comparison).** Extract the `Border.all_shapes`/`StraightFinal.lean` witness at N=2^k (k≤6) and compare term counts against the expedition's track-s93 explicit ω=9/4 scheme at the same N. **Kill gate:** thinmatmul's finite-N witness needs strictly more terms at every tested N → all-shapes bound is asymptotic-only, non-competitive at finite size; record as finding.
4. **Kernel/quantization braid (SiliQuant × panel sharing).** Test whether the two-disjoint-recoveries schedule braids into A16/blockH4 quantization as an exact reuse schedule for GEMV batched over quantization groups (v vectors sharing one block = shared scale group). **Kill gate:** recovery-disjointness padding overhead exceeds the group-size gain on any tested tile shape → non-fit; record and stop.

## 9. SOP-23 upstream opportunities (LOGGED ONLY — no PR opened)

- **No LICENSE file** while the footnote disclaims implied license and two patent applications (64/218,085; 64/219,851) are pending → reuse/IP risk for anyone building on the construction; suggest upstream adding an explicit license.
- **Verification gap (self-admitted):** axiom/dependency audits cannot bound program-extraction runtime, which the Word RAM optimality claims depend on; suggest upstream publishing an extraction-cost bound or a runnable extractor benchmark.
- **Reproducibility friction:** `verify.sh` needs elan + Bash ≥4 + network (Mathlib cache); no CI badge, no releases/tags; suggest a pinned CI workflow.
- Minor: README links `RankLower.lean` for the single-column lower bound — accurate; no content bugs found in the parts read.

## 10. Output inventory (all in `scratch/portal_thinmatmul/`)

`REPORT.md` (this file) · `FINDINGS.md` (≤35L digest + SHA-256s) · `sop19_interpose.json` · `link_dag.json` · `exact_check.py` + `exact_check.log` (2002/2002 PASS) · `build_link_dag.py` · `repo/` (clone @ e922bf6) · `sop19_stderr.log` (empty).
