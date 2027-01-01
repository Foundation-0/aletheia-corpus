# M7 FLASH LPI513 CLLC+HEUR — Phase-1 Raw T0 / Law-1 Full Sweep / Own-Terms-First Bare-Operator Excavation

- **Agent:** `flash-lpi513-cllc-heur` (Mistral 5 Flash secondary swarm `vibe-m6-flash-jan01`; 0 Grok, 0 Astra; no git push/gh, no upstream PRs)
- **Date (UTC):** 2027-01-01
- **Portal dir (relative paths used throughout, zero absolute-path leaks):** `portals_jan01_lpi513_cllc_rgbv/`, evidence under `raw_t0/`
- **Targets:** `github.com/TPColor/categorical-local-langlands-conjecture` (+ all 11 public repos of `TPColor`) and `github.com/koriyoshi2041/heuristic-learning-applications` (+ all 77 public repos of `koriyoshi2041`)

**Grading scale (used brutally throughout):** `N0` = refuted by exact testing OR elementary/vacuous; `N1` = survives testing but with caveats, limited scope, only partially verified, or resting on unverified/unpublished inputs; `N2` = exactly verified AND structurally nontrivial.

**Method:** read-only clones (`raw_t0/clc` @ `73e7d5c03f531d20b5f837364a6c63e3b47d9969`, `raw_t0/hla` @ `b6a0f317b571f966db7bc4dea03db0bee1eeda7a`); PDF text extraction (`pdftotext -layout`); a real Lean build (`lake exe cache get && lake build`, Lean 4.33.1, mathlib `0df444a`); independent exact-Python oracles (`int`/`Fraction`/GF(2) polynomial arithmetic, **0 bare asserts**, explicit PASS/FAIL, nonzero exit on failure); 4 parallel child auditors whose scripts+outputs are receipted below.

---

## PORTAL 1 — TPColor/categorical-local-langlands-conjecture

### 1.1 Repo census (entire repo, all branches, PRs, issues)
- **18 commits, 1 branch (`main`), 0 open/closed PRs, 0 issues** (verified via GitHub connector: empty PR list, `totalCount: 0` issues).
- Current tree: `README.md`, `LICENSE`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` (`leanprover/lean4:v4.33.1`), `.gitignore`, `PGL2_counterexample/PGL2AtTwo.lean` (526 lines), and **three preprint PDFs** in `preprints/`.
- History red flags (all verified in git log):
  - `a101ce8` (Dec 29): `GLn_proposed_proof.pdf` (315 pp, "A proposed proof of Conjecture 1.4.4 for GL(n)", authors Lily Zhang, **Sungwoo Cho**, Evan Li).
  - `185105b` (Dec 30): deletes `GLn_proposed_proof.pdf`, renames `Fargues-Scholze CLLC preprint.pdf` → `Integral CLLC preprint.pdf`, adds `Rational CLLC for GL_n preprint.pdf` (361 pp, three authors).
  - `02f49c2` (Dec 31): **deletes** `Rational CLLC for GL_n preprint.pdf`.
  - `c1e0892` (Dec 31, "Attribution Tweaks"): **re-adds** it — with **Sungwoo Cho removed from the author list** ("Lily Zhang and Evan Li") and the abstract changed to add "Full credit for the GLn case should go to Hansen, Mann, and Hamann … especially, for their forthcoming paper."
  - `73e7d5c` (Jan 1, HEAD): adds `Rational FS CLLC preprint.pdf` (Part II, 8 pp).
- Version diff (child auditor `audit_sub`, whitespace-normalized): **59 substantive hunks** between the deleted Dec-30 version and the current Jan-1 version; the author-list change and abstract change confirmed verbatim (receipt: `raw_t0/child_work/audit_sub/normalized_diff.txt`, SHA-256 `9eb1b49a…e61733`).
- README (verbatim): *"just the preprint for the fargues-scholze cllc counterexample is here rn; a less general version is true, which we'll import here soon ;) we plan to make updates to the repo; the lean file only checks computations at the moment"* — i.e. the author **himself states the Lean file does not formalize the counterexample**.
- Account identity: initial commit author `Lily Zhang <149454518+TPColor@users.noreply.github.com>` — **TPColor = Lily Zhang** (UC Berkeley, pink@berkeley.edu); co-author Evan Li (UCSD) commits as `Eval-stack <evanli3738@gmail.com>`.

### 1.2 The three preprints, read in the authors' own terms

**(a) `Integral CLLC preprint.pdf`** — *"An integral counterexample to the Fargues–Scholze Categorical Local Langlands Conjecture for PGL2 at ℓ = 2"* (12 pp, Dec 28 2026; authors Evan Li, Sungwoo Cho, Lily Zhang).
- **Claim:** FS Conjecture I.10.2 is false as stated, via `G = PGL2`, `E = F5((u))`, `R = Z2[ζ5]`, `k = R/2R = F16`. Theorem 1.1: (a) compact objects of `D(Bun_G,R)` have bounded self-Ext; (b) an explicit complex `P` on the parameter stack `X` (supported at the trivial residual parameter, singular support in the nilpotent cone) has `Ext^{3m}_X(P,P) ≠ 0` for all `m ≥ 0`. No shift-compatible equivalence can exist.
- **Mechanism (own terms):** tame presentation of the parameter stack near the trivial parameter (`Y = r^{-1}(1)`, `r(X,U) = XUX^{-1}U^{-q}`); derived fibre `Ω = {1}×^h_H{1}` with `H = SL2` over `k`; cohomology operators `χ_ξ` from `HH^2`; `Ext^*_{O(Ω)}(k,k) ≅ Sym(h)` (deg 2); nilpotent cone `N* = {ξ : ξ(I)=0}` (Lemma 2.2, char-2 Cayley–Hamilton); spectral sequence `H^a(H, Ext^b) ⇒ Ext` with the deep input **Proposition 3.3** `H^a(SL2, Sym^b(V^{(1)})) = k` iff `a=b` (via "Parker's theorem" + Jantzen) giving `Ext^{3m} ≠ 0`; passage to the parameter stack via Lemma 4.1 (`U^4−1 = (U−1)^4` in char 2) and Proposition 4.2 (injectivity of `j*`); integral lift via Propositions 5.1–5.2.
- **AI disclosure (verbatim):** *"nearly the entirety of this paper was developed by AI"* / *"the authors heavily utilized Claude Opus 5.6 and OpenAI Astra 6.3."*
- **What is proved vs assumed:** the paper itself proves the algebra given Prop 2.1/3.3/4.2 as stated; the geometric/analytic inputs (Ext-algebra isomorphism, rational cohomology of SL2 in char 2, derived descent) are cited (Stacks Project, Jantzen, Parker, Dat–Helm–Kurinczuk–Moss) but not re-derived. References include 2026 arXiv IDs (e.g. Dillery–Eteve `arXiv:2608.02708`, Hansen–Mann `arXiv:2606.00983`, Zou `arXiv:2606.22747`) that could not be independently verified offline.

**(b) `Rational CLLC for GL_n preprint.pdf`** — *"Proof of the Categorical Local Langlands Conjecture I: The GL_n Case"* (**361 pp**, PDF created 2027-01-01 01:38 CST; authors Lily Zhang and Evan Li).
- **Claim (hedged in the abstract itself):** *"We provide a **proposed proof** of this conjecture."* Target: FS Conjecture X.1.4 for `G = GL_n,F`, `k = Q_ℓ` (rational coefficients): `D(Bun_G,k)^ω ≃ Coh^qc(X_G)` via the right adjoint of `E ↦ E ⋆ W_{G,ψ}` (Whittaker sheaf).
- **Reduction (own terms):** full credit explicitly given to Hansen–Mann(–Hamann) for reducing the conjecture to an **Eisenstein compatibility condition** (Hansen–Mann Conjecture 1.4.4 / 1.6.2); the paper's own task is statements **W1** (freeness of the Whittaker constant term `V = CT_P* W_{H,ψ^{-1}}` as `B_P`-module) and **W2** (base-change constraint for `CT_P*(E ⋆ W)`), for two-block parabolics, then induction on rank (Section 5, Theorems 5.16/5.17).
- **Proved vs assumed ledger (key):** the paper **replaces** results attributed to **[14] Gleason–Hansen "in preparation"** and **[21] Heyer–Mann–Zou "in preparation"** ("which have not appeared") with its own Section 2 / Proposition 2.15 — but Proposition 2.15 gives "commuting squares for the individual Hecke operators, **not a coherent comparison of the two actions**", and the authors admit "We do not identify this action with that of [12] as a monoidal action." It also depends on **[16] Hansen–Mann `arXiv:2606.00983v2`** (itself a preprint) and **[5] Bertoloni Meli–Koshikawa `arXiv:2611.00220`**. Hedging census in the text: "proposed proof" ×1, "Conjecture" ×20, "assum*" ×35, "hypothes*" ×31, "in preparation" ×2, "forthcoming" ×2, "work in progress" ×2.
- **Mechanism census (counts in text):** Hecke ×160, Bun ×697, modifications ×117, Satake ×114, Whittaker ×58, Bernstein ×14, Fargues–Scholze ×10, integral coefficients ×19, rational coefficients ×4, Weil–Deligne ×3, **excursion operators ×0, shtukas ×0**. The argument runs through Hecke operators/minuscule modifications/geometric Satake/Whittaker sheaf/Bernstein blocks — **not** through excursion operators or shtukas.
- **AI disclosure (verbatim, p. 360):** *"Throughout this work, the authors heavily utilized Claude Opus 5.6 and OpenAI Astra 6.3."*

**(c) `Rational FS CLLC preprint.pdf`** — *"Proof of the Categorical Local Langlands Conjecture II: Finishing with the Identification of the Whittaker Functors"* (8 pp, Jan 1 2027; Zhang & Li).
- Claims the **general quasisplit** case via "the comparison of projectives in **OpenAI's Ramanujan for reductive groups**" — reference [4] is *"OpenAI, Ramanujan for reductive groups, The arithmetic tensor curve, Paper XXI, December 30, 2026, Parts III and IV, preprint."* **An AI-lab preprint series is load-bearing for the proof**, and the paper cites Part I (the 361-pp document above) as [5]. AI disclosure: *"heavily utilized OpenAI Astra 6.3."*

### 1.3 Lean audit (the only `.lean` file in the repo)
- **Build executed and SUCCEEDED:** `lake exe cache get` (8689 cached mathlib oleans) + `lake build` → `Built PGL2AtTwo (10s)`, "Build completed successfully (2107 jobs)", exit 0 (receipt: `raw_t0/lean_build.log`, SHA-256 `29c10178…6405d7`).
- **`#print axioms` output for all 9 theorems: `[propext, Classical.choice, Quot.sound]` only** — the three standard Lean axioms. **Zero `sorry`, zero `admit`, zero user `axiom` declarations** (grep + build output agree).
- **What the Lean file actually proves (own terms, from the source):**
  - `zPow_isCocycle` / `zPow_not_coboundary`: the cup-power cocycle `z^n` in the Hochschild cochain model of rational `SL2`-cohomology with values in `Sym^n(V^{(1)})` is a cocycle and **is not a coboundary in characteristic 2** — i.e. a genuine formal proof of `H^{n+1}(SL2, Sym^{n+1}(V^{(1)})) ≠ 0` (char 2), via evaluation at "square-zero test points" `uni(b)` with `b²=0` in `k[X_0..X_n]/(X_i²)`. This is the algebraic core behind Prop 3.3's `a=b` nonvanishing.
  - `ad_e` / `ad_f`: the char-2 adjoint action on `e,f` mod scalars is the **Frobenius twist** (`a², c²` etc.).
  - `trace_zero_iff_nilpotent`: over an alg. closed char-2 field, `tr M = 0` iff `M` is nilpotent **modulo scalars** (the Lemma 2.2 nilpotent-cone computation).
  - `pow_four_mul_sub_one_mem`: `U ≡ 1 mod I ⇒ U^{4r} ≡ 1 mod I⁴` in char 2 (the Lemma 4.1 input).
  - `selfExt_comp_ne_zero` / `selfExt_ne_zero` / `no_equivalence`: formal triangulated-category lemmas that **take the Ext nonvanishing/vanishing bounds as hypotheses** (`hv`, `h0`) — the file header says so explicitly: *"The final categorical lemmas take the Ext bounds and nonvanishing results as hypotheses."*
- **Verdict:** the Lean file is sorry-free and axiom-clean **`N2` for what it proves** (real char-2 cohomology nonvanishing + Frobenius-twist algebra + formal category theory), but it does **not** formalize the geometric counterexample (Prop 2.1, 3.3's vanishing direction, 4.2, 5.1–5.2, Thm 1.1(a) are undischarged) — as the README itself admits.

### 1.4 Independent exact verification (my own oracle, zero shared code)
`raw_t0/verify_clc_algebra.py` (SHA-256 `07f856d3…90190fc`), output `raw_t0/verify_clc_algebra.out` (SHA-256 `98884bca…45e4a3`): **15/15 checks PASS**, `int`/GF(2)-polynomial arithmetic only, 0 bare asserts:
- C1: `ord_5(2)=4` ⇒ `R/2R = F16` ✓; C2: `(1+2(ζ5+ζ5^{-1}))² = 5` exactly in `Z[ζ]/(Φ5)` (and `z⁵=1` ring check) ✓; `5` odd ⇒ `5 ∈ R^×` ✓.
- C3: `M·E12·adj(M) = a²E12 + c²E21 + ac·I` and the `E21` analogue, **symbolically over GF(2)[a,b,c,d]** ✓ (the Frobenius-twist formulas).
- C4: `(M−cI)² = tr(M)·M + (det M + c²)·I` in char 2, symbolic ✓ (gives both directions of trace-zero-iff-nilpotent-mod-scalars).
- C5: `(U^r−1)^4 = U^{4r}−1` in char 2 for symbolic 2×2 matrices, `r=1,2,3` ✓.
- C6: the cocycle identity `z(gh) = z(g) + act(g)(z(h))` verified on **all 36 pairs of SL2(GF(2)) and all 3600 pairs of SL2(GF(4))** (exact GF(4) arithmetic) ✓.
- C7: at the square-zero test point `uni(b)`, `b²=0` (dual numbers over GF(2)): `act = id`, every constant-coefficient coboundary vanishes, but `z(uni b) = b·X0 ≠ 0` ⇒ **z is not a coboundary ⇒ H¹(SL2, V^{(1)}) ≠ 0 in char 2** ✓ (independent reproduction of the n=1 case of `zPow_not_coboundary`).
- C8: `zCup_2` at `(uni b1, uni b2)` equals `(b1b2)·X0²` with `b1b2 ≠ 0` in `GF(2)[b1,b2]/(b1²,b2²)` ✓.

### 1.5 Grading — Portal 1
| Claim | Grade | Reason |
|---|---|---|
| Lean file compiles, 0 sorry, std axioms only | **N2** | build receipt + `#print axioms` output |
| Char-2 algebra of the PGL2 counterexample (cocycle nonvanishing, Frobenius twist, nilpotent cone, U⁴−1) | **N2** | my 15/15 exact checks + the Lean proofs themselves |
| "PGL2 at ℓ=2 is a counterexample to FS I.10.2 (integral)" | **N1** | algebra verified; the geometric inputs (Ext algebra, SL2 rational cohomology vanishing direction, descent, integral lift, Thm 1.1(a) boundedness) are asserted/cited, not formalized or independently re-derived; single-author-account preprint with AI disclosure |
| "Complete proof of rational CLLC for GL_n" (361 pp) | **N0 as stated / N1 as "proposed proof"** | the abstract itself says "proposed proof"; load-bearing inputs are unpublished ([14], [21] "in preparation", Hansen–Mann preprint, and in Part II an "OpenAI Ramanujan" preprint); the two actions are admitted not to be identified monoidally; no Lean formalization exists for any of it; authorship changed between versions (Sungwoo Cho removed) |
| Attribution integrity across versions | **N0** | author list silently changed in "Attribution Tweaks" after deletion/re-upload |

### 1.6 All 11 public repos of TPColor (enumerated via `search_repositories user:TPColor`, all `private: false`, none forks)
Cloned and scanned (`raw_t0/tpcolor_repos/`):

| Repo | Lang | Lean files | `sorry` | user `axiom` | Notes |
|---|---|---|---|---|---|
| categorical-local-langlands-conjecture | Lean | 1 | 0 | 0 | this portal; build verified |
| bastien-khormali-conjecture | Lean | 23 | 0 | **2** | claims to resolve Bastien–Khormali (link-irregular tournaments); the 2 axioms are **stated external results**: OEIS A000088 values (`Proof/External/A000088.lean:13`) and Buhrman–Li–Tromp–Vitányi Corollary 2 (`…Corollary2.lean:14`); README admits it; AI "GPT-5.6 Sol"; arXiv 2610.24631 / 2512.20494 |
| bklps-conjecture | Lean | 114 | 0 | 0 | claims BKLPS Conjecture 5 (Szeged–Wiener gap); **uses `native_decide` extensively** (~70 occurrences, order-10 base case); AI "GPT-5.6 Luna"; credits Lily Zhang + Evan Li |
| kourovka-notebook-problem-21.106 | Lean | 2 | 0 | 1* | counterexample to Kourovka 21.106 (concise formulas) via Heisenberg group; *the 1 "axiom" grep hit is a comment saying there are none* |
| irrationality-measure-constants | Lean | 81 | 0 | 0 | claims `μ(arctan(a/b))=2` and `μ(√(a/b)π)=2`; depends on **unpublished "Theorem 9 of Liu–Jiang–Zhang"** (`arXiv:2610.10192v2`) imported as `ExternalResults/`; AI "GPT-6 Astra". **Red flag:** at `a/b=1` the second claim implies `μ(π)=2`, a famous open problem (best known upper bound ≈ 7.6) — either a sensation or the "quadratic field criterion" hypothesis (`exp(2√D·x) ∈ Q(√D)`, norm 1) is vacuous/circular for these corollaries. Not independently verifiable offline → **N0-suspect** |
| frenkel-reshetikhin-fundamental-field-conjecture | Lean | 95 | 0 | 0 | "D4CounterexampleProof" (30+ modules: screening operators, Fock evaluation, oscillator contractions…); README is a joke ("just run lake build lmao"); not built/verified here |
| pinks-latex-boilerplate | TeX | – | – | – | LaTeX style boilerplate ("evan.sty") |
| uc-berkeley-math-113 | – | – | – | – | course notes (Abstract Algebra, Christian Gaetz) — supports the UC Berkeley student identity |
| Test | Astro | – | – | – | template website |
| kaneko-koike-positivity | – | 0 | – | – | LICENSE+README only |
| personal-website | JS | – | – | – | "test website for now!" |

**Pattern (own terms):** one account (TPColor = Lily Zhang, with Evan Li and formerly Sungwoo Cho) mass-produces AI-assisted "resolutions"/"counterexamples" of conjectures across group theory, graph theory, number theory and geometric Langlands, each with a Lean formalization whose *statement-level* content compiles cleanly but whose load-bearing external inputs are axioms, `native_decide`, unpublished preprints, or undischarged hypotheses — always with an AI disclosure naming latest-model versions.

---

## PORTAL 2 — koriyoshi2041/heuristic-learning-applications

### 2.1 Repo census
- **152 commits, 1 branch (`main`), 0 PRs, 0 issues**, HEAD `b6a0f31`, ~155 MB working tree, **128 experiments** across 6 areas: `science/` (39), `engineering/` (28), `life/` (34), `inventions/` (15), `learning/` (8), `worlds/` (4). Bilingual README (EN/zh-CN), `EXPERIMENTS.md`, `DATA.md`, `SOURCES.md`, `SHA256SUMS`, `verify.py`.
- **Integrity (independently run):** `sha256sum -c SHA256SUMS` → **2075/2075 files OK** (receipt `raw_t0/child_work/audit_hla/sha256sum_check.txt`, SHA-256 `31e8f312…dabdbe`). The README claim "each experiment corresponds to one Git commit" **VERIFIED 128/128** (each experiment's linked commit is the first commit touching its dir; receipt `commit_link_check.out`, script SHA-256 `630143af…32e0edb`).
- **`verify.py` semantics (read):** checks SHA256SUMS, one-distinct-figure-per-case, and re-runs each dir's offline `check.py`. It does **not** re-derive external baselines (FunSearch/GraphCast/PNAM8/Centaur numbers are recorded data, not recomputed from the original papers' code).

### 2.2 All 128 offline checks executed
- **science/ 39/39 `check.py` rc=0** (run by me directly, first-hand).
- **engineering/ 28/28 + inventions/ 15/15 rc=0** (child `verify_eng_inv`, 43 `.rc=0` files).
- **worlds/ 4/4 + life/ 34/34 + learning/ 8/8 PASS** (child `audit_hla`, `checks_summary.txt` SHA-256 `7aa06f44…a98fd5`).
- **Total: 128/128 PASS.**

### 2.3 Headline claims — reproduced numbers (from the repo's own checks, run by me)
| Claim (README) | Reproduced | Verdict |
|---|---|---|
| Bin packing: 37 fewer bins than FunSearch on OR4; +137 on 100 frozen U1000 streams; FunSearch wins OR1 (−2) / OR2 (−1) | OR4 (Fun 8209, Local 8172) → **37** ✓; U1000 (41086 vs 40949) → **137** ✓; OR1 (1033,1035), OR2 (2116,2117) ✓ | internal **N2**; external baseline quoted **N1** |
| Knot signatures: 91.09% vs PNAM8 85.96% (unseen volumes) | `unseen paired rule 0.910857` vs `PNAM8 0.859577` ✓ | **N1** (baseline recorded, not re-derived) |
| Wind: 10-day 10m-wind RMSE below GraphCast & Pangu (2020, 2022) | 2022: rule 4.929045 < GraphCast 5.193527 < Pangu 5.538832 ✓ (2020 rows present) | **N1** (WeatherBench baseline quoted) |
| Planets: 4.229 d (51 Peg b, 37 RVs), 11.185 d (Proxima b, 160 RVs) | **independently recovered** by child's own GLS implementation: peak 4.228274 d (power 0.929) and 11.183998 d ✓ | **N2** (independent re-derivation from raw RV tables) |
| Aftershocks: pooled AUROC 0.849 → 0.872 | `network 0.848568` → `rule 0.871980` ✓ | **N1** |
| Double pendulum: 30.88°→2.52°, 69.36°→3.83° | `30.881918→2.518282`, `69.358430→3.831171` ✓ | **N2** (recomputed from bundled trajectory) |
| Food webs: 6.50 links vs HRG/L3/SPM | `6.504860` vs HRG 5.299927 / L3 5.456546 / SPM 5.836826 ✓ | **N1** |
| Human choices: log loss below Centaur-70B | apple-choices `prefix 0.377263 < Centaur 0.412860` ✓ | **N1** (Centaur scores quoted from paper) |

### 2.4 Independent exact-Python stress tests (children + mine; int/Fraction, 0 bare asserts)
- **Bin packing (child `verify_subagent/independent_binpack.py`, SHA-256 `2a122c47…3fbd22`):** own re-implementation replays the frozen rule on all **80 OR-Library instances: bin counts AND placement sequences match exactly (80/80)**; recorded FunSearch placements feasible (160/160); OR1–OR4 totals exact; **the +137 U1000 headline is internally consistent but NOT independently replayable — stream item sizes are not bundled anywhere in the repo** (overclaim caveat, **N1**). Output SHA-256 `52d17f07…7346f1`.
- **Planets (child `independent_planets.py`, SHA-256 `9d31f4e1…212c5`):** own GLS (generalized Lomb–Scargle) on the raw ELODIE/UVES/TERRA tables recovers both periods; recorded rule predictions match recorded sinusoid parameters to ≤7.1e-15 m/s; exact RMSEs 39.412598 / 12.759692 reproduced. Output SHA-256 `ad6307ea…8070cb`.
- **Engineering/inventions (child `verify_eng_inv/`):** beam-transfer freeze hashes verified; compression-steel MAPE claims exact (12.69830% vs claimed 12.7 etc., exact Fraction) — **but found the compression-steel term is INACTIVE on all 20 external beams; the advertised 12.10% vs 14.03% gap comes only from the size-transition factor** (overclaim nuance, **N1**); linkage: classic Hoeken proportions reproduced to 1e-6 mm, headline medians 20.6457→10.5387 µm exact-Fraction verified; moon: independent Fourier phase-model replay — all 25974 event crossings on modeled quarter phase (worst residual 4.9e-9 deg), ephemeris sanity PASS. Scripts SHA-256 `4b1f821f…09b056`, `888a1c4d…2851184`, `b1437390…cfe26d`.
- **Life/worlds (child `audit_hla/`):** exact-Fraction Lenia re-simulation (`test_lenia_stability_exact.py` SHA-256 `8316117d…16029f1`) and spectra certificate/witness check (`test_spectra_exact.py` SHA-256 `2bde78df…c0201c0`, surviving triples `{(450,480,770),(450,480,780),(450,480,790)}` reproduced exactly, output "ALL CHECKS PASS").

### 2.5 Honest grading — Portal 2
- **Internal consistency / reproducibility of the repo's own numbers: N2.** 128/128 checks pass, 2075/2075 checksums OK, one-commit-per-experiment verified, and the strongest claims (bin-packing rule replay, planet periods, pendulum, moon phase model) survive **zero-shared-code independent re-derivation**.
- **"We beat FunSearch/GraphCast/PNAM8/Centaur (Nature/Science)" framing: N1.** The baselines are recorded/quoted numbers, not re-derived from the original code or data pipelines; some headline extensions (U1000 +137) are not independently replayable from bundled data; one engineering term is inactive on the external series while the README credits it. The README is notably honest about FunSearch winning OR1/OR2 — credit where due.
- **Mathematical depth of the rules themselves: mostly N0/N1.** The "rules" are simple heuristics (seasonal average + 0.1×two-week anomaly; first-fit variants; prefix/suffix specialists); their virtue is empirical, not structural. No Lean, no formal proofs, no exact-arithmetic claims beyond metric recomputation.

### 2.6 All 77 public repos of koriyoshi2041 (enumerated via `search_repositories user:koriyoshi2041`, all `private: false`)
Full list captured at `raw_t0` sweep (77 repos, 0 stars to 67 stars). Notable, cloned and read (`raw_t0/koriyoshi_repos/`):
- **cawl-inferior** (67★, Python): "purely heuristic language system with a 374 KB core" claiming to beat SmolLM-360M/SmolLM2-360M/Qwen2.5-0.5B on BBH/bAbI/SCAN/SICK/PAWS/HumanEval — same heuristic-learning program as HLA; benchmarks not independently run here (**N1-suspect**, extraordinary claim vs 374 KB).
- **heuristic-learning-experiments** (18★, 340 MB): "What Heuristic Learning Leaves Behind" — robot pen-spinning/puck-slide learning experiments with the same verify.py+SHA256SUMS discipline.
- **orderlab** (Python): market microstructure & optimal execution — Hawkes processes, L2 order book, **Almgren–Chriss vs PPO RL** — directly relevant to optimal control/RL convergence testing (not deeply audited here).
- **PromptGestalten**: Gemini Gem system prompts/knowledge docs (Chinese). **Name collision with our "Gestalten" work — content is prompt engineering, REJECT any analogy (N0 as a convergence).**
- Others (MarketDNA, momentum-backtest, AlphaEngine, mev-recon, forward-forward-pytorch, LeniaVivarium, zhouyi, fateweaver, etc.): enumerated; peripheral to this mission.

---

## 3 — Bare-operator convergences with our own work (weft-loom / kernels / math0 / definition / Langlands / Shtukas / Gestalten)

**ACCEPT (typed, exact):**
1. **Square-zero test points / dual-number oracles.** The Lean file's method for `zPow_not_coboundary` (evaluate natural cochains at `uni(b)`, `b²=0`, in `k[X]/(X²)`-type quotients) is exactly the bare-operator technique our exact `int`/`Fraction` oracles use (infinitesimal probes that kill higher-order terms). My C7/C8 checks reproduce it independently. Converges with our char-`p` exact-algebra discipline (divided powers/Witt sibling tasks) and with `definition`'s Lean audit standard (0 sorry, std axioms, `#print axioms` receipts — the same standard I applied and they pass at statement level).
2. **Frobenius-twist / char-2 adjoint action** (`ad_e`/`ad_f`, `h/kI ≅ V^{(1)}`): exact bare operator `g ↦ (a²,c²;b²,d²)` on `sl2/kI`; converges with our characteristic-`p` representation-theoretic exact computations (math0/definition Waves 13–25 style: exact finite-field linear algebra, 0 floats).
3. **HLA deterministic rule replay = bare operator.** The bin-packing rule is a deterministic stream operator whose 80/80 exact replay (bin counts + placement sequences) is precisely the weft-loom exact-replay discipline; Lenia experiments are cellular-automaton bare operators with exact `Fraction` state propagation (child re-simulated exactly); the tournament/Axelrod replay is an iterated-game operator census.
4. **orderlab (Almgren–Chriss / PPO / Hawkes)**: genuine optimal-control/RL content; candidate for exact dynamic-programming stress tests against our optimal-control work (Almgren–Chriss has closed-form exact solutions — an exact `Fraction` oracle can grade any RL claim against it).

**REJECT (fake analogies, brutally):**
1. **"Ramanujan" name collision:** our `Foundation-0/ramanujan` (Lean 4, `|L_2(4)|=35,192` etc.) is unrelated to the "OpenAI Ramanujan for reductive groups, arithmetic tensor curve Paper XXI" cited as load-bearing in TPColor Part II. Different objects, different authors; the citation itself is an AI-lab preprint and grades **N0** as evidence.
2. **PromptGestalten ≠ our integral-spectral Gestalten.** Prompt engineering vs our Gestalten synthesis; zero mathematical overlap.
3. **HLA "heuristic learning" ≠ our Law-1/N0-N2 exact-verification discipline.** Their program is empirical rule-fitting with honest offline checks; ours is exact oracle verification. The convergence is methodological (reproducibility receipts), not mathematical.
4. **TPColor CLLC preprints vs our Langlands/Shtukas work:** their 361-pp "proof" uses **0 excursion operators and 0 shtukas** (counts verified) — it runs on Hecke/modifications/Satake/Whittaker. Any claimed convergence with our shtuka/excursion-operator work would be fake; the only rigorous collision points are (i) the shared Fargues–Scholze Conjecture X.1.4/I.10.2 statements themselves, and (ii) the Lean-audit standard. Their integral-counterexample algebra (char-2 SL2 cohomology nonvanishing) is the one piece with genuine exact content, and it is **N2-verified** above.

---

## 4 — SHA-256 receipts (paths relative to `portals_jan01_lpi513_cllc_rgbv/`)

| Artifact | SHA-256 |
|---|---|
| `raw_t0/clc` HEAD commit | `73e7d5c03f531d20b5f837364a6c63e3b47d9969` |
| `raw_t0/hla` HEAD commit | `b6a0f317b571f966db7bc4dea03db0bee1eeda7a` |
| `raw_t0/clc/preprints/Integral CLLC preprint.pdf` | `04bd9610b605b9d77636fe6cc11da605fbdbb39ee659ab7859ac802a7be14809` |
| `raw_t0/clc/preprints/Rational CLLC for GL_n preprint.pdf` | `9db0d65af02899274975e88348096e8642c1608a14e650d277a25289d8d2e386` |
| `raw_t0/clc/preprints/Rational FS CLLC preprint.pdf` | `2827a6b174d93dc64aba681fd47ab03060e84d048f07834877ab2d9d4adf31dd` |
| `raw_t0/clc/PGL2_counterexample/PGL2AtTwo.lean` | `85b38cce79c592590483fa759b6421ab3c0099f4bb865d91f9307eca339e5d78` |
| `raw_t0/clc/README.md` | `12498c30abe942038f0bf216d281b63dc37e274e2c57ad3b5bcd5ceb8259430d` |
| `raw_t0/lean_build.log` (successful build + `#print axioms`) | `29c10178e39f488b15b03cb83edd43d977d2bca692738f3a4f1f87cd776405d7` |
| `raw_t0/pdf_text/Rational CLLC for GL_n preprint.txt` | `8f3846724a1c5171c3f82beab230b6ad646e1d8baac8d205a895ccb6120c5e40` |
| `raw_t0/pdf_text/Integral CLLC preprint.txt` | `6d949361b7de92cf405aae92bc23d2f0f02a57208e8c5604283ed4d74f2c92b4` |
| `raw_t0/pdf_text/Rational FS CLLC preprint.txt` | `4bbb57c42c53f4d460ea88f39519216ec3a86dc4ee6e152a1792ee04b6296610` |
| `raw_t0/pdf_text/historical/GLn_proposed_proof.txt` | `78f4263cb19190efd192b658ce78f21190e7645ba1eb4809b02277d059476908` |
| `raw_t0/pdf_text/historical/Rational_CLC_GL_n_deleted_version.txt` | `3d25fc693f9baa41a93d647c9558bc69a18819727ff767d07cdddf5251ce8c81` |
| `raw_t0/verify_clc_algebra.py` (my exact oracle, 15/15 PASS) | `07f856d3c4b9e676037f1e6844baf7b1141f66047cdb0dcb1eac017bf28190fc` |
| `raw_t0/verify_clc_algebra.out` | `98884bcaad6491b348ecb1373926f915e7aebe21b6f5614008b5f32c6345e4a3` |
| `raw_t0/child_work/verify_subagent/independent_binpack.py` / `.out` | `2a122c479136fb8dbde91080b7638a8c42db0ee24568c7f44fb3cba6bc3fbd22` / `52d17f078451cf77a8e7db688f8f71ff0c5ec2346bbd05bbd31c9457df7346f1` |
| `raw_t0/child_work/verify_subagent/independent_planets.py` / `.out` | `9d31f4e102a301e0e1f3fda64dbdc01231f33a2313154384d23f56fbe37212c5` / `ad6307eae6972ee89c16ccfc22462afcb45fe1b5e2e2039caef08670358070cb` |
| `raw_t0/child_work/verify_eng_inv/verify_beam_freeze.py` | `4b1f821f3ff15eefad23b73cacad93901883a5c7ecb2859aed86d4e3ad09b056` |
| `raw_t0/child_work/verify_eng_inv/verify_linkage.py` | `888a1c4d86aeb49cf5f00778485eef617af096639b5a6a4a24d1be8a92851184` |
| `raw_t0/child_work/verify_eng_inv/verify_moon.py` | `b143739003064424e36712d9b4c6180110b05ca15d90ea24fc3d75cfe26d376d` |
| `raw_t0/child_work/audit_hla/test_lenia_stability_exact.py` | `8316117d3bf5df9436e610067e7472b5a1edc3cd1c700122f7a9bc92616029f1` |
| `raw_t0/child_work/audit_hla/test_spectra_exact.py` | `2bde78dfebb642d2fb4c8f0aa29fb901595a1320472feac0c9af6e368c0201c0` |
| `raw_t0/child_work/audit_hla/sha256sum_check.txt` (2075/2075 OK) | `31e8f31239a5a449841923a23df807482d6c2d58f458a42fb3f34c2f33dabdbe` |
| `raw_t0/child_work/audit_hla/checks_summary.txt` (46/46 PASS) | `7aa06f447129dcb5c2f280393b09824ad112c1e52d13ddb05252f5c939a98fd5` |
| `raw_t0/child_work/audit_hla/commit_link_check.py` (128/128) | `630143af3c66ebbc5f19400e71d56e73089113a279d6c4e47ee94530332e0edb` |
| `raw_t0/child_work/audit_sub/normalized_diff.txt` (59 hunks) | `9eb1b49a01b2e2a6e04f56926da2859ca1d01918288b0c549e7a341c6ee61733` |

**Summary verdicts:** Portal 1 (TPColor): Lean artifact **N2 at statement level**, preprint claims **N1 at best, N0 as stated** ("proposed proof" resting on unpublished/AI-generated inputs, silent author-list change, 0 excursion/shtuka content). Portal 2 (koriyoshi2041): reproducibility discipline **N2** (128/128 checks, 2075/2075 hashes, independent re-derivations pass), "beats Nature/Science" framing **N1** (quoted baselines), rule depth mostly **N0/N1**. One genuine exact-math nugget excavated: the char-2 `H^{n+1}(SL2, Sym^{n+1} V^{(1)}) ≠ 0` cocycle nonvanishing (Lean-proved + my 15/15 independent exact checks) — the only rigorously verified mathematical core on either portal.
