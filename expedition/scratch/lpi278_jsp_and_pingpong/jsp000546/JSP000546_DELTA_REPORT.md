# JSP-000546 Delta Report and dawncx0825 Author-Graph Excavation

Date of run: 2026-12-21. Evidence: `repo_snapshot/`, `work/portfolio.tsv`, `work/portfolio_scan.tsv`, `work/plasma_extracts/`, `work/readme_titles_links.txt`, `work/oai_scan.json`, `work/interpose.json`. Everything below is the author's self-report or a local file count. No Lean rebuild or kernel replay was run here.

## 1. Live Delta vs 42df82f64f7d85cf791057d154f135521ba10885

| Item | Result | Source |
|---|---|---|
| Local HEAD | `42df82f64f7d85cf791057d154f135521ba10885` (2026-12-17) | `git -C repo_snapshot log -1` |
| Live HEAD (gh api) | `42df82f64f7d85cf791057d154f135521ba10885` | `gh api repos/dawncx0825/JSP-000546/commits` |
| Commit delta | **0 commits** (`rev-list 42df82f..HEAD` = 0) | git |
| Total commits | 4 | `rev-list --count HEAD` |
| Branches | 1 (`main`) | `git branch -a`, gh api |
| PRs (SOP-9) | 0 (state=all) | gh api pulls |
| Last push | 2026-12-17T13:55:47Z | gh api |

Commit history (newest first): `42df82f` (2026-12-17, publish mathematical companion), `b58a28b` (2026-12-16, empty-environment replay and finite-set answer), `dd98d13` (2026-12-16, Lean proof for all primitive APs of length >= 4), `f099e49` (2026-12-15, rational spectral proof and constant checks).

Note: `work/plasma_extracts/HEAD.txt` holds `3a9c2e48d1d96fb54e1bc157b6ad85f916a11cf1`. That is the SHA of the plasma extract source snapshot, not of JSP-000546. Do not confuse the two.

### Verification status of Erdos 672 (self-reported, unrefereed)
- Statement: for coprime positive a, d, k >= 4, l >= 2, `prod_{i<k}(a+i*d) != y^l`. Lean: `theorem erdos_672 {a d k l : N} (ha : 0 < a) (hd : 0 < d) (hc : Nat.gcd a d = 1) (hk : 4 <= k) (hl : 2 <= l) (y : N) : prod i in range k, (a + i*d) != y^l` in `lean/JSP546/Erdos672.lean` (32 lines).
- Axioms (`lean/axioms.txt`): `propext, Classical.choice, Quot.sound` only.
- `lean/` has 232 `.lean` files, 19123 lines total (local count). `checks/README.md` says 232 project files.
- Finite-set Formal Conjectures form: `Erdos672.negative_answer` in `checks/Answer.lean`.
- Empty-environment kernel replay: README claims 124,583 reachable declarations, log in `checks/fresh.log`. Not re-run here.
- `work/oai_scan.json`: 810 locked OpenAI/math modules ok, 0 bad_hash, 0 missing, 0 sorry, 0 axiom, 0 native_decide, 0 unsafe, 155318 lines.
- `verification.txt`: "All rational checks passed" (C(23) lower bound 5469252 millionths, G at n=34, 43, 100, 120). The script does not check the spectral theorem.
- Dependency: OpenAI's absolute spectral height inequality (paper, Thm 2.1) and the formalized Beal spectral inequality in OpenAI/math, plus Piscitelli's four-squares proof adapted. The README says the spectral preprint is used as a result and not re-proved. External review and priority are open.
- Plasma record (`work/plasma_extracts/E0672_claim_an.md`): status `claimed`, claim `disproved`, 9 claim pages on E0672, "no rebuild or replay was made here" by the registry.
- New solves, files or Lean proofs since baseline: none.

## 2. Author-Graph Portfolio (SOP-10, SOP-18)

`gh api users/dawncx0825` reports 34 public repos, matching the 34 rows of `work/portfolio.tsv`. `work/portfolio_scan.tsv` has 24 rows (repos with Lean or paper content). Its columns have no header. From the first columns: repo, HEAD short SHA, then four-plus numeric fields and the Lean toolchain; I read the first two numbers as file and line counts of Lean sources, but that mapping is unlabeled, so treat it as unverified.

### Erdos and formalization repos (portfolio.tsv, branches, commits, last push)
| Repo | Topic (from README title) | Commits | Last push |
|---|---|---|---|
| JSP-000546 | Erdos 672, perfect powers in primitive AP products | 4 | 2026-12-17 |
| jsp-000141-erdos-137 | Erdos 137, powerful products of consecutive integers | 3 | 2026-12-17 |
| jsp-000146-lean | Erdos 145, squarefree gap moments | 1 | 2026-12-13 |
| jsp-000196-erdos-212-lean | Erdos 212, Erdos-Ulam, negative via strong Bombieri-Lang | 4 | 2026-12-13 |
| jsp-000230-erdos-267 | Erdos 267, sparse reciprocal Fibonacci sums | 3 | 2026-12-21 |
| JSP-000300-Lean | Erdos 364, no three consecutive powerful numbers | 3 | 2026-12-15 |
| JSP-000621-Lean | Erdos 757 | 77 | 2026-12-21 |
| jsp-000773-erdos-931-lean, -paper, erdos-931-palomar | Erdos 931 | 2, 1, 3 | 2026-12-15 |
| jsp-000780-erdos-939-lean, -paper | Erdos 939, powerful sums | 2, 2 | 2026-12-16/17 |
| JSP000084-erdos-66 | Erdos 66, two-summand representation function | 3 | 2026-12-20 |
| JSP000302-Erdos366 | Erdos 366 | 1 | 2026-12-17 |
| JSP000396-sieved-gaps-palomar | Erdos 489 | 1 | 2026-12-21 |
| JSP000417-random-real-roots-palomar | Erdos 521 | 1 | 2026-12-21 |
| JSP000530-pinned-distances | Erdos 654, both questions | 2 | 2026-12-21 |
| JSP000571-chvatal, -chvatal-palomar | Chvatal star theorem; Erdos 701 | 1, 1 | 2026-12-20/21 |
| JSP000894-hypergraph-jump-palomar | Erdos 1075, uniform hypergraph jump counterexample | 1 | 2026-12-21 |
| JSP000960-triangle-removal | random triangle removal | 6 | 2026-12-20 |
| JSP000036-modularity | rational elliptic curves and weight-two eigenforms | 1 | 2026-12-20 |
| wowii-269, wowii-422c | Written on the Wall II conjectures 269 and 422c "false" | 3, 4 | 2026-12-11 |

Non-math repos: agent_demo, awards (fork of TheJustinSunPrize/awards, 27 branches, 1 open-or-listed PR field `pr=1`), BuyAnElephant, dawnai, daynightweigh, DeepLearning-d2l, DoTheDeed, learn-code-by-recall, Paper-Reading (16 commits), PTD-PO-repo (12 commits, Qwen3-VL-4B-Thinking reproduction, links arXiv 2606.07000v2 and PAPO-Eval).

### Plasma extracts (`work/plasma_extracts/`)
| Problem | Claim page | Status | Claim | Key facts |
|---|---|---|---|---|
| E0145 | `2026_12_13_an` | claimed | proved, full | convergence of every real moment of squarefree gaps; uses Liu's specialization of OpenAI's linear forms estimate; no abc hypothesis; repo `jsp-000146-lean` @ `1d8dfeb` |
| E0212 | `2026_12_13_an` | claimed | disproved, full | `JSP196.erdos_212_neg` from OpenAI's `strong_bombieri_lang`; axioms propext, Classical.choice, Quot.sound; repo @ `fb16a5c` |
| E0267 | `2026_12_17_an` | claimed | proved, full | An's Theorem 1: sum 1/F_{n_i} irrational when n_{i+1} >= c n_i, any c > 1; `JSP230.real_gap`, `JSP230.erdos_267`; builds on Snyder's signed expansion and norm argument; An claims no priority |
| E0672 | `2026_12_15_an` | claimed | disproved, full | see section 1 |

All four were created in the plasma registry 2026-12-20, with registry note that nothing was independently verified or replayed.

### Outbound links (`work/readme_titles_links.txt`)
Recurring targets: `github.com/openai/math` (cited from JSP-000300, 000036, 000302, 000960, 000141 (10), 000546 (6), 931 and others), `TheJustinSunPrize/awards`, `google-deepmind/formal-conjectures`, `erdosproblems.com`, and mathlib dependencies. Third-party parallel efforts linked: `herakles-dev/erdos672-four-squares-lean` (E672), `peilinliu66-dev/number-theory-notes` (17 links from 000621; used by 145, 212, 931), `PanoramicaSystems/erdos757-six-elevenths`, `aminouahchiao-lab/erdos757-eight-fifteenths`, `1337isnot1337/solved-conjectures` (37 links from 000530), `yooeonwoo/erdos-939-powerful-sums-lean`, `steven-khimba/palomar137`, `boonsuan/chvatal` and arXiv 2609.19123 (Chvatal/E701), arXiv 2610.20414 and 2412.15039v2 (triangle removal), arXiv 2601.22401v3 and 2308.10245 (E654). `jsp-000141-erdos-137` links itself 441 times and `jsp-000780-erdos-939-paper` links the lean repo 21657 times (generated tables); treat as noise.

### Unverified, partial or open adjacent items
- Every Erdos claim above is author or registry reported. None is refereed. Priority on E267 is disclaimed by the author.
- The shared dependency is OpenAI's unrefereed spectral height / Bombieri-Lang / linear forms material, so E145, E212, E672 all inherit that trust root.
- `JSP000302-Erdos366`, `jsp-000773-erdos-931-paper`, `PTD-PO-repo`: scan shows 0 Lean lines; no formal artifact found. `jsp-000780-erdos-939-paper` has 2 lines.
- `palomar-verification` branches (`JSP000396`, `000417`, `000571-chvatal-palomar`, `000894`) hold single commits with small Lean sources; their claims were not examined beyond README titles.
- `jsp-000141-erdos-137` has 1 open-or-listed issue; not inspected.

## 3. Turn-0 Domain-Stripped Interposition (SOP-19)

Command run: `python3 -I -B tools/portal_ingest_interpose.py --title "dawncx0825 JSP-000546 & author portfolio" --text "<bare operators>" --json`; output saved in `work/interpose.json`, schema `aletheia.turn0_interpose.v1`, law5_guard `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`.

Bare operators submitted: a finite product of a rank-one affine sequence over a unique-factorization domain, constrained to an l-th power; a per-prime maximal valuation assignment; a height inequality bounding a sum of local log terms of one rational point against flags on the projective line (spectral, eigenvalue-weighted); position-dependent weighted certificates transferring bounds to suffixes; short residual cases closed by descent on a sextic plus exact rational interval checks; a large prime divisor lower bound for the remaining range.

Pillar matrix: 3 of 7 pillars hit.
| Pillar | Score | Matched primitive : term |
|---|---|---|
| pure_math_formal (math0, quotient-lp-bounds, point-charges, incentre-lattices) | 2 | spectral_inertia_duality : divisor; asymptotic_complexity_constructivity : lower bound |
| architecture_silicon (HoloSphere, SiliKernels, HoloEmit, SiliSense) | 1 | fast_transform_fourier_hadamard : spectral |
| historical_heritage (bayt-al-hikma) | 1 | classical_exact_operators : divisor |
| optimization_quantization (SiliQuant, Weft), bio_connectome, physical_engineering, verification_swarm | 0 | none |

Top archive nodes: S204 (Farkas peeling, quotient-lp-bounds), S21h and S21d (exact rational witness to Lean certificate compiler; Krawczyk and Bareiss Sylvester inertia certification, point-charges), S105 (dual Chow matroid tomography), S164 and S156b (FWHT_256 / Monarch, HoloSphere), S126 (HoloEmit Lean 4.36 PTX), S138 (bayt-al-hikma interposition). RAG gate status on the listed rag_hits is `EXACT_OPERATOR_VERIFIED` per the tool; I did not independently audit those gates.

### Law 5 audit (no vocabulary smuggling)
Each hit rests on a single keyword ("divisor", "lower bound", "spectral"), so by themselves they prove nothing.
- **HoloSphere / FWHT (term "spectral"): OBSTRUCTION.** The 672 "spectral" object is an absolute height inequality on P^1 (a bound on sums of local log heights against flags, via eigenvalue weights). FWHT_256 / Monarch is a fixed orthogonal butterfly transform. No shared operator: one is a Diophantine height bound over number fields, the other a linear map on R^256.
- **SiliQuant / Weft: no hit (score 0). No exact-operator transfer. OBSTRUCTION by absence.**
- **bayt-al-hikma ("divisor"): OBSTRUCTION.** Match is on the word only.
- **math0 / quotient-lp-bounds / point-charges: partial, non-transferring as stated.** The shared exact content is the discipline "finite rational/interval checks plus a Lean certificate compiler" (S21h/S21d vs `scripts/verify.py`, `supplement/*.py`, `checks/ap.py`). That is a workflow match, not an operator match; the spectral height inequality is not an LP duality or inertia statement. The "spectral_inertia_duality" primitive fired on "divisor", which is unrelated to Sylvester inertia.
- Net: no exact-operator transfer survives. The only surviving transfer is procedural (exact-rational certificate checks in Lean), reported as such.

## 4. SOP-27 Retrodictive Why-Peel

Core mechanism M: reduce `prod (a+i d) = y^l` to a valuation-assignment problem, bound it with a weighted spectral height inequality (OpenAI), close small k by descent and finite checks, close large k by prime divisor bounds.

- Why 1: why can the product not be an l-th power? Because every prime p in the span must carry valuation divisible by l, but the height inequality bounds the total weighted valuation mass of one rational point (a:d) against flags, so too many "maximal valuation" primes cannot coexist.
  - T1 (hidden assumption): the inequality is OpenAI's unrefereed theorem; Lean version uses the Beal formalization, which is a formalized proof, so the assumption is checked in Lean there, but the formal statement fidelity is still the author's report.
- Why 2: why does the inequality bite? The constants must beat the number of positions; this is why Section 4 starts at k = 35 (exponents >= 3) and k = 101 (squares), and short lengths need separate arguments (SixDescent, SixSeven, `Sextic.no_point`, `CubeMap.cube_mid`, High.eliminate in the final proof).
  - T2 (parameter dependence): bounds hold only above explicit thresholds; verified only through `verification.txt` rational intervals and Lean, not re-run.
- Why 3: why do small lengths resist? Weights are too weak, so exact Diophantine structure (a sextic curve with no rational point, a cube map) is needed. Bedrock candidate: Faltings/Siegel-style finiteness replaced by explicit descent, i.e. a specific curve with no rational point.
  - T3 (scope leakage): final dichotomy `third_checkpoint` into three cases (sextic, 12/14 cube, p >= 11) is exhaustive only as proved in `ThirdCheckpoint.lean`; I read the case split but did not re-derive it.
  - T4 (trust root): axiom report is clean, but the real bedrock is the OpenAI-originated module set (810 modules), which this evidence only hash-checks.
- Verdict: not false bedrock for the Lean claim, but "bedrock" equals trust in OpenAI/math as published. Same root feeds E145 and E212.

## 5. Top 3 High-Leverage Neighbor Candidates

1. **Erdos 672 independent rebuild and cross-model replay.** Cheapest, highest information: build `lean/` from `lean/lakefile.toml` with the pinned `oai-lock.json`, rerun `checks/Fresh.lean`, and have a second architecture re-derive the `third_checkpoint` split and the k = 35 / 101 thresholds. Files: `repo_snapshot/lean/JSP546/ThirdCheckpoint.lean`, `lean/oai-lock.json`, `checks/fresh.log`, `supplement/bounds.py`.
2. **Erdos 267 (E0267) gap check, two-prime argument.** Short Lean artifact (`jsp-000230-erdos-267`, 14 Lean lines, 1432 bytes, per scan) against a claimed full theorem; the registry notes it rests on Snyder's norm argument. A pure-math ping-pong audit of the signed expansion and two-prime step is small and decisive. Pointers: `work/plasma_extracts/E0267_claim_an.md`, `work/portfolio_scan.tsv`.
3. **Erdos 145 / 212 shared-trust audit.** Both reduce to unrefereed OpenAI statements (linear forms estimate, strong Bombieri-Lang). Auditing the tail-bound adaptation in E145 (`jsp-000146-lean`, 660 Lean lines per scan) is feasible and tests the shared root. Pointers: `work/plasma_extracts/E0145_claim_an.md`, `E0212_claim_an.md`.

ML and optimization bridge: none survives Law 5. SiliQuant scored 0 and the FWHT match is vocabulary only (section 3). `PTD-PO-repo` is a Qwen3-VL reproduction, unrelated to the proof mechanism.

## Verification notes
- SHAs and counts above were read from local git, `gh api` (HEAD, branch list, PR count, public_repos = 34), and local files.
- Lean line counts (232 files, 19123 lines) come from `find lean -name '*.lean' | xargs cat | wc -l`.
- `portfolio_scan.tsv` column semantics are unlabeled; numbers cited from it are marked accordingly.
