# Confidential executive memorandum
**11 December 2026 · HALO final sprint and portfolio direction**

## Executive verdict

**Freeze training immediately. You have four credible prize contenders, five secondary entries, and zero verified final submissions.** The largest remaining threat to your competition outcome is administrative and evidentiary failure.

Across the broader portfolio, I would fund three bets, impose a 30-day moratorium on new repositories, and substantially reduce internal verification work.

| Priority | Bet | Investment thesis |
|---|---|---|
| 1 | **SiliQuant + PC-WSC + SiliKernels** | Fastest credible route to external adoption |
| 2 | **LPI-28** | Shortest route to paying customers and proprietary feedback |
| 3 | **Hone-0** | Highest scientific upside, highest probability of failure |

None has established breakthrough-level external validation yet.

**Evidence boundary.** I reviewed the authorized files, selected public repository READMEs and local HALO branch status. I independently checked the arithmetic below. Experimental measurements and Lean verification results are receipt-backed. I did not rerun experiments, inspect private implementation files or query external services.

---

# 1. White Circle HALO

## 1.1 Judge-eye assessment

All nine local branch heads match their cached `origin` counterparts. Only `public/competition` appears among cached public references. The executive snapshot records `final_review=false`.

The v1.3.1 competition README confirms **December 13, 23:59 PT**. The older checked-out `work` README contains the superseded deadline.

My scoring below assumes successful submission, reproducibility and valid priority records. These are deliberately conservative judgment estimates. Competitor distributions and unseen evaluation performance remain unknown.

Optimization columns follow **speed / uniqueness / step time / modularity / writeup**. Post-training follows **objective / usefulness / rigor / reproducibility**.

| Branch | My scores | Total | Judgment |
|---|---|---:|---|
| **opt-hf** `fb052dcd` | 31/16/14/10/13 | **84** | Best winning candidate |
| **opt-meta** `80c88aee` | 27/14/12/11/13 | **77** | Genuine podium contender |
| **opt-inkling** `48fd75ef` | 26/17/11/10/13 | **77** | Strongest specialist engineering |
| **ft-meta** `551322cf` | 26/15/15/21 | **77** | Podium upside after statistical correction |
| ft-gemma `1668202a` | 19/11/14/20 | **64** | Defensible secondary entry |
| opt-gemma `092ededb` | 19/11/0/10/12 | **52** | Interesting diagnosis, weak judged acceleration |
| opt-nemotron `87126f28` | 18/6/0/10/11 | **45** | Secondary CPU-category opportunity |
| opt-gpt-oss `4e43cdb7` | 18/5/0/10/11 | **44** | Secondary CPU-category opportunity |
| opt-mistral `6f7ddf5e` | 17/4/0/9/10 | **40** | Weakest, additional correctness concern |

I assigned shared C11 novelty once, primarily to `opt-hf`. Actual attribution could shift individual scores substantially. The CPU entries can still win thin categories.

[Executive snapshot, branches and rubric](scratch/MINDMAP_EXECUTIVE_DATA_DEC11.json#L35) · `halo-private@f46dfdbb:README.md`, lines 131–136, 163–171.

### What would actually impress me

- **opt-hf** — 2.2302× official GRPO, 2/2 points outside noise, 398/398 parity. Shared-prefix exploitation has a readily understandable mechanism.
- **opt-meta** — 1.3312×, nine comparable points outside noise, 34 GiB saved, previously infeasible 32k training enabled. Excellent practical utility.
- **opt-inkling** — 1.2918× and 40.7 GiB saved. Exact K=1152 dequantization is a meaningful model-specific contribution.
- **ft-meta** — 41/42 strict NONE, 51/51 utility, zero observed WC violations across 113 prompts. The central question is generalization beyond your constructed evaluation.

The remaining branches belong below these four in every judge-facing navigation surface.

## 1.2 Three potentially fatal objections

### 1. “Can I actually accept and reproduce this entry?”

**Four CPU-primary branches report `hardware:''` in the snapshot.** The competition README at `f46dfdbb`, lines 238–243, explicitly requests the machine's GPU type for CPU rows, alongside `run.gpus: 1`, `seed: null` and cold-cache runtime.

Inspect actual manifests immediately. Preserve the generated result block. Establish truthful hardware provenance and resolve any genuinely CPU-only ambiguity with organizers.

The App installation remains unverified. The README explicitly says the App sends no receipt. A failed PAT query establishes neither installation nor absence.

The internal `wc-*` repositories' 11–13 collaborators also require an actual access-history and participant review. Removing members today cannot establish historical compliance.

[Snapshot, Gates 1–2](scratch/MINDMAP_EXECUTIVE_DATA_DEC11.json#L222)

### 2. “Your headline speedup exaggerates training acceleration.”

I independently reproduced the **25.4844×** seven-track CPU geomean.

Assume preparation consumes 10% of original training time. Amdahl gives:

| Preparation acceleration | Actual end-to-end acceleration |
|---|---:|
| 4.09× competitor reference | 1.0817× |
| Your 25.4844× | 1.1063× |

That is a **2.27% relative end-to-end advantage** under this assumption.

Report measured preparation fractions wherever available. Separate CPU improvements, GPU improvements and OOM unlocks. Never multiply independent benchmark speedups.

For Mistral, test identical-length inputs with identical edge bytes and changed interiors. Its edge-byte fingerprint deserves scrutiny before claiming cache correctness.

### 3. “Your statistical claims exceed your evidence.”

**The `ft-meta` comparison needs correction before publication.**

The snapshot associates `41/42`, a +7.14 percentage-point improvement over v1.3.0, with McNemar \(p=9.09\times10^{-13}\).

The earlier version achieved 38/42. On the same 42 paired items, only two discordance tables are possible.

| Improvements / regressions | Exact two-sided McNemar p |
|---|---:|
| 3 / 0 | 0.250 |
| 4 / 1 | 0.375 |

The quoted \(9.09\times10^{-13}\) matches **41 improvements against zero regressions**, consistent with an all-failing baseline comparison. Label that comparator explicitly or remove the significance claim.

Furthermore, three bit-identical evaluation seeds establish repeatability. The independent prompt count remains 113.

Zero observed violations gives one-sided 95% binomial upper bounds of **2.62% for 113** and **7.78% for 37**, assuming independent representative items.

[Snapshot L127–139](scratch/MINDMAP_EXECUTIVE_DATA_DEC11.json#L127) · [PI ledger LPI-10](cartography/PI_IDEAS_LEDGER.md#L20)

## 1.3 Highest-EV final sprint

| Rank | Decision | Time budget | Reason |
|---|---|---:|---|
| 1 | **DO** verify App on both repositories, signed acknowledgment, team eligibility and historical access | 45–90 min | Potential portfolio-wide disqualification |
| 2 | **DO** audit all nine manifests against the actual submission contract | 2–3 h | Unknown fields, hardware, commands and missing artifacts can invalidate results |
| 3 | **DO** correct statistical comparisons and synchronize every public claim | 1–2 h | Protects credibility across all tracks |
| 4 | **DO** independently rehearse clean reproduction of the four leaders | 3–5 h | Highest remaining technical risk |
| 5 | **DO** publish required X communication and complete both gates | 1–2 h | Direct eligibility requirement |
| 6 | **DO** evaluate sanitized trajectories for Overall eligibility | 2 h maximum | Large incremental prize opportunity, material confidentiality risk |
| 7 | **DON'T** reopen `opt-gemma` GPU work | Save 6–12 h | 1.0228× raw, 1.000× judged, 0/3 outside noise |
| 8 | **DON'T** retrain `ft-gemma` | Save 4–10 h | Preserve the v1.3.0 champion |
| 9 | **DON'T** launch `ft-hf`, Lovable or Daytona onboarding | Save 8–20 h | Additional integration and disclosure burden |

For `ft-gemma`, authorize only a bounded evaluation extension if an untouched, appropriately licensed holdout and working inference pipeline already exist. Otherwise retain n=37 and report it plainly. The 150-item v1.3.1 ablation study is separate evidence.

**Submit all nine that pass independently.** Drop a questionable secondary entry before jeopardizing a flagship deadline.

The v1.3.1 README explicitly permits the old release for `ft-gemma`. Preserve its matching image. Rehearse from the repository root because stock cloud launch recipes can silently execute packaged Halo code instead of your checkout.

### Partner prizes and compute

- **White Circle** is the strongest partner narrative. Demonstrate an actual policy-dependent training or evaluation decision, a controlled failure, recovery and measured utility preservation.
- **Modal** is credible through its central benchmarking role. Ensure costs distinguish HALO usage from account-wide spending.
- **Nebius and Baseten** merit inclusion wherever the 6,483 teacher calls and three microVMs demonstrably contributed to that particular submission.
- **Lovable** offers little incremental value over an existing signed-out Space with nine dedicated pages.
- **Overall** is excluded by empty trajectories according to the snapshot. Pursue it only through demonstrably comprehensively sanitized, qualifying trajectories. Never upload raw swarm histories.

The latest authorized WC reconciliation records 15,095 events, $37.7375 notional usage, zero billed micros, and **7,548 unattributed events**. Staging copy undercounts usage by 5.39×.

Your stated additional 47,360 events imply **$118.40** at the documented rate, leaving approximately **$343.86** if completed after that snapshot. I could not verify the running job directly.

Finish that experiment if it produces useful controlled evidence. **Abandon the 85% credit-utilization target.** An unused grant is preferable to a synthetic volume metric.

Modal remains frozen. The five named alternative provider pools sum to **$749.64**, including blocked Daytona and Nebius Cloud access. Reserve them for post-competition work, with a small exception for essential reproduction.

[WC reconciliation](scratch/FINDINGS_WC_CREDIT_SOP26_FIX_DEC11.md#L9) · [Credits §26](cartography/COMPUTE_CREDITS.md#L419) · [Provider constraints](scratch/FINDINGS_EMBER_ROUTING_AND_LPI28_DEC11.md#L17)

---

# 2. Portfolio strategy

## 2.1 Your research organization is overproducing internal evidence

The snapshot counts 101 public repositories. The preceding triad census counted 99 before Braid and CoreInit. The frontier already records 623 candidate paths.

Your bottleneck is **independent judgment and external adoption**.

The current method rewards discovering another connection, formalizing it, extracting a repository, opening a tracker, and passing another internally designed test. Every step can succeed while the original commercial or scientific proposition remains unresolved.

The clearest example is Braid.

It achieves MRR 1.000 on 12 historical convergences. Its v0.2 changes explicitly address failures observed on those cases, including GT-06. That makes the 12-case result development performance. The Holm-adjusted \(p=5/201\) compares against rewired nulls.

**Freeze Braid development.** Prospectively rank 30 unseen opportunities against ordinary search and independent human selection. Measure successful discoveries per investigator-hour.

[Original portfolio census](scratch/PORTFOLIO_TRIAD_FUSION_MAP_DEC11.md#L6) · [Braid receipt L6–24](scratch/FINDINGS_BRAID_ENGINE_DEC11.md#L6) · [Frontier L5–8](cartography/UNLOCK_FRONTIER.md#L5)

## 2.2 The three bets

### Bet 1 — SiliQuant and PC-WSC

**The missing proof is an independently reproducible equal-byte quality–throughput win inside an established runtime.**

There is credible evidence worth pursuing. SiliQuant #143 reports 27B Wiki KL 0.017873. The Gemma-3-12B H200 study reports a 55.5% two-bit KL improvement from key-bias handling.

There is also a serious counterweight. The same live study found undamped scaling noise of 33.03 versus 0.1850 unscaled. The SiliQuant README records an A16 format decoding 2.5–3× slower despite improved quality.

The decisive experiment:

1. Ship one Qwen4-35B-A3B GGUF artifact.
2. Compare against stock quantization at equal actual bytes, activation precision and calibration budget.
3. Measure held-out KL, perplexity, downstream accuracy, long-context retrieval, prefill, decode, peak memory and joules/token.
4. Require independent reproduction on a second machine and a credible upstream integration path.

Keep the existing KL ≤0.025 and 40/40 retrieval gates. Add **≤5% decode regression** as a proposed adoption gate.

The reported 2,764× GGUF download gap compares different publishers and artifacts. It is a distribution hypothesis with substantial confounding. Run matched releases.

[Frontier L900](cartography/UNLOCK_FRONTIER.md#L900) · [SiliQuant README L254–268](../siliquant/README.md#L254) · [LPI-18](cartography/PI_IDEAS_LEDGER.md#L28)

### Bet 2 — LPI-28

**This is your best commercial opportunity. Kill the “100% accurate autonomous quote” positioning immediately.**

The actual evidence is:

| Stage-2A metric | Result |
|---|---:|
| Model size | 9,833,738 parameters |
| CPU median | 274.87 ms/sheet |
| Synthetic dimension exact match | 96.37% |
| Accepted synthetic quotes | 30/30 exact |
| Valid-sheet acceptance | 85.7% |
| Required abstentions | 15/15 |
| Real transfer | 87.84% low-confidence cluster rejection |

Five real pages and 732 clusters establish a substantial domain gap. Real quote accuracy remains unknown.

Even under ideal independent sampling, 0/30 errors permits a **9.50%** one-sided 95% upper error bound. Demonstrating a bound below 1% requires at least 299 independent accepted zero-error cases.

The strongest production traps are:

- **Scale identifiability.** Two independent dimension lengths generally underdetermine the three coefficients of a planar affine metric \(A^\top A\). Require a justified similarity model or sufficient independent constraints per viewport.
- **Drawing semantics.** Repeated details, mirrored plans, schedules, revisions, addenda, alternate elevations, conflicting callouts and exclusions.
- **Geometry.** Nested transforms, broken paths, clipping masks, mixed vector/raster pages, curved lengths, 3D stair runs and uncertain snapping tolerances.
- **Commercial arithmetic.** Stock lengths, waste, minimum orders, hardware, installation labor, SKU substitution and effective price dates.
- **Silent omissions.** An exact Hungarian assignment can associate the wrong dimension. Exact rational arithmetic can then price the wrong assembly perfectly.

`soko`'s `T_B3/T_B4b` conservation certificates are useful. Its own excavation receipt identifies missing planarization, winding and irrational-length support.

**Product recommendation:** estimator-reviewed railing takeoffs with source overlays, editable quantities, explicit unresolved items and deterministic pricing.

Acquire 30–50 fresh authorized jobs, split by drafter and template. Double-adjudicate locally. Measure missed dollars, review minutes, accepted coverage and repeat willingness to pay.

Only then spend the estimated $2.68 on the synthetic Stage-2B run. Keep client drawings and pricing local.

[Stage-2A receipt](scratch/FINDINGS_LPI28_STAGE2A_DEC11.md#L8) · [Soko limitations](scratch/FINDINGS_SOKO_GEOMETRY_EXCAVATION_DEC11.md#L13) · [LPI-28](cartography/PI_IDEAS_LEDGER.md#L38)

### Bet 3 — Hone-0

**Hone is the genuine high-risk research bet. Its central claim remains unproven.**

The favorable evidence is 52.02% algorithmic accuracy against BF16's 47.53%, a 23.82 MiB ternary core and promising local patch retention on language modeling.

The unfavorable evidence is more consequential:

- One of three required Scale-2 seeds.
- WT103 perplexity **28.32% worse** than BF16, FineWeb-Edu **25.15% worse**.
- Algorithmic patch retention 66.55%.
- H14a failed its own perplexity gate.

Three corrections before scaling:

**First**, the exact E8 equal-rate shaping improvement is 13.98%. The advertised 51.61% improvement incorporates an additional \(9/16\) rate factor. The projected 54.72% perplexity-gap closure remains analytic.

**Second**, the 2-bit core is 29.646 MiB and the full 4-bit-embedding binary is 33.906 MiB. Measure actual cache misses, DRAM traffic and energy. Binary dimensions alone cannot establish residency.

**Third**, I independently found a counterexample to a global reading of the reported \(D_4\cup D_4^*\) worst-case squared cosine of 0.81. For the conventional 48 directions, \(x=(2,1,1,0)/\sqrt6\) achieves at best 0.75. Scope the claim to the 424-point sample pending a global proof.

Run three paired seeds with matched data, compute, quantization rate and optimized dense controls. Preserve the 40% gap-closure requirement. Delay H15–H23.

[Hone snapshot L411–425](scratch/MINDMAP_EXECUTIVE_DATA_DEC11.json#L411) · [Triad derivations L74–93](scratch/PORTFOLIO_TRIAD_FUSION_MAP_DEC11.md#L74) · [Hone README](../hone-engine/README.md#L110)

## 2.3 What to consolidate or stop

| Workstream | Decision |
|---|---|
| **Weft** | Maintain one distributable ingestion package. Archive duplicate research implementations after migration. |
| **SiliKernels / HoloEmit** | Fund kernels demanded by the flagship runtime. Suspend standalone kernel proliferation. |
| **HoloSphere** | Preserve as an architectural control and reusable kernel library. Pause a competing flagship roadmap. |
| **SiliQwen / SiliGemma / Silqing / SiliLoop** | Consolidate experiments under a shared benchmark and release process. |
| **Braid / Aletheia** | Maintenance and prospective validation only. |
| **oracle-gate / crystal-mem** | Cancel proposed independent repositories for now. Keep reusable modules internally. |
| **Bayt al-Ḥikma** | Preserve as independent historical scholarship. Remove mandatory cross-domain integration pressure. |
| **OptiFab** | Continue one externally testable mechanics result. Park additional speculative transfers. |

Weft's **252.45×** is measured on 1.58 MiB against a mixed PyArrow/HF/Python pipeline. Its isolated Parquet advantage is 2.14×. The compiler startup alone takes 353.58 ms. Test realistic multi-gigabyte corpora, cold starts and downstream GPU idle time.

The staged GPU ports report **zero GPU expenditure and zero local Triton loads**. Their CPU checks and 181 README figure validations cannot establish fresh GPU performance.

HoloSphere V5 improved BPB from 2.7412 to 2.7350 while missing both Woodbury-overhead and batch-scaling gates. That warrants preservation and controlled comparison.

[C11 ports](scratch/FINDINGS_CLEANROOM_C11_PORTS_DEC11.md#L14) · [GPU ports](scratch/FINDINGS_CLEANROOM_GPU_PORTS_DEC11.md#L3) · [HoloSphere README](../holosphere/README.md#L21) · [Modular roadmap](cartography/MODULAR_STACK_ROADMAP.md#L17)

## 2.4 Foundation-0 — make formal verification externally consequential

The best externally useful artifact here may be **Verge**.

Its 16-core audit identified seven unnecessary hypotheses and 328 duplicated theorem stems. The resulting fixes to `wishart_kappa_strict_contraction` and `cheb_root_is_integer` demonstrate actual mathematical value.

The RSS reduction from 22.37 GiB to 814.54 MiB is meaningful, although the original total-RSS target of 250 MiB remains unmet.

The 427 declarations involving `propext` or `Quot.sound` are a dependency-policy finding. They establish no mathematical unsoundness.

**Stop optimizing portfolio-wide `[]` percentage as a primary research objective.**

Instead:

1. Keep CoreInit as a small constructive certificate kernel. Build a separately versioned Mathlib adapter proving correspondence between its objects and conventional mathematical definitions.
2. Benchmark Verge on independently maintained Lean libraries, including false positives, actionable findings, runtime and memory. Seek accepted upstream fixes.
3. Prioritize `gfq-codes`' claimed GF(7) **[55,10,40] exclusion** for independent expert review and a table-maintainer decision.
4. Advance the `incentre-lattices` unit-spring result \(C_{11}/C_{12}=(n-1)^2\) through novelty review. Its README already distinguishes classical geometry from candidate original contributions.
5. For `point-charges`, prioritize independent verification of the n=8, 51>49 result. For `continuum`, test Caelis on externally specified tasks with matched specialist baselines.
6. For `aska-physical/optifab`, reproduce the reported 1.83× Jacobi improvement on unseen physical meshes using an independently maintained solver.

One accepted mathematical record or widely used Lean audit tool would outweigh another thousand internally specified lemmas.

[CoreInit and fixes](scratch/FINDINGS_CORE_INIT_AND_FIXES_DEC11.md#L6) · [Triad audit](scratch/PORTFOLIO_TRIAD_FUSION_MAP_DEC11.md#L25) · [math0 README](../math0/README.md#L35) · [Incentre README](../incentre-lattices/README.md#L40) · [OptiFab LPI-04](cartography/PI_IDEAS_LEDGER.md#L14)

---

# 3. Execution orders

## Next 24 hours — Astra ultra allocation

Use the expensive reasoning windows for consequential adversarial decisions. Delegate formatting, indexing and deterministic checks to cheaper tooling.

| Wave | Exact assignments | Required output |
|---|---|---|
| **2 — tonight, before 5h reset** | Independent nine-branch eligibility audit, FT statistical reconstruction, CPU manifest discrepancy review, access and trajectory risk review | One blocking-defects register with evidence, owner and resolution |
| **3 — tomorrow, after reset** | Blind clean-checkout reproduction review of four leaders, compare public claims against final receipts, challenge data leakage and retention | Four independent judge reports and corrected technical summaries |
| **4 — tomorrow** | Final signed-out public artifact verification, partner attribution and release consistency. Then adversarial Hone and LPI-28 experimental design | Release matrix, exact hashes and two preregistered external-validation protocols |

**PI-owned actions take precedence over all agent waves.** Verify App access now. Finish partner declarations and X publication before setting `final_review=true`.

Target public cutover **December 12 by 18:00 PT**. Reserve December 13 for genuine defects, independent signed-out checks and remote commit verification. Freeze by 18:00 PT.

Keep competition assets immutable after cutoff. The GPU-port receipt describes an 08:00 UTC guard while the executive lock specifies 08:05 UTC. Respect the later time and independently review release provenance and applicable permissions before publishing ports.

Separately, close the snapshot's outstanding `GAP-01` credential-rotation item through its authorized owner.

## Next 30 days

| Period | Deliverable | Continue only if |
|---|---|---|
| Dec 14–17 | Consolidated flagship documentation, tested releases, external reproduction instructions | A stranger can reproduce the result |
| Dec 18–24 | Qwen GGUF comparison, HF cap **$42** | Quality advantage survives equal-byte runtime testing |
| Dec 18–31 | Hone E8 paired experiment, HF cap **$48** | Three-seed quality and measured hardware gates pass |
| Dec 14–31 | LPI-28 local blind pilot and synthetic Stage-2B, HF estimate **$2.68** | Review time falls materially without hidden dollar losses |
| Jan 1–10 | Independent replication, upstream submissions, paid pilot evaluation and mathematical expert review | At least one external party adopts, validates or pays |

This leaves **$28.46 HF reserve**. Release Brev funding only for kernels that survive the first empirical comparison. Defer B300 metrology until a real candidate warrants it.

My recommended allocation of research attention is **40% SiliQuant, 30% LPI-28, 20% Hone, 10% Foundation-0 external validation**.

---

# 4. SOP-27 — Looking backward from December 2028

**Your single biggest strategic blind spot is that you have automated the production of evidence much faster than you have developed independent sources of judgment.**

The laboratory proposes the hypothesis, constructs the benchmark, designs the null, writes the verifier, proves the auxiliary theorem, scores the opportunity and certifies completion.

The system can consequently become exceptionally good at answering questions it has selected for itself.

The warning signs already exist. Braid saturates its historical benchmark. Hone's exact geometry outruns its language-model results. LPI-28 achieves perfect accepted synthetic quotes and immediately encounters an enormous real-world transfer gap. The grant ledger rewards utilization.

The corrective principle is simple.

**Every flagship must have an external party capable of declaring it unsuccessful.**

For SiliQuant, that is a runtime maintainer or independent benchmarker. For Hone, an adversarial replication against competitive models. For Foundation-0, a mathematician or problem-list maintainer. For LPI-28, an estimator risking real money.

In December 2028, the decisive question will be how many of those people changed their behavior because of your work.

Make that the primary metric starting December 14.
