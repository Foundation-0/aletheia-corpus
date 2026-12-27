# What survives independent checking?

## T⁰ excavation of SMAT and OpenStriker

**Decision for the next 22 hours** — Fix the exact arithmetic boundary first. Then measure how much extra *independently verified work* a team delivers under fixed cost, with a separate authority deciding acceptance. A fast searcher can improve discovery. A checker that silently changes a number can erase the value of that improvement.

**Strongest findings**

- **Reproduced software fault.** OpenStriker accepts three decimal perturbations in its exact LP example. The [parser patch](raw/decimal.patch) rejects them. Upstream passed 33 tests before the new test, which failed against upstream and passed after the change. All 34 passed on the patched copy.
- **Two demonstrably incorrect recipes.** Signed interval multiplication can exclude a legal product. Logarithm terms for a negative argument increment all have the same sign. [Corrections](raw/enclosures.patch) and [test cases](raw/bounds.py) are separate from the software fix. These findings concern guidance and one example. They do not overturn a particular archived research result.
- **Strongest paper signal.** On ProgramBench the within-budget gain over Union@16 is 8.36 percentage points. Removing FFmpeg leaves 2.9475 points from displayed cells. On Terminal-Bench the difference is five successes in 168 task-rounds. Even the most favorable pairing gives a two-sided exact conditional sign-test probability of 1/16 under the independent-discordance null. The paper reports a descriptive lead. Its aggregates cannot establish a conventional 5% result by that test.
- **A mathematical extension.** For the released five-cycle linear program the all-half primal optimum is unique and its sharp coefficient perturbation radius in the infinity norm is 3/5 up to the first tie. A constructive competing matching witnesses sharpness. This is a deduction from the example. No claim of priority.

**Navigation** — [Evidence](#evidence-and-limits) · [SMAT](#smat) · [OpenStriker](#openstriker) · [Arithmetic audit](#arithmetic-audit) · [Transfers](#bare-operators-and-interposition) · [Bedrock](#why-peel) · [Build plan](#three-experiments-in-22-hours) · [Tree and owner](#a-public-traversal-and-author-graph) · [All retrievals](#b-interposition-receipts-and-test-assignments) · [Tables](#c-primary-numerical-exhibits-and-verbatim-locators).

## Evidence and limits

Snapshot collected 26 December 2026 US Central, beginning 02:18 UTC on 27 December. All local commands used `CUDA_VISIBLE_DEVICES=""`. No accelerator queries, model runs, hosted submissions, external messages or changes to the upstream repositories. The two specified models are proposed experiment roles. All new proofs here are elementary derivations with CPU checks, not newly kernel-checked Lean theorems.

Source | What was recovered | What remains unavailable
---|---|---
[arXiv HTML v1](https://arxiv.org/html/2612.34628v1) · [abstract](https://arxiv.org/abs/2612.34628v1) · [PDF](https://arxiv.org/pdf/2612.34628v1) · [TeX](https://arxiv.org/src/2612.34628v1) | [HTML](raw/paper.html), [abstract](raw/abs.html), [21-page PDF](raw/paper.pdf), [submitted archive](raw/paper.tar.gz), [main source](raw/tex/main.tex), all 15 figure PDFs and corresponding text layers | `main.tex:23` announces a future release at [microsoft/SMAT](https://github.com/microsoft/SMAT). [API](raw/smat.json) and [web](raw/smat.html.headers) returned 404. No team implementation, hidden tests, raw outcome matrix, pricing trace or solver artifact in the source bundle. A 404 establishes public unavailability here only.
[Tomás Correia’s project page](https://www.tomdco.com/projects/openstriker) | [Original HTML](raw/site.html), [continuous text](raw/site.txt), all eight gallery images and logo, both levels of public navigation, plus [catalog JSON](https://www.tomdco.com/research-catalog.json) | Static HTML links only. The secondary graph has refusals and throttling. No login, form submission, challenge solving or discovery of hidden routes.
[Toolbloxindex/OpenStriker](https://github.com/Toolbloxindex/OpenStriker) | [README](raw/os/README.md), [archive](raw/os.tgz), entire non-truncated [tree](raw/main.json), 103/103 Git blob hashes matched, [MIT](raw/os/LICENSE), owner inventory and README scan | Deployment history, private ledgers, manual approvals and full external verification corpus are outside this release. No assumption that every lab practice is automated.

**Depth accounting.** The root contributes 33 references to 25 distinct destinations. At depth one, 24 returned HTTP 200 and LinkedIn returned 999. At depth two, 1,205 new destinations include 1,116 HTTP 200 responses without a detected challenge. Across 1,231 nodes including root, 1,147 returned 200, six of those showed a sign-in or challenge page, leaving 1,141 candidate bodies. HTTP 200 alone cannot establish substantive access. Of the other 84, 47 DOI requests returned 429, 19 were excluded actions, schemes or authentication paths, and two share links had malformed space-containing URLs. The remainder comprise four 400, four 403, two 426 and one each of 999, 500, 401, 405, 202 and 404. Eight challenge/sign-in titles in total. [Every URL and outcome](raw/destinations.tsv) · [graph with links](raw/walk.json) · [collector](raw/walk.py). Defragmented absolute request URLs are visited once. Distinct redirect aliases retain their own receipts. Navigation includes anchors at both hops and root media. Images embedded only inside neighboring sites are inventoried without recursively mirroring unrelated assets. All HTTP 200 bodies were checked against the harvest digests. No large binary archive of the neighboring research projects was taken.

**Verbatim evidence layer.** The primary copies and [lossless line index](raw/lines.jsonl) carry exact strings, including source comments and whitespace. Each line record has file, one-based line, search tags and original text. [Combined text](raw/corpus.txt) includes all repository text, TeX, extracted PDF and graph labels, page prose and OCR. [File digests](raw/sources.json) cover 193 originals or derived text layers. [Python bodies](raw/bodies.json) contains 172 definitions, [math](raw/math.json) all 108 inline MathML alt texts by ID, [TeX blocks](raw/tex-blocks.json) theorem, proof, display and table spans, [full table sources](raw/tex-tables.json) the complete tabulations including nested macros, and [links](raw/links.json) literal URL candidates alongside their locations. For exact URL syntax use the HTML, bibliography or linked file. The PDF has 11 numbered tables plus the unnumbered resource table. There is no formal theorem, displayed governing equation or numbered algorithm in the SMAT research text. Inline expressions include `\binom{16}{k}`, `k\in\{1,2,4,8,16\}`, `\binom{20}{k}` and `k=1,\ldots,20`. The mathematical formalization below is mine.

The line index retains 12,897 lines including duplicates across formats, with 4,052 number-bearing lines, 6,213 source lines, 680 constraint matches and 1,643 potential failure or question matches. Tags overlap and are search aids. Untagged lines are retained. For diagrams the original PNG or PDF takes precedence over OCR. No unlabelled curve is treated as a numerical dataset. Tables and example equations are reproduced in Appendix C. Complete prose and source are linked locally to keep the report distinct from the evidence.

## SMAT

**Identity.** [Self-Managing Agent Teams Achieve Collective Intelligence](https://arxiv.org/abs/2612.34628v1), Xinglang Zhang, Hang Li, Donglin Bai, Yiqiu Guo, Xueting Han and Jing Bai, v1 submitted 21 December 2026 at 12:11:29 UTC, cs.AI and cs.CL. Huazhong University of Science and Technology, Microsoft Research Asia and Fudan University. The unrelated preprint on the project site is [2612.27195](https://arxiv.org/abs/2612.27195), Correia and Islam Faisal on the PPT power conjecture. No affiliation between the two research systems is established.

### What the agents can actually change

[`2](raw/tex/sections/sec3-SMAT.tex) and [Appendix A](raw/tex/appendix/implementation.tex) describe an Agensh-based team with direct messages, a shared board and private contexts. Any active member can **Recruit** an equal peer with a handoff and either copied history or a fresh session. **Wait** suspends one's own calls until timeout or **Wake** by another active member. **Retire** permanently releases one's open claims while leaving output and useful notes in place. A recruit may outlive its recruiter. The invitations form a forest. Communication need not follow that forest.

Any member can **Post**, **Search**, **Edit** or **Delete**. Search copies current matching notes into the private prefix. Editing the board preserves earlier cached prefixes. It does not recall a private copy. The authors report private history edits can increase inference cost or cause rechecking. The distinction matters whenever searches precede commits. No atomic transaction across retrieval and later use is specified. Example in Figure 2 follows a reader/writer claim narrowed to writer, then withdrawn, with the reader test surviving retirement.

Suite | Work and score | Initial / lifetime cap | Model and implementation
---|---|---|---
ProgramBench | Five hardest of 200 by published mean, offline executable plus docs, isolated workspaces, mean hidden-test pass rate | 4 / 100 | GPT-6.2-sol high, Copilot CLI 1.0.70, 3 h for peers and independent runs, 24 h for solo and Native Subagents
SWE-sweep | 948 hidden bugs in V, pandas, Nim, Symfony and Rails, shared workspace, pooled fix fraction | 2 / 32 | GPT-6.1-sol xhigh, mini-swe-agent 2.4.6, 2 h/repo, summary after 100K tokens. Baselines from published study
Terminal-Bench 4.1 | 56/66 tasks, shared workspace, equal task weights, three rounds | 1 / 4 | GPT-6.2-sol max, Copilot CLI 1.0.114, task-specific deadline. Per-task independent k equals ceiling of SMAT mean working concurrency. DeLM and Agensh use two
Solver case | One empty repository, five tracks, offline public problems and docs, no selected test list or reference solver source | 1 / 512, active ≤256 | GPT-6.3 Astra high, 3 h, $4,595.80 list cost

Both Copilot benchmark configurations use 272K context and 80% compaction. Native subagents disabled for SMAT. Retirements consume cumulative slots. “Working” includes model/tool response time or a mini-swe step. “On team” includes waiting. ProgramBench time-averaged team size 16.5 and 44.5, 61.3, 33.4, 81.3, 24.4 working agent-hours in table order imply 244.9 total agent-hours and about 16.33 average working members. SWE working hours 9.3, 13.2, 10.3, 18.5, 16.4. Final 30 minutes of pandas versus Nim show 6.83 vs 6.75 members and 6.35 vs 3.71 working. [Terminal panels A–L](raw/plots/team-size-terminal-1.txt) and [M–Z](raw/plots/team-size-terminal-2.txt) give every duration and concurrency in one round.

### Evaluation and failure analysis

1. **ProgramBench.** At 3 h SMAT reports 73.05%/$1,731 vs 64.14%/$3,051 for Agensh-32 and 63.04%/$1,861 for Union@16. That is +8.91 points and 43.26% less using printed totals against the fixed team. The paper prints 43.2%. Within each task's Union cost the latest affordable comparison gives 71.40%/$1,207, +8.36 points and 35.14% less. The full run exceeds the Union budget individually on Pandoc and FFmpeg. The within-budget deltas are +6.48, +6.44, +0.49, +29.99, −1.62 points. FFmpeg alone supplies 29.99/41.78 ≈ 71.8% of their sum. At 75 min, 67.78%/$765 beats 51.66%/$1,029 solo and 55.84%/$1,368 led on all five. Individual rounded costs occasionally differ from printed totals by $1. Do not reconstruct unrounded bills from them.
2. **Marginal return.** FFmpeg expected Union coverage rises 17.76→18.68% from eight to sixteen runs. A1 recruited A15 and A17 to implement both MPEG-4 and AAC. A reported gap remained unclaimed in the fixed team and unassigned in the led team. In a separate GPT-6.2 Astra case A3 factored a shared file into a plugin interface, allowing 13 later members to add 19 plugins. The two examples describe distinct runs. Ctags grew to 19 within 20 min then fell to five, FFmpeg to 27 within 20 min and 31 later, including recruitment at minute 106.
3. **GROMACS.** TPR 129 and 110 were absent from the stated specification and 138 was generated by the reference. At minutes 150→165 the two new commands changed the failure mix from 25/501/105 to 0/526/105 and left 603 successes unchanged. 526/631 = 83.36% of failures at the latter checkpoint. Conditional on fixing version support alone and preserving existing successes, the possible increment is 0 through 526. That is a ceiling of 1,129/1,234 overall, not a forecast. The transition explains the plateau but does not identify comparative causal effects.
4. **SWE-sweep.** The final 11.60% corresponds to 110/948 compared with 51/948 Union@20 and 91/948 compact. $232 is 50.65% above $154. The separate 9.60% checkpoint at 13.4% below $171 implies approximately $148.09, below the Union budget and above its fix rate. This reconciles the reduced-cost comparison. Exact per-repository checkpoint dollars, tokens, paired bug IDs and harness parity are still needed. Serial leads on Rails and Nim. Figure 4 averages all subsets for each k. Endpoints alone cannot recover those curves.
5. **Terminal-Bench.** 68.45±1.03 vs 65.48±1.03 pass@k, $92.74±2.04 vs $106.12±4.41. Selection excludes three GPU tasks, four requiring separate safety review, one broken download and two disputed graders. In FreeCAD the competing angle conventions agree at 45° only in the interior acute range. For Photonic, a point outside a rectangle by offsets (4d/5,4d/5) clears Euclidean distance d because 32/25>1 but lies in the axis-expanded rectangle. (4d/5,0) genuinely fails. This is a specification mismatch with an exact counterexample. See [selection discussion](raw/tex/appendix/tb-selection.tex) and issues [2306](https://github.com/harbor-framework/terminal-bench/issues/2306) and [2985](https://github.com/harbor-framework/terminal-bench/issues/2985). The adaptive k is derived from the treatment and should be fixed on a separate pilot for prospective comparisons.
6. **Ablations.** Five price bands on two programs give structure increments 1.96, 2.51, 14.97, 20.72, 22.39 points and additional context increments 2.30, 2.82, 3.02, 3.32, 3.72. The missing fixed-structure/editable-context cell prevents identification of an interaction. Multiple checkpoints share trajectories. Among FFmpeg and Pandoc peers, 207 claims and 132 progress updates were retrieved within five minutes. A 2.0–6.7% overall edit share accompanies 484→0 stale claim retrievals. GROMACS conflict rate worsens 6.4→7.9% and repair time 27.7→33.2 s. Zero stale search returns is partly dictated by lookup semantics. Count stale decisions and lost work too.
7. **Solver.** [Appendix D](raw/tex/appendix/smt-solver.tex) reports 150 participants, 50 recruiters, 14 direct recruits by A1 and 135 by 49 peers. Four concurrent recruitments fit eight seconds. Peak 147 at 18 min 13 s. By hour one, 93 retired members contributed 58,820/124,998 final lines. Figure 1 shows 505, 864, 963, 996 and 1,012 PRs at 30, 60, 90, 120 and 180 minutes. A144 helped answer 621 labeled queries across 139 scripts. Eleven of 26 waited at minute 90. A67 later contributed four of the final 49 merges. A28 compared builds near the end. A34 and A150 never overlapped. Encoding record reconstruction as equations turned one development timeout at 10 s into a 0.033 s answer under a 1 s limit. This is a single development case.
8. **Evaluation hardware.** Two AMD EPYC 7662 CPUs, 128 physical cores, 512 GiB DDR4-3200. Batch 112 physical cores, 380 GiB and no swap. Four tracks use four logical CPUs pinned across four physical cores and 30.72 GB per input. Parallel uses 16 physical cores and 64 GiB. Wall limit 10 s including startup or entire incremental script, separate 30 s per certificate checker. Reported 24,132 validated cores, 18,627 validated models and no detected invalid answers. The 103,768 total uses all 400 Parallel inputs, while the matched Bitwuzllob comparison uses 52, yielding 103,420 matched inputs. cvc5 covers four tracks. Local result 65 wins/4 ties/0 losses in 69 shared divisions, five track leads. Four leads versus published winners with different hardware and up to 1,200 s, losing Incremental. The published Single Query comparison depends on inferred labels. No official new win or universal soundness proof follows.

### What the visible results mathematically determine

For test j and attempt i let $X_{ij}\in\{0,1\}$, $r_j=\sum_i X_{ij}$, $w_j\ge0$ and $\sum_jw_j=1$. Mean averages individual scores, Best selects the maximum, Vote selects by agreement, and the empirical union is $\sum_j w_j[ r_j>0]$. With one binary outcome per task this gives pass@k. Union may be unattainable by any single executable. It upper-bounds selection from those recorded attempts, not all independent sampling policies.

Uniformly sampling k of N recorded attempts gives

$$E[U_k]=\sum_jw_j\left(1-\frac{\binom{N-r_j}{k}}{\binom Nk}\right),\qquad E[C_k]=\frac{k}{N}\sum_i c_i.$$

Count the subsets missing every success. This identity requires no independence among tests. The miss probability changes by a factor $(N-r_j-k)/(N-k)$ while nonzero. This yields all expected points from hit counts, with no subset enumeration. Conditioning on an actual dollar cap breaks uniformity when costs differ. [Exact checks](raw/verify.py) match the hypergeometric sum for 272+420 combinations. For a same-size null, two attempts each with one of two hits have equal mean 1/2 whether their hits coincide or differ, but union is 1/2 versus 1.

**Tight paired-data sensitivity.** Assume binary task success, all three rounds have 56 equally weighted tasks, and means and sample SDs round to the reported hundredths. Enumeration gives only sorted round totals (38,38,39) and (36,37,37). The overlap h of 115 and 110 positives among 168 satisfies $57\le h\le110$. Both endpoints and every intermediate integer are attainable by nesting or separating positives within rounds. Discordant counts are $115-h,110-h$, so $D=225-2h$ ranges from 5 to 111 by twos. Under independent symmetric discordance signs, the exact two-sided probability is

$$p_D=2^{1-D}\sum_{i=0}^{(D-5)/2}\binom Di,\quad 0.0625\le p_D\le0.7043793155.$$

[All 54 values were checked for monotonicity](raw/verify.log). This sensitivity calculation does not assume the actual repeated tasks are independent. Their cluster structure is unknown. Neither an actual paired p-value nor evidence of no effect can be inferred. A task-cluster permutation needs the missing assignments and exchangeability. [`7](raw/tex/sections/sec7-limitations.tex) additionally leaves open benchmarks that require endogenous decomposition, when to recruit versus finish alone, and credit assignment to a recruit whose benefits accrue to later members.


## OpenStriker

Tomás Correia's [project](https://www.tomdco.com/projects/openstriker) describes the lab. The [MIT release](https://github.com/Toolbloxindex/OpenStriker) is a provider-neutral Python 3.9+ POSIX harness with no third-party Python dependencies. [CITATION.cff](raw/os/CITATION.cff) dates release to 24 December. It has no CAD, PCB, mechanical drawings, actuator firmware, sensor drivers, bill of materials or physical prototype. Working constraints are compute, disk, replay and human review. Its neighboring optics and measurement repositories are distinct projects.

**SOP-9/10.** Public main `f6fab570c146e06c37b49d0d09423c7881f9dc4d`, 26 returned commits, no non-main branches, zero open PRs, empty all-PR and issues lists, no tags or releases at the snapshot. The API returned a separate fork `stussysenik/OpenStriker`. It is not a branch. The public owner list returned 26/26, including five forks, with `private is False` checked before fetching README content, equivalent to `isPrivate==false`. 25 READMEs returned 200, `Fibonnaci-Sequence-Simulations-Dozens` returned 404. No additional pagination link. Appendix A lists every repository and path. [solved-problems](https://github.com/Toolbloxindex/solved-problems) is the archive, [Personal-Portfolio](https://github.com/Toolbloxindex/Personal-Portfolio) the website, [open-math-agents](https://github.com/Toolbloxindex/open-math-agents) a registry fork. Only OpenStriker received the full source and ref audit.

**Best adjacent tests.** [PortBounds](raw/authors/PortBounds.txt) reports two model fits straddling a 10% limit at 215.75 GHz, 25 Ω, 8.00% vs 12.24%. [GratingAudit](raw/authors/GratingAudit.txt) separates 80–120 nm geometric repair from optical loss, with −4.66 vs −0.58 points for rows 11 and 32. [ViewCheck](raw/authors/ViewCheck.txt) explicitly stops a reliability claim despite a stronger held-out bound because an independent reference failed on two discs. These are examples of independent acceptance predicates, not replications or evidence about medical use.

### Six versions and the diagrams

Period | Operating change and cause | Evidence to retain
---|---|---
v1, Nov 26–29 | 1 vCPU, 1 GB VPS could not carry Mathlib, then Windows/Ubuntu WSL2, GPT-6.2 Astra deep and Sol short, 15–18 min checkpoints | Reported 1.47 billion cached tokens, quota burn 6.4% weekly allowance/hour and HDD I/O stalls at 60%. Early checked releases and dated catalog rows differ
v2, Nov 30–Dec 3 | SSD, Opus 5.5, SQLite scheduler, 12–16 disposable Sol workers, 25 min cap, 1,980 sessions | 323 entries Dec 3, 333 dated v2 entries. The separate 576 figure extends through Dec 5 per [journey](raw/os/docs/JOURNEY.md)
v3, Dec 4–6 | Research charter, named problem lists and preprints, two same-family prior-art misses | Six frozen tasks, five axes. Three prior-art tasks per effort, 64 vs 69 out of 75, 16.0 vs 6.9 quality points per weekly quota point. Model routing heuristic with three paired tasks
v4, Dec 7–14 | Gemini 4 Neon with Opus 5.5, two-key review, GPT-6.3 Astra added Dec 12 | 246 reported Astra runs over next week, statement cards, outreach cap six/day. Six-hour storage work, 65 runs and 1.83 TB reclaimed by trim differ from 156.41 GB pruned
v5, Dec 15–24 | Formatting drift and 13→40 highlights. Strategy separated from discovery, file mailbox, hostile checks and blind rebuild | Self-rated Major tier, 15 highlight cap. Project page specifies 10–24 injected defects, [playbook 02](raw/os/playbooks/02-hostile-refereeing.md) 10–20, example six. No universal count encoded in the runner
v6, Dec 24–25 | Public toolkit, comment-aware Lean scan and reusable operations | Distribution phase, not a sixth outcome cohort. Report window Nov 26–Dec 24 inclusive, 29 days

[Cover](raw/walk/0014.png) · [authority and feedback](raw/walk/0015.png) · [architecture evolution](raw/walk/0016.png) · [attempts](raw/walk/0017.png) · [tier mix](raw/walk/0018.png) · [sources](raw/walk/0019.png) · [field flows](raw/walk/0020.png) · [reuse](raw/walk/0021.png). Each 2560×1440 image and the [logo](raw/walk/0006.png) matched a repository PNG byte for byte. [Digest crosswalk](raw/index.log). The tier graphic uses discovery cohorts 42/333/205/166/111, with v1 90% notes, v2 100%, v3 96%, v4 7% notes, 50% standard, 40% flagship and 3% Major, v5 43% flagship and 57% Major. Its unit is a published result.

### Software paths and trust boundary

- **Execution.** [assignment.txt](raw/os/assignment.txt) → `harness.py:15` launches an external command in a new process session, bounds time, retains stderr and rejects stdout over 32 KiB. JSON status is `continue`, `candidate` or `blocked` with 1–4,000 stripped handoff characters. `harness.py:43` onward pins question text within a workspace, locks, resumes numbered JSON rounds, accepts retry feedback, replaces a temporary checkpoint and refreshes the human view. `current.py:8` avoids overwriting an unrelated CURRENT.md. Defaults one round and 300 s. The size check is post-execution, not an output disk quota.
- **Scheduling.** `supervisor.py:31` holds a distinct supervisor lock, defaults to 300 s and 60 s intervals. Optional admission exit 75 waits, other nonzero stops. Failed runner attempts back off with $\min(3600,I2^f)$ seconds and stop after three consecutive failures. Successful rounds consume the checkpoint limit. Repeated admission deferrals lack an overall deadline. On a candidate with a configured verifier, `supervisor.py:58–77` logs check start, result, exit code and time, rechecks after restart, and can return the last ten log lines cropped to 600 characters for repair. `portfolio.py:9` reports two distinct workspaces and matches receipts by round. A supervisor can exit zero on a blocked or unverified terminal status. Consumers need explicit passed evidence tied to the artifact.
- **Adapters and operations.** [Codex, Claude, Gemini](raw/os/adapters/README.md) are shell examples. `extract_report.py` parses the response and `quota_guard.py` separates hard, wait and admitted states using finite percentage and optional process counts. `deploy/research@.timer` starts after one minute and repeats 30 min after inactivity. Alarms run after two minutes and every ten. `tools/ops_alarms.py` handles disk, memory, stale heartbeat, quota, service failures, output decline and waste. Defaults include 5 GiB disk, 3 GiB memory, 300 s and 5%. `lab_watch.py` detects changes and exits 10 for new alerts. `storage_hygiene.py` and `safe_backup.py` default to dry runs. `outreach_crm.py` tracks pacing. No such system jobs were installed or triggered.
- **Governance.** `tools/init_problem.py` scaffolds a lane. `file_mailbox.py:28` uses locking, timestamp and slot, fsync and replacement. `freeze_inputs.py` copies inputs with 0444 permissions and a digest manifest. `blind_ab_judge.py` separates blinded scoring and reveal. The seven [prompts](raw/os/prompts/) cover coordination, scouting, prior art, attack, blind referee, Lean and packaging. Eight [playbooks](raw/os/playbooks/) add architecture, attack, quota, etiquette, postmortems, scope, proof and publication practice. Three [templates](raw/os/templates/) support disclosure, specialist correspondence and journal submission. These rules require orchestration outside the one-command CLI.
- **Arithmetic and proof.** `gates/zero_float_audit.py:58` walks Python syntax, including division, literal and import checks, negative powers and removable assertions. At line 137 it runs normal isolated and optimized replay with default 240 MiB address-space limit where supported, 120 s each, and compares stdout digests. [Lean scanner](raw/os/gates/lean4/scan_lean_bans.py) excludes comments and strings. [Build](raw/os/gates/lean4/check_lean_project.sh) defaults to one Lean thread. Optional Audit.lean goes through `check_axioms.py` with allowlist `propext`, `Classical.choice`, `Quot.sound`. Empty reports fail. The [sample](raw/os/gates/lean4/Audit.lean) checks just `n + 0 = n`. The 14 GiB default RSS watchdog is separate. A nonempty answer about the sample theorem says nothing about a publication target.
- **Release.** `tools/preflight_release.py:42` checks untouched scaffold markers, one manuscript, top-level verifier scripts, Lean lexical scan and ≤60-line statement card, and available PDF tools. It explicitly skips kernel build. [Manuscript lint](raw/os/gates/manuscript_lint.py) checks typography and prose. [PDF gate](raw/os/gates/visual_pdf_gate.py) can render first, second and last pages. [Catalog gate](raw/os/gates/catalog_hygiene.py) checks a configurable cap, strict subset and consistency. [Endpoint parity](raw/os/gates/aeo_check.py), [corpus counts](raw/os/gates/corpus_scanner.py) and [publisher](raw/os/gates/publish_zenodo.py) are separate. The publisher defaults to dry run, lints, packages deterministically and checks upload hashes when used. It does not establish two human approvals or replay a blind proof. [CI](raw/os/.github/workflows/ci.yml) tests 3.10, 3.12 and 3.14, exercises samples, validates shell syntax and checks typography. It does not build every external Lean project or enforce the website's current catalog.
- **Examples.** The demo checks adjacent gaps of ten squares. Its verifier checks the entire table. The sample theorem follows by expansion, while `sample_exact_verifier.py` checks 1,000 integer instances and $H_4=25/12$. The short lane searches $n^2+n+41$ for $0\le n<100$ and can exhibit $n=40$, giving $1681=41^2$. These are finite checks where indicated. The worked LP supplies the substantive certificate.

### Reconciliation of public claims

I independently counted the [catalog copy](raw/catalog.json) and compared [metrics](raw/os/data/december_2026_metrics.json) and [report](raw/os/REPORT.md). All observed domain, tier, source, outcome, verification and daily cells matched, including the Major subsets where specified. See [computed results](raw/verify.log). Among 857 rows there are 847 populated DOI fields and 689 distinct DOI values. All 68 Majors have distinct DOIs. 53 are partial advances, 12 full resolutions and three disproofs. The 15 selected highlights are a separate flag. The 731 entries through Dec 11 include zero Majors. The later 126 include all 68. Literature contributes 66/283, arXiv 2/122, MathOverflow 0/428 and other categories 0/24. Non-math supplies 116/857 results and 34/68 Majors, a representation ratio of about 3.69. These are editorial categories. A result count cannot estimate the effect of changing the orchestration protocol when tasks, models, selection and grading changed together.

**Denominator problem.** `REPORT.md:90–99` gives 23+331+161+157+111 = 783 problems with publication, so 783/4,316 = 18.1418%. `december_2026_metrics.json:361–364` calls 857/4,316 = 19.8563% publish CVR and 857/2,357 = 36.3598% proof-stage publish CVR. The latter two count outputs per attempt. In v1 there were 42 outputs for 36 attempts, only 23 problems with publication. Expose both measures by name. A proof-stage problem rate needs the intersection of the published and proof-stage sets. Summing per-era counts also presumes the reported deduplication. v5 yields 111/142 published problems, 63/142 cohort Major entries, 65/142 live Major entries, 63/111 Major share in the figure. Eight results, two Major, moved between dates. The Dec 24 snapshot timestamp predates the Dec 25 citation fields. Distinguish their as-of dates.

**Evidence the repo cannot independently supply.** It reports 4,316 attempts, 4,173 started/active, 2,357 reaching proof/research, 9,032 runs, 362 directories, 1,564,243 LOC split 742,487 Lean + 764,707 Python + 57,049 C/C++, 82 Lean projects, 1,098 files, 36,839 declarations, 58 cards and 411 PDFs/3,458 pages. Only 48/158 top-level Python checkers pass the strict retrospective AST test. That is a style and implementation constraint, not a failure count for results. There were 106 passes and nine holds in 115 verdicts, 23 withdrawals, 12+ stopped moonshots. The public reuse account gives 53+ independent works in 38 groups, 15+ MathWorld entries, three merged external PRs, no peer-reviewed citing articles then, 64 emails covering 65 papers, two collaborations and five submissions. [Citation audit](raw/os/docs/CITATIONS_DEC_2026.md) preserves individual references. No private ledgers, external proofs or citation independence were independently certified here.

**Failure ledger.** [Postmortems](raw/os/playbooks/05-postmortems-and-kills.md) and `REPORT.md:144–151` describe a missing $2^{80}$ scale factor in Erdős #36, a failed $j=0$ decay bound, incomplete coefficient coverage, a calculus step and $d=18$ load repair, a concentration statement over 3,548,556 mesh points, packaging, typography and model-label defects. Earlier 5.1 GiB tmpfs use, concurrent launches 19 s apart, Lean memory pressure, category inflation and specialist review friction motivate the disk, lock, card and cap controls. Stopped targets include AS versus APPT after 69,071 trials, log-rank, Erdős–Gyárfás, two multicolor Ramsey lower bounds, Vizing, Ryser, Tuza, makespan, metric UFLP and online bin packing. A failed route or prior-art stop is not a disproof. The archived prose retains exact thresholds, margins and qualifications.

## Arithmetic audit

### Reproduced parser fault and independent statement binding

[Worked LP](raw/os/examples/worked_lp_dual_certificate/paper.tex) · [verifier](raw/os/examples/worked_lp_dual_certificate/verify_dual.py) · [certificate](raw/os/examples/worked_lp_dual_certificate/certificate.json). `verify_dual.py:28` uses default JSON decoding. Lines 24 and 34 subsequently convert the rendered number to Fraction. The unquoted input `15.5000000000000001` is larger than $31/2$ by exactly $10^{-16}$. On Python 3.14.8 the float round trip maps it to 15.5. The same decimal as a string fails correctly. Replacing a weight by `7.0000000000000001` or a half by `0.50000000000000001` also passed. [Red test](raw/red.log) shows three incorrect accepts. The fourth subcase, NaN, already failed upstream but with a different diagnostic. The [patch](raw/decimal.patch) rejects nonintegral numeric syntax and nonstandard constants during decoding. It retains exact integer tokens and rational strings. [Green](raw/green.log) and [fixed preflight](raw/fixed-preflight.log) confirm the targeted repair. This is a local candidate, not merged.

A different [valid LP](raw/case-other_objective.json) changes c to (8,5,6,5,9) and the first dual entry to 13/2, retaining the prose label. The checker correctly certifies 33/2 **for that other LP**. Thus the generic checker still needs an independently fixed target. A caller must compare the variables, order, sense, coefficients, units and requested bound against an independently produced manifest. Requiring the witness to describe its own target cannot do this.

### Sharp odd-cycle stability boundary

Number vertices and edges modulo odd n, edge i joining i and i+1. A is unsigned incidence. Put $x_*=\mathbf1/2$ and

$$y_i(c)=\tfrac12\sum_{j=0}^{n-1}(-1)^j c_{i+j}.$$

Cancellation gives $y_i+y_{i+1}=c_i$. Hence $A^\top y=c$ and $c^\top x_*=\mathbf1^\top y$. With nonnegative y this certifies optimality. Strict positivity forces every vertex constraint tight at any optimum. The homogeneous alternation $z_i=-z_{i-1}$ closes on an odd cycle only at zero, proving uniqueness. For the converse, the matching $M_i$ leaving vertex i uncovered uses edges $i+1,i+3,\ldots,i+n-2$. It scores $\mathbf1^\top y-y_i$. A zero minimum yields a tie and a negative one a strict improvement over the all-half vector. This argument requires no claim that this particular matching is globally optimal beyond the boundary.

Each dual row has absolute sum n/2, so the distance to the first tie for $y>0$ is $\rho_\infty=2\min_i y_i/n$. The bound is attained by choosing $\delta c_{i+j}=-\rho_\infty(-1)^j$ for a minimizing i. The released weights give $y=(11,3,7,5,5)/2$, value 31/2, unique inside radius 3/5. At i=1 the direction in edge order is $(-1,-1,1,-1,1)$. Edges 2 and 4 then tie at radius 3/5 and lead by 1/40 at 61/100. At 59/100 minimum slack in y is 1/40. [Replay](raw/verify.log) checks all 32 corners at each radius and 22,140 weight vectors in $\{1,2,3\}^n$ for n=3,5,7,9. Even cycles have an alternating null vector, so this uniqueness argument fails there.

### Proof guidance that needs correction

[Playbook 07](raw/os/playbooks/07-exact-certificates-and-lean4-craft.md) separates numerical discovery from LP dual verification, rational LDL and minors, radical comparison, Taylor bounds and scaled outward rounding. The most important open-source opportunity is correcting its hypotheses.

- **Lines 56–57.** For independent integer endpoint intervals $[a,b]/S,[c,d]/S$ with $S>0$, extrema of the product occur at corners by linearity in each coordinate separately. Let $P=\{ac,ad,bc,bd\}$. Output scaled endpoints $\lfloor\min P/S\rfloor,\lceil\max P/S\rceil$. The original same-endpoint rule returns [1,1] for two independent [−1,1] inputs, missing −1. On all 23,409 pairs of ordered endpoint intervals on −8…8, the original failed 19,376/19,202/16,771/12,096 times at scales 1, 3, 16, $2^{80}$ respectively. Zero failures on the nonnegative control or with corrected extrema. Results are for that grid only.
- **Lines 49–50.** For $t=-1/4$ the first three logarithm sums are $-1/4,-9/32,-55/192$. Every subsequent term is negative. Thus consecutive truncations both overestimate the limit. For either sign, $|R_N|\le |t|^{N+1}/((N+1)(1-|t|))$ by summing a geometric tail. The 792 finite comparisons check nesting against an order-80 enclosure. The proof is the tail bound. For exp use $u=|x|/2^m\le1/4$, positive endpoint powering then reciprocal reversal for negative x. $3/(4^{17}17!)$ controls local error. Width after repeated powering must be checked separately.
- **Lines 33–36.** For semidefinite claims, nonnegative leading minors alone are insufficient, e.g. diag(0,−1). Require a checked factorization with nonnegative diagonal, or all principal minors. Positive leading minors suffice for strict positive definiteness. In a perturbation argument the eigenvalue lower bound must independently certify the approximant. These are clarifications, not a claim of a released PSD implementation error.
- **Other checks.** `gates/README.md:30` invokes unsupported `--once`. `lean_memwatch.sh:15–30` rejects it with [exit 2](raw/memwatch.log). Remove the flag, the script already makes one pass. `tools/preflight_release.py` accepts 60 lines, while the card template says under 60. Specify one convention. `run_mutations.py` counts any nonzero exit as a rejection. Require a successful positive control and distinguish expected mathematical rejection from a crashed verifier.

### SOP-23 local contribution queue

Priority | State | Evidence and next atomic contribution
---|---|---
1 | STAGED locally | MIT, public, [contribution rules](raw/os/CONTRIBUTING.md). [Decimal parser and tests](raw/decimal.patch) apply cleanly. Retain regression cases, confirm integer-token contract with maintainer. No repository issue or pull listed
2 | STAGED locally | [Signed intervals and series patch](raw/enclosures.patch) applies cleanly. [Tests](raw/bounds.log) include nonnegative control. Add playbook examples and a machine-checked worked enclosure
3 | READY_TO_STAGE | Split publication yield from problem hit rate in the JSON and [table](raw/os/REPORT.md#L90), reconcile dates and add a multi-output fixture. Remove unsupported watchdog flag separately
4 | NEEDS_VERIFICATION | Bind review receipts to exact statement, verifier, artifact and required declarations. Check interrupted runs, failed checks, expired approvals and empty cards. Distinguish optional gates in a deployment profile
5 | NEEDS_VERIFICATION | SMAT public code 404. Request per-seed hit vectors, budgets, stale-read/use events, artifact and checker identities, inferred-label ablation, complete subset tables and missing ablation arm. Supply independent scoring tooling once the format is known

Scope stays inside this scratch directory. The queue above records handoff items without modifying the shared ledger or filing third-party issues. Upstream review, alternate Python versions, blind model review and a fresh Lean build are outstanding. No external submission is claimed.


## Bare operators and interposition

### Stage A to Stage B

Portal | Stage A after removing product names | Stage B, typed objects and transitions
---|---|---
SMAT | Agents may create peers, suspend activity, relinquish claims and change shared notes. Only future searches get edits. | Finite state $(V_t,A_t,W_t,R_t,B_t,H_t,D_t,C_t)$ with disjoint active/waiting/retired sets partitioning all ever admitted IDs, partial key→value map B, local sequences H, dependency relation D and cumulative spend C. Recruit adds a fresh ID and a parent edge, wait and wake transfer IDs, retire is absorbing. Update overwrites B, deletion removes a key, retrieval concatenates a filtered snapshot to H. $|V_t|\le L$, $|A_t|\le P$, $C_t=\sum_e c_e$. A version counter is my proposed instrumentation
OpenStriker | Search proposes artifacts, a different process judges candidates, and some failures return to the searcher. Labels and publication require separate policy decisions. | Bounded state recursion $s_{i+1}=F(s_i,q_i)$ with persisted output and optional feedback. A fixed target $\theta$ defines $R_\theta(w)$. Proposed acceptance is $\bigwedge_{g\in G_\theta}[g(\theta,w)=1]$ with complete domain, immutable inputs and positive controls. A verifier failure, process fault and missing gate are distinct. The code computes a configurable subset. For the LP, $b^\top y-c^\top x=y^\top(b-Ax)+x^\top(A^\top y-c)$
Joint | Exploration can be decentralized while a result is accepted only by checks independent of exploration | Partition transitions into proposal and approval. A revision creates a new evidence obligation. Count distinct satisfied target IDs, not messages, lines, models, votes or attempts. Optimize $\sum_j w_j[\exists w:R_{\theta_j}(w)]$ under spend, time and review caps

**SOP-19 execution.** [turn0.py](raw/turn0.py) runs the requested `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title … --text … --json` twice with mechanism plus source. The SMAT input is the PDF text, the OpenStriker input is the project text, README, REPORT, LP, harness, supervisor and preflight. [bare.py](raw/bare.py) repeats with compact primitive-only inputs to test sensitivity. [Database and tool fingerprints](raw/allnodes.log) include `epistemic_rag.sqlite` SHA-256 `25d997f0f1ddff17b7db0d5c3a9c79a449bcf587112f4132d6a693008813a8d1`. All four runs had RAG available. Full pillar scoring precedes the tool's internal 8,000-character retrieval preparation and top-eight output. It does not retrieve every SQLite row. There were 32 ranked and 80 archive occurrences, 50 distinct node IDs. All 32 ranked records have the engine label `EXACT_OPERATOR_VERIFIED`. That label describes retrieval metadata and does not prove transfer into these portals.

Pillar | SMAT body / bare | OpenStriker body / bare | Decision
---|---:|---:|---
SiliQuant / Weft | 5 / 0 | 7 / 1 | Budget alone gives no distortion objective. Retain LP residuals and precision counterexample only
HoloSphere / SiliKernels / HoloEmit / SiliSense | 6 / 0 | 6 / 2 | No device mapping. A cited author's surname Walsh and excluded JAX task are false leads
math0 / quotient-lp / incentre / point-charges | 7 / 3 | 12 / 2 | Exact LP transfer into OpenStriker. No nonlinear equilibrium enclosure, incentre or force certificate
S102 | 2 / 1 | 0 / 0 | Active-block work bound transfers to a proposed scheduler, conditional on layout
OptiFab | 2 / 0 | 3 / 0 | Clearance counterexample transfers to axis-aligned geometry checks. No claim of measured manufacturing performance
Aletheia | 22 / 7 | 13 / 6 | Set union, null controls, replay and receipt validity. No automatic independence
Bayt al-Hikma / heritage | 0 / 0 | 2 / 2 | Exact additive partitions and signed differences. No inference of historical influence

### Four-step transfer decisions

Each test fixes **(1)** typed input and destination, **(2)** the proposed map, **(3)** an identity or defect and matched null, **(4)** what it predicts or rules out. Appendix B assigns *every* candidate, including repeated and archive-only matches. A failed step blocks stronger claims. Cross-application beyond the retrieving portal is explicitly marked. [CPU oracle](raw/transfers.py) · [results](raw/transfers.log).

1. **S168, exact.** (1) Boolean test vectors from independent runs and keyed sets of killed mutants under fixed inputs. (2) Map pass or kill to support, merge by union. (3) $K_1\cup K_2=K_1\cup(K_2\setminus K_1)$, checked on 65,536 eight-bit pairs. Summing sizes overcounts by intersection. (4) Rechecks of already killed cases are redundant only for unchanged context, test command, artifact and mutation identity. A changed checker requires a new key. See `track-s168-aletheia-velocity-engine/fast_mutate.py:10`.
2. **S142 and tradition T2, exact checksum only.** (1) Integer parent and child counts in a hierarchy versus result cohorts. (2) Apply $D(v)=v_p-\sum_{i\in children}v_i$ to disjoint partitions. (3) $857-(42+333+205+166+111)=0$. All ten single ±1 changes detected, all 40 ordered canceling changes missed. (4) Require stable leaf IDs to detect reclassification or duplicates. No historical transmission, chirality or hydraulic effect follows. See S142 report `2.
3. **S102, P106, S162, conditional.** (1) Blocked Boolean activity mask versus ready jobs packed into n blocks of width b, k nonempty. (2) Transfer summary-word traversal in `DrosophilaConnectomeOperators.lean:104`. (3) $n+kb<nb$ iff $k<n(1-1/b)$ at equal unit costs. For n=8,b=4, all 35,960 four-job placements need 12–24 checks vs 32. Dense null takes 40. (4) Use only if saved checks cover maintenance. No neural firing law, wiring motif or real speedup is inferred.
4. **S154/S204, exact LP kernel for OpenStriker.** (1) Rational primal and dual vectors with ordered rows and columns. (2) Relabel by permutation matrices $A'=PAQ^\top,b'=Pb,c'=Qc,x'=Qx,y'=Py$. (3) Residual vectors transform by P and Q, gap is invariant. All 120 row relabelings pass with paired y. Only two keep equality without relabeling y, maximum L1 residual 14. (4) Validate coefficient order and active rank, revealing the sharp odd-cycle boundary above. S154 appeared for SMAT, whose binary coverage scores alone furnish no LP dual. This is a cross-application to the released LP, without inheriting S204 model performance. See `track-s154-exact-farkas-delsarte-bench/README.md:3`.
5. **S213, exact information restriction.** (1) Binary terminal result versus hidden fault index among m positions. (2) Project a detailed outcome to its one-bit verdict. (3) At most two output classes, and all single-fault AND failures map to the same value. A position label on the same cases distinguishes all m. (4) Binary acceptance cannot localize a repair for m>1 when all fail equally. Transfer this bound, not a learned-gradient variance or model training result.
6. **S226, exact.** (1) Signed integer counts by ID and live rows after insertion or withdrawal. (2) Add the delta, then project $d(x)=[x>0]$. (3) $\Delta d=d(x+\delta)-d(x)$ telescopes in 4,096 three-key state transitions. $d(1)+d(1)=2\ne d(2)$. (4) A second supporting publication must survive deletion of the first. A count-only stream cannot reconstruct ID overlap. This also explains why mean rates require denominator weights. See `track-s226-ddlog-zset-mean-lean/STAGE1_REPORT.md:7`.
7. **Aletheia/S201, conditional engineering transfer.** (1) Revision-bound evidence versus a decision referring to a board key or solver artifact. (2) Require current version equal to recorded version at commit. (3) Of the three orders with read R before commit C and one write W, RWC alone is stale, RCW and WRC are controls. Read-only validation misses RWC. (4) Compare at an atomic commit boundary or retry. A key version does not protect omitted dependencies. Adapt the evidence binding of `track-s201-research-dag/research_dag.py:8`. This is proposed instrumentation.
8. **S31/S158/S160/S147/S87/S83/S84, unresolved.** (1) Governance or incidence graphs versus a task-specific dependency relation. (2) Forget labels and map nodes to peers. (3) Same three vertices can form a path or triangle. A complete-graph assumption adds one edge and a triangle on the path null. Archive summaries provide no edge-preserving map or common recurrence denominator. (4) No curvature, governance efficacy or higher-order invariant transfers. Collect typed event edges first.
9. **S164/S156B/S126/S189/HoloSphere, reject.** (1) Linear, orthogonal or coded vector operators versus Boolean success aggregation and overwrite. (2) Try treating support union as vector addition. (3) $u\lor u=u$ but $u+u=2u$ for a nonzero real vector. A reversible transform cannot recover an overwritten history. (4) No Walsh, SU(2), SECDED, bandwidth or occupancy prediction survives this map.
10. **S77/S67/S175D/S175/S215/S42/S80/S96, reject performance analogy.** (1) Weight perturbations, continuous losses or allocation curves versus discrete coverage. (2) Try per-item independent gain allocation. (3) For two equal-cost actions with equal single gains, duplicate hits give union one and disjoint hits give two. Complementary prerequisites can even have single gains zero and joint gain one. (4) No Fisher, water-filling, LoRA, margin, low-rank or token-speed advantage follows. Overlap and complementarity must be measured.
11. **S21H/S21D/S20A/S28/S37, reject physical equivalence.** (1) Nonlinear field roots, quadratic forms and smoothing versus LP evidence or approvals. (2) Try projecting to residual size alone. (3) $f(x)=x^2+\epsilon$ and $g(x)=x^2-\epsilon$ have equal absolute residual at zero and different real-root counts for $\epsilon>0$. (4) Neither a root certificate nor a physical threshold follows. Exact rational serialization is reusable but supplies no missing interval derivative.
12. **S105/S209/S152/S82/P221, reject general theorem transfer.** (1) Matroid rank, specific formal statements and complexity witnesses versus a finite acceptance mask. (2) Restrict a claim to tested indices. (3) Two predicates agreeing on n indices and differing on n+1 have zero observed defect. (4) No universal rank, asymptotic, complexity-class or equivalence claim follows without a proof of complete coverage or a statement-preserving reduction.
13. **S89/S145/S138/Bayt/P095/Ramanujan, reject broad analogy.** (1) Exact arithmetic traditions versus finite JSON rational values. (2) Try fixed radix B and length m. (3) A reduced denominator q is exact iff $q\mid B^m$. Base ten admits 1/2 and never 1/3 at finite m. (4) Rational pairs avoid that restriction. Neither a specific historical algorithm nor a new identity follows from the catalog labels. The valid hierarchical checksum is confined to test 2.
14. **S169/S172, reject.** (1) Measured signals or physical flows versus active counts. (2) Average activity over an interval. (3) (0,2) and (1,1) have equal mean, unequal variance and peak load. (4) Mean concurrency cannot identify synchronization, health effects or dissipation. No comparable calibrated measurements exist here.

The Photonic counterexample supplies a further geometric transfer to an OptiFab-style clearance audit. For a point and closed rectangle, project onto each coordinate interval and form the nonnegative offset vector. The squared Euclidean threshold and axis expansion agree on a single nonzero offset, fail on the matched corner above, and predict conservative rejection. No device or process-specific data are implied.

## Why peel

**Future-back objective.** Suppose a public lab can accept reproducible discoveries faster than a human review queue grows. Which information must survive every increase in search parallelism? For SMAT it is enough information to integrate dependencies without redoing work. For OpenStriker it is enough information for an independent party to decide the exact requested proposition. These are separate constraints. Below each T4 states the scope of the certificate.

### SMAT wall 1 — More workers need not reduce completion time

Why does progress stall? Successful subparts wait for dependencies. Why can recruitment help? It can expose a parallel subproblem or change the interface. Why can this still fail? Required chains cannot execute before their inputs exist.

- **T1 prototype/capacity.** Hold a known task graph, costs and deadlines fixed. Vary only the scheduler. Compare against the same work with every dependency removed. A blocked TPR reader is an upstream dependency, not evidence of a universal team-size limit.
- **T2 basis/metric.** Use elapsed time, busy agent-hours and weighted depth separately. Reordering node IDs changes none. Four unit jobs in series and four independent jobs share work 4 but have span 4 and 1.
- **T3 dual/inversion.** Drop fixed architecture. Replace edits to one serialized file by an interface of cost h and independent plugins of lengths $t_i$. With enough processors the ideal time changes from $\sum_i t_i$ to $h+\max_i t_i$ before integration. A benefit requires $h+\max_i t_i<\sum_i t_i$. Allowing graph rewrites changes the bound's premises.
- **T4 certificate.** For a fixed DAG of mandatory nonnegative durations, total work W, longest weighted path L and at most P simultaneous unit-speed slots, $T\ge\max(W/P,L)$. Integrating busy slots gives $W\le PT$, and path edges forbid overlap. Independent balanced jobs and a chain separately attain the terms. This is bedrock for that prescribed graph only. The observed 16.5 members, ideal decomposition and measured causal effect remain open.

### SMAT wall 2 — Current notes do not ensure current decisions

Why can conflicts survive zero obsolete retrievals? A worker already holds an earlier copy. Why does cleaning the board fail? Search affects a future read. Why is merely waiting insufficient? A consumer may see the same local history whether a remote edit occurred or not.

- **T1.** RWC versus RCW and WRC isolates use-after-change from search bugs under perfect storage.
- **T2.** Rename keys or replace text by version counters. The observable trace at the consumer is unchanged until a new message arrives.
- **T3.** Mirror deletion by retaining an append-only revision history and serving a latest-value projection. Compare versions at commit. An invalidation or a serialized ownership lease changes what is observable.
- **T4.** In two worlds with identical local observations but opposite correct commit decisions, any observation-only decision function is identical. Under equal priors its error is at least 1/2, including randomization independent of the worlds. Always abstaining avoids a wrong commit but fails a requirement to accept the valid case. This bound applies to no-contact, mandatory binary choice. It does not imply that a real SMAT worker never rechecks.

### OpenStriker wall 1 — Replaying the same check cannot recover a lost proposition

Why did double replay accept a different decimal? Both executions checked the same decoded value. Why does exact arithmetic fail to fix it? The distinction vanished before Fraction arithmetic. Why can blind review help? It can start from the intended statement and an independent representation.

- **T1.** Same rational witness, quoted versus numeric decimal. Rejecting decimal tokens fixes this implementation artifact. Valid integer and rational controls remain admissible.
- **T2.** In exact decimal or numerator/denominator coordinates the defect is $10^{-16}$. In the rounded image it is zero. The second valid LP still differs even with faithful parsing.
- **T3.** Reverse the data flow. Derive the expected relation from a separately approved statement before reading the witness. Require all claims to refer to this target. Replay the dual independently.
- **T4.** For any encoder E and required Boolean predicate R, a checker V with $R=V\circ E$ exists exactly when R is constant on every fiber of E. Necessity follows by substitution. For sufficiency define V by the common value on each image point. The two decimals give a nonconstant fiber for equality to 31/2 under default decoding. More compute downstream cannot recover the erased distinction. A faithful representation changes the premise.

### OpenStriker wall 2 — Throughput and true impact diverge

Why do high conversion numbers fail to establish quality? The era changes the proposal distribution and the labeler. Why can independent-looking approvals still agree in error? Shared premises and inputs. Why is a second family insufficient by itself? Model names impose no probabilistic independence.

- **T1.** Hold tasks, costs, acceptance criteria and independent judge fixed. Compare two review policies. Recounting 857 rows validates labels as recorded, not scientific status.
- **T2.** Exchange publications for distinct problems and declarations for exact statements. The observed rate changes from 19.8563 to 18.1418%. Matching the unit precedes any era comparison.
- **T3.** Condition on a known false claim. For miss events A and B with fixed rates a and b, intersect errors under both identical and maximally separated failures. The independence estimate ab is a testable assumption.
- **T4.** $\max(0,a+b-1)\le P(A\cap B)\le\min(a,b)$ by inclusion-exclusion and containment. Nested events and opposite-end intervals on [0,1] attain the bounds. Era totals alone also permit a pure task-mix explanation or a pure treatment explanation, by assigning observed potential outcomes identically in the first world and changing unobserved alternatives in the second. Without common tasks or assignment assumptions the causal gain is unidentified. Actual error rates and causal benefit remain `FALSE_BEDROCK_SUSPECT` pending paired data.

**Recursive check.** Q1, what is the common attractor? Distinct target IDs with independently replayable witnesses. Q2, where is the erasure boundary? A bare total loses overlap, a private copy loses later edits, a rounded decoder loses digits. Q3, what collision does a dual check resolve? A lower witness alone cannot distinguish a better feasible point, while a valid upper witness cancels that gap. Self-peel the cancellation itself. Both sides may describe the wrong matrix. Pin the target externally, and keep the output-to-problem mapping open to independent challenge. The remaining higher-order unknown is shared failure across discovery, translation and review.


## Three experiments in 22 hours

The civilization-scale bottleneck exposed by **SMAT** is coordination cost in producing integrated, testable public software and scientific infrastructure. The one exposed by **OpenStriker** is the scarcity of independent verification that preserves the exact claim. The shared opportunity is faster trustworthy review of checkable outputs. The immediate result can be an open test harness and a small proof library. Improved scientific productivity at scale remains a hypothesis.

The following are prospective preregistrations. Only the CPU controls documented above have run. Use `gpt-6.3-astra` and `claude-opus-5-6` as implementation and independent evaluation roles if available, with separate context and frozen inputs. Neither family may edit its own acceptance tests. Swap roles on half of paired tasks. Charge all discovery, coordination and checking calls. Record raw tokens by category, price sheet and actual cost. No model or hardware performance claim rests on the local arithmetic checks. Thresholds below are proposed engineering decisions.

### 1 · Hours 0–6 · Statement-bound exact certificates

**Output.** A standard-library verifier wrapper, two independent checkers, a signed-interval and series example, and the two local patches ready for review. Freeze target θ as canonical ordered $A,b,c$, objective sense, bound and units in a separate file. Astra adapts the parser and target comparison. Opus reconstructs the mathematics from the statement before seeing the implementation.

**Experiment.** Compare stock, parser-only and parser-plus-binding on the same positive and negative cases. Generate 120 paired row permutations of C5, with manifests transformed consistently. Include 118 unmatched relabelings that change the dual equality. Two unchanged cases must stay valid. Include 96 decimal perturbations across positive denominators, primal and dual values and target fields, and 32 valid LPs for a different objective. For the latter choose $y'=y+k e_0$, $c'=A^\top y'$, $v'=\mathbf1^\top y'$ for integer $1\le k\le32$. Check against original θ and against the correct alternative θ. Each run returns one of accept, mathematical rejection, schema rejection or execution error. Compare all three Python modes. Use 93,636 interval pairs and 792 series cases as a separate documentation regression.

**Falsifier.** Kill the release candidate on any wrong acceptance, rejected valid case, crash counted as a kill, mode discrepancy, or disagreement between independent checkers. If parser-only rejects an exactly encoded alternative with the correct target, investigate unintended overrestriction. The backed-up mathematical deliverable is the odd-cycle stability lemma and witness even if upstream declines the API change.

### 2 · Hours 6–16 · Does shared control improve verified output at matched cost?

**Output.** A local event simulator and replayable 2×2 comparison. Use 24 newly generated CPU tasks, eight conjunctions requiring two compatible modules, eight independent fixes and eight serial dependency chains. Generate from explicit fixtures with held-out assertions, change interfaces without changing difficulty within a pair, and freeze all assignments before evaluation. Hold model mix and approval protocol fixed. Compare fixed versus self-selected participation crossed with append-only search versus an editable latest view. Add independent isolated attempts and a single lead with delegates. The independent arm supplies both individual and empirical union scores. Keep an immutable side log for every condition. Never reveal the hidden union during execution.

**Budget and score.** Six arms × 24 tasks = 144 runs. Use at most four concurrently active roles per team, eight lifetime entrants and 180 s per task-arm. Limit actual total cost per arm on each task to the same B determined by a separate two-task pilot, including verification. Pre-register B before opening test fixtures. Record the last checkpoint before B, assigning misses to unmet obligations on timeout. At 180 s the serial run ceiling is 7.2 h before overhead. If the pilot cannot fit the budget or time, stop the model trial and report simulator results only. Keep the host CPU-only. Let $Y_{ta}=\sum_j w_{tj}[\text{integrated artifact passes }j]$ with within-task weights summing to one. Compute paired mean differences against fixed/append and the empirical union, plus the interaction $\bar Y_{11}-\bar Y_{10}-\bar Y_{01}+\bar Y_{00}$. Count stale uses, retries, active-seconds, dollars and testable merges. The last measure is separate from test union.

**Falsifier.** Require ≥5 percentage points against fixed/append and positive gain over union with no higher aggregate spend. Test both paired differences using a predeclared one-sided task-level sign-flip randomization under exchangeability, Holm familywise 0.05, and require positive mean gains after dropping each task in turn. Failure means insufficient evidence to promote the policy. Any budget breach, hidden-test access or unequal checking invalidates comparison. Do not treat four agents or repeated checkpoints as independent replicates.

### 3 · Hours 16–22 · Can a change of evidence invalidate exactly the right approvals?

**Output.** A small versioned research board with a deterministic model checker. Astra implements registration, read, update, retirement, approval and conditional commit. Opus independently specifies a serial reference and adversarial schedules. Keep discovery authority broad. A release requires approval of the same statement, witness and verifier revision by both independent roles. Implement commit and comparison as one indivisible operation.

**Equations and controls.** Maintain a dependency vector $v_e$ for each evidence item e. For claim j with required evidence set $D_j$, authorize only when both decisions are positive and $\forall e\in D_j,\ v_e^{read}=v_e^{commit}$. Model two claims, two evidence keys, one shared key, two judges and a concurrent writer. Generate every legal interleaving of two ordered read→approve pairs, one write, one commit after approvals and an optional delete/recreate pair. Compare plain cached verdict, full replay after any change, and selective revalidation. Include no-op edits, unrelated edits, ABA value restoration with distinct revision and incomplete dependency manifests. Track accepted stale claims, lost valid claims, checks recomputed and wall time. Initial [three-event control](raw/transfers.log) already distinguishes RWC from RCW and WRC.

**Falsifier.** Require zero stale acceptance and identical valid decisions to full serial replay on every schedule after one quiescent retry. Require at least 25% fewer checker calls on a frozen equal mixture of relevant and irrelevant writes. A missing dependency must produce an explicit incomplete status, with an independently enumerated manifest as oracle. If hidden dependencies cannot be enumerated, fall back to full replay. Failure on work savings kills the optimization only. Failure on equivalence kills selective approval.

### Reproduction and audit scope

From this directory, enter `raw/` and use the following offline checks. The last line stages a temporary copy for regression testing. `turn0.py` and `bare.py` require the existing local interposer and SQLite database. The original capture is preserved separately from the proposed diffs.

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
cd raw
python3 -I -B verify.py
python3 -I -B transfers.py
python3 -I -B bounds.py
(cd os && python3 -B -m unittest discover -s tests && python3 -B tools/preflight_release.py examples/worked_lp_dual_certificate && python3 -B examples/worked_lp_dual_certificate/run_mutations.py)
python3 -I -B fix.py
```

[Baseline](raw/tests.log) · [preflight](raw/preflight.log) · [six supplied mutations](raw/mutations.log) · [proposed test](raw/decimal.patch) · [full receipts](raw/SHA256SUMS). Normal, optimized and warnings-as-errors isolated runs produced byte-identical logs within each of verify, transfers and bounds. Hash parity checks deterministic output, not independent derivation. No formal proof checker was invoked on these new deductions.


## A. Public traversal and author graph

The project root is vertex 0. All first-hop destinations follow. The [complete destination ledger](raw/destinations.tsv) includes every second-hop status, final URL and body digest. [Edges](raw/edges.json) retain repeated references and image alt text. A null destination on a second-level image edge denotes a resource outside the navigation walk.

ID | HTTP | Destination | Local copy
---|---|---|---
0 | 200 | [www.tomdco.com/projects/openstriker](https://www.tomdco.com/projects/openstriker) | [site.txt](raw/site.txt)
1 | 200 | [www.tomdco.com/](https://www.tomdco.com/) | [walk/0001.txt](raw/walk/0001.txt)
2 | 200 | [www.tomdco.com/projects](https://www.tomdco.com/projects) | [walk/0002.txt](raw/walk/0002.txt)
3 | 200 | [www.tomdco.com/experience](https://www.tomdco.com/experience) | [walk/0003.txt](raw/walk/0003.txt)
4 | 200 | [www.tomdco.com/about](https://www.tomdco.com/about) | [walk/0004.txt](raw/walk/0004.txt)
5 | 200 | [www.tomdco.com/contact](https://www.tomdco.com/contact) | [walk/0005.txt](raw/walk/0005.txt)
6 | 200 | [www.tomdco.com/images/OpenStriker/logo-v2.png](https://www.tomdco.com/images/OpenStriker/logo-v2.png) | [walk/0006.png](raw/walk/0006.png)
7 | 200 | [www.tomdco.com/research](https://www.tomdco.com/research) | [walk/0007.txt](raw/walk/0007.txt)
8 | 200 | [github.com/Toolbloxindex/OpenStriker](https://github.com/Toolbloxindex/OpenStriker) | [walk/0008.txt](raw/walk/0008.txt)
9 | 200 | [arxiv.org/abs/2612.27195](https://arxiv.org/abs/2612.27195) | [walk/0009.txt](raw/walk/0009.txt)
10 | 200 | [palomar-registry.org/?q=Correia](https://palomar-registry.org/?q=Correia) | [walk/0010.txt](raw/walk/0010.txt)
11 | 200 | [github.com/Toolbloxindex/solved-problems](https://github.com/Toolbloxindex/solved-problems) | [walk/0011.txt](raw/walk/0011.txt)
12 | 200 | [github.com/Toolbloxindex/OpenStriker/blob/main/REPORT.md](https://github.com/Toolbloxindex/OpenStriker/blob/main/REPORT.md) | [walk/0012.txt](raw/walk/0012.txt)
13 | 200 | [zenodo.org/communities/tomas-correia-research](https://zenodo.org/communities/tomas-correia-research) | [walk/0013.txt](raw/walk/0013.txt)
14 | 200 | [www.tomdco.com/images/OpenStriker/cover-v4.png](https://www.tomdco.com/images/OpenStriker/cover-v4.png) | [walk/0014.png](raw/walk/0014.png)
15 | 200 | [www.tomdco.com/images/OpenStriker/architecture-v4.png](https://www.tomdco.com/images/OpenStriker/architecture-v4.png) | [walk/0015.png](raw/walk/0015.png)
16 | 200 | [www.tomdco.com/images/OpenStriker/lab-architecture-v6.png](https://www.tomdco.com/images/OpenStriker/lab-architecture-v6.png) | [walk/0016.png](raw/walk/0016.png)
17 | 200 | [www.tomdco.com/images/OpenStriker/attempts-cvr-v6.png](https://www.tomdco.com/images/OpenStriker/attempts-cvr-v6.png) | [walk/0017.png](raw/walk/0017.png)
18 | 200 | [www.tomdco.com/images/OpenStriker/quality-evolution-v4.png](https://www.tomdco.com/images/OpenStriker/quality-evolution-v4.png) | [walk/0018.png](raw/walk/0018.png)
19 | 200 | [www.tomdco.com/images/OpenStriker/source-dots-v5.png](https://www.tomdco.com/images/OpenStriker/source-dots-v5.png) | [walk/0019.png](raw/walk/0019.png)
20 | 200 | [www.tomdco.com/images/OpenStriker/domain-sankey-v4.png](https://www.tomdco.com/images/OpenStriker/domain-sankey-v4.png) | [walk/0020.png](raw/walk/0020.png)
21 | 200 | [www.tomdco.com/images/OpenStriker/citations-v4.png](https://www.tomdco.com/images/OpenStriker/citations-v4.png) | [walk/0021.png](raw/walk/0021.png)
22 | 200 | [www.tomdco.com/projects/bookhero](https://www.tomdco.com/projects/bookhero) | [walk/0022.txt](raw/walk/0022.txt)
23 | 200 | [github.com/toolbloxindex](https://github.com/toolbloxindex) | [walk/0023.txt](raw/walk/0023.txt)
24 | 999 | [www.linkedin.com/in/tom%C3%A1s-correia-367810278/](https://www.linkedin.com/in/tom%C3%A1s-correia-367810278/) | [walk/0024.txt](raw/walk/0024.txt)
25 | 200 | [github.com/Toolbloxindex/Personal-Portfolio](https://github.com/Toolbloxindex/Personal-Portfolio) | [walk/0025.txt](raw/walk/0025.txt)

### SOP-10 public owner snapshot

[Owner](https://github.com/Toolbloxindex) · [API inventory](raw/owner.json) · [README receipts](raw/authors.json). Each API row has private=false. Size is the API repository figure in KiB, not the harvested bytes. Descriptions below are metadata. The fork flag matters for attribution.

Repository | Default | Fork | Language | KiB | Pushed UTC | Readme | Description
---|---|---|---|---:|---|---|---
[awesome-distraction-blocker](https://github.com/Toolbloxindex/awesome-distraction-blocker) | main | True | — | 16 | 2026-12-19T21:29:20Z | [200](raw/authors/awesome-distraction-blocker.txt) | A curated list of top productivity distraction blocker apps
[awesome-openstreetmap](https://github.com/Toolbloxindex/awesome-openstreetmap) | main | True | — | 191 | 2026-12-24T12:27:19Z | [200](raw/authors/awesome-openstreetmap.txt) | 😎 Curated list of awesome OpenSteetMap-projects
[awesome-userscripts](https://github.com/Toolbloxindex/awesome-userscripts) | master | True | — | 12219 | 2026-12-19T20:13:34Z | [200](raw/authors/awesome-userscripts.txt) | 📖  A curated list of Awesome Userscripts.
[BuoyScope](https://github.com/Toolbloxindex/BuoyScope) | main | False | HTML | 1259 | 2026-12-26T15:05:44Z | [200](raw/authors/BuoyScope.txt) | Recover candidate GPS courses from resampled DUNEX buoy velocities. Offline viewer, NetCDF exporter, and six-date prospective confirmation.
[Chronos-OSINT](https://github.com/Toolbloxindex/Chronos-OSINT) | main | False | Python | 36508 | 2026-12-24T12:29:30Z | [200](raw/authors/Chronos-OSINT.txt) | Estimate when audio and video recordings began by matching electrical hum and light flicker to historical power grid measurements. Runs locally.
[CSES-Problems](https://github.com/Toolbloxindex/CSES-Problems) | main | False | Java | 54 | 2026-08-28T13:23:20Z | [200](raw/authors/CSES-Problems.txt) | 
[EchoBounds](https://github.com/Toolbloxindex/EchoBounds) | main | False | Python | 4536 | 2026-12-26T15:09:36Z | [200](raw/authors/EchoBounds.txt) | Sub-millisecond dispersion timing bounds and prospective stop verdicts across 92 held CHIME/FRB bursts, with offline audit and interactive explorer.
[FCC-Projects](https://github.com/Toolbloxindex/FCC-Projects) | main | False | HTML | 11975 | 2026-12-26T15:03:57Z | [200](raw/authors/FCC-Projects.txt) | track my progress on my freecodecamp learning journey
[Fibonnaci-Sequence-Simulations-Dozens](https://github.com/Toolbloxindex/Fibonnaci-Sequence-Simulations-Dozens) | main | False | Python | 5 | 2024-11-19T18:07:03Z | [404](raw/authors/Fibonnaci-Sequence-Simulations-Dozens.txt) | 
[Fintech-Investing-App](https://github.com/Toolbloxindex/Fintech-Investing-App) | main | False | TypeScript | 26619 | 2026-08-02T00:50:27Z | [200](raw/authors/Fintech-Investing-App.txt) | 
[FlockTrace](https://github.com/Toolbloxindex/FlockTrace) | main | False | HTML | 137738 | 2026-12-26T14:59:56Z | [200](raw/authors/FlockTrace.txt) | Single-sample 3D radio localization and camera track relinking for zebra finches, with explicit failure bounds, offline HTML replay, and missing-WAV restoration.
[GratingAudit](https://github.com/Toolbloxindex/GratingAudit) | main | False | Python | 1598 | 2026-12-26T14:59:19Z | [200](raw/authors/GratingAudit.txt) | Verify intercell clearance bounds on eight-cell optical gratings and compare full-wave RCWA simulations of repaired layouts.
[instagram-unreeled](https://github.com/Toolbloxindex/instagram-unreeled) | main | False | JavaScript | 392 | 2026-11-28T02:21:57Z | [200](raw/authors/instagram-unreeled.txt) | Userscript: Instagram without Reels, Explore or the feed. Just DMs, Stories (as a grid) and your profile. Works on iPhone Safari, Chrome and Firefox.
[Jarvis](https://github.com/Toolbloxindex/Jarvis) | main | False | TypeScript | 678 | 2026-11-26T21:15:45Z | [200](raw/authors/Jarvis.txt) | 
[Movie-Finder-App](https://github.com/Toolbloxindex/Movie-Finder-App) | main | False | TypeScript | 48357 | 2026-08-02T01:09:22Z | [200](raw/authors/Movie-Finder-App.txt) | 
[open-math-agents](https://github.com/Toolbloxindex/open-math-agents) | main | True | Lean | 2749901 | 2026-12-04T07:25:16Z | [200](raw/authors/open-math-agents.txt) | Collaborative registry of open mathematical problems and AI-solved problems for multi-agent research (shipfastwith.me)
[OpenStriker](https://github.com/Toolbloxindex/OpenStriker) | main | False | Python | 19747 | 2026-12-25T20:00:38Z | [200](raw/authors/OpenStriker.txt) | Verification-first autonomous multi-agent research harness for open STEM problems. Plain Python 3.9+, zero dependencies.
[OSINT-Framework](https://github.com/Toolbloxindex/OSINT-Framework) | master | True | — | 2681 | 2026-12-24T12:27:12Z | [200](raw/authors/OSINT-Framework.txt) | OSINT Framework
[Personal-Portfolio](https://github.com/Toolbloxindex/Personal-Portfolio) | main | False | TypeScript | 575901 | 2026-12-26T17:45:18Z | [200](raw/authors/Personal-Portfolio.txt) | 
[PortBounds](https://github.com/Toolbloxindex/PortBounds) | main | False | Python | 1447 | 2026-12-26T14:59:31Z | [200](raw/authors/PortBounds.txt) | Verifiable exact rational and integer bounds on loaded two-port return loss under passive reciprocal model error, tested across 121 Touchstone traces.
[RinexPress](https://github.com/Toolbloxindex/RinexPress) | main | False | HTML | 11991 | 2026-12-26T15:01:17Z | [200](raw/authors/RinexPress.txt) | Byte-exact lossless compressor for archived Compact RINEX (.crx.gz) GNSS station files, with offline Go/WASI WebAssembly app and reproducible transfer studies.
[ROUTEKEY](https://github.com/Toolbloxindex/ROUTEKEY) | main | False | Python | 20417 | 2026-12-24T12:25:45Z | [200](raw/authors/ROUTEKEY.txt) | Global GPS-free driving video geolocation from OpenStreetMap road geometry.
[solved-problems](https://github.com/Toolbloxindex/solved-problems) | main | False | Lean | 493266 | 2026-12-24T13:52:38Z | [200](raw/authors/solved-problems.txt) | 
[Toolblox-Labs](https://github.com/Toolbloxindex/Toolblox-Labs) | main | False | — | 12315 | 2026-08-02T02:49:35Z | [200](raw/authors/Toolblox-Labs.txt) | ToolBlox Labs is a collection of engineering and experimental projects. Prototype 1, its first model rocket, was designed in OpenRocket to study aerodynamics and flight stability. The repository includes simulations, STL/OBJ files, thrust curves, and launch photos. Test flights closely matched the simulated results.
[Toolbloxindex](https://github.com/Toolbloxindex/Toolbloxindex) | main | False | — | 13 | 2026-09-07T21:42:28Z | [200](raw/authors/Toolbloxindex.txt) | Config files for my GitHub profile.
[ViewCheck](https://github.com/Toolbloxindex/ViewCheck) | main | False | HTML | 24033 | 2026-12-26T15:09:43Z | [200](raw/authors/ViewCheck.txt) | Integer pixel-change lower bounds on sparse-view CT reconstructions from one unused X-ray angle (HTC2022, offline viewer & research note)

### SOP-9 full tree

All files on [the pinned revision](https://github.com/Toolbloxindex/OpenStriker/tree/f6fab570c146e06c37b49d0d09423c7881f9dc4d). Directories follow from the paths. [Tree API](raw/main.json) holds modes, full OIDs and directories, [function index](raw/bodies.json) includes verbatim Python bodies and source spans.

Path | Bytes | Git blob prefix | Python entry points and line numbers
---|---:|---|---
[.github/workflows/ci.yml](raw/os/.github/workflows/ci.yml) | 2130 | 70a6d6d2cc2a | 
[.gitignore](raw/os/.gitignore) | 306 | 004751f85434 | 
[CITATION.cff](raw/os/CITATION.cff) | 534 | af0e2afaa1ea | 
[CONTRIBUTING.md](raw/os/CONTRIBUTING.md) | 1304 | f80128efa9d6 | 
[LICENSE](raw/os/LICENSE) | 1071 | 6c4119a5725d | 
[README.md](raw/os/README.md) | 10100 | 596b8a5ff535 | 
[REPORT.md](raw/os/REPORT.md) | 20445 | 372f1cbf2b63 | 
[adapters/README.md](raw/os/adapters/README.md) | 2822 | e73ce00701b4 | 
[adapters/claude_adapter.example.sh](raw/os/adapters/claude_adapter.example.sh) | 590 | d019d967cd21 | 
[adapters/codex_adapter.example.sh](raw/os/adapters/codex_adapter.example.sh) | 936 | 1db29484bdef | 
[adapters/extract_report.py](raw/os/adapters/extract_report.py) | 1597 | fab5169d474a | extract_report L19, main L38
[adapters/gemini_adapter.example.sh](raw/os/adapters/gemini_adapter.example.sh) | 600 | 9bd03d22cd30 | 
[adapters/quota_guard.py](raw/os/adapters/quota_guard.py) | 3877 | 064b19645881 | lookup_dotted L25, count_processes L34, main L43
[assets/01_architecture.png](raw/os/assets/01_architecture.png) | 138502 | 07f14e326b50 | 
[assets/02_quality_evolution_by_technique.png](raw/os/assets/02_quality_evolution_by_technique.png) | 116583 | c4714e827adf | 
[assets/03_attempts_and_cvr.png](raw/os/assets/03_attempts_and_cvr.png) | 157812 | 8a240575c935 | 
[assets/04_where_breakthroughs_came_from.png](raw/os/assets/04_where_breakthroughs_came_from.png) | 125830 | 19e5cc7a193e | 
[assets/05_breakthroughs_by_field.png](raw/os/assets/05_breakthroughs_by_field.png) | 108696 | 97dd61d2972f | 
[assets/09_external_citations.png](raw/os/assets/09_external_citations.png) | 138011 | f30883487cf4 | 
[assets/11_lab_architecture_evolution.png](raw/os/assets/11_lab_architecture_evolution.png) | 179077 | 0bf889385d64 | 
[assets/cover_light.png](raw/os/assets/cover_light.png) | 59898 | aebfee4d681f | 
[assets/logo_folded_os.svg](raw/os/assets/logo_folded_os.svg) | 376 | 871f2602e68c | 
[assets/logo_folded_os_dark.png](raw/os/assets/logo_folded_os_dark.png) | 7939 | 97f1af890281 | 
[assets/logo_folded_os_light.png](raw/os/assets/logo_folded_os_light.png) | 7845 | a51938c998cc | 
[assignment.txt](raw/os/assignment.txt) | 831 | 4cd0608b5797 | 
[current.py](raw/os/current.py) | 886 | c2226f980128 | write_current L8
[data/december_2026_metrics.json](raw/os/data/december_2026_metrics.json) | 12769 | 0c742a16e860 | 
[deploy/lab-alarms.service](raw/os/deploy/lab-alarms.service) | 477 | 3687375d7ed9 | 
[deploy/lab-alarms.timer](raw/os/deploy/lab-alarms.timer) | 182 | 251b6b320d48 | 
[deploy/research@.service](raw/os/deploy/research@.service) | 232 | fab8ac257046 | 
[deploy/research@.timer](raw/os/deploy/research@.timer) | 160 | cd8a486b6f78 | 
[docs/CITATIONS_DEC_2026.md](raw/os/docs/CITATIONS_DEC_2026.md) | 22122 | e24922b66547 | 
[docs/JOURNEY.md](raw/os/docs/JOURNEY.md) | 8693 | a2d2dd7b5347 | 
[examples/check_factor.py](raw/os/examples/check_factor.py) | 510 | 469b674b9e85 | 
[examples/check_squares.py](raw/os/examples/check_squares.py) | 289 | 384e00dbc865 | 
[examples/demo.py](raw/os/examples/demo.py) | 687 | 7bdf784b5ef2 | 
[examples/prime-question.txt](raw/os/examples/prime-question.txt) | 93 | 2ab20f0815eb | 
[examples/prime_probe.py](raw/os/examples/prime_probe.py) | 671 | 407dea4c2310 | 
[examples/question.txt](raw/os/examples/question.txt) | 74 | 6834c3415d1d | 
[examples/sample_catalog.json](raw/os/examples/sample_catalog.json) | 872 | a61b3d925df0 | 
[examples/sample_exact_verifier.py](raw/os/examples/sample_exact_verifier.py) | 800 | 2b181ccc9ebf | verify L7
[examples/sample_paper.tex](raw/os/examples/sample_paper.tex) | 2489 | 55d80518d094 | 
[examples/short.json](raw/os/examples/short.json) | 266 | 1b2a53e4ac8c | 
[examples/supervisor.json](raw/os/examples/supervisor.json) | 229 | 12fdbae9ec52 | 
[examples/worked_lp_dual_certificate/README.md](raw/os/examples/worked_lp_dual_certificate/README.md) | 1254 | e4721c3ace4c | 
[examples/worked_lp_dual_certificate/certificate.json](raw/os/examples/worked_lp_dual_certificate/certificate.json) | 467 | fb7f8f56a9d5 | 
[examples/worked_lp_dual_certificate/paper.tex](raw/os/examples/worked_lp_dual_certificate/paper.tex) | 4054 | de3e57e3ef14 | 
[examples/worked_lp_dual_certificate/run_mutations.py](raw/os/examples/worked_lp_dual_certificate/run_mutations.py) | 2538 | d5db92f7bf66 | build_mutations L22, main L58
[examples/worked_lp_dual_certificate/verify_dual.py](raw/os/examples/worked_lp_dual_certificate/verify_dual.py) | 3249 | 52f2552824c0 | parse_vec L21, verify_certificate L27, main L78
[gates/HOUSE_STYLE.tex](raw/os/gates/HOUSE_STYLE.tex) | 3569 | 5c4c3eb55cbb | 
[gates/README.md](raw/os/gates/README.md) | 3767 | ede909f027ca | 
[gates/aeo_check.py](raw/os/gates/aeo_check.py) | 5270 | d651a5d5010c | _fetch_url L25, check_aeo_payloads L33, main L84
[gates/catalog_hygiene.py](raw/os/gates/catalog_hygiene.py) | 6560 | a5d368998f1e | lint_catalog L40, main L132
[gates/corpus_scanner.py](raw/os/gates/corpus_scanner.py) | 7996 | 7885e5fbd20c | _is_skipped L43, _pdf_pages L47, scan_corpus L63, main L170
[gates/lean4/Audit.lean](raw/os/gates/lean4/Audit.lean) | 764 | 58e8fe24c49e | 
[gates/lean4/STATEMENT_CHECK.template.md](raw/os/gates/lean4/STATEMENT_CHECK.template.md) | 1747 | 7c1f64cdab35 | 
[gates/lean4/check_axioms.py](raw/os/gates/lean4/check_axioms.py) | 2608 | b87f6230e47b | parse_axiom_report L30, check_axioms L38, main L51
[gates/lean4/check_lean_project.sh](raw/os/gates/lean4/check_lean_project.sh) | 2020 | 30e78d48044c | 
[gates/lean4/lean_memwatch.sh](raw/os/gates/lean4/lean_memwatch.sh) | 1779 | d292a5c751d2 | 
[gates/lean4/scan_lean_bans.py](raw/os/gates/lean4/scan_lean_bans.py) | 7525 | 9306ba74eff8 | strip_lean_comments_and_strings L36, scan_lean_text L128, iter_lean_files L147, scan_path L161, main L173
[gates/manuscript_lint.py](raw/os/gates/manuscript_lint.py) | 10583 | eb18b48a7f3f | strip_tex_comments L58, thanks_line_numbers L66, lint_tex L80, main L185
[gates/publish_zenodo.py](raw/os/gates/publish_zenodo.py) | 12488 | 3f6cdae8e9a7 | file_digest_hex L42, collect_sources L62, verify_upload L73, build_reproducible_tarball L83, zenodo_request L98, main L128
[gates/visual_pdf_gate.py](raw/os/gates/visual_pdf_gate.py) | 5297 | 97550d035977 | inspect_pdf_text L36, get_pdf_page_count L48, extract_pdf_text L58, render_key_pages L64, audit_pdf L82, main L106
[gates/zero_float_audit.py](raw/os/gates/zero_float_audit.py) | 9614 | af633d01a464 | _is_negative_constant L49, audit_ast L58, _set_mem_limit L127, replay_dual_mode L137, main L172
[harness.py](raw/os/harness.py) | 5159 | ce524ece967b | run_round L15, run L43
[playbooks/01-architecture.md](raw/os/playbooks/01-architecture.md) | 4920 | 972d68231b8e | 
[playbooks/02-hostile-refereeing.md](raw/os/playbooks/02-hostile-refereeing.md) | 4170 | cad47397ae9f | 
[playbooks/03-quota-and-stability.md](raw/os/playbooks/03-quota-and-stability.md) | 5516 | f6b832db8f75 | 
[playbooks/04-academic-etiquette.md](raw/os/playbooks/04-academic-etiquette.md) | 4396 | a82699518f18 | 
[playbooks/05-postmortems-and-kills.md](raw/os/playbooks/05-postmortems-and-kills.md) | 5763 | 32410169b8dc | 
[playbooks/06-problem-selection-and-scoping.md](raw/os/playbooks/06-problem-selection-and-scoping.md) | 7316 | 9bae57b9fc38 | 
[playbooks/07-exact-certificates-and-lean4-craft.md](raw/os/playbooks/07-exact-certificates-and-lean4-craft.md) | 8688 | e70ab182dad6 | 
[playbooks/08-from-proof-to-publication.md](raw/os/playbooks/08-from-proof-to-publication.md) | 7897 | 044246b7ad96 | 
[portfolio.py](raw/os/portfolio.py) | 1879 | f5efad37144c | lane_status L9
[prompts/blind-referee.md](raw/os/prompts/blind-referee.md) | 2077 | c8f61d1887b9 | 
[prompts/hostile-striker.md](raw/os/prompts/hostile-striker.md) | 2177 | c4367e66e5f0 | 
[prompts/lean4-formalizer.md](raw/os/prompts/lean4-formalizer.md) | 1703 | 43744d374411 | 
[prompts/paper-packager.md](raw/os/prompts/paper-packager.md) | 2014 | cfce0e181ea3 | 
[prompts/prior-art-auditor.md](raw/os/prompts/prior-art-auditor.md) | 2504 | 3a897bfe1923 | 
[prompts/problem-scout.md](raw/os/prompts/problem-scout.md) | 2470 | 770821c4bbcf | 
[prompts/research-coordinator.md](raw/os/prompts/research-coordinator.md) | 2631 | 6867bf9823c2 | 
[supervisor.py](raw/os/supervisor.py) | 5447 | 919c1c3ce992 | command L16, record_verification L23, supervise L31
[templates/ai_disclosure_statement.md](raw/os/templates/ai_disclosure_statement.md) | 1985 | c547d1227a25 | 
[templates/expert_outreach_email.md](raw/os/templates/expert_outreach_email.md) | 2673 | 7fcf54ad901a | 
[templates/journal_cover_letter.md](raw/os/templates/journal_cover_letter.md) | 2137 | ae260d3af4ba | 
[tests/test_gates.py](raw/os/tests/test_gates.py) | 5539 | a18db7280c9f | TestReleaseGates L15
[tests/test_harness.py](raw/os/tests/test_harness.py) | 6365 | 10e0e785dbce | TestCoreHarness L15
[tests/test_new_gates_and_parity.py](raw/os/tests/test_new_gates_and_parity.py) | 5885 | 1a349ddc73a9 | TestNewGatesAndParity L22
[tests/test_ops_alarms.py](raw/os/tests/test_ops_alarms.py) | 5764 | dd944d95f2cf | TestOpsAlarms L15
[tests/test_ops_toolkit.py](raw/os/tests/test_ops_toolkit.py) | 7620 | 5e2076112d7f | TestOpsToolkit L11
[tests/test_scientist_toolkit.py](raw/os/tests/test_scientist_toolkit.py) | 6461 | 1b43792d5e0d | TestScientistToolkit L18
[tests/test_tools_and_scanners.py](raw/os/tests/test_tools_and_scanners.py) | 8315 | 06fe2c167d6c | TestLeanBanScanner L23, TestCorpusScanner L49, TestVisualPdfAndAeoGates L81, TestOperationalTools L112
[tools/README.md](raw/os/tools/README.md) | 4340 | ca34bee33005 | 
[tools/blind_ab_judge.py](raw/os/tools/blind_ab_judge.py) | 9216 | 4afde039dace | redact_text L69, reveal_path L81, prepare_comparison L87, decode_verdict L122, main L169
[tools/file_mailbox.py](raw/os/tools/file_mailbox.py) | 5605 | 61a92ac53f3c | send_message L29, read_unread L69, prepend_messages L84, mark_read L94, main L113
[tools/freeze_inputs.py](raw/os/tools/freeze_inputs.py) | 4803 | 54ca65bbfd5b | sha256_file L23, freeze_bundle L31, verify_bundle L64, main L102
[tools/init_problem.py](raw/os/tools/init_problem.py) | 10183 | d2cb86f81ce2 | slugify L29, scaffold_problem L34, main L233
[tools/lab_watch.py](raw/os/tools/lab_watch.py) | 8932 | 3fe99090a8d7 | _utc_now L29, harness_lane_state L33, lane_changed L59, snapshot_state L69, diff_snapshots L133, load_state L163, save_state L172, main L179
[tools/ops_alarms.py](raw/os/tools/ops_alarms.py) | 24020 | 700803b874ee | _utc_iso L38, parse_timestamp L42, parse_meminfo_available_gib L65, read_mem_available_gib L78, load_acks L87, is_acked L98, check_heartbeats L108, check_disk L134, check_memory L148, check_quota L164, check_systemd_units L208, load_ledger L232, evaluate_production_ledger L256, reconcile_episodes L398, deliver_notifications L435, run_check L479, build_parser L579, main L609
[tools/outreach_crm.py](raw/os/tools/outreach_crm.py) | 15264 | 4b0a89a032c7 | _today_utc L72, _clean_cell L76, parse_md_table L80, write_md_table L103, redact_text L112, cmd_init L119, cmd_add L132, cmd_add_journal L161, cmd_queue L179, cmd_record_send L207, cmd_update L237, cmd_reminders L258, cmd_export_metrics L276, build_parser L341, main L412
[tools/preflight_release.py](raw/os/tools/preflight_release.py) | 7662 | efbcf16fe178 | _run_cmd L35, run_preflight L42, main L136
[tools/safe_backup.py](raw/os/tools/safe_backup.py) | 8185 | dc1df72ba80b | is_excluded_file L60, scan_file_for_secrets L64, collect_files L81, main L127
[tools/storage_hygiene.py](raw/os/tools/storage_hygiene.py) | 5964 | 36e25a051361 | plan_status L31, dir_size_bytes L43, fs_free_gib L56, scan_and_prune L61, main L112

[Branch response](raw/branches.json) · [Open pulls](raw/pulls.json) · [All pulls](raw/allprs.json) · [Issues](raw/issues.json) · [Forks](raw/forks.json) · [Commit metadata](raw/commits.json) · [Tags](raw/tags.json) · [Releases](raw/releases.json).


## B. Interposition receipts and test assignments

The run codes S, O, B1 and B2 denote SMAT with body, OpenStriker with body and the two corresponding primitive queries. Each archive node inherits the four-part test identified below. A repeated ID indicates a repeated retrieval, not independent evidence.

### S · [input](raw/smat.input.txt) · [JSON](raw/smat.rag.json)

Pillar | Score | Matched terms by primitive | Archive nodes
---|---:|---|---
verification_swarm | 22 | eval_governance_efficiency (benchmark, cache, compaction, context window, harness, swarm, verifier) · autonomous_agent_eval_cost_contamination (contamination, token usage, usd 4) · reward_hacking_robustness_stability (long-horizon) · multi_agent_collective_ladder (collective intelligence, collective intelligence, distributed information, emergence, equal cost, equal-budget, majority vote, multi-agent) · asymptotic_mirage_mutation_gate (counterexample) | S160, S168, S201, S147
pure_math_formal | 7 | formal_lean_certificate (certificate, formalization, formalizing) · collective_sheaf_game_topology (emergence, equal-budget, majority vote, pass@k) | S204, S21H, S105, S21D
architecture_silicon | 6 | fast_transform_fourier_hadamard (walsh) · hardware_memory_sparsity (cache) · inference_only_perturbation_parallelism (vllm) · gpu_tree_mcmc_swar_kernel (jax, parallelizing) · matrix_sort_hardware_crossover (pipeline) | S164, S156B, S126, S189
optimization_quantization | 5 | convex_covering_packing (covered) · discrete_sign_pruning_mask (mask, masks, prune, pruning) | S77, S67, S31, S175D
bio_connectome | 2 | neural_belief_message_passing (planning) · signed_connectome_topology (topology) | S162, S102, P221, P106
physical_engineering | 2 | stochastic_diffusion_landscape_control (long-horizon) · physical_universe_realizability (navier-stokes) | S21H, S37, S21D, S20A
historical_heritage | 0 | — | —

Rank | ID | RRF | PPR | Engine verdict
---:|---|---:|---:|---
1 | Foundation-0/aletheia | 4/33 | 2909/500000 | EXACT_OPERATOR_VERIFIED
2 | S213 | 1/10 | 2353/500000 | EXACT_OPERATOR_VERIFIED
3 | S28 | 4/41 | 4563/1000000 | EXACT_OPERATOR_VERIFIED
4 | S158 | 2/21 | 889/200000 | EXACT_OPERATOR_VERIFIED
5 | S154 | 4/43 | 4183/1000000 | EXACT_OPERATOR_VERIFIED
6 | S89 | 4/55 | 2487/1000000 | EXACT_OPERATOR_VERIFIED
7 | S152 | 4/57 | 2399/1000000 | EXACT_OPERATOR_VERIFIED
8 | S145 | 4/61 | 41/20000 | EXACT_OPERATOR_VERIFIED

### O · [input](raw/os.input.txt) · [JSON](raw/os.rag.json)

Pillar | Score | Matched terms by primitive | Archive nodes
---|---:|---|---
verification_swarm | 13 | eval_governance_efficiency (audit, benchmark, harness, mutation, verifier) · autonomous_agent_eval_cost_contamination (ai agents, autonomous research, cost per verified) · reward_hacking_robustness_stability (long-horizon) · multi_agent_collective_ladder (multi-agent) · asymptotic_mirage_mutation_gate (counterexample, finite precision, mutation testing) | S160, S168, S201, S147
pure_math_formal | 12 | formal_lean_certificate (axiom, certificate, formalization, formalizations, formalized, lean 4, lean4, mathlib) · symbolic_analytic_verification (symbolic) · asymptotic_complexity_constructivity (lower bound) | S204, S21H, S105, S21D
optimization_quantization | 7 | convex_covering_packing (cover, packing) · minimax_lp_chebyshev (linear program) · discrete_sign_pruning_mask (pruned, pruning) · asymptotic_crossover_finite_regime (asymptotics, finite precision) | S77, S67, S31, S175D
architecture_silicon | 6 | fast_transform_fourier_hadamard (kernel) · recurrent_loop_state_transport (loop, loops, recurrence) · matrix_sort_hardware_crossover (matrix product, pipeline) | S164, S156B, S126, S189
physical_engineering | 3 | physical_mechanics_field (structural) · stochastic_diffusion_landscape_control (long-horizon) · physical_universe_realizability (navier-stokes) | S21H, S37, S21D, S20A
historical_heritage | 2 | classical_exact_operators (polyhedra, recurrence) | S164, S138, Foundation-0/bayt-al-hikma, P095
bio_connectome | 0 | — | —

Rank | ID | RRF | PPR | Engine verdict
---:|---|---:|---:|---
1 | S142 | 4/33 | 147/31250 | EXACT_OPERATOR_VERIFIED
2 | S215 | 2/17 | 1093/250000 | EXACT_OPERATOR_VERIFIED
3 | T2_andean_amazonian_nonprose | 4/35 | 2149/500000 | EXACT_OPERATOR_VERIFIED
4 | S175 | 4/45 | 683/250000 | EXACT_OPERATOR_VERIFIED
5 | S42 | 2/25 | 1291/500000 | EXACT_OPERATOR_VERIFIED
6 | S80 | 4/51 | 2579/1000000 | EXACT_OPERATOR_VERIFIED
7 | S209 | 1/14 | 1987/1000000 | EXACT_OPERATOR_VERIFIED
8 | S82 | 4/59 | 77/40000 | EXACT_OPERATOR_VERIFIED

### B1 · [input](raw/b1.input.txt) · [JSON](raw/b1.rag.json)

Pillar | Score | Matched terms by primitive | Archive nodes
---|---:|---|---
verification_swarm | 7 | autonomous_agent_eval_cost_contamination (contamination) · multi_agent_collective_ladder (collective intelligence, distributed information, equal cost, equal-budget, majority vote, pass@k) | S160, S168, S201, S147
pure_math_formal | 3 | collective_sheaf_game_topology (equal-budget, majority vote, pass@k) | S204, S21H, S105, S21D
bio_connectome | 1 | signed_connectome_topology (topology) | S162, S102, P221, P106
architecture_silicon | 0 | — | —
historical_heritage | 0 | — | —
optimization_quantization | 0 | — | —
physical_engineering | 0 | — | —

Rank | ID | RRF | PPR | Engine verdict
---:|---|---:|---:|---
1 | Foundation-0/aletheia | 4/31 | 12669/1000000 | EXACT_OPERATOR_VERIFIED
2 | S213 | 4/33 | 11439/1000000 | EXACT_OPERATOR_VERIFIED
3 | S154 | 2/17 | 11341/1000000 | EXACT_OPERATOR_VERIFIED
4 | S169 | 4/35 | 11073/1000000 | EXACT_OPERATOR_VERIFIED
5 | Moissanite-Labs/holosphere | 4/43 | 809/100000 | EXACT_OPERATOR_VERIFIED
6 | S89 | 2/23 | 6567/1000000 | EXACT_OPERATOR_VERIFIED
7 | S87 | 2/25 | 49/8000 | EXACT_OPERATOR_VERIFIED
8 | S83 | 4/51 | 6077/1000000 | EXACT_OPERATOR_VERIFIED

### B2 · [input](raw/b2.input.txt) · [JSON](raw/b2.rag.json)

Pillar | Score | Matched terms by primitive | Archive nodes
---|---:|---|---
verification_swarm | 6 | eval_governance_efficiency (audit, fail-closed, mutation, verifier) · asymptotic_mirage_mutation_gate (counterexample, mutation testing) | S160, S168, S201, S147
architecture_silicon | 2 | fast_transform_fourier_hadamard (kernel) · recurrent_loop_state_transport (recurrence) | S164, S156B, S126, S189
historical_heritage | 2 | classical_exact_operators (polyhedron, recurrence) | S164, S138, Foundation-0/bayt-al-hikma, P095
pure_math_formal | 2 | formal_lean_certificate (certificate) · asymptotic_complexity_constructivity (lower bound) | S204, S21H, S105, S21D
optimization_quantization | 1 | minimax_lp_chebyshev (linear program) | S77, S67, S31, S175D
bio_connectome | 0 | — | —
physical_engineering | 0 | — | —

Rank | ID | RRF | PPR | Engine verdict
---:|---|---:|---:|---
1 | S209 | 4/43 | 123/50000 | EXACT_OPERATOR_VERIFIED
2 | S226 | 4/45 | 1191/500000 | EXACT_OPERATOR_VERIFIED
3 | S96 | 1/12 | 2323/1000000 | EXACT_OPERATOR_VERIFIED
4 | Foundation-0/ramanujan | 2/25 | 2239/1000000 | EXACT_OPERATOR_VERIFIED
5 | S172 | 1/13 | 431/200000 | EXACT_OPERATOR_VERIFIED
6 | S84 | 4/53 | 269/125000 | EXACT_OPERATOR_VERIFIED
7 | S87 | 1/14 | 2089/1000000 | EXACT_OPERATOR_VERIFIED
8 | S82 | 4/57 | 2069/1000000 | EXACT_OPERATOR_VERIFIED

### All 50 unique candidates

An asterisk marks a ranked retrieval. Unstarred entries are pillar archive suggestions. The source IDs expand in [the SQLite snapshot extract](raw/nodes.json). Column 3 refers to the numbered transfer tests in the body.

ID | Runs | Test | Full node key
---|---|---:|---
P095 | O, B2 | 13 | portal:P095
P106 | S, B1 | 3 | portal:P106
P221 | S, B1 | 12 | portal:P221
Foundation-0/aletheia | S\*, B1\* | 7 | repo:Foundation-0/aletheia
Foundation-0/bayt-al-hikma | O, B2 | 13 | repo:Foundation-0/bayt-al-hikma
Foundation-0/ramanujan | B2\* | 13 | repo:Foundation-0/ramanujan
Moissanite-Labs/holosphere | B1\* | 9 | repo:Moissanite-Labs/holosphere
S102 | S, B1 | 3 | track:track-s102-drosophila-malecns-connectome
S105 | S, O, B1, B2 | 12 | track:track-s105-dual-chow-matroid-tomography
S126 | S, O, B2 | 9 | track:track-s126-holoemit-lean436-ptx-avx512
S138 | O, B2 | 13 | track:track-s138-heritage-fractals-interposition
S142 | O\* | 2 | track:track-s142-andean-khipu-and-amazonian-networks
S145 | S\* | 13 | track:track-s145-mediterranean-africa-exact-operators
S147 | S, O, B1, B2 | 8 | track:track-s147-continuum-universal-invariants
S152 | S\* | 12 | track:track-s152-3sat-timecut-audit
S154 | S\*, B1\* | 4 | track:track-s154-exact-farkas-delsarte-bench
S156B | S, O, B2 | 9 | track:track-s156b-bias-monarch2-fwht-head
S158 | S\* | 8 | track:track-s158-sop-gap-curator
S160 | S, O, B1, B2 | 8 | track:track-s160-wave21-exact-operators
S162 | S, B1 | 3 | track:track-s162-malecns-wave22-neuro-crosspollination
S164 | S, O, O, B2, B2 | 9 | track:track-s164-fourier-mux-holosphere-v5
S168 | S, O, B1, B2 | 1 | track:track-s168-aletheia-velocity-engine
S169 | B1\* | 14 | track:track-s169-mozart-neuro-stage1
S172 | B2\* | 14 | track:track-s172-laminar-data-flow-stage1
S175 | O\* | 10 | track:track-s175-sovereign-pt-stage1
S175D | S, O, B2 | 10 | track:track-s175d-1p5b-lora-es-s1
S189 | S, O, B2 | 9 | track:track-s189-silisphere-v5
S201 | S, O, B1, B2 | 7 | track:track-s201-research-dag
S204 | S, O, B1, B2 | 4 | track:track-s204-gemma4-farkas
S209 | O\*, B2\* | 12 | track:track-s209-formal-conjectures-ismi
S20A | S, O | 11 | track:track-s20a-point-charges-n2-equilibria
S213 | S\*, B1\* | 5 | track:track-s213-rlvr-info-bounds
S215 | O\* | 10 | track:track-s215-zobolt-margin-loop
S21D | S, S, O, O, B1, B2 | 11 | track:track-s21d-point-charges-n7-n8-frontier
S21H | S, S, O, O, B1, B2 | 11 | track:track-s21h-point-charges-lean-compiler
S226 | B2\* | 6 | track:track-s226-ddlog-zset-mean-lean
S28 | S\* | 11 | track:track-s28-alcubierre-adm-slemma-tomography
S31 | S, O, B2 | 8 | track:track-s31-aletheia-v22-society-misfolding-tomography
S37 | S, O | 11 | track:track-s37-entropy-smoothing-bulk-projection
S42 | O\* | 10 | track:track-s42-fisher-waterfilling-kintsugi-margins
S67 | S, O, B2 | 10 | track:track-s67-blockh4-and-reentrant-flip-ceer
S77 | S, O, B2 | 10 | track:track-s77-mellin-glu-wsp-quantization-tomography
S80 | O\* | 10 | track:track-s80-rocket-songe-unsloth-optimizations
S82 | O\*, B2\* | 12 | track:track-s82-vpvnp-cross-field-propagation
S83 | B1\* | 8 | track:track-s83-all-to-all-epistemic-mesh
S84 | B2\* | 8 | track:track-s84-higher-order-k16-mesh
S87 | B1\*, B2\* | 8 | track:track-s87-universal-higher-order-atlas
S89 | S\*, B1\* | 13 | track:track-s89-islamic-heritage-corpus-atlas
S96 | B2\* | 10 | track:track-s96-beyond-lora-and-inkling2-loop
T2_andean_amazonian_nonprose | O\* | 2 | tradition:T2_andean_amazonian_nonprose


## C. Primary numerical exhibits and verbatim locators

Each row links to the original LaTeX. The numerical cells below preserve printed precision and order. Costs in parentheses are USD. Source grouping, annotations, macros and color conventions are retained in the linked originals. [All 12 source files containing tabulations](raw/tex-tables.json) · [108 inline math occurrences](raw/math.json) · [full PDF layout](raw/paper.txt) · [full preprint](raw/paper.pdf).

Table | Original | Contents
---|---|---
1 | [tex/tables/programbench.tex](raw/tex/tables/programbench.tex) | ProgramBench
2 | [tex/tables/swe-sweep.tex](raw/tex/tables/swe-sweep.tex) | SWE-sweep
3 | [tex/tables/terminal-bench.tex](raw/tex/tables/terminal-bench.tex) | Terminal-Bench
4 | [tex/tables/ablation.tex](raw/tex/tables/ablation.tex) | Ablation
5 | [tex/tables/claim-updates.tex](raw/tex/tables/claim-updates.tex) | Claim changes and conflicts
6 | [tex/tables/smat-membership.tex](raw/tex/tables/smat-membership.tex) | Lifecycle
7 | [tex/tables/smat-context.tex](raw/tex/tables/smat-context.tex) | Board
8 | [tex/tables/tb-exclusions.tex](raw/tex/tables/tb-exclusions.tex) | Exclusions
9 | [tex/tables/programbench-75min.tex](raw/tex/tables/programbench-75min.tex) | 75 minutes
10 | [tex/appendix/gromacs.tex](raw/tex/appendix/gromacs.tex) | GROMACS
11 | [tex/appendix/smt-solver.tex](raw/tex/appendix/smt-solver.tex) | SMT
A.1 unnumbered | [tex/appendix/implementation.tex](raw/tex/appendix/implementation.tex) | Initial sizes and caps

### All figures

No interpolation of unlabelled chart points. The vector PDFs preserve labels, plotted traces, uncertainty markers and diagrams.

Number | Original | Text layer
---:|---|---
1 | [tex/figures/smt-teaser.pdf](raw/tex/figures/smt-teaser.pdf) | [plots/smt-teaser.txt](raw/plots/smt-teaser.txt)
2 | [tex/figures/smat-overview.pdf](raw/tex/figures/smat-overview.pdf) | [plots/smat-overview.txt](raw/plots/smat-overview.txt)
3 | [tex/figures/acc-cost.pdf](raw/tex/figures/acc-cost.pdf) | [plots/acc-cost.txt](raw/plots/acc-cost.txt)
4 | [tex/figures/swe-scaling.pdf](raw/tex/figures/swe-scaling.pdf) | [plots/swe-scaling.txt](raw/plots/swe-scaling.txt)
5 | [tex/figures/organization.pdf](raw/tex/figures/organization.pdf) | [plots/organization.txt](raw/plots/organization.txt)
6 | [tex/figures/context.pdf](raw/tex/figures/context.pdf) | [plots/context.txt](raw/plots/context.txt)
7 | [tex/figures/sol-codecs.pdf](raw/tex/figures/sol-codecs.pdf) | [plots/sol-codecs.txt](raw/plots/sol-codecs.txt)
8 | [tex/figures/astra.pdf](raw/tex/figures/astra.pdf) | [plots/astra.txt](raw/plots/astra.txt)
9 | [tex/figures/smt-branches.pdf](raw/tex/figures/smt-branches.pdf) | [plots/smt-branches.txt](raw/plots/smt-branches.txt)
10 | [tex/figures/acc-time.pdf](raw/tex/figures/acc-time.pdf) | [plots/acc-time.txt](raw/plots/acc-time.txt)
11 | [tex/figures/team-size-repositories.pdf](raw/tex/figures/team-size-repositories.pdf) | [plots/team-size-repositories.txt](raw/plots/team-size-repositories.txt)
12 | [tex/figures/team-size-terminal-1.pdf](raw/tex/figures/team-size-terminal-1.pdf) | [plots/team-size-terminal-1.txt](raw/plots/team-size-terminal-1.txt)
13 | [tex/figures/team-size-terminal-2.pdf](raw/tex/figures/team-size-terminal-2.pdf) | [plots/team-size-terminal-2.txt](raw/plots/team-size-terminal-2.txt)
14 | [tex/figures/smt-recruitment.pdf](raw/tex/figures/smt-recruitment.pdf) | [plots/smt-recruitment.txt](raw/plots/smt-recruitment.txt)
15 | [tex/figures/smt-lifetimes.pdf](raw/tex/figures/smt-lifetimes.pdf) | [plots/smt-lifetimes.txt](raw/plots/smt-lifetimes.txt)

### Code, benchmark and evaluation links in the paper

- [github.com/microsoft/SMAT](https://github.com/microsoft/SMAT)
- [programbench.com/extended/](https://programbench.com/extended/)
- [github.com/harbor-framework/terminal-bench/tree/v4.1.0](https://github.com/harbor-framework/terminal-bench/tree/v4.1.0)
- [github.com/FFmpeg/FFmpeg/tree/360a4025fb2582d52d871ea2129d6b659598bb49](https://github.com/FFmpeg/FFmpeg/tree/360a4025fb2582d52d871ea2129d6b659598bb49)
- [github.com/php/php-src/tree/c8912639008a89a195a258fc8cb924b5763c6766](https://github.com/php/php-src/tree/c8912639008a89a195a258fc8cb924b5763c6766)
- [github.com/gromacs/gromacs/tree/665ea4ca703128d057f978d9d2f99871aa816618](https://github.com/gromacs/gromacs/tree/665ea4ca703128d057f978d9d2f99871aa816618)
- [github.com/jgm/pandoc/tree/5caad90fc44669ced0abdd7a890108a995689a90](https://github.com/jgm/pandoc/tree/5caad90fc44669ced0abdd7a890108a995689a90)
- [github.com/universal-ctags/ctags/tree/243595eebc1178ac04695524ee5f8356cc28d480](https://github.com/universal-ctags/ctags/tree/243595eebc1178ac04695524ee5f8356cc28d480)
- [docs.github.com/en/copilot/concepts/agent-capabilities/choosing-and-delegating-agent-work/delegating-and-parallelizing-work-with-agents](https://docs.github.com/en/copilot/concepts/agent-capabilities/choosing-and-delegating-agent-work/delegating-and-parallelizing-work-with-agents)
- [smt-comp.github.io/2026/rules.pdf](https://smt-comp.github.io/2026/rules.pdf)
- [github.com/harbor-framework/terminal-bench/issues/2306](https://github.com/harbor-framework/terminal-bench/issues/2306)
- [github.com/harbor-framework/terminal-bench/issues/2985](https://github.com/harbor-framework/terminal-bench/issues/2985)
- [smt-comp.github.io/2026/results/](https://smt-comp.github.io/2026/results/)
- [zenodo.org/records/20571963](https://zenodo.org/records/20571963)
- [zenodo.org/records/20631919](https://zenodo.org/records/20631919)


### Numerical table cells from the PDF

Caption text and descriptive labels are in the originals. Fixed-width text retains the extracted line order.

**1** · [PDF text L330–349](raw/paper.txt#L330)

```text
                                                                          Hidden test pass rate (%) ↑                                              Overall
Method
                                                 PHP                  Pandoc        Ctags         FFmpeg GROMACS                             Avg.         Cost ($)
Single Agent (24 h)                           49.57 ($204) 73.76 ($201) 79.05 ($230) 15.82 ($154) 40.11 ($239)                              51.66          1,029
Independent parallel agents (16 runs, 3 h each)
Mean@16                       42.50 ($437) 44.89 ($199) 63.74 ($462) 14.91 ($194) 34.41 ($569)                                              40.09
Best@16                       67.19 ($437) 47.43 ($199) 69.44 ($462) 16.21 ($194) 38.74 ($569)                                              47.80          1,861
Union@16                      84.00 ($437) 74.36 ($199) 87.69 ($462) 18.68 ($194) 50.49 ($569)                                              63.04
Orchestrator-led teams (24 h)
Native Subagents              51.42 ($254) 78.04 ($252) 79.23 ($312) 32.03 ($197) 38.49 ($353)                                              55.84          1,368
Decentralized teams (3 h)
Agensh N =4                                   35.96 ($103) 60.55 ($76) 68.73 ($126) 19.27 ($66)                             41.33 ($134)    45.17           504
Agensh N =16                                  83.00 ($469) 74.74 ($313) 82.29 ($301) 18.68 ($307)                           44.57 ($508)    60.65          1,897
Agensh N =32 (3 h)                            86.74 ($582) 80.13 ($741) 83.79 ($456) 25.55 ($638)                           44.49 ($634)    64.14          3,051
Agensh N =32 (within budget)                  83.06 ($405) 74.20 ($177) 83.79 ($456) 22.62 ($132)                           44.49 ($505)    61.63          1,675
SMAT (3 h)                                    90.48 ($370) 85.40 ($368) 88.18 ($288) 52.32 ($536)                           48.87 ($169)    73.05          1,731
SMAT (within budget)                          90.48 ($370) 80.80 ($187) 88.18 ($288) 48.67 ($193)                           48.87 ($169)    71.40          1,207
SMAT vs. Union@16 | SMAT wins on 4 of 5 programs at three hours and within budget.
At 3 hours              ↑ 6.48      ↑ 11.05    ↑ 0.49       ↑ 33.64       ↓ 1.62   ↑ 10.01                                                                 ↓ $130
Within budget           ↑ 6.48      ↑ 6.44     ↑ 0.49       ↑ 29.99       ↓ 1.62   ↑ 8.36                                                                  ↓ $654
```

**2** · [PDF text L408–415](raw/paper.txt#L408)

```text
                                                                           Fix Rate (%) ↑                                       Overall
 Method
                                                             V       pandas Nim             Symfony Rails         Fix Rate (%)       Total Cost ($)
 Union@20                                                5.44         6.58      4.17         2.68        7.86            5.38               154
 Serial ×20                                              7.11        10.09      7.29         6.71       18.57            9.49               155
 Mini-swarm (N = 20)                                    8.79         10.53      5.21          8.72      12.86           9.07                181
 Mini-swarm + compact (N = 20)                          8.79         10.09      6.25         11.41      12.86           9.60                171
 SMAT                                                   10.04        14.47      6.25         13.42      15.00           11.60               232
```

**3** · [PDF text L457–461](raw/paper.txt#L457)

```text
                                      Independent parallel agents              Other decentralized teams                          SMAT gain over
 Metric                                                                                                                SMAT
                                 Mean@k             Vote@k        pass@k             DeLM            Agensh                       Vote@k pass@k
 Avg. Acc. (%) ↑ 57.64 ±1.41 60.12 ±2.73 65.48 ±1.03 52.38 ±1.03                                  58.93 ±4.72         68.45 ±1.03 ↑ 8.33 ↑ 2.98
 Avg. cost ($) ↓             106.12 ±4.41            99.44 ±7.08                                  138.08 ±7.19        92.74 ±2.04    ↓ 12.6%
```

**4** · [PDF text L479–486](raw/paper.txt#L479)

```text
                                            Self-Management                                Pandoc                                            FFmpeg
Method
                                            Structure Context               $187–246              $315–504             $102–132              $242–290      $346–428
Agensh N =32                                     –                –         76.54 ($246)          78.81 ($504)        22.62 ($132)       24.73 ($290)      24.96 ($428)
SMAT w/o Context Mgmt.                           ✓                –         78.50 ($215)          81.32 ($316)        37.59 ($118)       45.45 ($257)      47.35 ($388)
SMAT (full)                                      ✓                ✓         80.80 ($187)          84.14 ($315)        40.61 ($102)       48.77 ($242)      51.07 ($346)
         ∆ from self-managed structure                                       ↑ 1.96                ↑ 2.51              ↑ 14.97               ↑ 20.72        ↑ 22.39
         ∆ from self-managed context                                         ↑ 2.30                ↑ 2.82               ↑ 3.02               ↑ 3.32         ↑ 3.72
```

**5** · [PDF text L602–609](raw/paper.txt#L602)

```text
Metric                                                  PHP            Pandoc                                            Ctags         FFmpeg        GROMACS
SMAT — share of entries changed after posting
All shared notes               4.9%                                        6.4%                                          3.6%           6.7%               2.0%
Task claims                    7.9%                                        9.5%                                          5.0%           4.9%               0.8%
Agensh (N =32) → SMAT
Outdated claim retrievals ↓    99 → 0          39 → 0         232 → 0          17 → 0          97 → 0
PR conflict rate ↓          8.7% → 3.6% 7.5% → 5.5% 6.7% → 4.3% 15.3% → 10.9% 6.4% → 7.9%
Mean fix time ↓             22.3 s → 17.2 s 31.3 s → 16.5 s 21.2 s → 12.7 s 21.3 s → 15.2 s 27.7 s → 33.2 s
```

**A.1** · [PDF text L904–907](raw/paper.txt#L904)

```text
Benchmark                                          Starting team size                             Cumulative cap
ProgramBench                                               4                                                100
SWE-sweep                                                  2                                                32
Terminal-Bench 4.1                                         1                                                 4
```

**8** · [PDF text L946–957](raw/paper.txt#L946)

```text
Reason for exclusion                                              Count                Task ID                                                 Issue
GPU required                                                          3                fp8-rmsnorm-gemm
                                                                                       jax-speedrun-gpu
                                                                                       math-eval-grader
Separate safety review required                                       4                atrx-vep-crispr
                                                                                       formal-crypto
                                                                                       kv-live-surgery
                                                                                       uefi-bootkit
Bug in the downloaded version                                         1                cumulative-layout-shift
Disputed specification or grading                                     2                freecad-spring-clip                                    #2306
                                                                                       photonic-waveguide-routing                             #2985
Total                                                                 10
```

**9** · [PDF text L1007–1012](raw/paper.txt#L1007)

```text
                                                                      Hidden test pass rate (%) ↑                                  Overall
 Method                              Time
                                                  PHP             Pandoc           Ctags         FFmpeg GROMACS                 Avg.     Cost ($)
 Single Agent                        24 h 49.57 ($204) 73.76 ($201) 79.05 ($230) 15.82 ($154) 40.11 ($239)                      51.66        1,029
 Native Subagents                    24 h 51.42 ($254) 78.04 ($252) 79.23 ($312) 32.03 ($197) 38.49 ($353)                      55.84        1,368
 SMAT                               75 min 84.20 ($174) 79.84 ($150) 85.65 ($180) 48.67 ($193) 40.52 ($69)                      67.78         765
```

**10** · [PDF text L1027–1031](raw/paper.txt#L1027)

```text
                                        Test outcome                         Minute 150       Minute 165
                                        Command not implemented                         25                0
                                        Unsupported input version                      501              526
                                        Other failures                                 105              105
                                        Tests passed                                   603              603
```

**11** · [PDF text L1243–1249](raw/paper.txt#L1243)

```text
                                                   Our machine (10 s)        Official winner vs. local SMAT
Track                 Solver           Inputs     Winner         SMAT       Winner (1,200 s)      SMAT (10 s)
Single Query          cvc5            45,821     26.1933       48.9372               40.3731           48.9372
Unsat Core            cvc5            27,728     15.5727       50.4600               26.3034           50.4600
Model Validation      cvc5            19,094     21.7960       36.6176               28.2627           36.6176
Parallel              Bitwuzllob     52 / 400     0.0006        0.6099                0.6498            3.3707
Incremental           cvc5            10,725     10.8326       17.1723               40.3808           17.1723
```

### OpenStriker exhibits

[Report](raw/os/REPORT.md) · [full metrics](raw/os/data/december_2026_metrics.json) · [catalog](raw/catalog.json) · [citations and limits](raw/os/docs/CITATIONS_DEC_2026.md). All numerical tables below refer to the authors’ audit.

```text
| Dimension | Verified Metric | How It Was Measured |
|---|---|---|
| **Sprint Window** | **29 calendar days** (`2026-11-26` to `2026-12-24`) | Live `research-catalog.json` timestamps |
| **Unique Problems Attempted** | **4,316** (`2,357` proof/research stage, `9,032` tracked runs) | Primary SQLite, director, receipt, and wave ledgers |
| **Total Published Results** | **857** (`847` with Zenodo DOI, `689` unique DOIs) | Live `research-catalog.json` |
| **Major Breakthroughs / Selected Highlights** | **68 Majors** / **15 Selected Highlights** (`10/15` Lean 4) | Hard-capped via `gates/catalog_hygiene.py` |
| **Total Verification Code** | **1,564,243 LOC** (`1.56M` physical lines, including blanks, comments, and embedded certificate data) | `gates/corpus_scanner.py` across `362` dirs |
| **Pure-Kernel Lean 4 Corpus** | **742,487 LOC** (`1,098` files, `82` projects, `36,839` decls) | `gates/corpus_scanner.py` |
| **Lean 4 Escape Hatches (`sorry` / `native_decide`)** | **0** code violations across `742,487` LOC (source scan; also `0` `decide +native` and `bv_decide`) | `gates/lean4/scan_lean_bans.py` |
| **Python & C/C++ Verification Code** | **764,707 LOC** Python (`1,174` files) + **57,049 LOC** C/C++ (`245` files) | `gates/corpus_scanner.py` |
| **Compiled Manuscripts** | **411 PDFs**, **3,458 total pages** (`8.4` pp avg, `34` pp max, `113.2 MiB`) | `pdfinfo` via `gates/corpus_scanner.py` |
| **Human-Auditable Statement Cards** | **58** `STATEMENT_CHECK.md` files (`< 60` lines each) | `gates/corpus_scanner.py` |
| **Formal Adversarial Verdicts Logged** | **115** (`106` passed, `9` explicit withholds/prior-art holds) | Verdict ledger (`92.2%` pass, `7.8%` kill) |
| **External Citations, Reuse & Reach (25 Dec 2026)** | **53+** independent citing works (`38` author groups, `7` arXiv preprints, none peer-reviewed yet), **15+** Wolfram MathWorld entries (`19` cites), **44** Palomar Registry entries, **1** joint arXiv (`2612.27195`), **5** journal submissions under review (none accepted yet), merged PRs in `google-deepmind/formal-conjectures` & `tejstead/heilbronn-site`, **702** Zenodo works (**20,184** views / **34,344** downloads) | Live-verified Dec 25, 2026 across Zenodo API, OpenAlex, arXiv, MathWorld, and GitHub |
| **Orchestration & Storage Telemetry** | **274** subagents, **32,000** transcript events, **145** audits, **1,704.3 GiB (`1.83 TB`)** reclaimed via `fstrim` | Execution logs & 65 automated hygiene runs |
```

```text
| Category | Breakdown |
|---|---|
| **Domain (`857`)** | Mathematics `741` (`86.5%`) · Computer Science `59` (`6.9%`) · Physics `38` (`4.4%`) · Biology `19` (`2.2%`) |
| **Impact Tier (`857`)** | Major Breakthrough `68` (`7.9%`, incl. `15` Selected Highlights) · Flagship `120` (`14.0%`) · Standard `91` (`10.6%`) · Note `578` (`67.4%`) |
| **Outcome (`857`)** | Partial Progress `458` (`53.4%`) · Full Resolution `204` (`23.8%`) · Disproof `195` (`22.8%`) |
| **Verification (`857`)** | Lean 4 Verified `547` (`63.8%`: `477` factory-era Lean formalizations archived in `solved-problems` outside `research/` + `70` standalone paper formalizations across `82` Lean dirs in `research/`, `58` with `STATEMENT_CHECK.md` cards) · Cross-Family Checked `296` (`34.5%`) · Tri-Family Audited `14` (`1.6%`) |
| **Problem Source (`857`)** | MathOverflow `428` (`49.9%`) · Open-Problem Literature `283` (`33.0%`) · arXiv `122` (`14.2%`) · OEIS `13` (`1.5%`) · Other `6` (`0.7%`) · Erdos Problems `5` (`0.6%`) |
| **Majors by Domain (`68`)** | Mathematics `34` (`50.0%`) · Computer Science `20` (`29.4%`) · Physics `9` (`13.2%`) · Biology `5` (`7.4%`) |
| **Majors by Outcome (`68`)** | Partial Progress `53` (`77.9%`) · Full Resolution `12` (`17.6%`) · Disproof `3` (`4.4%`) |
| **Majors by Verification (`68`)** | Cross-Family `49` (`72.1%`) · Lean 4 `17` (`25.0%`) · Tri-Family `2` (`2.9%`) |
```

```text
| Era | Dates (UTC) | Unique Attempted (Proof-Stage) | Problems Published (Hit Rate) | Cohort Majors (Cohort CVR) | Live Catalog Pub / Maj (Live Major CVR) |
|---|---|---:|---:|---:|---:|
| **v1** | Nov 26-29 | 36 (36) | 23 (63.9%) | 0 (0.0%) | 42 / 0 (0.0%) |
| **v2** | Nov 30-Dec 3 | 3,107 (1,178) | 331 (10.7%) | 0 (0.0%) | 333 / 0 (0.0%) |
| **v3** | Dec 4-6 | 799 (769) | 161 (20.2%) | 0 (0.0%) | 205 / 0 (0.0%) |
| **v4** | Dec 7-14 | 232 (232) | 157 (67.7%) | 5 (2.2%) | 158 / 3 (1.3%) |
| **v5** | Dec 15-24 | 142 (142) | 111 (78.2%) | 63 (44.4%) | 119 / 65 (45.8%) |
| **Total** | **29 days** | **4,316 (2,357)** | **783 (18.1%)** | **68 (1.6%)** | **857 / 68 (1.6%)** |
```

```text
| Verdict Outcome | Count | Share | Meaning |
|---|---:|---:|---|
| `CERTIFIED_PASS` | 81 | 70.4% | Independent replay & adversarial review passed cleanly |
| `no_gap` | 24 | 20.9% | Blind theorem-by-theorem audit found zero gaps |
| `CERTIFIED_PASS_AFTER_MINOR_FIX` | 1 | 0.9% | Passed after patching an audit-identified defect |
| `HOLD_PRIOR_ART` | 4 | 3.5% | Killed before publication due to prior art uncovered by auditor |
| `WITHHELD_NO_NEW_UNIVERSAL_RECORD` | 2 | 1.7% | Cleanly verified partial work withheld because no universal record fell |
| `WITHHELD_NO_NEW_RECORD` | 2 | 1.7% | Withheld against live optimization benchmarks (`teorth/optimizationproblems`, etc.) |
| `WITHHELD_TINY_DELTA` | 1 | 0.9% | Mathematically clean but improvement delta too minor to publish |
| **Total Formal Verdicts** | **115** | **100.0%** | **106 passed (`92.2%`), 9 withheld (`7.8%`)** |
```

```text
| External Outcome (Anonymized Aggregate) | Count |
|---|---:|
| Active human researcher co-authorships (incl. public [`arXiv:2612.27195`](https://arxiv.org/abs/2612.27195)) | **2** |
| Independent citing works live-verified Dec 25, 2026 (`38` author groups; `7` arXiv preprints, `41` Zenodo preprints, `3` software deposits, `2` datasets; **0 peer-reviewed yet**) | **53+** |
| Wolfram MathWorld editorial citations (15/15 entries live-verified Dec 25, 2026; editorial listing is not peer review) | **15+ entries / 19 cites** |
| External repository reuse PRs merged (`google-deepmind/formal-conjectures#9281`, `tejstead/heilbronn-site#434` & `#493`) | **3 merged PRs** |
| Zenodo public account totals (owner `2045934`, `702` works / `1,586` versions; raw event counters can include automated traffic) | **20,184 views / 34,344 downloads** |
| Explicit publish green lights or specialist confirmation of Lean 4 statement accuracy | **4** |
| Substantive specialist exchanges (technical feedback, venue advice, obstruction proofs, new leads) | **17+** |
| Submissions under review at peer-reviewed journals, none accepted yet (plus 2 scope/backlog desk-rejects, 0 math objections) | **5** |
| Fastest specialist reply confirming publishability | **25 min** |
| arXiv endorsement unlocked (`math.OC`) | **1** |
| Permanent [Palomar Registry](https://palomar-registry.org/?q=Correia) entries (`23` self-withdrawn) | **44** |
| Polite acknowledgments or deferred reading | **10** |
| Critical / negative reactions | **1** |
```

### Exact mathematical statements from the examples

[os/examples/sample_paper.tex](raw/os/examples/sample_paper.tex)

```tex
\begin{theorem}\label{thm:square-diff}
For every integer $n \ge 0$, we have $(n + 1)^2 - n^2 = 2n + 1$.
\end{theorem}

\begin{proof}
Expanding the binomial square directly gives $(n + 1)^2 - n^2 = (n^2 + 2n + 1) - n^2 = 2n + 1$, as in~\cite{HardyWright}.
\end{proof}
```

[os/examples/worked_lp_dual_certificate/paper.tex](raw/os/examples/worked_lp_dual_certificate/paper.tex)

```tex
Let $A \in \{0,1\}^{5 \times 5}$ be the vertex-edge incidence matrix of the 5-cycle $C_5$ with edges $(0,1),(1,2),(2,3),(3,4),(4,0)$ and edge weight vector $c = (7, 5, 6, 5, 8)^\top$. Consider the weighted fractional matching linear program
\[
\nu_f(C_5, c) \;=\; \max \bigl\{ c^\top x : A x \le \mathbf{1},\; x \ge 0 \bigr\}.
\]

\begin{theorem}\label{thm:c5-opt}
With the edge weights $c = (7, 5, 6, 5, 8)^\top$, the exact weighted fractional matching value is $\nu_f(C_5, c) = 31/2$.
\end{theorem}

\begin{proof}
Set the primal vector $x = (1/2, 1/2, 1/2, 1/2, 1/2)^\top \ge 0$. Every vertex has degree $2$, so $(A x)_i = 1 \le 1$ for all $i \in \{0,1,2,3,4\}$, establishing the lower bound
\[
\nu_f(C_5, c) \;\ge\; c^\top x \;=\; \frac{7 + 5 + 6 + 5 + 8}{2} \;=\; \frac{31}{2}.
\]
For the matching upper bound, set the dual vector $y = (11/2, 3/2, 7/2, 5/2, 5/2)^\top \ge 0$. Direct rational addition confirms $(A^\top y)_j = c_j$ on every edge:
\[
\frac{11}{2}+\frac{3}{2}=7,\quad
\frac{3}{2}+\frac{7}{2}=5,\quad
\frac{7}{2}+\frac{5}{2}=6,\quad
\frac{5}{2}+\frac{5}{2}=5,\quad
\frac{5}{2}+\frac{11}{2}=8.
\]
By weak linear programming duality, every feasible primal vector $x$ satisfies
\[
c^\top x \;\le\; y^\top A x \;\le\; \mathbf{1}^\top y \;=\; \frac{11 + 3 + 7 + 5 + 5}{2} \;=\; \frac{31}{2}.
\]
Combining both inequalities gives $\nu_f(C_5, c) = 31/2$.
\end{proof}
```

### Replay records

[verify.log](raw/verify.log)

```text
Git blobs match 103 tree f6fab570c146e06c37b49d0d09423c7881f9dc4d
case-positive.json 0 VERIFIED EXACT OPTIMUM: 31/2 (primal == dual == 31/2, gap = 0)
case-string.json 1 FAIL: Optimum mismatch: primal=31/2, dual=31/2, claimed=155000000000000001/10000000000000000
case-decimal.json 0 VERIFIED EXACT OPTIMUM: 31/2 (primal == dual == 31/2, gap = 0)
case-other_objective.json 0 VERIFIED EXACT OPTIMUM: 33/2 (primal == dual == 33/2, gap = 0)
Decimal exact difference 1/10000000000000000
C5 radius 59/100 32 corners min y 1/40 best edge pair excess at critical direction -1/40
C5 radius 3/5 32 corners min y 0 best edge pair excess at critical direction 0
C5 radius 61/100 32 corners min y -1/40 best edge pair excess at critical direction 1/40
odd cycle 3 27 cases
odd cycle 5 243 cases
odd cycle 7 2187 cases
odd cycle 9 19683 cases
Terminal 68.45 [(38, 38, 39)]
Terminal 65.48 [(36, 37, 37)]
two-sided exact McNemar sensitivity 54 1/16 14286509791787406113591300129743/20282409603651670423947251286016 0.7043793154248914
hypergeometric cases 16 272
hypergeometric cases 20 420
ProgramBench 3h / within vs Union, pp excluding FFmpeg
5003/500 1639/400
2089/250 1179/400
SMT full set 103768 matched set 103420
Catalog 857 68 15 847 689
857 domain {'physics': 38, 'biology': 19, 'math': 741, 'cs': 59} diff []
68 domain {'physics': 9, 'biology': 5, 'math': 34, 'cs': 20} diff []
857 impact {'major': 68, 'flagship': 120, 'standard': 91, 'note': 578} diff []
857 outcome {'disproof': 195, 'partial_progress': 458, 'full_resolution': 204} diff []
68 outcome {'disproof': 3, 'partial_progress': 53, 'full_resolution': 12} diff []
857 source {'literature': 283, 'arxiv': 122, 'mathoverflow': 428, 'other': 6, 'oeis': 13, 'erdos': 5} diff []
68 source {'literature': 66, 'arxiv': 2} diff []
857 verification {'lean4': 547, 'cross_family': 296, 'tri_family': 14} diff []
68 verification {'lean4': 17, 'cross_family': 49, 'tri_family': 2} diff []
857 published_at {'2026-12-12': 7, '2026-12-24': 10, '2026-12-19': 17, '2026-12-18': 10, '2026-12-15': 20, '2026-12-16': 53, '2026-12-17': 9, '2026-12-11': 12, '2026-12-10': 12, '2026-12-09': 59, '2026-12-08': 58, '2026-11-29': 20, '2026-11-28': 16, '2026-11-26': 3, '2026-12-07': 10, '2026-12-05': 84, '2026-12-06': 4, '2026-12-04': 117, '2026-12-03': 323, '2026-11-30': 10, '2026-11-27': 3} diff []
68 published_at {'2026-12-12': 3, '2026-12-24': 4, '2026-12-19': 17, '2026-12-18': 10, '2026-12-15': 1, '2026-12-16': 27, '2026-12-17': 6} diff []
by era
v1 Counter({'note': 38, 'flagship': 4})
v2 Counter({'note': 333})
v3 Counter({'note': 196, 'standard': 8, 'flagship': 1})
v4 Counter({'standard': 81, 'flagship': 63, 'note': 11, 'major': 3})
v5 Counter({'major': 65, 'flagship': 52, 'standard': 2})
through 2026-12-03 Counter({'note': 371, 'flagship': 4})
through 2026-12-11 Counter({'note': 577, 'standard': 88, 'flagship': 66})
all problems with publication sum 783
783 4316 18.1418
857 4316 19.8563
783 2357 33.2202
857 2357 36.3598
majors 68 unique DOI
PASS
```

[transfers.log](raw/transfers.log)

```text
Sparse occupancy work histogram {12: 8, 16: 1904, 20: 16128, 24: 17920} dense cost 40
8-bit union pairs 65536
count deltas 4096 multiplicity vs distinct 2 1
C5 paired relabels 120 unpaired zero 2 max L1 14
tree checksum single detected 10 offsetting ordered pairs missed 40
schedule RWC would commit stale True compare version rejects True
schedule RCW would commit stale False compare version rejects False
schedule WRC would commit stale False compare version rejects False
corner 4/5 4/5 L2 squared 32/25 Linf 4/5
corner 4/5 0 L2 squared 16/25 Linf 4/5
PASS
```

[bounds.log](raw/bounds.log)

```text
1 pairs 23409 original invalid 19376 nonnegative invalid 0 four-corner invalid 0
3 pairs 23409 original invalid 19202 nonnegative invalid 0 four-corner invalid 0
16 pairs 23409 original invalid 16771 nonnegative invalid 0 four-corner invalid 0
1208925819614629174706176 pairs 23409 original invalid 12096 nonnegative invalid 0 four-corner invalid 0
[-S,S] squared as independent intervals, S=16 (-16, 16)
log nested finite comparisons 792
t=-1/4 first 3 sums -1/4 -9/32 -55/192
local exp remainder bound 1/2036887828360895397888000
PASS
```
