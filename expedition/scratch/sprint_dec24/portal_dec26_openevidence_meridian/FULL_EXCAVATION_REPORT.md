# OpenEvidence public code · what a map, a score and a check mark can establish

**Snapshot:** 2026-12-26 Central, around 02:28 UTC on Dec 27. [MERIDIAN 0.24.0](https://github.com/openevidence/meridian/tree/6ec58e6878096b4f0f9e2225643f21d25f6c5c4e) · Git tree `b383635ed11630681f82526f5d0c0b1cebd43036` · [public organization](https://github.com/orgs/openevidence/repositories).

**Decision.** Repair the measurement harness first. On an unchanged 128-point cloud translated by 10,000, the benchmark reported Recall@15 of **0.153646**. Direct binary64 distances gave **1.0**. Even a perfect score would answer only a question about geometry. The highest-impact opportunity is to make every displayed evidence claim traceable to an independently checked statement with scope, omissions and abstentions intact.

The public portfolio contains 23 original projects and five forks. MERIDIAN is **Multi-Scale Particle-Mesh Manifold Embedding**, distributed as `meridian-embed`, MIT, Python ≥3.10. It maps tabular or single-cell observations to coordinates. PANBIOTA wraps analysis packages. Orrery explores atlases. A mobile Markdown fork renders citation chips and checked text. I found no public end-to-end medical literature retriever, evidence-entailment checker, clinical answer model or patient-outcome validation in these trees. No production integration between the renderer and MERIDIAN is established.

**Reading guide.** §§1–3 give the audit trail, implementation and benchmark provenance. §4 contains CPU counterexamples and upstream work. §5 covers every sibling. §§6–8 give the transfer tests, why-peel and routed strikes. Appendices A–C pin every repository, nondefault head, PR, issue, MERIDIAN file and the extracted bibliography. The file ledger links to the exact text so code and long descriptions can be inspected in context.

## 1 · Evidence boundary and reproducibility

- **Inventory.** Ran `gh repo list openevidence --limit 100 --json name,description,isPrivate,stargazerCount,pushedAt,url` with a false-only jq filter, then added parent, fork and branch metadata. Matched the 28 names to a public-only GitHub GraphQL connection with totalCount 28. Checked every nested count against returned nodes, every head against Git, and every default SHA against its checkout. The live API supplier takes precedence over a stale web listing. 73 heads = 26 main + 2 master + 45 other. **47 literal non-main heads**, 41 open PRs (35 original, 6 fork), 16 open non-PR issues. MERIDIAN has one main, zero open PRs, two open issues. No cross-repo atomic timestamp is implied.
- **Harvest.** All 28 public repos cloned beneath `/tmp/excavate_openevidence/`. Fetched full MERIDIAN history (53 reachable commits) and fork histories for merge-base comparisons. Other originals are tip snapshots. Scanned all 3,612 tracked default-tree paths, read file contents for hashing/text extraction, parsed every MERIDIAN Python AST including tests, extracted local PDF text and compared branch trees. Retrieved open bodies and paginated PR-file records. Source locators below use the pinned default in A. MERIDIAN module names are relative to `src/meridian/`. No issue, comment, PR or package was published.
- **Limits.** This is a source-indexed audit with targeted semantic review and executable probes. It does not certify line-by-line understanding of 1.25 million extracted lines, reproduce every chart, archive verbatim repositories, or independently validate every PR. Titles and short identifiers retain original wording. Full bodies and code are linked. Sensitive biological workflows are covered at the level of public identity, evidence quality and limitations. Operational reconstruction and improvement of high-risk biological pipelines are outside this report.
- **Link discipline.** Followed local paper references, normalized split DOI/arXiv identifiers, extracted selected public paper, blog and spec URLs from documentation and discussions, and followed matching citation/spec anchors one further hop. Used visited sets, explicit revision URLs, bounded public requests, no logins to content sites or challenge bypass. Sixteen bundled paper PDFs, 471 distinct DOI lookups matched in Crossref/DataCite after repairing wrapped lines, 41 other seeds and 34 additional URLs. Five seed requests failed (three DNS failures, two 404s). The Claude artifact and SciBoard returned page shells, insufficient to verify their content. The HTML pass is bounded to recognizable patterns and hosts, excludes archive mirrors, security topics, arbitrary navigation, media and data downloads, and is not an exhaustive crawl of unlinked references or all branches. See C.
- **Evidence classes.** “Reported” means the cited upstream document or issue. “Observed” means this CPU run or directly read code. “Derived” means a calculation under stated assumptions. “Proposed” means no validation yet. A registry match, a passing suite, or a generated graph tag cannot upgrade one class to another.

## 2 · MERIDIAN from inputs to a saved reference

### 2.1 Route selection is part of the algorithm

The [bundled paper](https://github.com/openevidence/meridian/blob/6ec58e6878096b4f0f9e2225643f21d25f6c5c4e/paper/MERIDIAN.pdf) §5 identifies **v0.3.0**. Its §2 describes fuzzy attraction, coercive tail, softened particle mesh, landmark Cauchy KL, heat-kernel virial, two-reading novelty and a >250k atlas. Release history changes the default. v0.18 brought full rows, v0.19–20 reworked new-row search, v0.21 unified 2-D, v0.22 added streaming, v0.22.1 thread determinism, v0.23 rank refinement and v0.24 native arrays. See [changelog](https://github.com/openevidence/meridian/blob/6ec58e6878096b4f0f9e2225643f21d25f6c5c4e/CHANGELOG.md). Applying the old paper's equations to all current calls would misdescribe both objective and costs.

|Decision|Actual behavior and locator|
|---|---|
|Inputs|Default k=15, dimension 2, seed 42, atlas_size=200,000, n_ivf=1,024, n_probe=32, gamma_macro=1, compression=0, init=pca, n_epochs=700. Reject invalid dimensions, require ≥4 ordinary observations. Zero features yield an explicit empty latent. Dense, sparse and backed inputs have distinct preparation paths. `meridian.py:947–999,1028–1050,1173–1192`, `anndata.py:10–135`.|
|Metric|Euclidean centers features and applies a common scale. Cosine normalizes rows, correlation centers each row first. Precomputed square distances or sparse graph use masked neighbors, normalized distances and separate rectangular query parsing. Zero-edge queries have zero support. No precomputed incremental fit. `_metrics.py:114–343,379–707`, `_sparse_graph.py:9`, `_incremental.py:1413–1419`.|
|Every-row path|Try 2-D without core or compression, 4k≤256. CPU or CUDA, subject to memory and crowding. A CUDA device lacking the required driver path can fall back to CPU. GPU pressure can trigger host-backed whole rows. `meridian.py:1051–1172`.|
|Other routes|If unsuitable, direct reference up to the atlas threshold, sampled landmarks plus projection above it. Precomputed dispatches directly. `fit_route_['rows']=='all'` alone also covers direct reference. Record reason, streamed flag and actual reference length. 3-D uses trilinear FFT, higher dimensions have random Fourier features. `_nd.py:128,166,450`.|
|Native runtime|Linux auto/CUDA, compatible options, compute capability ≥8 and usable kernels. `_arrays.py:17–110` scopes array dispatch and converts state on fallback. Torch and Numba remain dependencies in `pyproject.toml:31–47`. A native invocation can avoid importing either.|

The README says zero **dataset-specific** tuning. It exposes parameters and acknowledges nine open statistical constants. [Design notes](https://github.com/openevidence/meridian/blob/6ec58e6878096b4f0f9e2225643f21d25f6c5c4e/docs/design-constants.md) §§1–5 also cover legacy optimizer choices. The count is an author classification. The code has further algorithmic schedules and hardware cutoffs.

### 2.2 Neighbors, graph mass and the macro metric

1. **Search.** `meridian.py:1373–1458`, `_graph_cuda.py:451–505` reorder by list with stable sort and map results back. Probe own list then nearby centers. Start at 17 lists, expand goal to 2g−1. Stop when reduction in mean neighbor distance ≤ current mean / shell width, or exhaust lists. Missing slots get a repair search. A mean stopping criterion cannot bound worst-row miss rate. `_screen.py:1–8,67–86,764–813` uses byte enclosures, rounded error bounds, kth witness and direct double differences for survivors. Overflow retries smaller jobs. Exactness is conditional on the probed lists. `_list_search.py` and `_tickets.py` implement list scans and team-restricted candidates with different ordering rules.
2. **Affinities.** For a complete shell up to 4k, first solve a Gaussian entropy target 2k and normalize the profile in ℓ₂. Use shared-neighbor overlap S to divide row-scaled distances by max(S,10⁻⁶)^(1/4). Combine 2/3 Gaussian at target 3k and 1/3 normalized sharp weights on the first k. Finite shells constrain entropy. Pack, symmetrize, represent missing reverse links separately. `_graph_cuda.py:508–588`, `primitives.py:370,461,544,596`, `_calibrate_cuda.py`. The 50/50 comment in the fit function is stale for this route. Storage losslessness for IDs does not imply unrounded affinities.
3. **Coarse support.** Density-tempered seeding, soft membership B over up to four patches, intrinsic dimension from local distance ratios, empirical patch mass and within-patch variance. `primitives.py:15,104,197`, `meridian.py:123,1460–1522`. For normalized membership weights w, centroid z and v=Σw‖x−z‖², Σw‖u−x‖²=‖u−z‖²+v by cancellation of the centered cross term. `_population.py:1–34` uses the identity and has exact-sort versus histogram CDF paths. `_macro.py:63–148` uses weighted medians and pair ranks mapped to a ball-distance law. The moment identity is exact in real arithmetic. Rank blending is a modeling choice.
4. **Unrolling.** `geodesic.py:685–688,789–887,912,1000` uses mutual patch conductance, effective degree (Σc)²/Σc² and component-level topology, spectrum, thickness and chart error. The blend includes a=√max(0,1−(e_chart+e_edge+e_thick+e_1d)/max(e_bend,10⁻¹²)). Preserve ambient cross-component distances. A rule for accepting an approximate chart cannot certify intrinsic flatness from finite samples.
5. **Scaffold.** Double-center squared distances with masses, solve weighted rank-two Gram approximation by eigendecomposition or accelerated factor descent (16 power steps, ≥160 iterations, learning rate .18, momentum .85). `primitives.py:718–816`, `meridian.py:1523–1615`. Every-row relative stress uses Wᵢⱼ=mᵢmⱼ/Dᵢⱼ², inverse graph Laplacian on the centered subspace, alignment of whole initial charts and up to 200 majorizations. `_allrows.py:80–142`. This is distinct from the direct branch's 40-step sheet refinement.

### 2.3 Forces and projection

- **Every-row objective.** Patch-normalized Cauchy neighbor KL, coarser KL terms and global distance-order correlation. With q=1/(1+r²), the scale controller tracks the typical Σq², anneals log occupancy toward log max(k/2,1), then settles. A fourfold stage is nominally n_epochs/14. `_allrows.py:1–36,268–344` uses learning rate max(N/12,1), momentum .8, adaptive gains, global weights 4.8/1.5. It budgets pull and global work against outward push, uses remaining pressure on links at matching scale, and clamps log growth to ±.5. `_far_links.py:12–15`, `_scales.py:11–34`, `_moves.py:1–13` provide wider random-team links, passed scales and discrete piece trials. No monotonicity proof for the composite schedule follows from accepting individual improving moves.
- **Repulsion.** `_repulsion_cuda.py:1–24` separates short-range direct interactions from long-range mesh work. CPU Gaussian split, direct radius four spacings, fringe and exact no-mesh cases. CUDA compact C⁵ split, six spacings, eighth-order Padé differentiation, spline deposit, Parseval combination. For fixed mesh width G, transform work has order G² log G, in addition to deposition, interpolation, correction and fringe work. Pair crowding and large candidate lists can dominate. A mesh approximation to all pairs is different from explicit evaluation of every distance.
- **Final ranking.** `_ranks.py:1–18,206–230,252–307` uses the smooth surrogate I_{1/(1+u)}(s,s) for normalized squared distance u, motivated by ratios of local Gamma areas. At s=1 this is Cauchy. Default large-N sizes are 1,2,4,8,15,30,60. Selected outer ranks approximate larger discs. Refresh map neighbors with `_map_tree.py`, attract desired rows, oppose radius collapse, add entropy weight .001. Local homogeneity and independence are assumptions. Improving this surrogate cannot guarantee exact ordering everywhere.
- **Direct and sampled.** `meridian.py:266–943,1833–1850`, `primitives.py:853` retain exaggerated then ordinary optimization, tail, mesh and macro gradients. `megascale.py:21–152,202–256` estimates codebook counts, samples by exponential clocks, reweights selected rows and projects. `_charts.py:55,290,308,383` and `_charts_cuda.py` refine overlapping Morton charts. `_atlas.py:185–305` builds routes and log-domain marginal scalings with up to 30 iterations, tolerance 10⁻⁴, and damping CV₀/(1+CV₀) from inbound occupancy. Disconnected support can preclude requested marginals. Check residuals before claiming balance.
- **Queries.** `meridian.py:2082–2251`, `ood.py:243,377–499`, `_place.py:1–16,221–273` separate landmark placement from placement on a finished map. The latter scores reverse reach via ½ erfc(√k log u/2), discounts hubs by [k/(k+Nⱼ)]^.85 and weights inverse squared distances. A local ridge chart uses up to 2k map neighbors with radius taper and shrinkage, blending toward a near-copy by exp(−k d²/s²). Empty graph queries may share the same open point. Distortion KL, local Jacobian norm and log anisotropy describe the computed projection. A zero placeholder for missing distortion inputs is not measured zero error.
- **Novelty.** `ood.py:11–162` fits reference mean neighbor radius d, outer-shell-tapered neighboring mean s, then adds robust z-scores of log s and log(d/s). Median absolute deviations use factor 1.4826 with floor 10⁻⁶. Relative taper width .001, nearly flat shells revert to uniform. For score t, m references, r scores strictly below t and k valid neighbors, support is 1−(r/m)^k. Empty support is forced to zero. All ties give one. This is an empirical score, with no patient-level interpretation.
- **Append.** `_incremental.py:77–110,271–464,478–563,699,1254–1447` merges reference and within-batch candidates, freezes old positions by default, relaxes new rows against cached or full repulsion, re-places and joins, updates calibration and stable list permutations. Optional joint updates move prior rows. Landmark capping can change the search index. `meridian.py:2291–2357` serializes host state with protocol 5, excludes device cache and migrates old state. Coordinate immobility is independent of future scores, future retrieval or equality to a joint refit.

### 2.4 Systems and trust boundary

The every-row kernels have CPU twins in `_kernels_cpu.py:1–32`, deterministic linear algebra in `_cpu.py`, compiled dispatch through `_opt_cuda.py` and `_cuda.py`. `_affine.py:1–6` retains half storage only when raw values round-trip, subtracts and scales in double, rounds once. `_apart.py` differences first. `_edge_storage.py:1–8` stores low bits with affinity and prefix-indexed exceptions. `_patch_reduce.py` shares weights between forward and transpose. `_target_builder.py` and `_targets_cuda.py` reduce row-patch terms in bounded tiles. `_stream.py:1–9` double-buffers registered host rows while positions, offsets, accumulators and mesh stay resident.

In `_native/`, ffi/driver/runtime own ABI, streams and allocation, buffer/region/numeric handle views, graph/commands record steps, kernels enumerates build units. api/ops/element/index/order/select/rows/reduce/sampling provide array semantics. products/linear/krylov/fourier provide matrix, spectral and cuFFT operations. `_native/graph.py:1–7` distinguishes the executed warm step from capture and replay. See B for each file. Publish workflow builds CUDA images via `packaging/build_cuda.py`. CI uses Python 3.12, builds distributions, checks metadata and runs pytest on Ubuntu. Neither CI nor this CPU audit certifies device rounding, driver compatibility, allocator lifetime or benchmark VRAM.

## 3 · What the benchmark evidence measures

All numbers here are **reported**, unless marked observed in §4. Host peak, device allocation, cold wall, warm wall and statistical quality have different denominators. See the [pinned results](https://github.com/openevidence/meridian/blob/6ec58e6878096b4f0f9e2225643f21d25f6c5c4e/README.md#L51-L211).

|Version and source|Result|Boundary or cost|
|---|---|---|
|Paper §§3.1–3.6, v0.3.0|12/12 Recall@15 wins vs UMAP, median +.066. Global rank 11/12, +.181 median. Sheet battery 49/50, 0/24 control false positives. 100M×48 H100 31.8–38.5 s, 4.82 GB allocated.|Eight development, four held out. The 100M result used the historical atlas. Zero errors above a 5%-of-width threshold is weaker than zero coordinate changes.|
|0.21→0.22, README.md:121–149,188–202|71 sets, 3 seeds, 0.22 mean overall rank 3.5536, Recall@15 .4828, global Spearman .7630. Eight-core 1.26M immune Euclidean .1276→.1262 recall, 428.6→392.1 s.|Some comparator rows are published single seeds. Immune timing here has one seed. 0/30 long-shape cuts covers ten families.|
|17.77M Census, README.md:138,204|L4 host streaming .0500→.1582 recall, global .7482→.7453.|54.6→776.5 s, host 8.6→37.1 GiB, VRAM 2→11.7 GiB. Recall on 3,000 queries vs all rows.|
|0.23, README.md:72–92,179–186|20 blind cohorts, 5/9 author-designated strict firsts. Fit Trust@15 .9602, recall .3647. Transform .3384→.3712. Frozen within-batch .3044.|Sealed mean fit 1.50→1.75 s. Gaussian transform radial KS .017→.111. No per-cohort sealed replay here.|
|0.23→0.24, README.md:51–70|Fresh L4 10k×50 VmHWM 4,788.1→458.5 MiB, cold fit 10.490→2.288 s, transform .981→.029 s. With Torch absent 423.9 MiB. H100 brain warm 6.461→4.802 s, Atlas607 86.708→67.158 s.|10k warm 1.024→1.236 s. Open-20 slower on 19/20 repeated fits. Without cuBLAS wide repeat transform .044→.474 s. Open-20 R1 .7912→.7911, R15 .6550→.6544, global .7854→.7857. Host savings do not establish faster steady service.|

### Six executable harnesses

|Path under benchmarks/|Estimator and interpretation|
|---|---|
|`metrics.py:12–114,116–260`|Probe ≤3,000 rows against full reference. T=1−2Σmax(rank_X−k,0)/(P k(2N−3k−1)) over Y neighbors, continuity exchanges X,Y. Recall is intersection/k. R100 uses min(100,N−1). 50k sampled ordered pairs discard self-pairs. Orthogonal Procrustes fits rotation/reflection and scale on ≤20k. Label purity, silhouette, centroid scores, OOS 2k probes, 30k cross pairs, optional AUROC. Strict rank and arbitrary top-k ties can disagree.|
|`ablation.py:29–105`|Default, γ=0, core=True, geodesic off. Class pieces ignore components <2% and connect within 4× median 15th radius. Sheet score is absolute rank correlation with first PC. Core changes route, confounding a one-factor interpretation.|
|`cpu_timing.py:21–48`|Set thread pools before imports, warm fresh models on 10k×20, compare UMAP default and optional Adam, repeat full fits. Timing seeds and threading differ from strict determinism tests.|
|`novelty_splits.py:28–84`|Hold out size-ranked classes and random pairs, fit 80% of remaining rows, score novelty vs plain distance, placement, cohesion, purity and support. First split can remove just one class if fewer than six. Removing first neighbor assumes unique self.|
|`unroll_battery.py`|Rolls, holes, mixtures, higher-dimensional embeddings and non-sheet controls. Examine geometry diagnostics, sheet R², rank and group purity together.|
|`scaling.py:27–218`|Seeded synthetic and cover-type cases, occupancy, blockwise neighbors, recall and probe standard error, replay errors. CUDA warm-up is explicit. Did not run it.|

The checkout lacks the complete blind/Open-20/Suite-71 datasets, frozen predictions, paired trial logs and a single exact reproduction command for the release tables. A benchmark bug below is evidence about that harness. Its effect on any specific published row remains unknown without the actual scorer, inputs and run IDs.

## 4 · Independent checks and SOP-23 upstream queue

**Observed environment.** Linux x86-64, CPython 3.12.16, torch 2.9.1+cpu, NumPy 2.5.5, SciPy 1.18.1, Numba 0.68.1, scikit-learn 1.10.0. Source on PYTHONPATH. CUDA_VISIBLE_DEVICES empty, devices isolated with bubblewrap, sysfs hidden, driver loading disabled and test network isolated. Restarted with two threads per CPU pool after initial contention. No GPU probes, timings or profiling. **SUITE_RESULT**. The separate Markdown C++ parser suite reported zero failed rules for verified text and for citations. No iOS simulator run.

### P0 · Publish measurement tests before claiming a model regression

**Observed.** This small reproducer runs from the checkout with CPU dependencies.

```python
import numpy as np
from benchmarks.metrics import evaluate_embedding, _exact_knn
from scipy.spatial.distance import cdist
x = np.random.default_rng(7).normal(size=(128, 2))
for offset in [0, 10_000, 1_000_000]:
    print(evaluate_embedding(x, x + offset, device="cpu"))
def neighbors(a):
    d = cdist(a, a)
    np.fill_diagonal(d, np.inf)
    return d.argsort(kind="stable")[:, :15]
print(np.array_equal(neighbors(x), neighbors(x + 10_000)))
a = np.array([[0.], [1.], [4.], [9.]])
print(_exact_knn(a, a[[2]], 1, True, "cpu"))
```

|Offset|Trust15|Continuity15|Recall15|Recall100|Global rank|
|---:|---:|---:|---:|---:|---:|
|0|1|1|1|1|1|
|10,000|.605094|.874678|.153646|.800234|1|
|1,000,000|.530570|.851855|.127604|.777109|1|

- **Cancellation.** `benchmarks/metrics.py:12–44,48–87` casts to float32 then subtracts large nearly equal norms and dot products. At 10,000 direct cdist gives set recall 1 on the original float64 data and .998958 after float32 conversion. The cast alone explains little. Use direct differences in blocks with double accumulation as oracle, recenter before casting and verify small margins. Require invariant neighbor sets on the translated double fixture and a tie policy. Check all published scorers separately.
- **Self exclusion.** The last call returns row **2**, the query itself. True nearest nonself row is **1**. Subset ordinal is used as reference ID. Require explicit query IDs for exclusion. Current label purity re-queries 16 with exclusion off and removes the real ID separately. Do not attribute this helper bug to that caller.
- **Rare group visibility.** Set y=0 except last two labels 1, Y=X. Observed macro purity .982011. Direct class means .982011 and 0 give .491005 equally weighted. `metrics.py:183–206` drops classes with fewer than three probe observations, and the described stratified silhouette slice uses ordinary uniform sampling. Return support, omitted classes, conditional and all-observed macro scores. Reject undersized k and degenerate silhouette domains explicitly.

### P0 · Correct the atlas weighting statement

**Derived and observed.** `megascale.py:21–28,97–149` describes exact Horvitz–Thompson weights. Consider a codebook with cells of sizes 4 and 1. Select four without replacement by clocks Exp(1)√n_c. The four common rows have rate 1/2 each, the singleton rate 1. Probability of missing the singleton is

> (2/3)(3/5)(1/2)(1/3) = 1/15.

If present, n_c/m_c post-stratification and normalization give the singleton 1/5 of total weight. If absent it gets zero. Expected share **14/75**, target **1/5**, bias **−1/75**. True unnormalized inverse inclusion weight is 15/14 for that row. Normalizing to the draw size does not repair missing strata. Conditional on all strata represented and fixed within-cell counts, exchangeability within cells does justify the post-stratified mean.

```python
from meridian.megascale import _choose_atlas_weighted
import numpy as np, torch
x = np.array([0,0,0,0,10], dtype="f")[:,None]
for seed in [0,18]:
    _, ids, w, *_ = _choose_atlas_weighted(x, 4, torch.device("cpu"), seed)
    print(ids, w)
```

Observed seed 0 gives [0,2,3,4] and [1.0666667,1.0666667,1.0666667,.8]. Seed 18 gives [0,1,2,3] and four ones. The calculation concerns ideal exponential clocks conditional on the partition. The seeds demonstrate both branches. `tests/test_v090.py:14` checks mass summation, which both pass. `_incremental.py:699–770` is a **different** systematic water-filling PPS scheme with explicit inclusion probabilities. Its tests cannot discharge this claim. Rename the first estimator, expose unrepresented mass and add exact small-population tests. Audit `meridian.py:1936–1965` separately for the related capping language.

### P1 · Keep the same score when a query joins the reference

- `ood.py:11–35,65–97,109–154` uses tapered neighboring radii. `_incremental.py:95–103` inserts a score based on an unweighted mean while retaining old standardizers. With scalar reference [0,1,4,9,20], k=2, q=−2, neighbors [0,1] at [2,3], observed query novelty **−2.2038** vs appended null entry **−2.1074**. Reproduce with indices [[1,2],[0,2],[1,0],[2,1],[3,2]], distances [[1,4],[1,3],[3,4],[5,8],[11,16]] in float32. Call `fit_ood_state`, `score_ood`, then `_merge_ood_state_append` with those query neighbors. Old graph fixed, same evidence, different statistic. Share the taper or explicitly version the calibration. Even a shared taper would leave old radii stale under distribution shift.
- Exported helper `fit_ood_state` multiplies padded distances by zero. For three rows with indices [[1,0],[0,1],[1,0]], validity [true,false] repeated, valid radii 1,2,3, a zero pad gives finite results. Replacing the invalid pad by ∞ or NaN yields three NaN null entries and zero query supports here. Sanitize before arithmetic or reject clearly. The high-level parsers repack invalid entries, so scope this finding to direct helpers.
- **Finite null.** For a fresh exchangeable continuous score and m independent calibration scores, strict rank is uniform on 0…m. Mean unsupported score is Σ(r/m)^k/(m+1), generally different from 1/(k+1) for a population CDF. For m=2,k=2 it is 5/12 versus 1/3. Shared kNN fits and append invalidate even the simple independence model. Keep “support” descriptive.

### P1 · Verify which solver a test actually exercises

`tests/test_density_cap.py:297–334` uses N>atlas_size to infer landmark execution. On the 128-row fixture above in float32 with cap 32, observed default route all, reference length 128. Adding core=True gives landmarks, length 32. `benchmarks/ablation.py:29–35` also changes routes through core. Assert actual path, run paired route-specific fixtures and isolate force changes inside a common path. On a separate 128-row fit, explicit append caps −1,0,1,2,3 each retained four rows because `meridian.py:1952` clamps, despite the at-most wording at `meridian.py:2252–2269`. Validate before mutation as the constructor does.

### Issue replay · old reports versus current source

[Issue 4](https://github.com/openevidence/meridian/issues/4) reports 0.6.0 R0 change failures 31/146→0/146 tonsil, 18/80→0/80 intestine, 0/40 both lymphoma. Its prespecified three-class neighborhood scores were .438 changed, .435 released, .440 t-SNE. The 21 tonsil sections came from one block. Some island and readability analyses were post hoc. Do not count sections as independent people or assume a current failure.

[Issue 20](https://github.com/openevidence/meridian/issues/20) reports v0.16.1 grid 512 cached-minus-full median −1.02 pp on five seeds, 2.84× paired speedup. **New CPU replay** uses the issue's seed-0 design extended to seeds 0…4 for both PCG64 data and fitting. These are my replicates. No assertion that the four other seeds are identical to the author's. Each model used one torch thread. Draw 10,000 then 2,000 rows, groups a permutation of arange(n)%4, centers ±4 on axis 0 or 1, independent Gaussian noise σ=.6 in 24 dimensions, cast float32. Shift first 400 arrivals by +8 on axis 2. Copy the fitted reference before each arm, set grid only then. Use the same frozen update, replacing `_FrozenRefField2D` by a callable returning None for the existing full FFT branch at `_incremental.py:385–425`. Confirmed one constructor call per arm. cKDTree in float64, 17 candidates, remove self, stable direct-distance resolution at boundary ties. Score first 400 versus all 12,000.

|Seed|256 cached|256 full|512 cached|512 full|512 Δ pp|
|---:|---:|---:|---:|---:|---:|
|0|2394|2325|2427|2409|+.300|
|1|2351|2381|2344|2312|+.533|
|2|2315|2335|2317|2383|−1.100|
|3|2432|2405|2445|2361|+1.400|
|4|2486|2469|2442|2445|−.050|

Counts out of 6,000. Paired medians +.283 pp at 256 and +.300 pp at 512. Two losses at each grid. All 20 fits/updates finite, shape (12,000,2), old bytes unchanged. The historical uniform direction did not recur. This does not establish equivalence or a speedup. Preserve the shifted fixture and report worst seed alongside median.

## 5 · The other 27 projects

The strongest integration evidence is [PANBIOTA's registry](https://github.com/openevidence/panbiota/blob/6caa47ced9/src/panbiota/_registry.py#L28-L307). There are **22 ToolSpec records**. Sixteen core names are Meniscus, MERIDIAN, FISSURE, Rheon, Fulcrum, Nomos, SOLSTICE, PARALLAX, Isocline, INTAGLIO, VERNIER, WEFT, CHIASM, CLADON, SCANSION and Carina. Six non-core names are SEPTUM, SOLVUS, APSIDAL, LITTORAL, CUPELLA and Orrery. The header's “16” counts core. They are separate distributions. Registry membership proves a declared adapter edge, not concurrent compatibility. The other five projects are forks. Appendix A links the source for every row below. Numbers are author claims except the explicit checks.

### 5.1 Analysis, uncertainty and display

|Repo|Source anatomy and evidence|Limit, issue or proposed check|
|---|---|---|
|panbiota|Lazy imports, slots and provenance via `src/panbiota/_registry.py`, `schema.py`, `sc.py:346–407,551–553,671–701,718,1195–1234,1370`. Rejects zero-column embedding even though MERIDIAN itself returns an empty latent. `tests/test_wrappers_contract.py`, `test_live_e2e.py` distinguish mocked and live contracts.|Loader reports installed version but does not itself compare the minimum. DA status uses empty latent or zero draws. A single possible permutation can give no resolution despite positive draws. #20 addresses this, normalization and velocity provenance. #15–19 cover API drift, effect controls, grouping, status and permutations. Issue #21 tested older versions. Before adding a PR, extend the compatibility matrix around these changes.|
|orrery|Memory-mapped spatial pyramid, viewport prefixes, exact density bins, point packets and Morton streams. `analysis.py:30,127,273,419,473` retains original row identity, separates high-D search from view. README.md:7,20–29 advertises 100M+, 60 fps and 8-byte points. Welch/BH markers and selection statistics.|A lasso can choose the same evidence later used to test a group. Preserve selection history and identify exploratory results. `test_markers_welch.py` checks arithmetic, not selection validity.|
|meniscus|`_ambient.py`, `model.py`, `_spectral.py:98,166,393–400` combine count nuisance estimation, doublet scores and streamed variance-stabilized spectral structure. `benchmarks/benchmark_results.json`. README.md:31–35 reports 233→0 spurious PCs on 14 dense iid nulls and .5972→.5988 mean F1 on Open-8.|Zero-dimensional output is evidence of abstention. Downstream should preserve it. A dense iid null does not cover correlated batch effects.|
|fissure|Multiscale graph proposals and diffusion against interface nulls, `_core.py`, `_stats.py:1,173,229`, native counterparts. `benchmarks/final_scorecard.json`, `tests/test_fissure.py`. README.md:9–18 reports rare recovery to .05%, 0/60 Pearson-residual null splits and 9/9 real-atlas parity.|#18 concerns tied shells. #28–30 change noisy categorical splitting, directional spread and passage tests. Measure order invariance and under-splitting on rare positives jointly.|
|rheon|`walk.py:99`, `orientation.py`, `counts_null.py`, `fate.py` separate heat transport, orientation, count controls and terminal probabilities. `test_cyclic_velocity_and_hodge.py`. README.md:16 reports 38-set Spearman .6645→.6906 with zero fill, fate AUROC .8313→.8603 with .5 fill.|Direction may be unidentified. Report conditional scores and coverage alongside imputed scores. #23 tie symmetry, #27 online block memory.|
|fulcrum|`quantize.py`, `intrinsic.py`, `calibration.py:39,86,225,359,375` separate abundance, state, blocked permutation orbit, weighted BH and local FDR. `api.py:52–53` exposes minimum attainable p and power. `_packed.py` uses escape records. README.md:17–19 reports 3.45–5.85× lower peak RAM at 1.26M.|#9 reports 73 called cells on a depth control. #14 concerns a low-count unit. **#17 explicitly warns against merging its results.** #23 and #24 concern multi-DOF and Monte Carlo stability. See the independent test below.|
|nomos|Measurement, response and evidence modules. `_evidence.py:31–63,347–359` converts p to e, inverts e-BH over included hypotheses and uses conditional ranks. `tests/test_nomos.py`. README.md:55–59 DREAM4 Net 1 AUROC .794→.793 and directional accuracy .821→.827.|An observational ranking does not identify interventions. #11 addresses small batches. #14 describes itself as superseding the earlier #8 parity concept. Verify tested family and effective degrees of freedom before calibration.|
|solstice|`geometry.py`, `domains.py`, `moments.py`, `svg.py:83,134`, `ccc.py:53,133,215,442,959` combine spatial geometry, second moments, tree bases, cross-fitting and modeled covariance. README.md:9–11 reports Open-15 fixed-K .6715 and automatic-K .6238, 0/90 depth nulls.|Issue #1 reported null z SD ≈1.45 on 0.4.0. #24 concerns 2,048-row starts on 0.13.0. #5 scoped to 0.10.0. Current 0.18.0 requires matched replay before claiming persistence.|
|isocline|`_estimability.py:1–20,60,133,216,338` checks ker X_active ⊆ ker L, exact within-block centering and leave-one-independent-unit rank with information floor 10⁻⁶. `_windows.py`, `math_core.py`, `test_donor_metadata_alignment.py`. README.md:15–17 gives 5.2–12.2× for empirical-Bayes moderation.|Estimability is prior to inference. It cannot repair mismatched IDs. #20 addresses repeated sample IDs, #24 macOS threading.|
|intaglio|Peak-free accessibility and footprint analysis, native count kernels, `_aj2_core.py`, `tests/test_intaglio.py`. README.md:26–30 reports base-pair F1 .317→.567 on a 10% slice of 12 tissues, .741→.745 on full data.|Agreement with a reference set is endpoint-specific. #17 and #31 concern paired-donor and capped-count numerics.|
|apsidal|`_spectral.py:76–155` exposes factored LD products. `_finemap.py`, `_coloc.py`, `_link.py` separate posterior inclusion, overlap and linking. README.md:67–70 reports .423→.159 s on 1,400-variable flipped duplicates with zero max PIP change.|Alias invariance and dense/operator parity matter when interpreting posterior sets. #21 and #23 concern tied bases and sparse solver parity.|
|septum|Unbalanced transport, spatial nulls and sparse frontier accounting in `solver.py`, `passage.hpp`, `frontier_3d.hpp`. `benchmarks/summary_invariances_and_nulls.json`. README.md:5–12 reports exact parity on 13 Open-6 arms, four 3-D/sparse arms and six regions.|#14 asks whether splitting a weighted row into identical parts preserves the result. Bit parity between two implementations can coexist with failed representation invariance.|

### 5.2 A verified shared operator and a falsified inference

[Nomos](https://github.com/openevidence/nomos/blob/bb26833af4/src/nomos/_evidence.py#L31-L63) and [Fulcrum](https://github.com/openevidence/fulcrum/blob/b14f9496d8/src/fulcrum/expression.py#L665-L669) share a concrete integral. For 0<p<1 let u=−log p.

> E(p)=∫₀¹ a p^(a−1) da = (exp(u)−1−u)/u² = (1−p+p log p)/(p log²p).

The limit at one is 1/2. Nomos evaluates in value space with a small-u Taylor branch. Fulcrum returns log E and flattens log p>−.001 to log .5. On p=.01,.02,…,1, observed max absolute difference after exponentiation **9.11×10⁻¹⁵ or less**. This is a shared analytic law with different numerical boundaries.

If each p is uniform, integrating first over p gives mean one. For super-uniform p monotonicity gives mean ≤1. A fixed convex average retains this e-value property under arbitrary dependence. **Inverting E on the average does not generally return a valid p-value.** [Fulcrum looks.py:15–43](https://github.com/openevidence/fulcrum/blob/b14f9496d8/src/fulcrum/looks.py#L15-L43) already cautions about contradictory looks. The following stronger diagnostic shows that high positive overall correlation is insufficient.

Take 100 equiprobable worlds. p₁=i/100 and p₂=(9−i)/100 for i≤8, otherwise i/100. Both marginals are valid grid ranks. Correlation .998991899. On the first eight worlds the average p is .045. Convexity of the integrand makes average E at least E(.045), hence its inverse ≤.045. Beyond eight both scores agree. **8/100 rejections at .05** versus 5/100 for identical looks. Executed unchanged AST bodies of the four scalar/aggregation functions with NumPy only, identity leaf assignments, one leaf per world. First four outputs .02020565, .03301637, .04081878, .04454213, then reversed. This is a counterexample to a distribution-free interpretation, not an estimate of the package's false positive rate on actual donors.

**Upstream test.** Add the grid permutation to `test_looks.py`, expose mean e separately, qualify the inverse as model-dependent, and compare a conservative min(1,1/mean E) baseline for fixed valid inputs or calibrate the entire selection pipeline under valid randomization. Test post-selection and adaptive weights separately. No implication that MERIDIAN support is a valid p-value.

### 5.3 Other scientific repositories

These are evidence-level readings. The numbers below are reported comparisons on particular panels. They carry no clinical validation. Named files and the inventory distinguish primary results, historical scorecards and tests.

|Repo|What the public artifact measures|What to withhold|
|---|---|---|
|parallax|Sequence and structure similarity search. `benchmarks/scorecard.json` and paired summaries. README.md:27–33 cites 26 paired H100 runs and output parity.|Historical scorecard coverage, calibration, portability and multi-hit interpretation are disputed in #1–4. #33 and #51 are proposals.|
|vernier|Read mapping and quantification. `benchmarks/numbers.json`, `test_audit_regressions.py`. README.md:15–16 describes 174/1,228 small cells dropped in a historical comparison.|Input selection changes denominators. #17 reports pairing sensitivity.|
|weft|Transcript assembly. `benchmarks/all_benchmarks.json`, README.md:15–25. Paper v0.2.0 versus current .13.0. Fifteen open comparisons, +.08 to +.76 pp F1.|An adverse shared-adapter null is disclosed. This name is unrelated to the local Weft quantization project.|
|chiasm|Variant calling. `test_v200_unified_engine.py`, README.md:75–77 gives .9973 SNP and .9862 indel F1 for one CMRG panel.|Per-event and family attribution errors can be hidden by aggregates. #8, #18 and PR #20 are open.|
|cladon|Alignment and tree inference. README.md:9–15 reports BAliBASE 3 SP .9113 and TC .6685, versus .8017/.5846 on RV11.|Alignment agreement and inferred topology correctness are different endpoints. #19 questions constrained optimization.|
|scansion|Genome annotation. `test_v170_invariants.py`, README.md:16–20 distinguishes whole-file rejection from within-file nulls, 26/35 zero-call files.|Do not extrapolate those controls to local false calls. Issue #1 and PR #12 remain open.|
|carina|Genome assembly. README.md:9–16 reports 2 h and 65 GiB versus 8.6 h and 118 GiB in one comparison. Native test families `test_v10_core_*`.|Resource efficiency does not establish completeness. #6 concerns input completeness.|
|solvus|Somatic variation and copy-number analysis. `benchmarks/numbers.json`, README.md:23–26. Eleven-set SNV F1 .8183→.8554 while indel .6201→.5870.|Retain both directions. PR #20 questions constrained segmentation optimality.|
|cupella|Proteomics search and quantification. `benchmarks/numbers.json`, `tests/test_cupella.py`, README.md:13–14 reports 1.14–5.04× on 13 paired workloads.|Entrapment controls are distribution-specific. #22 flags numerical and accounting questions on an earlier release.|
|littoral|Metagenomic profiling. `benchmarks/numbers.json`, README.md:25–27 reports mean F1 .9097 unchanged over nine mocks for .13→.14.|Mock-panel accuracy is insufficient for patient-level use. PR #23 concerns background estimation.|

### 5.4 Forks and the evidence-display boundary

- **react-native-enriched-markdown** is the most consequential fork. [README](https://github.com/openevidence/react-native-enriched-markdown/blob/f94e81e507/README.md#L5-L42), `cpp/parser/MD4CParser.cpp:71`, `cpp/tests/verified_text_test.cpp:17–33`, `ios/renderer/VerifiedTextRenderer.m:18–32`, `src/native/EnrichedMarkdownText.tsx:144–149`. C++ builds a Markdown AST with citations and optional verified spans. iOS draws a check for a labeled span and reserves space for pending ones. Tap returns an ID. The parser tests cover missing IDs, feature-off and span termination. This establishes presentation semantics only. All ten dose-checks heads are ancestors of main, the tenth has the same tree. The separate dosing/dose-marks head diverges. #20 covers Android accessibility ranges, #2/#3 dependencies. No inference about private dose logic is warranted.
- **celery-healthcheck** `server.py:18–39` registers a FastAPI route in a Celery boot step. A truthy inspect ping yields 200, else 503. Another worker's reply may satisfy this test. The micah branch addresses self-only behavior and timeout configuration. Do not duplicate it.
- **django-rest-framework** has serializers, fields, request/response, views, routers and API docs. `tests/test_fields.py` anchors the contract. Eighteen heads include historical releases, serializer, routing, search and CI experiments. #1/#3 are dependency bumps.
- **openai-python** is a 1.16.2 SDK fork. `src/openai/_base_client.py`, generated resources and `tests/test_client.py` show transport and typed interfaces. Nine other heads include historical asyncio, embeddings, release and logging work. Presence does not identify a deployed model.
- **terraform-null-label** builds naming components from context and attributes. `main.tf`, `tests/id_invariance.tftest.hcl`, `tests/partial_context.tftest.hcl`. Naming consistency does not supply semantic identity. Both nondefault branch and PR #1 concern test dependencies.

## 6 · SOP-19 interposition and bare-form transfer tests

### Stage A → B

|Labeled object|Bare operator and conserved quantity|Where identity stops|
|---|---|---|
|Atlas search|Partition a finite metric set, bound a candidate interval, refine survivors, return order statistics.|A bound over a subset cannot certify the omitted complement.|
|Embedding|Compress a weighted distance table into a low-rank Gram approximation, then optimize multiscale sparse attraction and radial repulsion.|Neighbor ranks do not determine global scale, topology or causality.|
|Frozen update|Append rows with P_old Y′=Y. Extend a sorted empirical distribution.|The old prefix restriction commutes with append. A future query generally does not.|
|Novelty and inference|Standardize log scale and relative radius, then rank. Separately, test estimability, enumerate a null orbit, calibrate p into e and aggregate.|Support, p, e, q and posterior inclusion have different contracts.|
|Citation and verified text|Resolve a span ID to a typed assertion and its derivation, render a state.|The public implementation supplies presentation. The derivation check is the proposed missing edge.|
|Decision|Given loss L(a,θ), choose an action only if its worst-case excess loss over admissible states is below a declared abstention cost.|Neither that uncertainty set nor a clinical utility function appears in MERIDIAN.|

**Reproduction.** Ran the specified command with the following one-line input. The title is the only named label. Database `$HOME/Projects/expedition/cartography/epistemic_rag.sqlite`, 1,367 nodes, SHA-256 `25d997f0f1ddff17b7db0d5c3a9c79a449bcf587112f4132d6a693008813a8d1` at audit. Schema `aletheia.turn0_interpose.v1`, rag_available=true, top-k=8. Replayed the wrapper's prepared text through its inner query to recover shared tags.

```bash
export CUDA_VISIBLE_DEVICES=""
text='Normalize distances by a common scale. Sparse nearest neighbor graph with local entropy, reciprocal ranks and a tapered outer shell. Low-rank Gram factorization and spectral initialization. Compare graph paths to chord distances, choose a chart per component. Balance nonnegative mass by diagonal scaling. Scatter particles to a grid, Fourier convolution with a softened radial kernel, gather and remove self forces. Project out translation and dilation. Compress by partition, inverse probability weighting of sampled pairs. Finite precision, deterministic reductions, bounded memory stream, cache and replay. Append rows to a frozen reference. Dual readings of log radius and log relative isolation standardized by median absolute deviation. Strict empirical rank under ties, null calibration, permutation test, multiple testing, negative controls, abstain on missing support. Verify invariance by counterexample and certificate.'
python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "openevidence/meridian + openevidence org" --text "$text" --json
```

|Pillar|Score|Raw rule matches and disposition|
|---|---:|---|
|architecture_silicon|5|fast_transform_fourier_hadamard from convolution, fourier, kernel, spectral. hardware_memory_sparsity from cache. Test group law and resource accounting separately.|
|optimization_quantization|3|discrete_sign_pruning_mask from low-rank, sparse. asymptotic_crossover_finite_regime from finite precision. No sign-mask identity.|
|verification_swarm|3|eval_governance_efficiency from cache. asymptotic_mirage_mutation_gate from counterexample and finite precision. Preserve perturbation tests.|
|pure_math_formal|1|formal_lean_certificate from certificate. No Lean proof supplied by the repo.|
|bio_connectome|0|Graph adjacency alone supplies no synaptic orientation, latency or intervention target.|
|historical_heritage|0|No named heritage premise. The independent S147 cancellation link below is algebraic.|
|physical_engineering|0|Optimizer time is not physical time. Grid-Cert-Q contributes checker design only.|

Four of seven fired. The 16 archive nodes are selected by fixed pillar anchors. They are not 16 independent direct matches. Direct gates labeled **all eight** `EXACT_OPERATOR_VERIFIED`. In `tools/epistemic_rag_graph.py:1645–1732` tag intersection and ranked retrieval precede this output. The shared tags were F=formal_statement_fidelity, W=woodbury_rank_update and G=spherical_harmonic_gegenbauer. Neither low rank nor a radial kernel suffices to establish W or G.

### Every direct hit, then all archive leads

The four tests in each row are **1** name a typed source map in its own terms, **2** specify the proposed receiving map, **3** exhibit the invariant or a falsifying input, **4** narrow the verdict to what survives. Track IDs refer to the local Expedition track directories. Scores are exact RRF and PPR fractions from this run.

|Direct hit · tags · RRF / PPR|1 · source|2 · receiving operation|3 · equality test or obstruction|4 · verdict|
|---|---|---|---|---|
|S220 F · 2/17 / 2269/500000|Separate a key offset before position-dependent rotation.|Subtract a common origin before ranking distances.|‖(x−b)−(y−b)‖=‖x−y‖. With two rotations Rᵢb≠Rⱼb the offsets no longer cancel.|Common-frame translation only. No RoPE theorem.|
|S234 FW · 4/37 / 4121/1000000|Packed KV state and arena reuse.|Frozen map and cached field.|Appending changes reference support and repulsion even with unchanged prefix. No inverse A+UVᵀ is updated.|Reject W. Retain replay comparison.|
|Foundation-0/ramanujan FWG · 1/11 / 3341/1000000|Archive describes a mathematics repo, no typed matching identity in retrieved summary.|Try to identify a radial mesh spectrum with a spherical expansion.|Rectangular convolution uses translation characters. No sphere, measure or Gegenbauer coefficients supplied.|Insufficient evidence. Reject.|
|S82 FWG · 4/45 / 3267/1000000|M5 balanced-cut counting with uniform vertex mass.|Substitute weighted patch volumes.|Two equal halves by count may carry mass .99 and .01. Product .0099 vs .25.|Exact obstruction. Retain weighted null.|
|S232 F · 1/12 / 269/100000|Fixed arena and buffer lifetime accounting.|Map activation, edge, host and scratch intervals.|At a fixed device, peak live bytes=max over t of Σ live sizes. Allocator reserve and host RSS differ.|Accounting identity only.|
|S221 F · 4/49 / 533/200000|Per-channel scale before quantization.|Anisotropic feature normalization.|From zero, (1,0) precedes (0,2). Scaling axis one by 3 reverses them.|Reject general order preservation.|
|S240 F · 1/13 / 2541/1000000|Assign precision under sensitivity estimates.|Choose screening precision by average error.|An arbitrarily small kth gap can flip at fixed mean error. Matched-byte inverted control required.|No rank guarantee.|
|S96 FW · 4/53 / 1243/500000|Low-rank adapter update.|Rank-two Gram scaffold.|UUᵀ is PSD, arbitrary UVᵀ need not be symmetric. A rank constraint is not an inverse-update identity.|Reject W.|

|Archive lead|1 · source|2 · candidate|3 · test|4 · verdict|
|---|---|---|---|---|
|S164|Walsh convolution on bits|Mesh convolution|1 XOR 1=0 while 1+1=2 modulo 4.|Reject FWHT substitution.|
|S156b|Monarch factors, FWHT and additive bias|Distance-preserving transform|Common shift cancels. General factors need AᵀA=cI to preserve all distance ratios.|Conditional isometry only.|
|S126|Linear parity and correction|Packed edge IDs|Round-trip reconstruction of a packed ID has no independent redundant syndrome.|Reject correction claim.|
|S189|Structured layer execution|Multiscale solver|A changing discrete graph breaks fixed linear composition.|Reject architecture equivalence.|
|S77|Quadrature and lattice quantization|Grid interpolation|Conservation of total deposited mass follows if weights sum to one. That alone does not integrate pair forces exactly.|Conditional partition identity.|
|S67|Re-entrant quantization oscillation|Repeated rank updates|A two-cycle is detected by xₜ=xₜ₊₂≠xₜ₊₁. Momentum is hidden state.|Only full-state repeat test.|
|S31|Independent validation and drift|Benchmark audit|Scorer and method can share cancellation. A second direct-distance oracle detects it.|Audit procedure only.|
|S175d|Low-rank zeroth-order perturbation|Gram descent|Evaluating two perturbed losses differs from differentiating a factorized objective.|Reject.|
|S160 Q42C|Binary reciprocal-edge decomposition|Mutual neighbor table before weighting|For loop-free binary A, tr(A²)=2 times unordered mutual pairs. Weighted A instead counts products.|Exact binary suboperator.|
|S168|Mutation-aware verification cache|Reuse benchmark results|Equal results require input, scorer, environment and parameters in the key. Changing offset breaks an underspecified key.|Conditional memoization.|
|S201|Typed acyclic research dependencies|Claim-to-run provenance|Topological check detects cycles. Removing a premise still leaves a DAG.|Transfer cycle test only.|
|S147 class B|Subtraction condition x/(1−x)|Distance as A−B|Set x=B/A, perturb B relatively by ε. Relative output error is εx/(1−x) for 0<B<A.|Exact sensitivity, observed in §4.|
|S204|LP primal and dual witnesses|Map fidelity|No linear constraints or matching dual for adaptive KL and rank ascent. Its own track reported a failed accuracy gate.|Reject optimizer transfer.|
|S21h|Rational witness replay|Check integer ranks|Cross-multiplication decides exact counts. It cannot certify candidate completeness by itself.|Transfer predicate only.|
|S105|Matroid rank under constrained exchanges|Neighbors ordered by distance|Rank of vectors is permutation invariant. A tie-broken list need not be equivariant.|Reject.|
|S21d|Interval root enclosure and inertia|Certify final layout|Translation/rotation produce null modes, graph switches defeat a smooth fixed Jacobian.|No root certificate without gauge and stable active set.|

**Independent operator checks.** `track-s160-wave21-exact-operators/q42c_reciprocity_gate/verify_s160_q42c_reciprocity_gate.py:105–127` counts opposite directed pairs. `_graph_cuda.py:150–165` tests reciprocal adjacency once with j>i. Thus the same unordered predicate transfers before patch filtering. `track-s147-continuum-universal-invariants/REPORT_S147_CONTINUUM_UNIVERSAL_INVARIANTS.md:15–18` supplies the cancellation class. §5 supplies a separate measured e-calibrator convergence outside the automatic hit set. No end-to-end model transfer cleared.

## 7 · SOP-27 future-back why-peel

Start with a future reviewer asking “which precise statement survives a change of origin, reference, sample or software version?” A decision needs a scoped loss comparison. That comparison needs estimable quantities. Estimation needs a valid sampling and selection law. Selection needs a traceable set of observations. Traceability needs immutable identities and independently replayable operations. Below each wall, T1 removes prototype/tooling imprint, T2 changes basis or metric, T3 flips to a dual or quotient, T4 identifies the surviving certificate.

|Wall|T1 · prototype|T2 · basis|T3 · inversion|T4 · bedrock and higher-order residual|
|---|---|---|---|---|
|Exact local order|Replace norm expansion by direct differences. The offset artifact collapses.|Rigid motions preserve distances. General whitening changes their order.|Bound the best omitted candidate instead of trusting the selected list.|With a complete partition, valid lower bounds and strict separation, membership is decidable. Approximate list selection leaves an open complement.|
|Unique global layout|Change optimizer or initialization.|Quotient rotation, reflection and translation.|Inspect the Gram spectrum at the rank cutoff.|Repeated positive eigenvalues across the cutoff leave multiple optimal Gram matrices. No solver fixes non-identifiability.|
|Stable streaming|Disable the field cache. Coordinate freeze survives, subgroup recall changes.|Preserve row IDs through list permutation.|Project the extended array back to its old prefix.|Byte equality is checkable. A changed null or candidate universe has no inverse from the prefix. Store both states.|
|Representative atlas|Replace clocks by exact enumeration.|Relabel strata or rescale all weights.|Compute inclusion probabilities from the design instead of inferring them from realized counts.|An omitted stratum cannot report its observed mean. §4 quantifies the bias.|
|Calibrated joint evidence|Eliminate Monte Carlo noise with a finite grid.|Relabel worlds, hold both marginals fixed.|Invert mean evidence and compare tail mass under another coupling.|Linearity preserves the mean. §5 refutes universal inverse-p validity. Unknown dependence and selection remain.|
|Verified statement|Remove styling and restore plain text.|Change line wrapping, locale, units and span offsets.|Resolve the mark back to its source and a replayable derivation.|An ID and a label alone imply no proposition. `ios/utils/ENRMVerifiedText.m:14–18` sets checked from label length. Source relevance and external truth need separate review.|

**Minimal axiom check on the paper.** In §2.3 the argument moves from absence of spurious minima to a unique global frame from random starts. Take four equally weighted vertices of a regular tetrahedron. Their centered Gram matrix is proportional to H=I−11ᵀ/4, eigenvalues 1,1,1,0 up to scale. Any rank-two projector onto a plane in the centered three-space has the same optimal residual. Two distinct planes give distinct UUᵀ. Right orthogonal transformations leave UUᵀ unchanged, so these are inequivalent even after removing planar gauge. Also U=0 is stationary in the factor loss. This latter point illustrates why a landscape result alone gives no finite iteration guarantee, without assigning positive probability to an exact zero random start. [Ge, Jin and Zheng](https://arxiv.org/abs/1704.00708) analyze landscape properties. Neither that result nor [low-rank SDP factorization](https://doi.org/10.1007/s10107-002-0352-8) supplies a release-specific 160-step error bound. Amend `meridian.py:1522` and report eigengap and residual. Compare [Understanding UMAP](https://pair-code.github.io/understanding-umap/) and [contrastive analysis](https://arxiv.org/abs/2206.01816) for why map-reading and optimization should be evaluated separately.

**Constraint-drop and bottleneck bypass.** Drop the requirement to trust a picture, a passed test suite or a model's confidence. Check only a finite statement. If k distinct witnesses have upper distances ≤R and every omitted item has lower distance >R, no omitted item can be in the closed kth shell. Equality must survive pruning. This certifies exclusion, not relative order among retained candidates. Recompute those distances and check identity, completeness and ties independently.

**Executed Stage-1 theorem probe.** Enumerated every four-element subset of integers −5…5, all eleven queries and k=1,2,3, treating a query as external even when coincident. Center c=3⌊x/3⌋+1 gives enclosure [max(0,|q−c|−1), |q−c|+1]. Take kth upper R. Over 10,890 cases including 900 with expanded boundary ties, discarding L>R removed 14,040/43,560 candidate incidences and lost zero true shell members. The mutant discarding L≥R failed **108** cases. This checks an integer analogue only. Certifying the CUDA byte bounds and list completeness remains open.

**Recursive fold.** Q1 — The common attractor is a finite witness with an explicitly named universe. Q2 — The erasure boundary is the first reduction that loses a denominator, omitted candidate, group identity, dependence assumption or source span. Q3 — The productive collision is between a fast proposer and a smaller independent checker with a different failure mode. The inverse self-peel applies to this report too. A source hash proves identity, a reproducible fixture proves existence, and a numerical null measures only the sampled law. None alone certifies downstream utility.
