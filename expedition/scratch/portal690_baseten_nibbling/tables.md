
## Article 1 

| Environment | Task | Train | Held out |
|---|---|---|---|
| Scientific and visual reasoning |  |  |  |
| Causal Structure Lab | Recover a causal graph given a limited number of experiments | 7,564 | 113 |
| Graph Navigation | Find the cheapest route on a graph over several turns | 1,915 | 113 |
| Visual Block Counting | Count the cubes, including those obscured by other cubes | 1,662 | 113 |
| Exact Math | Solve a math problem exactly, without tools | 797 | 85 |
| Parametric CAD | Design a part in FreeCAD which we can subsequently resize | 500 | 16 |
| Knowledge work |  |  |  |
| Structured Authoring | Write a document subject to constraints on syntax, language and content | 1,016 | 150 |

## Article 2 

| Setting | Value |
|---|---|
| Student initialization | Inkling 2 Small (base) |
| Teachers | One per domain, each scoring only its own domain’s episodes |
| Environments | 10: 5 scientific and visual reasoning, 3 knowledge work, 2 software engineering |
| Episodes per update | 384 (first 48 groups to finish) |
| Teacher signal | Log-probability of the sampled token |
| β | 0.2 |
| Learning rate | 2 × 10⁻⁶, constant |
| Score centering | Off |
| Maximum lag k | 16 |
| Context | 262,144 tokens, with compaction |
| Sampling | Temperature 1.0 |

## Article 3 

| Benchmark | Tasks | Inkling 2 Small | Nibbling |
|---|---|---|---|
| SWE-bench Pro | 661 | 60.1 (53K) | 59.0 (34K) |
| SWE-Atlas RF | 65–66 | 50.0 (64K) | 44.6 (38K) |
| SWE-Atlas QnA | 123–124 | 43.1 (43K) | 40.3 (26K) |
| Terminal-Bench 4.0 | 54–55 | 16.7 (226K) | 18.2 (149K) |
| ATLAS-Finance v1.1 | 100 | 52.9 (172K) | 51.9 (121K) |
| Tau3 Banking | 97 | 37.1 (8K) | 38.1 (7K) |
| Harvey LAB | 197–200 | 80.9 (82K) | 80.1 (48K) |
| EnterpriseOps-Gym | 644–645 | 41.6 (3K) | 40.2 (3K) |
| BrokenArXiv | 51–52 | 58.8 (106K) | 64.1 (63K) |
| CritPt v2 | 48 | 52.1 (93K) | 54.2 (46K) |
| HLE-Diamond | 999 | 22.7 (30K) | 21.6 (19K) |
| ZeroBench | 434 | 41.0 (18K) | 38.2 (10K) |
| Humanity’s Sixth Sense | 430 | 30.2 (5K) | 29.8 (3K) |
| GDP.pdf v2 | 100 | 17.0 (16K) | 21.0 (11K) |
| PerceptionBench | 2,998 | 64.5 (8K) | 63.8 (4K) |

## Article 4 

| Layout | Context | Parallelism | Peak PyTorch allocated memory per GPU |
|---|---|---|---|
| 6 × B200:8 | 256K | PP6 × CP8 × EP8 | 154.1 GiB |
| 8 × B200:8 | 256K | PP8 × CP8 × EP8 | 140.7 GiB |
| 12 × B200:8 | 1M | PP4 × CP24 × EP24 | 142.6 GiB |

## nibbling 1 

| Model | Parameters | Description |
|---|---|---|
| Inkling 2 Small | 594B MoE | General-purpose base model |
| Nibbling | 594B MoE | Distilled from three domain teachers for shorter reasoning at the same or higher accuracy |

## nibbling 2 

| Effort | Inkling 2 Small | Teachers | Nibbling |
|---|---|---|---|
| Low | 55.3 (10.6K) | 68.5 (8.3K) | 69.3 (8.0K) |
| Medium | 61.7 (19.7K) | 70.6 (13.0K) | 71.0 (12.7K) |
| High | 62.0 (30.7K) | 74.7 (19.6K) | 74.0 (18.5K) |
| Xhigh | 61.3 (43.4K) | 74.0 (24.4K) | 73.8 (22.8K) |

## nibbling 3 

| Domain | Environments | Inkling 2 Small | Teacher | Nibbling |
|---|---|---|---|---|
| Scientific and visual reasoning | Visual Block Counting, Exact Math, Graph Navigation, Causal Structure Lab, Parametric CAD | 67.1 (40.4K) | 79.6 (23.9K) | 80.0 (23.9K) |
| Knowledge work | MultiChallenge, HealthBench, Structured Authoring | 55.5 (4.4K) | 71.1 (3.0K) | 68.1 (2.9K) |
| Software engineering | 77 issues and 10 cyber tasks, pooled | 67.6 (44.3K) | 68.5 (31.8K) | 75.6 (26.8K) |

## nibbling 4 

| Effort | Inkling 2 Small | Nibbling |
|---|---|---|
| Low | 38.4 (36%) | 37.8 (28%) |
| Medium | 42.5 (63%) | 41.2 (44%) |
| High | 45.0 (100%) | 44.5 (65%) |
| Xhigh | 44.4 (142%) | 45.3 (91%) |

## nibbling 5 

| Benchmark | Tasks | Inkling 2 Small | Nibbling |
|---|---|---|---|
| SWE-bench Pro | 661 | 60.1 (53K) | 59.0 (34K) |
| SWE-Atlas RF | 65–66 | 50.0 (64K) | 44.6 (38K) |
| SWE-Atlas QnA | 123–124 | 43.1 (43K) | 40.3 (26K) |
| Terminal-Bench 4.0 | 54–55 | 16.7 (226K) | 18.2 (149K) |

## nibbling-environments 1 

| Domain | Environment | Folder | Train | Held out | License |
|---|---|---|---|---|---|
| Scientific and visual reasoning | Visual Block Counting | visual-block-counting/ | 1,662 | 113 | Apache-2.0 |
|  | Exact Math | exact-math/ | 797 | 85 | Apache-2.0 |
|  | Graph Navigation | graph-navigation/ | 1,915 | 113 | Apache-2.0 |
|  | Causal Structure Lab | causal-structure-lab/ | 7,564 | 113 | Apache-2.0 |
|  | Parametric CAD | cad-parametric/ | 500 | 16 | Apache-2.0 |
| Knowledge work | HealthBench (Harbor + hardened grader) | healthbench-v1/ | 4,826 | 150 | MIT (OpenAI) |
|  | MultiChallenge (Harbor + hardened grader) | multichallenge-2603/ | 113 | 141 | CC-BY-4.0 (Scale AI) |
|  | Structured Authoring | structured-authoring/ | 1,016 | 150 | Apache-2.0 (source passages CC-BY-SA-4.0) |
| Software engineering | Issue Fixing | swe-issue-fix/ | 1,491 | 77 | Per-collection (Apache-2.0 / CC-BY-4.0; underlying repos retain original licenses) |
