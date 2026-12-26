---
pretty_name: Claude Fable 5 Agent Traces
license: cc-by-4.0
language:
  - en
annotations_creators:
  - machine-generated
task_categories:
  - text-generation
size_categories:
  - 10K<n<100K
tags:
  - "traces"
  - "code"
  - "agentic"
  - "tool-use"
  - "coding-agent"
  - "coding-agents"
  - "agent-traces"
  - "instruction-following"
  - "function-calling"
  - "parallel-tool-calling"
  - "multi-turn"
  - "sft"
  - "distillation"
  - "reasoning"
  - "chain-of-thought"
  - "cot"
configs:
  - config_name: default
    data_files:
      - split: train
        path:
          - data/train-00000.parquet
          - data/train-00001.parquet
          - data/train-00002.parquet
          - data/train-00003.parquet
          - data/train-00004.parquet
          - data/train-00005.parquet
          - data/train-00006.parquet
          - data/train-00007.parquet
          - data/train-00008.parquet
          - data/train-00009.parquet
          - data/train-00010.parquet
          - data/train-00011.parquet
          - data/train-00012.parquet
          - data/train-00013.parquet
          - data/train-00014.parquet
          - data/train-00015.parquet
          - data/train-00016.parquet
          - data/train-00017.parquet
          - data/train-00018.parquet
          - data/train-00019.parquet
          - data/train-00020.parquet
          - data/train-00021.parquet
          - data/train-00022.parquet
          - data/train-00023.parquet
          - data/train-00024.parquet
          - data/train-00025.parquet
          - data/train-00026.parquet
          - data/train-00027.parquet
          - data/train-00028.parquet
          - data/train-00029.parquet
          - data/train-00030.parquet
          - data/train-00031.parquet
          - data/train-00032.parquet
          - data/train-00033.parquet
          - data/train-00034.parquet
          - data/train-00035.parquet
          - data/train-00036.parquet
          - data/train-00037.parquet
          - data/train-00038.parquet
          - data/train-00039.parquet
          - data/train-00040.parquet
          - data/train-00041.parquet
          - data/train-00042.parquet
          - data/train-00043.parquet
          - data/train-00044.parquet
          - data/train-00045.parquet
          - data/train-00046.parquet
          - data/train-00047.parquet
          - data/train-00048.parquet
          - data/train-00049.parquet
          - data/train-00050.parquet
          - data/train-00051.parquet
          - data/train-00052.parquet
          - data/train-00053.parquet
          - data/train-00054.parquet
          - data/train-00055.parquet
          - data/train-00056.parquet
          - data/train-00057.parquet
          - data/train-00058.parquet
          - data/train-00059.parquet
          - data/train-00060.parquet
          - data/train-00061.parquet
          - data/train-00062.parquet
          - data/train-00063.parquet
          - data/train-00064.parquet
          - data/train-00065.parquet
          - data/train-00066.parquet
          - data/train-00067.parquet
          - data/train-00068.parquet
          - data/train-00069.parquet
          - data/train-00070.parquet
          - data/train-00071.parquet
          - data/train-00072.parquet
          - data/train-00073.parquet
          - data/train-00074.parquet
          - data/train-00075.parquet
          - data/train-00076.parquet
          - data/train-00077.parquet
          - data/train-00078.parquet
          - data/train-00079.parquet
          - data/train-00080.parquet
          - data/train-00081.parquet
          - data/train-00082.parquet
          - data/train-00083.parquet
          - data/train-00084.parquet
          - data/train-00085.parquet
          - data/train-00086.parquet
          - data/train-00087.parquet
          - data/train-00088.parquet
          - data/train-00089.parquet
          - data/train-00090.parquet
          - data/train-00091.parquet
          - data/train-00092.parquet
          - data/train-00093.parquet
          - data/train-00094.parquet
          - data/train-00095.parquet
          - data/train-00096.parquet
          - data/train-00097.parquet
          - data/train-00098.parquet
          - data/train-00099.parquet
          - data/train-00100.parquet
          - data/train-00101.parquet
          - data/train-00102.parquet
          - data/train-00103.parquet
          - data/train-00104.parquet
          - data/train-00105.parquet
          - data/train-00106.parquet
          - data/train-00107.parquet
          - data/train-00108.parquet
          - data/train-00109.parquet
          - data/train-00110.parquet
          - data/train-00111.parquet
          - data/train-00112.parquet
          - data/train-00113.parquet
          - data/train-00114.parquet
          - data/train-00115.parquet
          - data/train-00116.parquet
          - data/train-00117.parquet
          - data/train-00118.parquet
          - data/train-00119.parquet
          - data/train-00120.parquet
          - data/train-00121.parquet
          - data/train-00122.parquet
          - data/train-00123.parquet
          - data/train-00124.parquet
          - data/train-00125.parquet
          - data/train-00126.parquet
          - data/train-00127.parquet
          - data/train-00128.parquet
          - data/train-00129.parquet
          - data/train-00130.parquet
          - data/train-00131.parquet
          - data/train-00132.parquet
          - data/train-00133.parquet
          - data/train-00134.parquet
          - data/train-00135.parquet
          - data/train-00136.parquet
          - data/train-00137.parquet
          - data/train-00138.parquet
          - data/train-00139.parquet
          - data/train-00140.parquet
          - data/train-00141.parquet
          - data/train-00142.parquet
          - data/train-00143.parquet
          - data/train-00144.parquet
          - data/train-00145.parquet
          - data/train-00146.parquet
          - data/train-00147.parquet
          - data/train-00148.parquet
          - data/train-00149.parquet
          - data/train-00150.parquet
          - data/train-00151.parquet
          - data/train-00152.parquet
          - data/train-00153.parquet
          - data/train-00154.parquet
          - data/train-00155.parquet
          - data/train-00156.parquet
          - data/train-00157.parquet
          - data/train-00158.parquet
          - data/train-00159.parquet
          - data/train-00160.parquet
          - data/train-00161.parquet
          - data/train-00162.parquet
          - data/train-00163.parquet
          - data/train-00164.parquet
          - data/train-00165.parquet
          - data/train-00166.parquet
          - data/train-00167.parquet
          - data/train-00168.parquet
          - data/train-00169.parquet
          - data/train-00170.parquet
          - data/train-00171.parquet
          - data/train-00172.parquet
          - data/train-00173.parquet
          - data/train-00174.parquet
          - data/train-00175.parquet
          - data/train-00176.parquet
          - data/train-00177.parquet
          - data/train-00178.parquet
          - data/train-00179.parquet
          - data/train-00180.parquet
          - data/train-00181.parquet
          - data/train-00182.parquet
          - data/train-00183.parquet
          - data/train-00184.parquet
          - data/train-00185.parquet
          - data/train-00186.parquet
          - data/train-00187.parquet
          - data/train-00188.parquet
          - data/train-00189.parquet
          - data/train-00190.parquet
          - data/train-00191.parquet
          - data/train-00192.parquet
          - data/train-00193.parquet
          - data/train-00194.parquet
          - data/train-00195.parquet
          - data/train-00196.parquet
          - data/train-00197.parquet
          - data/train-00198.parquet
          - data/train-00199.parquet
          - data/train-00200.parquet
          - data/train-00201.parquet
          - data/train-00202.parquet
          - data/train-00203.parquet
          - data/train-00204.parquet
          - data/train-00205.parquet
          - data/train-00206.parquet
          - data/train-00207.parquet
          - data/train-00208.parquet
          - data/train-00209.parquet
          - data/train-00210.parquet
          - data/train-00211.parquet
          - data/train-00212.parquet
          - data/train-00213.parquet
          - data/train-00214.parquet
          - data/train-00215.parquet
          - data/train-00216.parquet
          - data/train-00217.parquet
          - data/train-00218.parquet
          - data/train-00219.parquet
          - data/train-00220.parquet
          - data/train-00221.parquet
          - data/train-00222.parquet
          - data/train-00223.parquet
          - data/train-00224.parquet
          - data/train-00225.parquet
          - data/train-00226.parquet
          - data/train-00227.parquet
          - data/train-00228.parquet
          - data/train-00229.parquet
          - data/train-00230.parquet
          - data/train-00231.parquet
          - data/train-00232.parquet
          - data/train-00233.parquet
          - data/train-00234.parquet
          - data/train-00235.parquet
          - data/train-00236.parquet
          - data/train-00237.parquet
          - data/train-00238.parquet
          - data/train-00239.parquet
          - data/train-00240.parquet
          - data/train-00241.parquet
          - data/train-00242.parquet
          - data/train-00243.parquet
          - data/train-00244.parquet
          - data/train-00245.parquet
          - data/train-00246.parquet
          - data/train-00247.parquet
          - data/train-00248.parquet
          - data/train-00249.parquet
          - data/train-00250.parquet
          - data/train-00251.parquet
          - data/train-00252.parquet
          - data/train-00253.parquet
          - data/train-00254.parquet

---

# Claude Fable 5 Agent Traces

![Moonshiner — Claude Fable 5 instruction following, tool use, and coding](./moonshiner-dataset-banner.png)

<div align="center">
  <h2>2,380 TRAJECTORIES · 12,490 TRAINING ROWS · 14 MB PARQUET · 663 MB JSONL</h2>
</div>

> Generated by **[moonshiner](https://github.com/greghavens/moonshiner)** — an open harness for
> distilling verified instruction-following, tool-use, and agentic coding traces.


Behavior-preserving **instruction-following, tool-use, and agent trajectories**
from **Claude Fable 5** (`anthropic/claude-fable-5`). The category and row-share tables
below describe the actual mix seen during training rather than assuming a
particular task domain.

**This is an actively growing dataset. More is coming**: additional training
programs and substantially more sessions will be added to this same repo.

## What makes it different

- **All real model trajectories.** Every row is a cumulative prefix of a genuine
  Claude Fable 5 session captured end-to-end. The agent's causal exploration, tool
  arguments, results, corrections, and final responses are retained.
- **One next step per row.** A trajectory with N assistant turns produces N
  rows. Row k contains the complete context through assistant turn k; that final
  assistant message is the sole training target.
- **Runtime-normalized.** Runtime plumbing, UI decoration, control sequences,
  and verbose success boilerplate are removed or canonicalized while causal
  context remains.
- **Independently verified.** Coding sessions must pass deterministic tests and
  protected-file checks. Instruction-following sessions must pass deterministic
  tool-call, staging, argument, and response-constraint checks. Every retained
  trajectory also clears independent review.

- **Reasoning-effort step-down.** Failed trace attempts proceed through `xhigh → medium → low` (up to the configured attempt count) and stop at the first judge-accepted trace. If higher reasoning fails a task that lower reasoning succeeds on, the lower-effort trace is retained.

## Task mix

High-level training programs, calculated from accepted trajectories using the
same program mapping published in the seed catalog:

| kind | trajectories | share | row share | flavor |
|---|---:|---:|---:|---|
| Tool calling | 694 | 29.2% | 14.2% | Select tools, construct grounded arguments, run independent calls together, and stage dependent calls. |
| Instruction following | 559 | 23.5% | 11.5% | Honor constraints, formats, corrections, state, context, memory, relevance, and abstention. |
| Building | 312 | 13.1% | 13.6% | Implement complete libraries, services, CLIs, workflows, and systems from specifications. |
| Debugging | 280 | 11.8% | 11.4% | Diagnose failures, repair defects, resolve compiler/runtime issues, and preserve regressions. |
| Project & integration | 199 | 8.4% | 13.4% | Coordinate multi-file, repository-scale, migration, and integration work. |
| Clarification | 101 | 4.2% | 1.5% | Recognize missing information, ask only when required, and never invent parameters. |
| Feature development | 81 | 3.4% | 4.8% | Extend working systems while preserving existing behavior. |
| Error recovery | 75 | 3.2% | 2.0% | Recover from tool failures, partial results, retries, and idempotency hazards. |
| Seed authoring | 49 | 2.1% | 26.2% | Accepted trajectories grouped by their explicit published dataset category. |
| Refactoring & performance | 21 | 0.9% | 0.9% | Restructure safely and improve measured performance without behavior drift. |
| VMware Cloud Foundation 9.1 | 5 | 0.2% | 0.3% | Catalog program awaiting description. |
| Security | 3 | 0.1% | 0.1% | Enforce authorization, resource, path, boundary, and adversarial-input safety in defensive systems and repairs. |
| Uncategorized | 1 | 0.0% | 0.1% | Catalog program awaiting description. |

## Languages (current drop)

`English`, `Python`, `TypeScript`, `Go`, `Java`, `PowerShell`, `C#`, `Rust`, `Bash`, `C`, `C++`, `Ruby`, `Zsh`, `JavaScript`, `Assembly`

## Schema

Each row:

| column | type | contents |
|---|---|---|
| `task` | string | stable task id |
| `lang` | string | English (`en`) or primary programming language |
| `category` | string | detailed recipe category |
| `split` | string | trajectory-disjoint `train` or `val` partition |
| `assistant_step` | int | 1-based target assistant turn |
| `assistant_steps` | int | assistant turns in the source trajectory |
| `target_message_index` | int | index of the final assistant target |
| `n_messages` | int | cumulative message count through the target |
| `messages` | list of objects | cumulative context ending at the target |

`messages` is native JSON.

## Layout

The Hugging Face viewer reads the validated active Parquet shards listed in `dataset-manifest.json`. The equivalent canonical `traces.jsonl` is also published for direct download and conversion. It currently contains
12,490 cumulative next-step rows derived from 2,380 accepted
trajectories over disjoint train and validation tasks.

When training from the cumulative view, supervise only the final assistant
message in each row. Supervising every assistant span would repeatedly
overweight early steps because those spans recur as context in later prefixes.

## Intended use

Supervised fine-tuning of instruction-following, tool-calling, and coding
agents, plus analysis of multi-step planning, parallel calls, tool selection,
state tracking, build-test-fix loops, and verification-driven completion.

## Provenance

Generated with Claude Fable 5 (`anthropic/claude-fable-5`), then filtered by deterministic verification and
explicit Codex acceptance review. Codex supplies no demonstration content; it
only judges or requests replacement of candidate traces. Provider credentials,
user keys, and host-identifying data are scrubbed before publication.

## License

[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) — free for training,
research, commercial products, modification, redistribution, and inclusion in
other datasets or corpora, with attribution.

Suggested attribution:

> Claude Fable 5 Agent Traces —
> https://huggingface.co/datasets/greghavens/fable-5-coding-and-debugging-traces
