# Evaluation

## Main results

These are the Original and ReDAPT rows from Table 1. All scores are
percentages. ReDAPT improves on the starting model on all 34 evaluated
model–benchmark pairs. A dash indicates that the model was evaluated on
math and code only.

| Model | Method | AIME25 | AIME26 | HMMT25 | LCB v5 | LCB v6 | BFCL multi-turn | Avg. |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Qwen3-1.7B | Original | 35.52 | 37.40 | 21.98 | 33.69 | 30.34 | 12.88 | 31.79 |
| Qwen3-1.7B | ReDAPT | 50.63 | 60.10 | 32.29 | 50.36 | 41.79 | 38.63 | **47.03** |
| Qwen3-4B | Original | 64.69 | 65.21 | 45.52 | 54.30 | 47.33 | 32.88 | 55.41 |
| Qwen3-4B | ReDAPT | 76.35 | 82.71 | 62.81 | 68.19 | 60.11 | 46.38 | **70.04** |
| Qwen3-8B | Original | 68.65 | 68.44 | 43.85 | 56.81 | 48.85 | 41.50 | 57.32 |
| Qwen3-8B | ReDAPT | 83.96 | 86.35 | 69.69 | 75.54 | 67.18 | 51.88 | **76.54** |
| Qwen3-30B-A3B | Original | 73.02 | 71.98 | 53.33 | 61.56 | 55.73 | 32.63 | 63.12 |
| Qwen3-30B-A3B | ReDAPT | 87.29 | 90.21 | 77.50 | 78.05 | 72.33 | 51.38 | **81.07** |
| OLMo-3-7B-Think | Original | 68.02 | 72.50 | 45.00 | 55.02 | 49.24 | — | 57.96 |
| OLMo-3-7B-Think | ReDAPT | 77.81 | 75.63 | 56.15 | 66.49 | 61.26 | — | **67.47** |
| Ministral-3-8B-Reasoning | Original | 78.85 | 82.40 | 59.38 | 27.87 | 29.58 | — | 55.61 |
| Ministral-3-8B-Reasoning | ReDAPT | 80.63 | 83.75 | 63.02 | 70.52 | 66.41 | — | **72.87** |

**Avg.** gives each of the three math benchmarks and two LiveCodeBench
versions equal weight. BFCL is reported separately. The per-domain gains
in the [README](../README.md) pool problems within each domain before
averaging improvements across the evaluated models. For example, the
pooled code score gives v5 a weight of 279/410 and v6 a weight of 131/410.

## Evaluation protocol

The paper uses each model's native chat template, with thinking enabled
for Qwen3. The pass count stays fixed throughout generation. ReDAPT uses
three passes per token. All tasks use temperature 0.6 and top-p 0.95.

| Benchmark | Problems | Samples per problem | Top-k | Metric |
| --- | ---: | ---: | ---: | --- |
| AIME25, AIME26, HMMT25 | 30 each | 32 | 20 | Avg@32 |
| LiveCodeBench v5 | 279 | 4 | Disabled | Avg@4 |
| LiveCodeBench v6 | 131 | 4 | Disabled | Avg@4 |
| BFCL v3 multi-turn | 800 | 1 | 20 | Conversation success rate |

**Math.** Use an 81,920-token context, extending OLMo-3-7B-Think from
65,536 tokens. Append `Please reason step by step, and put your final answer within \boxed{}.`
to each problem. Math-Verify checks the boxed answer or final mathematical
expression against the reference.

**Code.** The v5 and v6 problem sets start on August 1, 2024 and February 1,
2025, respectively. Ask for a Python solution that completes the supplied
starter code or reads from standard input and writes to standard output.
Use an 81,920-token generation budget. The external grader extracts the
last fenced code block. A sample succeeds if it passes every benchmark
test, with a six-second timeout per test.

**Tool use.** BFCL v3 multi-turn uses an 81,920-token context and four
groups of 200 conversations covering standard tasks, long contexts,
missing functions and missing parameters. Each conversation receives
one binary result from the benchmark's multi-turn checks.

**Avg@k.** Divide the number of correct samples for each problem by
the number of attempts, then average across problems. A math problem
with one correct sample out of 32 contributes 1/32 to Avg@32 and would
contribute 1 to pass@32.

## Summarize externally graded results

Use one JSONL file per model and training method. Each line represents
one problem or BFCL conversation. The summarizer reads only scores.
Generation, grading, tool calls and execution of generated programs
are outside this command.

```jsonl
{"benchmark":"aime25","problem_id":"a25-01","correct":24,"attempts":32}
{"benchmark":"aime26","problem_id":"a26-01","correct":16,"attempts":32}
{"benchmark":"hmmt25","problem_id":"h25-01","correct":8,"attempts":32}
{"benchmark":"lcb_v5","problem_id":"v5-01","correct":4,"attempts":4}
{"benchmark":"lcb_v5","problem_id":"v5-02","correct":2,"attempts":4}
{"benchmark":"lcb_v6","problem_id":"v6-01","correct":1,"attempts":4}
{"benchmark":"bfcl","problem_id":"conversation-01","correct":1,"attempts":1}
```

Use the exact benchmark names above and a nonempty string `problem_id`
unique within each benchmark. Both counts must be integers. Include every
attempt in the denominator, counting unsuccessful attempts as failures.
For BFCL, `correct` is 0 or 1 for the entire conversation.

```bash
python -m evaluation.summarize --input runs/scores.jsonl
```

The command prints JSON with problem counts and percentages for each
benchmark present, pooled `math_avg32` and `code_avg4`, and the five-way
`avg`. It computes all means before rounding to two decimal places.
The illustrative subset above yields 50% on math, 58.33% on code, 100%
on BFCL and a five-way average of 50%.

For partial inputs, pooled scores cover only the supplied problems.
Missing domains and an average missing any of the five benchmarks return
`null`. Add `--require-full` to check the five benchmark sizes against the
paper. If BFCL is included, that flag also requires all 800 conversations.
