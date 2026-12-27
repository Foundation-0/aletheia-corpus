# Nanbeige4.3-3B · Tier 2 IH-4 · RTX 3080 Laptop GPU · R2
**HOLD** — IH-4 passed 3/5 direct prompts versus BF16’s 4/5. Only P3 regressed at the 192-token cap. Both passed 2/2 thinking checks.

The official Jinja template closes the thinking block before generation with `enable_thinking=False`. Greedy decoding used the exact R1 prompts, batch size 1 and EOS 166101.
Cells show judgment, generated tokens including any EOS, and stop reason. A capped answer passes only if it already delivers the requested result.

| Mode and cap | Prompt | BF16 streaming | Tier 2 IH-4 | Comparison |
|---|---|---|---|---|
| Direct 192 | P1 arithmetic | PASS 3 EOS | PASS 3 EOS | Both gave only 42 |
| Direct 192 | P2 algebra | PASS 192 cap | PASS 192 cap | Both derived x = 7 before cutoff |
| Direct 192 | P3 Python | PASS 192 cap | FAIL 192 cap | Only BF16 completed the function |
| Direct 192 | P4 logic | PASS 44 EOS | PASS 51 EOS | Both explained why no blip can be a tram |
| Direct 192 | P5 prose | FAIL 116 EOS | FAIL 73 EOS | Shared conceptual error |
| Default thinking 512 | P1 arithmetic | PASS 41 EOS | PASS 32 EOS | Both gave only 42 |
| Default thinking 512 | P2 algebra | PASS 150 EOS | PASS 222 EOS | Both derived and checked x = 7 |

BF16 direct P2 cut off in an optional verification heading. All four thinking generations reproduced their R1 token prefixes exactly.
On P3, BF16 closed the code fence and passed 100,101 sieve checks from −100 through 100,000. IH-4 stopped inside the loop before its increment and final `return True`. Its delivered `is_prime(5)` returned `None`. This result applies to the tested budget.
On P5, both attributed lower error to redistributing error itself. Spreading weight outliers can narrow the range a 4-bit scale must cover, allowing finer steps. BF16 also added a third sentence.

NVML board energy includes prefill and generation in each mode. Laptop power was uncontrolled. BF16 used CPU embedding lookup and streamed two layers from pinned memory instead of R1’s six, limiting energy comparisons across rounds.
| Model and mode | Tokens | Seconds | Avg W | J/tok | tok/J | Wh |
|---|---:|---:|---:|---:|---:|---:|
| BF16 direct | 547 | 84.6333008280053 | 52.678248483871805 | 8.150519288899336 | 0.12269156903437525 | 1.238426125285538 |
| IH-4 direct | 511 | 84.57628756000486 | 79.36603551658425 | 13.135977773675515 | 0.0761268035946284 | 1.8645790673189413 |
| BF16 thinking | 191 | 28.645777583005838 | 53.8268379572383 | 8.072835749316987 | 0.12387220935154122 | 0.42830878558876234 |
| IH-4 thinking | 254 | 41.893181241001 | 79.82979777764186 | 13.166630656422084 | 0.07594957480729858 | 0.9289789407586693 |

All 14 outputs had zero triple repeats or generation loops. Checked logits had NaN=0 and Inf=0. Peak sampled board memory was 7,349.25 MiB BF16 and 3,287.25 MiB IH-4.
Guarded wall time was 270 s, above the 180 s target and within 420 s. `POST_EXIT_VRAM_MIB=2`. All 988 expedition weight paths, sizes and mtimes matched.
IH-4 SHA-256 before and after matched the manifest and R1 at `a1dcaa194296acf7e15a30cc1287ba21ede2c13d6ff33fa7eb51ab14f120217f`.
Replay with `bash run_chat_eval_r2.sh`, then `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B seal_chat_eval_r2.py <printed-run-directory>`. [Verbatim completions, token IDs, judgments and NVML traces](metrics/nanbeige43_v2_chat_eval_r2_receipt.json)
