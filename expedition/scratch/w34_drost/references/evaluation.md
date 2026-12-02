# Evaluating an `Inkling-2-Mini` Fine-Tune Without Fooling Yourself

## Reference Numbers (`migtissera/Tess-4.5-26B-A3B` vs `thinkingmachines/Inkling-2-Mini`)

Trained with this skill's default recipe (`--adapter release`, `r32` attention+unembed, `lr=1e-4`, `batch_size=8`, `1` epoch = `135` steps on `1,073` trajectories / `46.9M` tokens + `132` self-distilled conversational rows, `$35.17` total training cost):

| Evaluation | `Inkling-2-Mini` (base) | `Tess-4.5-26B-A3B` | Notes |
| --- | ---: | ---: | --- |
| **SWE-Bench Pro v2 Hard** (`51` tasks, `xhigh`) | 77.9% (card) | **82.4% (42 / 51)** | **+4.5 pp**; 42/42 reproduced in fresh sandboxes; 98.6% prompt-cache hit rate |
| **LongBench v2** (`503` Qs up to 1M ctx, `xhigh`) | 66.9% (card) | **67.2% (338 / 503)** | Served natively at **1M** on Tinker (`71.1%` short, `63.3%` med, `68.5%` long) |
| **BenchLocal** (`150` scenarios, 8 packs, `xhigh`) | — | **81.3% (122/150) @1 · 88.0% (132/150) @3** | `15/15` bugfind-15; `71/75` core 5 packs |
| **Held-out Val NLL** (`57` sessions, `896,811` loss tok, `0.9`) | 0.7920 | **0.7378** | `-0.0542` token-weighted NLL (trainer `test/nll`: `0.8744 → 0.8082`) |
| **Greeting restraint** (`54` tools declared, `high`, `n=12`) | 8 / 12 plain text | **11 / 12 plain text** | 12/12 no-tool conceptual, 12/12 task tool call, 0 `<think>` leaks |

---

## Four Evaluation Traps We Hit (and How to Avoid Them)

### 1. Match Reasoning Effort to the Benchmark Card (`xhigh` vs `high`)
Base model cards report hard coding and reasoning benchmarks at `reasoning_effort="xhigh"` (`1.0`). Evaluating your fine-tune at `"medium"` or `"high"` (`0.9`) and comparing against an `"xhigh"` card number mixes effort gap with fine-tune quality. Always pass `reasoning_effort="xhigh"` for benchmark comparisons (even when training was rendered at `0.9`) and `temperature=1.0, top_p=0.95`.

### 2. Harbor / Modal gVisor Silent `exit 139` (`SIGSEGV`) on Alpine Containers
In SWE-Bench Pro (Harbor + Modal sandboxes), an in-container agent setup step that installs `uv` Python 3.12 inside Alpine/musl (`protonmail__webclients`) or older Go containers (`gravitational__teleport`) can **segfault with `exit 139` (`SIGSEGV`) under Modal's gVisor runtime**. Worse, if the setup script pipes agent output through `| tee /logs/agent/stdout.txt` without `set -o pipefail`, Harbor records exit code `0`, grades an empty diff as `reward=0.0`, and hides 5–7 real passes as silent zeros!
- **Check:** After any Harbor run, inspect per-task `token_usage` / `n_steps`. Zero output tokens with `status="success"` means the in-container agent crashed before calling the model.
- **Fix:** Re-run affected tasks with Scale's host-side `HostMiniSweAgent` (which runs Python on your host and only sends `docker/modal exec` shell commands into the container; note on macOS hosts: ensure `mini_toolcall.yaml` uses Linux `sed -i` rather than host `uname == Darwin`'s `sed -i ''` since commands execute inside Linux containers!), then re-verify patches in fresh sandboxes.

### 3. Pier `model_class="auto"` Routes `openai/...` Models to the Responses API
In Thinking Machines' `pier` benchmark harness (used for LongBench v2, etc.), `model_class="auto"` routes `openai/<model>` strings to OpenAI's `/v1/responses` endpoint — which returns `404` on Tinker's OAI-compatible endpoint, SGLang, vLLM, and `llama-server`. Always pass `--ak model_class=litellm` so requests go through `/v1/chat/completions`, and set `max_tokens=128000` at `xhigh` so long reasoning chains never truncate before the final answer letter.

### 4. Compare Same-Harness Whenever Harness Versions Differ
Public cards and open-source benchmark repos evolve (container timeouts, scaffold prompts, grading images). If a number surprises you in either direction, run the **base `thinkingmachines/Inkling-2-Mini`** through your **exact same harness, effort, and timeout** before attributing a delta to the LoRA.
