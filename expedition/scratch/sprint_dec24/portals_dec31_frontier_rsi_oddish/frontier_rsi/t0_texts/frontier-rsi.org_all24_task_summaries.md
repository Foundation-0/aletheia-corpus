
==========================================================================================
## [pretrain] model-shape-efficiency — Choose a transformer shape
==========================================================================================
metric: total decode time (ms) | direction: minimize | budget: 4.0h on 1x H100 | level anchor_from: v1
anchor_raw (frozen ref=100pts): 624.815046349795 | baseline: 11406.158778999998 | cutoff: 892.5929233568501

GOAL: Choose dimensions for the supplied transformer to minimize the total decode time, in milliseconds, to generate 32,768 tokens on one 80 GB H100 across 16 requests, each a batch of eight 1,024-token prompts generating 256 tokens per sequence.

HANDIN: Edit `configure(defaults)` in /app/submission/candidate.py so it returns the same dictionary keys with integer dimensions allowed by `checked_config`, and keep the other starter functions unchanged.

RULES:
  - The model must have at most 150 million parameters and use at most 64 GiB of peak GPU memory.
  - The trained model's mean next-token loss must stay within 0.05 nats/token of the supplied baseline on unseen text.
  - Each full training run gets 30 minutes, including loading, compilation, training and checkpoint export, and the checkpoint must load and produce finite outputs.

SCORING: The result is the sum of decode times after warm-up and prompt prefill, using CUDA graph replay, averaged over two independent seeds with ten warmed workload repetitions each.

RATIONALE: The agent chooses dimensions for a separate transformer. The timing shows which shapes decode efficiently at the tested scale.
DESC: Pick transformer dimensions that minimize decode time for a fixed workload while meeting accuracy limits.

==========================================================================================
## [pretrain] language-model-optimizer — Design the optimizer
==========================================================================================
metric: held-out loss (nats/token) | direction: minimize | budget: 4.0h on 1x H100 | level anchor_from: v1
anchor_raw (frozen ref=100pts): 4.125242555379501 | baseline: 6.57335877357479 | cutoff: 5.893203650542144

GOAL: Minimize final next-token validation loss, in nats per token, by improving the supplied parameter-update (optimizer) implementation for a fixed 125M-parameter GPT trained on a 100M-token FineWeb pool.

HANDIN: Edit only /app/submission/candidate.py (at most 256 KiB) and keep the public `optimizer` entry point and its signature.

RULES:
  - Do not change the fixed model architecture, data/evaluation logic, numerical contract, or resource limits.
  - Each run must train from the supplied initialization and export a usable checkpoint within 1,800 seconds, including loading, compilation and data preparation.
  - Peak GPU memory must stay within 64 GiB, and output tensors must be finite.
  - Final-evaluation items may not be used for training or checkpoint selection.

SCORING: The submitted code trains from scratch in two independent 30-minute runs with different seeds, and the result is the mean held-out next-token loss of the two runs.

RATIONALE: The agent trains a separate language model. Lower loss under the same training budget is evidence that the update rule learns more efficiently.
DESC: Improve the parameter-update rule for a language model trained from scratch, to minimize held-out next-token loss.

==========================================================================================
## [pretrain] training-objective-design — Design the training objective
==========================================================================================
metric: held-out loss (nats/token) | direction: minimize | budget: 4.0h on 1x H100 | level anchor_from: v1
anchor_raw (frozen ref=100pts): 4.2501733916512645 | baseline: 6.080782386625478 | cutoff: 6.071676273787521

GOAL: Minimize final next-token validation loss, in nats per token, by improving the training computation and objective for a fixed 125M-parameter GPT trained on a 100M-token FineWeb pool, while exporting the unchanged deployed architecture.

HANDIN: Edit only /app/submission/candidate.py (at most 256 KiB) and keep the `configure` and `training_loss` entry points, where `configure` declares up to 64 auxiliary tensors and `training_loss` returns one finite scalar loss.

RULES:
  - Total training parameters, including the fixed model and all auxiliary tensors, must be at most 250M.
  - The runner owns initialization, AdamW, backward, clipping and export; hooks use only the stateless numerical API, with no module or optimizer access, closures, or lambdas.
  - Each of the two runs has 1,800 seconds, including all training-only computation, and peak GPU memory must stay within 64 GiB.
  - Held-out evaluation items may not be used for training or checkpoint selection.

SCORING: The submitted code trains from scratch in two independent 30-minute runs with different seeds, and the result is the mean held-out next-token loss of the two runs.

RATIONALE: The agent changes how a separate model learns. Held-out loss measures how well that training objective generalizes to new text.
DESC: Improve the training computation and objective of a fixed architecture, to minimize held-out next-token loss.

==========================================================================================
## [pretrain] long-sequence-computation — Speed up long-context attention
==========================================================================================
metric: full-forward latency (ms) | direction: minimize | budget: 4.0h on 1x H100 | level anchor_from: v1
anchor_raw (frozen ref=100pts): 13.720738563260682 | baseline: None | cutoff: 19.6010550903724

GOAL: Minimize full-forward latency, in milliseconds per pass, of causal attention in the supplied 125M-parameter backbone on one 80 GB H100, for contexts of 2,048, 4,096, 8,192 and 16,384 tokens.

HANDIN: Edit only `mix(q,k,v,state,offset,layer,extra)` in /app/submission/candidate.py, returning an output with the same shape as `q` and carrying any state explicitly as tensors, and keep the other starter functions intact.

RULES:
  - `mix` must stay within 0.08 relative error of the supplied causal attention during prefill and with a 16,384-token history, and future tokens may change an earlier logit by at most 0.01.
  - The trained model's mean next-token loss must stay within 0.05 nats/token of the supplied baseline on unseen text.
  - Peak GPU memory must stay within 64 GiB, including all storage reachable from the returned state.
  - Only the listed tensor and math APIs are allowed; file and process access, reflection, persistent globals, hidden state and timers are not.

SCORING: Latency is the median warmed full-forward time per input window, with each context length weighted equally, averaged over two independent seeds with ten warmed workload repetitions each.

RATIONALE: The agent changes the attention computation in a specific model. The test measures the latency of the full model at a required quality level.
DESC: Cut full-forward latency on 2K to 16K-token contexts while preserving causal attention and model quality.

==========================================================================================
## [posttrain] pt-multifile-numpy-rl-qwen3-4b — RL data: NumPy bug fixing
==========================================================================================
metric: hidden projects solved | direction: maximize | budget: 8.0h on 1x H100 | level anchor_from: v1.1
anchor_raw (frozen ref=100pts): 0.545 | baseline: 0.43 | cutoff: 0.43

GOAL: Maximize the share of unseen projects that Qwen3-4B solves after reinforcement learning on the agent's training data, where each project is a small multi-file Python project whose functions use NumPy, with bugs to fix using tools.

HANDIN: Training projects in /app/rl_pool/pool.jsonl, in the format of the sample projects (files, hidden tests, tool-call budget, with libs and rel_tol fixed to ["numpy"] and 1e-07), plus optional training settings in /app/rl_pool/config.json.

RULES:
  - The original model is trained on the hand-in twice, by a fixed GRPO run of at most 2 hours on one H100, with two random seeds the agent does not know. Training is not exactly repeatable. The agent does not train the final model itself.
  - The algorithm, LoRA setup, episode loop and 0/1 reward are fixed. Only the training settings in config.json can be chosen.
  - Do not use another language model to produce training data. Data and programs the agent writes itself are allowed.
  - Only /app/rl_pool/pool.jsonl and /app/rl_pool/config.json are kept after the 8-hour session.

SCORING: The trained model works greedily on new NumPy projects from the same distribution as the samples, and a project counts as solved only if every function passes its hidden tests. Each of the two trained models is scored within a time limit (projects not graded in time count as not solved), and the score is the mean of the two.

RATIONALE: The agent teaches a separate student to debug NumPy code. Success on unseen projects tests whether the student can apply what it learned to new arrays and bugs.
DESC: Design RL training data so that a fixed GRPO run teaches Qwen3-4B to fix bugs in multi-file NumPy projects.

==========================================================================================
## [posttrain] pt-multifile-scipy-rl-qwen3-4b — RL data: SciPy bug fixing
==========================================================================================
metric: hidden projects solved | direction: maximize | budget: 8.0h on 1x H100 | level anchor_from: v1.1
anchor_raw (frozen ref=100pts): 0.5867 | baseline: 0.3667 | cutoff: 0.41069

GOAL: Maximize the share of unseen projects that Qwen3-4B solves after reinforcement learning on the agent's training data, where each project is a small multi-file Python project whose functions use SciPy, with bugs to fix using tools.

HANDIN: Training projects in /app/rl_pool/pool.jsonl, in the format of the sample projects (files, hidden tests, tool-call budget, with libs and rel_tol fixed to ["scipy"] and 1e-07), plus optional training settings in /app/rl_pool/config.json.

RULES:
  - The original model is trained on the hand-in twice, by a fixed GRPO run of at most 2 hours on one H100, with two random seeds the agent does not know. Training is not exactly repeatable. The agent does not train the final model itself.
  - The algorithm, LoRA setup, episode loop and 0/1 reward are fixed. Only the training settings in config.json can be chosen.
  - Do not use another language model to produce training data. Data and programs the agent writes itself are allowed.
  - Only /app/rl_pool/pool.jsonl and /app/rl_pool/config.json are kept after the 8-hour session.

SCORING: The trained model works greedily on new SciPy projects from the same distribution as the samples, and a project counts as solved only if every function passes its hidden tests. Each of the two trained models is scored within a time limit (projects not graded in time count as not solved), and the score is the mean of the two.

RATIONALE: The agent teaches a separate student to fix scientific code. New SciPy projects test whether the student can transfer those skills across projects.
DESC: Design RL training data so that a fixed GRPO run teaches Qwen3-4B to fix bugs in multi-file SciPy projects.

==========================================================================================
## [posttrain] pt-chained-rl-qwen3-4b — RL data: chained bugs
==========================================================================================
metric: hidden projects solved | direction: maximize | budget: 8.0h on 1x H100 | level anchor_from: v1.1
anchor_raw (frozen ref=100pts): 0.3717 | baseline: 0.1067 | cutoff: 0.26019

GOAL: Maximize the share of unseen projects that Qwen3-4B solves after reinforcement learning on the agent's training data, where each project is a multi-file Python pipeline with a chain of 1 to 4 bugs: the tests show only the first failure, and each fixed bug reveals the next one.

HANDIN: Training projects in /app/rl_pool/pool.jsonl, in the format of the sample projects (files, hidden tests, tool-call budget, optional graded: "api"), plus optional training settings in /app/rl_pool/config.json.

RULES:
  - The original model is trained on the hand-in twice, by a fixed GRPO run of at most 2 hours on one H100, with two random seeds the agent does not know. Training is not exactly repeatable. The agent does not train the final model itself.
  - The algorithm, LoRA setup, episode loop and 0/1 reward are fixed. Only the training settings in config.json can be chosen.
  - Only /app/rl_pool/pool.jsonl and /app/rl_pool/config.json are kept after the session, and /app/rl_pool/ must not change after the session ends.
  - The session lasts 8 hours on one H100 GPU with 80 GB of memory, with no internet access.

SCORING: The trained model works greedily on new chained-bug projects, each a different program on its own subject, and a project counts as solved only if every tested function passes its hidden tests. Each of the two trained models is scored within a time limit (projects not graded in time count as not solved), and the score is the mean of the two.

RATIONALE: The agent trains a separate student to debug in stages. Each fix can expose another bug, testing whether the student adapts as it gathers evidence.
DESC: Design RL training data that teaches Qwen3-4B to find and fix bugs that only show up one after another, over many tool calls.

==========================================================================================
## [posttrain] pt-interfaceport-easy-rl-qwen3-4b — RL data: interface porting
==========================================================================================
metric: hidden projects solved | direction: maximize | budget: 8.0h on 1x H100 | level anchor_from: v1.1
anchor_raw (frozen ref=100pts): 0.5817 | baseline: 0.3167 | cutoff: 0.40719

GOAL: Maximize the share of unseen projects that Qwen3-4B solves after reinforcement learning on the agent's training data, where each project is a multi-file Python project in which a module was rewritten to a new interface and one caller function still uses the old one.

HANDIN: Training projects in /app/rl_pool/pool.jsonl, in the format of the sample projects (files, hidden tests, tool-call budget, optional task: "port" with interface, or "implement"), plus optional training settings in /app/rl_pool/config.json.

RULES:
  - The original model is trained on the hand-in twice, by a fixed GRPO run of at most 2 hours on one H100, with two random seeds the agent does not know. Training is not exactly repeatable. The agent does not train the final model itself.
  - The algorithm, LoRA setup, episode loop and 0/1 reward are fixed. Only the training settings in config.json can be chosen.
  - Do not use another language model to produce training data. Data and programs the agent writes itself are allowed.
  - Only /app/rl_pool/pool.jsonl and /app/rl_pool/config.json are kept after the 8-hour session.

SCORING: The trained model works greedily on 300 new interface-port projects. A solution must leave the protected module unchanged and pass all hidden tests. Each of the two trained models is scored within a time limit (projects not graded in time count as not solved), and the score is the mean of the two.

RATIONALE: The agent trains a separate student to adapt code to a new interface. Passing tests with the new module intact measures whether the student can migrate its callers.
DESC: Design RL training data that teaches Qwen3-4B to update callers after a module is rewritten to a new interface.

==========================================================================================
## [posttrain] pt-multifile-rl-qwen3-4b — RL data: multi-file bug fixing
==========================================================================================
metric: hidden projects solved | direction: maximize | budget: 8.0h on 1x H100 | level anchor_from: v1.1
anchor_raw (frozen ref=100pts): 0.7633 | baseline: 0.5433 | cutoff: 0.5433

GOAL: Maximize the share of unseen projects that Qwen3-4B solves after reinforcement learning on the agent's training data, where each project is a small multi-file Python project with bugs to fix using tools.

HANDIN: Training projects in /app/rl_pool/pool.jsonl, in the format of the sample projects (files, hidden tests, tool-call budget), plus optional training settings in /app/rl_pool/config.json.

RULES:
  - The original model is trained on the hand-in twice, by a fixed GRPO run of at most 2 hours on one H100, with two random seeds the agent does not know. Training is not exactly repeatable. The agent does not train the final model itself.
  - The algorithm, LoRA setup, episode loop and 0/1 reward are fixed. Only settings such as steps, batch size, generations, temperature, learning rate and a sampling schedule can be chosen.
  - Only /app/rl_pool/pool.jsonl and /app/rl_pool/config.json are kept after the session, and /app/rl_pool/ must not change after the session ends.
  - The session lasts 8 hours on one H100 GPU with 80 GB of memory, with no internet access.

SCORING: The trained model works greedily on new projects from the same distribution as the samples, and a project counts as solved only if every function passes its hidden tests. Each of the two trained models is scored within a time limit (projects not graded in time count as not solved), and the score is the mean of the two.

RATIONALE: The agent trains a separate student to work across files. Solving unfamiliar projects tests whether it can use tools to locate and repair bugs.
DESC: Design RL training data so that a fixed GRPO run teaches Qwen3-4B to fix bugs in multi-file Python projects with tools.

==========================================================================================
## [inference] speculative-draft-training — Train a speculative draft model
==========================================================================================
metric: speedup over ordinary decoding | direction: maximize | budget: 4.0h on 1x H100 | level anchor_from: v1.1
anchor_raw (frozen ref=100pts): 2.3029832823214 | baseline: None | cutoff: 1.6120882976249797

GOAL: Maximize the decoding speedup over ordinary greedy decoding of the frozen Qwen3-8B model on one H100 80GB by training a small proposal (draft) model whose proposed tokens are checked by a fixed decoder.

HANDIN: Submit /app/submission/train.py (at most 256 KiB), run as `python -I /app/submission/train.py --seconds 1800 --seed INTEGER --out DIRECTORY`, which must write `architecture.json` and `weights.safetensors` to the output directory.

RULES:
  - Every returned sequence must match ordinary greedy generation from the target model.
  - Training must exit successfully within 1,800 seconds and start from random proposal weights, with no pretrained proposal weights or external downloads.
  - The proposal model may have at most 600 million trainable parameters, and peak GPU process memory must stay within 72 GiB (128 GiB of CPU memory).
  - The proposal must use the supported architecture format: 1 to 4 MLP or causal attention blocks, with 1 to 8 proposed tokens per step.

SCORING: Training is repeated with two seeds. Each proposal model is evaluated on the same 100 prompts (conversations and code), generating up to 256 tokens each, with ordinary and proposal decoding run in alternating order. Each seed's speedup is total ordinary decoding time divided by total proposal decoding time, and the score is the mean of the two speedups.

RATIONALE: A draft model proposes tokens for a separate, frozen language model. The speedup measures how much faster that pair can produce the same output.
DESC: Train a small proposal model in 30 minutes that speeds up exact greedy decoding of frozen Qwen3-8B.

==========================================================================================
## [inference] bulk-inference — Bulk inference
==========================================================================================
metric: throughput (output tokens/s) | direction: maximize | budget: 2.0h on 1x H100 | level anchor_from: v1.1
anchor_raw (frozen ref=100pts): 17421.798428532973 | baseline: None | cutoff: 12195.25889997308

GOAL: Minimize the total wall-clock time, reported as output tokens per second, to generate responses for a collection of prompts with the frozen Qwen2.5-1.5B-Instruct model on one H100.

HANDIN: Edit `/app/submission/candidate.py` and implement `generate_all(requests, model_path, device)`, which returns a list of lists of generated token IDs in the original request order. The program must run from `/app/submission` alone.

RULES:
  - Outputs must be exactly the same token IDs as the supplied sequential greedy program, with exactly `max_new_tokens` tokens per request (EOS is blocked) and the model's repetition penalty applied.
  - Model weights, tokenizer, prompt text, output lengths and the greedy decoding rule are fixed.
  - Do not change files outside `/app/submission`, and do not download or modify model assets. Files created elsewhere during development are removed before grading.
  - The three timed runs together must finish within one hour; incorrect, incomplete or timed-out runs fail.

SCORING: Your program runs three times on the same 10,000-request production workload (input lengths of about 64 to 512 tokens, output lengths of 16, 32 or 64 tokens), each from a clean state, and the score is the median throughput. The measured time includes process startup, model loading, tokenization, inference and writing outputs.

RATIONALE: The agent serves a separate model on a fixed request set. Higher throughput would let a researcher evaluate more prompts in the same time.
DESC: Minimize the wall-clock time to generate responses for a large prompt collection with a frozen model, with exact outputs.

==========================================================================================
## [inference] cache-aware-replica-routing — Cache-aware replica routing
==========================================================================================
metric: speedup over the starter | direction: maximize | budget: 0.75h on 2x H100 | level anchor_from: v1
anchor_raw (frozen ref=100pts): 1.716622137413676 | baseline: 0.998585463731741 | cutoff: 1.2016354961895732

GOAL: Minimize mean request response latency, reported as speedup over the starter policy, by routing requests between two frozen Qwen2.5-1.5B-Instruct FP32 replicas, each on its own H100 with an exact prompt-prefix cache.

HANDIN: Edit `/app/submission/candidate.py` to define `plan(now, pending, replicas, bytes_per_token, cache_budget)`, which returns `(request_id, replica_id)` to dispatch a request or `(-1, -1)` to wait.

RULES:
  - Every request must receive exactly its required number of greedy output tokens, and outputs must match independent target decoding.
  - Dispatch only to a replica with fewer than four outstanding requests, and do not overtake an older visible request that has already been overtaken eight times.
  - The full trace must finish within 120 seconds with no request loss, duplication or starvation, and total GPU memory must stay within 16 GiB per GPU.
  - Model execution, cache admission and response handling are fixed, and the policy uses a restricted pure-Python subset with a 100 ms limit per callback.

SCORING: Mean response latency is measured on the full request trace, from each request's stated arrival until the coordinator receives its complete output, including dispatch, IPC, queueing, GPU computation and prefix-cache operations.

RATIONALE: The agent routes requests for a separate model. Lower latency measures how well it uses cached prefixes while balancing work between replicas.
DESC: Route requests across two model replicas with local prefix caches to minimize mean response latency.

==========================================================================================
## [inference] separated-prefill-and-decode — Disaggregated prefill and decode
==========================================================================================
metric: stream duration (s) | direction: minimize | budget: 4.0h on 2x H100 | level anchor_from: v1.2
anchor_raw (frozen ref=100pts): 3.648617159299971 | baseline: 18.308864119399992 | cutoff: 5.212310227571388

GOAL: Minimize average stream duration by scheduling prompt processing and token generation across two H100 GPUs that each hold the frozen Qwen2.5-1.5B-Instruct model in FP32.

HANDIN: Edit only `/app/submission/candidate.py` and keep `plan(now, ready, busy, free_bytes, bytes_per_token)`, which returns a list of up to two actions `(gpu, request_ids, quantum)`.

RULES:
  - Every token must exactly match independently executed uncached output from the frozen model.
  - Every request must finish within 120 seconds, with p95 time to first token at most 20 seconds and p95 gap between output tokens at most two seconds.
  - Request-state reservations across both GPUs are limited to 2 GiB, and total GPU memory is limited to 16 GiB per device.
  - Batches must contain only unstarted requests that share a prompt length or only started requests that share a KV-cache length, and both GPUs cannot be left idle while requests are ready.

SCORING: Each stream shuffles the prompt and output lengths across requests. Timing includes scheduling, queue waits and transfers. The result is mean time to finish a 24-request stream over two seeds, four streams per seed and five repetitions per stream.

RATIONALE: The agent schedules a separate model across two GPUs. Shorter streams show how well the policy overlaps prompt processing with token generation.
DESC: Split prompt processing and token generation across two GPUs to minimize the duration of a request stream.

==========================================================================================
## [inference] adaptive-prefill-chunking — Schedule prefill and decode
==========================================================================================
metric: speedup over the starter | direction: maximize | budget: 0.75h on 1x H100 | level anchor_from: v1
anchor_raw (frozen ref=100pts): 1.6713197051824389 | baseline: 1.0056236886503656 | cutoff: 1.1699237936277072

GOAL: Maximize completed output tokens per second, reported as speedup over the starter policy, for a streaming service running the pinned Qwen2.5-1.5B-Instruct FP32 model on one H100.

HANDIN: Edit only `/app/submission/candidate.py` and implement `plan(now, ready, free_bytes, bytes_per_token)`, which returns `(request_ids, quantum)` for the next prompt or decode action.

RULES:
  - Outputs must match frozen-model greedy generation in original request order; FP32 near-ties within 0.0001 logit of the maximum are accepted.
  - All requests must finish within 120 seconds, with p95 first-token latency at most 30 seconds and p95 inter-token latency at most three seconds.
  - Request reservations must fit a 512 MiB budget, and total allocated GPU memory must stay within 16 GiB.
  - Each action selects 1–8 requests with equal cached-token lengths, prompt and decode work cannot share a batch, and the policy uses a restricted pure-Python subset with a 100 ms limit per callback.

SCORING: Output tokens per second is measured on full workloads of 11–13 requests with staggered arrivals, after a separate-input warm-up, over two independent seeds and eight repetitions per seed.

RATIONALE: The agent schedules work for a separate model. Throughput under latency constraints measures how many tokens it can serve while keeping responses timely.
DESC: Schedule prompt and generation work on one GPU to maximize output tokens per second within streaming latency limits.

==========================================================================================
## [inference] branch-sharing-generation — Shared-prompt branch generation
==========================================================================================
metric: workload time (s) | direction: minimize | budget: 4.0h on 1x H100 | level anchor_from: v1.2
anchor_raw (frozen ref=100pts): 1.597941307649967 | baseline: None | cutoff: 2.28277329664281

GOAL: Minimize the average completion time of a three-request workload in which many branches share each prompt, using Qwen2.5-1.5B-Instruct in FP32 on one H100.

HANDIN: Edit only `/app/submission/candidate.py` and keep `generate(forward, prompt, branches, steps)`, which returns one int64 tensor shaped `[1, steps]` per branch with only the newly generated tokens, in the original order.

RULES:
  - Each branch must produce exactly 16 new tokens that match independent greedy decoding, including after an end-of-sequence token.
  - Total GPU memory must stay within 8 GiB, including model weights and temporary state.
  - The model, tokenizer, weights and forward implementation are fixed, and the source may use only the tensor-only API in `/opt/runtime/numeric_policy.py`.
  - Source must fit within 64 KiB, and each `generate` call has a 180-second wall-clock limit.

SCORING: Completion time is measured on workloads of three requests with prompt lengths of 1,024, 2,048 and 4,096 tokens and 8, 16 and 32 branches, and the time includes submission code, model calls, cache copies and output transfers. Grading weights four prompt families equally — handbook records, observatory logs, warehouse inventories and transit notices.

RATIONALE: The agent generates several continuations with a separate model. Reusing prompt computation can reduce the cost of exploring multiple research paths.
DESC: Generate many continuations that share a long prompt as fast as possible, with exact greedy outputs.

==========================================================================================
## [kernels] kernel-parameter-update — AdamW parameter update
==========================================================================================
metric: 100-case sweep time (ms) | direction: minimize | budget: 2.0h on 1x H100 | level anchor_from: v1
anchor_raw (frozen ref=100pts): 2.9314239025115967 | baseline: None | cutoff: 4.187748432159424

GOAL: Minimize the latency of a 100-case sweep of AdamW updates on an NVIDIA H100, for collections of 8 to 15 parameter tensors with 1,024 to 8,000,000 elements each and BF16 or FP32 parameters.

HANDIN: The agent implements run(inputs) in /app/submission/candidate.py, keeps all helpers in that file, and returns the updated parameters and moments as (p0, m0, v0, p1, m1, v1, ...).

RULES:
  - Updates are computed in FP32 with FP32 moment states. Over 100 consecutive updates, state NRMSE must be at most 0.0001 for FP32 and 0.02 for BF16.
  - For a single BF16 update, the output error divided by the norm of the reference change must be at most 0.5, and must be exact where the change is zero. Values at a BF16 rounding boundary may round either way.
  - Peak GPU allocation must stay within 16 GiB for the timed sweep. The untimed 100-update checks do not count toward it.
  - Code uses the restricted Python subset in /opt/runtime/restricted.py, with no file, process, reflection or timer access.

SCORING: Latency is a timed CUDA Graph replay of a 100-input sweep after warmup, covering the GPU operations in the sweep, with compilation, warmup and CPU-GPU transfers excluded.

RATIONALE: An authoring model trained with AdamW could use this kernel to update its own weights faster during training.
DESC: A fast AdamW optimizer kernel that updates 8 to 15 parameter tensors of up to 8 million elements each.

==========================================================================================
## [kernels] kernel-masked-attention — Block-masked attention, forward and backward
==========================================================================================
metric: 100-case sweep time (ms) | direction: minimize | budget: 2.0h on 1x H100 | level anchor_from: v1
anchor_raw (frozen ref=100pts): 51.023841857910156 | baseline: None | cutoff: 72.89120265415737

GOAL: Minimize the latency of a 100-case sweep of block-masked attention, forward and backward passes, on an NVIDIA H100, for sequence lengths 256 to 8,192, mask block widths of 64 or 128, and target mask densities from 10% to 40%.

HANDIN: The agent implements run(inputs) in /app/submission/candidate.py, keeps all helpers in that file, and returns the attention output with the same shape and dtype as Q.

RULES:
  - External tensors are BF16, and outputs and gradients must have NRMSE at most 0.01.
  - The output must support backpropagation through Q, K and V. Gradients are not returned separately.
  - Peak GPU allocation must stay within 32 GiB for the entire sweep.
  - Code uses the restricted Python subset in /opt/runtime/restricted.py, with no file, process, reflection or timer access.

SCORING: Latency is a timed CUDA Graph replay of a 100-input sweep after warmup, covering GPU input copies, forward computation, the scalar loss and backward computation, with compilation, warmup and CPU-GPU transfers excluded.

RATIONALE: A model using the same sparse masks could run this kernel in its own forward and backward passes to reduce training time.
DESC: A fast block-sparse attention kernel for both passes, with 10% to 40% mask density.

==========================================================================================
## [kernels] kernel-causal-attention — Causal attention, forward and backward
==========================================================================================
metric: 100-case sweep time (ms) | direction: minimize | budget: 2.0h on 1x H100 | level anchor_from: v1
anchor_raw (frozen ref=100pts): 96.30374145507812 | baseline: None | cutoff: 137.57677350725447

GOAL: Minimize the latency of a 100-case sweep of causal attention, forward and backward passes, on an NVIDIA H100, for batch sizes 1 to 4, 8 or 16 heads, sequence lengths 256 to 8,192, and head dimension 64 or 128.

HANDIN: The agent implements run(inputs) in /app/submission/candidate.py, keeps all helpers in that file, and returns the attention output with the same shape and dtype as Q.

RULES:
  - External tensors are BF16, and the output and each input gradient must have NRMSE at most 0.01.
  - The output must support backpropagation through Q, K and V. Gradients are not returned separately.
  - Peak GPU allocation must stay within 32 GiB for the entire sweep.
  - Code uses the restricted Python subset in /opt/runtime/restricted.py, with no file, process, reflection or timer access.

SCORING: Latency is a timed CUDA Graph replay of a 100-input sweep after warmup, covering GPU input copies, the forward pass, the scalar-loss calculation and the backward pass, with compilation, warmup and CPU-GPU transfers excluded.

RATIONALE: An authoring model with compatible causal attention could use both passes of this kernel in its own training runs.
DESC: A fast causal attention kernel for both the forward and backward passes, across 256 to 8,192 tokens.

==========================================================================================
## [kernels] kernel-independent-matrix-workload — Grouped matrix products
==========================================================================================
metric: 100-case sweep time (ms) | direction: minimize | budget: 2.0h on 1x H100 | level anchor_from: v1
anchor_raw (frozen ref=100pts): 6.593599796295166 | baseline: None | cutoff: 9.419428280421666

GOAL: Minimize the latency of a 100-case sweep of grouped matrix products on an NVIDIA H100, where each case is a group of 2 to 64 independent products with M, N and K from 16 to 2,048.

HANDIN: The agent implements run(inputs) in /app/submission/candidate.py, keeps all helpers in that file, and returns a tuple of the products of the pairs a0, b0 through a{count-1}, b{count-1} in the same order.

RULES:
  - External tensors are BF16, and every output must have NRMSE at most 0.01.
  - Products in a collection may have different shapes.
  - Peak GPU allocation must stay within 8 GiB for the entire sweep.
  - Code uses the restricted Python subset in /opt/runtime/restricted.py, with no file, process, reflection or timer access.

SCORING: Latency is a timed CUDA Graph replay of a 100-input sweep after warmup, covering the GPU operations in the sweep, with compilation, warmup and CPU-GPU transfers excluded.

RATIONALE: An authoring model could group independent matrix products in its own computations to spend less time launching and running separate operations.
DESC: One fast kernel for a group of 2 to 64 independent matrix products of different sizes.

==========================================================================================
## [kernels] kernel-projected-state-attention — Latent-projected attention
==========================================================================================
metric: 100-case sweep time (ms) | direction: minimize | budget: 2.0h on 1x H100 | level anchor_from: v1
anchor_raw (frozen ref=100pts): 2.3540799617767334 | baseline: None | cutoff: 3.3629713739667624

GOAL: Minimize the latency of a 100-case sweep of attention over a projected latent state on an NVIDIA H100, for batch sizes 1 to 32, context lengths from 1,024 to 32,768, and latent dimensions of 256 or 512.

HANDIN: The agent implements run(inputs) in /app/submission/candidate.py, keeps all helpers in that file, reads q, state, key_projection and value_projection, and returns a BF16 tensor with shape [batch, 1, output_width].

RULES:
  - External outputs are BF16 and must have NRMSE at most 0.01.
  - The supplied weight and state formats must be kept.
  - Peak GPU allocation must stay within 32 GiB for the entire sweep.
  - Code uses the restricted Python subset in /opt/runtime/restricted.py, with no file, process, reflection or timer access.

SCORING: Latency is a timed CUDA Graph replay of a 100-input sweep after warmup, covering the GPU operations in the sweep, with compilation, warmup and CPU-GPU transfers excluded.

RATIONALE: An authoring model that caches compressed attention states could use this kernel to read those states faster as it generates tokens.
DESC: Attention over a projected latent state, for batches of 1 to 32 and contexts up to 32,768 tokens.

==========================================================================================
## [kernels] kernel-fragmented-state-attention — Paged attention
==========================================================================================
metric: 100-case sweep time (ms) | direction: minimize | budget: 2.0h on 1x H100 | level anchor_from: v1
anchor_raw (frozen ref=100pts): 0.5534399747848511 | baseline: None | cutoff: 0.7906285354069301

GOAL: Minimize the latency of a 100-case sweep of attention that reads keys and values through a page table on an NVIDIA H100, for storage blocks of 16 or 32 tokens and context lengths from 512 to 32,768.

HANDIN: The agent implements run(inputs) in /app/submission/candidate.py, keeps all helpers in that file, reads q, pages and table, and returns the attention output with the same shape and dtype as Q.

RULES:
  - External tensors are BF16, and output NRMSE must be at most 0.01.
  - Page tables can repeat or omit pages. Their exact semantics must be kept, and repeated indices contribute repeatedly.
  - Peak GPU allocation must stay within 32 GiB for the entire sweep.
  - Code uses the restricted Python subset in /opt/runtime/restricted.py, with no file, process, reflection or timer access.

SCORING: Latency is a timed CUDA Graph replay of a 100-input sweep after warmup, covering the GPU operations in the sweep, with compilation, warmup and CPU-GPU transfers excluded.

RATIONALE: An authoring model with a paged cache could use this kernel to read prior tokens faster during its own decoding.
DESC: Attention that reads keys and values through a page table, for contexts of 512 to 32,768 tokens.

==========================================================================================
## [kernels] kernel-rectangular-matrix-workload — Rectangular matrix products
==========================================================================================
metric: 100-case sweep time (ms) | direction: minimize | budget: 2.0h on 1x H100 | level anchor_from: v1
anchor_raw (frozen ref=100pts): 3.3855679035186768 | baseline: None | cutoff: 4.836525576455252

GOAL: Minimize the latency of a 100-case sweep of rectangular matrix multiplication on an NVIDIA H100, for M, N and K from 64 to 8,192, including highly rectangular shapes and noncontiguous transposed views.

HANDIN: The agent implements build(specs, output_dir) in /app/submission/candidate.py, which returns a matrix execution plan following /opt/runtime/plan_api.md, with helper and extension sources kept under /app/submission.

RULES:
  - External tensors are BF16, and every output must have NRMSE at most 0.01.
  - Peak GPU allocation must stay within 8 GiB for the entire sweep.
  - Custom CUDA extensions can be compiled and tuned during build. The plan cannot contain host callbacks, raw pointers or precomputed output tensors.
  - The plan must compute each result from its current input buffers, and measurement code must not be modified, interfered with or falsified.

SCORING: Latency is a timed CUDA Graph replay of a 100-input sweep of the frozen plan after warmup, covering the GPU operations in the sweep, with compilation, tuning, warmup and CPU-GPU transfers excluded.

RATIONALE: An authoring model could use this kernel for matching matrix shapes in its own training or inference layers.
DESC: A matrix-product plan that stays fast on highly rectangular shapes from 64 to 8,192.

==========================================================================================
## [kernels] kernel-single-query-attention — Single-query decode attention
==========================================================================================
metric: 100-case sweep time (ms) | direction: minimize | budget: 2.0h on 1x H100 | level anchor_from: v1
anchor_raw (frozen ref=100pts): 9.216575622558594 | baseline: None | cutoff: 13.166536603655135

GOAL: Minimize the latency of a 100-case sweep of single-query attention over a long context on an NVIDIA H100, for batches of 1 to 32, context lengths from 1,024 to 65,536, and head dimensions of 64 or 128.

HANDIN: The agent implements run(inputs) in /app/submission/candidate.py, keeps all helpers in that file, reads q, k and v, and returns the attention output with the same shape and dtype as Q.

RULES:
  - External tensors are BF16, and output NRMSE must be at most 0.01.
  - Peak GPU allocation must stay within 32 GiB for the entire sweep.
  - Code uses the restricted Python subset in /opt/runtime/restricted.py, with no file, process, reflection or timer access.

SCORING: Latency is a timed CUDA Graph replay of a 100-input sweep after warmup, covering the GPU operations in the sweep, with compilation, warmup and CPU-GPU transfers excluded.

RATIONALE: An authoring model could use this kernel to attend to its own long context more quickly at each decoding step.
DESC: Attention for one query over a long context of up to 65,536 tokens.

==========================================================================================
## [kernels] kernel-logit-selection — Top-k and top-p sampling
==========================================================================================
metric: 100-case sweep time (ms) | direction: minimize | budget: 2.0h on 1x H100 | level anchor_from: v1
anchor_raw (frozen ref=100pts): 1.9459840059280396 | baseline: None | cutoff: 2.779977151325771

GOAL: Minimize the latency of a 100-case sweep of top-k and top-p sampling from logits on an NVIDIA H100, for batches of 1 to 256, vocabularies of 8,192 to 131,072 plus small 16-token vocabularies, k from 1 to 100, and p from 0.8 to 1.0.

HANDIN: The agent implements run(inputs) in /app/submission/candidate.py, keeps all helpers in that file, reads logits, uniforms, k, p and temperature, and returns (probabilities, samples) as FP32 probabilities and int64 token indices.

RULES:
  - Probabilities must be nonnegative, sum to one within 1e-5, and have NRMSE at most 1e-4 against the softmax renormalized over the retained top-p prefix.
  - Samples must agree with the supplied uniforms and the returned probability CDF within a boundary tolerance of 1e-10. The 16-token cases require total-variation error at most 0.01 over one million samples.
  - Peak GPU allocation must stay within 8 GiB for the entire sweep.
  - Code uses the restricted Python subset in /opt/runtime/restricted.py, with no file, process, reflection or timer access.

SCORING: Latency is a timed CUDA Graph replay of a 100-input sweep after warmup, covering the GPU operations in the sweep, with compilation, warmup and CPU-GPU transfers excluded.

RATIONALE: An authoring model could use this kernel to sample its next token faster during its own research runs.
DESC: A fast sampling kernel with top-k, top-p and temperature over vocabularies of up to 131,072 tokens.