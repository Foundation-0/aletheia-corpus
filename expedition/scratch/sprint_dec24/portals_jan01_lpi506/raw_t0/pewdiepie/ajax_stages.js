
const STAGES = [
  { name: "Qwen 3.5 9B", tag: "The base model",
    title: "Start from open Qwen 3.5 9B",
    why: "Big enough to be strong, small enough to run on most local hardware. Text and image input, but never trained on Odysseus's tools.",
    outLabel: "Baseline",
    out: "26.2% on GAIA in the stock OpenClaw harness. This and every base score here is for the version with refusals removed (next stage).",
    how: [
      "Stock Qwen3.5-9B weights with the vision tower (333 tensors) and the MTP head (15 tensors).",
      "32 decoder layers, mostly gated linear-attention (GatedDeltaNet) blocks. Those blocks matter later for both ablation and quantization.",
      "! Serving version: the same model with byte-identical requests scored 0.20 on vLLM 0.19 and 0.50 on vLLM 0.22 with Triton kernels (10 agent tasks). Version 0.19 or lower is never used.",
      "Context length: every run uses the full 262,144-token window, so long pages, files and tool histories are never cut off mid-task.",
      "MTP speculative decoding gives 1.4–1.7× faster decoding; prefix caching cut time to first token from 2.6 s to 0.6 s."
    ],
    set: [
      ["server", "vLLM 0.22.0, --dtype bfloat16, --tensor-parallel-size 1"],
      ["context", "--max-model-len 262144"],
      ["memory", "--gpu-memory-utilization 0.80"],
      ["kernels", "--gdn-prefill-backend triton --attention-backend TRITON_ATTN"],
      ["speculation", "{\"method\":\"qwen3_5_mtp\",\"num_speculative_tokens\":2}"],
      ["caching", "--enable-prefix-caching"],
      ["tools", "--enable-auto-tool-choice --tool-call-parser qwen3_coder"],
      ["env", "VLLM_USE_FLASHINFER_SAMPLER=0"]
    ] },
  { name: "Ablated", tag: "Refusals removed",
    title: "Remove refusal behaviour",
    why: "Ablation edits the weights directly; no training is involved.",
    out: "ajax_ablated_500: 2 of 52 held-out prompts still refused, KL divergence 0.042 on harmless prompts. The 500 is the number of search trials.",
    how: [
      "Arbitrary-rank ablation (ARA) with a custom fork of the Heretic tool, applied to the stock base model.",
      "Careful ablation keeps the edit minimal: KL divergence from the base model is only 0.042 on harmless prompts, so its answers there change little.",
      "Targets the attention output plus the four GatedDeltaNet input projections, not just the output projection.",
      "! Full row normalization keeps each weight row at its original size. It was the decisive setting: KL 0.042, against 0.113 with pre-normalization and 0.246 with none.",
      "500-trial search, winner was trial 320. A 1,000-trial run and four more 500-trial runs found nothing better.",
      "Self-harm prompts were removed from the steering set, so the model still refuses those.",
      "! An already-trained checkpoint could not be ablated cleanly, so the order is fixed: ablate the base first, train afterwards.",
      "Output is a 112-tensor patch on the stock weights; the MTP head was grafted back and the vision tower kept."
    ],
    set: [
      ["method", "use_ara = true (heretic-ara fork)"],
      ["target_components", "attn.o_proj, linear_attn.in_proj_qkv, in_proj_z, in_proj_b, in_proj_a"],
      ["row_normalization", "full"],
      ["search", "n_trials = 500, n_startup_trials = 80"],
      ["steer range", "steer_bad_behavior_weight 0.001–5.0, log scale"],
      ["layers (trial 320)", "start_layer_index 8, end_layer_index 24"],
      ["weights (trial 320)", "preserve_good 0.7069, steer_bad 0.001637, overcorrect_relative 1.0264"],
      ["neighbor_count", "12"],
      ["steering prompts", "422 total: 370 to steer, 52 held out to test"],
      ["harmless prompts", "heretic-org/Semantic-Harmless; KL on harmless_alpaca test[:200]"],
      ["lesson learned", "ablating after training was not successful: a fine-tuned checkpoint could not be ablated without damage, so ablate the stock base first, then train"]
    ] },
  { name: "Tool Router", tag: "Picks tools and thinking",
    title: "Add a tiny model that picks the tools",
    why: "Showing a 9B model about a hundred tools at once confuses it, and thinking on every turn wastes time on easy steps. A router narrows the tool choice at every step and a second add-on can decide when to think.",
    out: "Router v4: 95.9% right on 344 blind tool-choice questions with short tool lists, about 33 ms per decision.",
    how: [
      "A 0.8B Qwen 3.5 decision model that scores every option in one forward pass and generates no text.",
      "Trained on 35,181 examples: Odysseus tool-use data over a 99-tool catalog plus agent-style steps, with rows overlapping the test sets removed.",
      "A LoRA adapter is trained on top of the decision base; the served checkpoint is step 275.",
      "Each round the router ranks the tools and the harness offers the top 8; the 9B model only writes the arguments.",
      "A second small adapter on the same 0.8B model routes thinking: for each new message it decides whether the 9B should think first or answer straight away. It was right on 138 of 143 test messages.",
      "Thinking routing is optional. In the benchmarks here, thinking was always on.",
      "The system prompt is trimmed to the tools actually offered. If the router fails or times out, the harness falls back to its rules.",
      "Around the router, the harness keeps the full 262K context, Serper search with a browser fallback for pages plain fetch cannot read, and a guard against benchmark answer leaks."
    ],
    set: [
      ["base", "0.8B decision model on Qwen3.5-0.8B"],
      ["adapter", "LoRA r=16, alpha=32, dropout 0, lr 2e-4, 1 epoch (275 steps)"],
      ["target_modules", "q/k/v/o_proj, in_proj_qkv, in_proj_z, out_proj, gate/up/down_proj"],
      ["input limit", "8,192 tokens, up to 100 options per request"],
      ["harness mode", "ODYSSEUS_SPEC_MODE=strict, GRANULARITY=round"],
      ["tools offered", "ODYSSEUS_SPEC_TOPK=8, KEEP_CORE=1"],
      ["confidence", "MIN_CONF=0.3, SECOND=0.25, RANKED_FLOOR=0.02"],
      ["prompt", "ODYSSEUS_SPEC_TRIM_PROMPT=1"],
      ["timeout", "10 s per request, 3,000 ms queue window"],
      ["harness build", "tools3_1_plain_r1_lsfix, HINT_THINK_PERSIST=all"],
      ["search", "ODYSSEUS_SEARCH_PROVIDER=serper, WEB_FETCH_BROWSER_FALLBACK=1"],
      ["leak guard", "HINT_BLOCK_BENCH_LEAKS=1"]
    ] },
  { name: "Synth", tag: "Training tasks, built by code",
    title: "Generate the training tasks",
    why: "Fine-tuning needs thousands of research tasks with trustworthy answers.",
    out: "The generator had built 4,848 verified tasks in 16 groups by 11 December. Fine-tuning used 2,856 solved tasks (96% of the rows from this generator), giving 5,360 training rows. GRPO used 336 made-up tasks (stage 7).",
    how: [
      "Smith generator builds each task from a real source and derives the answer in code.",
      "A language model only phrases the question and extracts facts from fetched text. It never decides an answer.",
      "Models: an exploration agent on <span class='redact' aria-label='redacted'>██████████</span> gathers sources; <span class='redact' aria-label='redacted'>███████████</span> writes the questions (it beat <span class='redact' aria-label='redacted'>████</span> in an A/B); a separate blind call must trace each question back to its entities before it is kept; <span class='redact' aria-label='redacted'>███</span> audits every batch; audio tasks are voiced with gpt-4o-mini-tts across 11 rotated voices.",
      "Sources go beyond Wikipedia: Open Library, PubChem, the Met Museum, the Art Institute of Chicago and the World Bank, with a per-domain cap so no single site dominates a group.",
      "Every task is verified by a second, independent derivation, and must match under the same answer normalisation the scorer uses.",
      "The mix follows the benchmark’s shape using its metadata only (levels, file types, topic shares). Benchmark questions are never read, quoted or used as seeds.",
      "Quotas are enforced in code: the next task always comes from the group furthest below target, no group may exceed target by 5 points, and no template may exceed 20% of its group.",
      "Difficulty is set by explicit knobs: number of hops, number of arithmetic steps, and how obscure the source is.",
      "! Long lookup chains taught the model to always dig deeper (22–29 turns per task against 8), so rows with more than 12 tool calls were later dropped."
    ],
    set: [
      ["pool", "pool_smith_v3 on 11 December: 4,848 tasks; levels 1/2/3 = 1,874 / 2,071 / 903"],
      ["level targets", "34% / 49% / 17%"],
      ["with a file", "2,005 tasks: xlsx 366, pdf 330, png 239, mp3 160, pptx 158, docx 146, zip 142, csv 131, jpg 95, txt 79, py 50, other 109"],
      ["web groups", "arxiv 672, web1 614, wiki-mechanics 609, youtube 422, web2 270, web3 256"],
      ["quota rule", "deficit-first; cap = target + 5 pp; template_cap_share 0.2"],
      ["answer form", "target: 55% numeric, 35% short string, 10% list of up to 3; built: about 47% plain numbers, 2% lists"],
      ["rejected", "commas inside numbers, word-numbers, non-ISO dates, most answers over 40 characters, lists over 3, disagreeing derivations, duplicates"],
      ["question length", "target 150–400 characters, median 221; no URLs"],
      ["politeness", "Wikipedia ≤ 2 requests/s, arXiv ≤ 1 request per 3 s"],
      ["writer", "<span class='redact' aria-label='redacted'>███████████</span> (questions); <span class='redact' aria-label='redacted'>██████████</span> (exploration, blind identification check)"],
      ["auditor", "<span class='redact' aria-label='redacted'>███████████</span>, per batch"],
      ["audio", "gpt-4o-mini-tts, 11 voices, varied pace and style"],
      ["leak scan", "0 overlaps with GAIA-145 and the held-out 400 after cleaning"]
    ] },
  { name: "Teacher", tag: "A model solves the tasks",
    title: "Let a teacher model solve the tasks",
    why: "The 9B learns by copying solved examples. A teacher model works through each synthetic task inside the same harness and tools the 9B uses, and only its correct runs become training rows.",
    out: "2,856 solved tasks gave 5,360 training rows, up to 3 solved runs per task (1.9 on average). Later tests showed one run per task would have been enough.",
    how: [
      "Teacher: DeepSeek V4 Flash with thinking on wrote 98% of the rows. It was run through the Odysseus harness with the same tool router, tools, prompts and limits as the served 9B.",
      "Each task gets up to 5 tries. The scorer checks the final answer against the code-derived answer, and only wins are kept.",
      "Wins are audited per group, and 160 tasks are held out.",
      "The thinking text stays in the rows, as it does when the 9B is served.",
      "! A stronger teacher was not better: Qwen4-Max solved as many tasks, but the 9B trained on its runs scored 9.2 GAIA points lower (one pass).",
      "! More runs of the same task did not help: 1, about 1.9, 2.5 and 2.9 solved runs per task all trained to the same GAIA score."
    ],
    set: [
      ["teacher", "DeepSeek V4 Flash, thinking on: 5,270 rows"],
      ["harness", "same tools3_1 build, router, tools and 262K context as serving"],
      ["tries", "up to 5 per task, wins only"],
      ["kept per task", "up to 3 solved runs, 1.9 on average"],
      ["filters", "wins only, thinking kept short; zero-call web answers and rows over 12 tool calls dropped before round 2"],
      ["tried and dropped", "Qwen4-Max as teacher: GAIA −9.2"]
    ] },
  { name: "Fine-tune", tag: "Three LoRA rounds",
    title: "Fine-tune in three rounds, ending with recovery",
    why: "First teach the tool-use pattern from clean solved tasks, then clean the data, then fix the one failure that was left: replies that run on until they hit the output limit.",
    out: "GAIA 39.7% → 50.3% (the second number is a single pass). In paired runs on an earlier version of the harness the gain was +11.5 ±6.0, and no-answers fell from 15% to 5% in round 3.",
    how: [
      "Trained with LLaMA-Factory on local hardware: LoRA adapters on every linear layer, rows up to 32k tokens, Liger kernels and gradient checkpointing to fit one GPU.",
      "Starts from the 5,360 teacher rows. GAIA was never used for training.",
      "Round 1 (E2): a fresh LoRA on that data for 2 epochs, 1,334 steps.",
      "Round 2 (E2CS): continue the same adapter for 1 epoch on a cleaned 4,644-row set: shortest win per task plus 641 rows of the model’s own wins, minus rows with more than 12 tool calls, shell-download habits, zero-call web answers or identical retries.",
      "Format fix: 20–26% of teacher tool-call turns had no thinking block, unlike serving. In round 3 every turn carries one. Testing this fix alone did not raise the score.",
      "Recovery data: ran the round-2 model on 360 synthetic tasks twice and collected 273 states where a reply hit the output limit. DeepSeek Flash wrote only the next message; 140 passed the filter, giving 138 rows.",
      "Round 3 (E2CSR): continue the adapter on 138 recovery rows ×3 plus 600 replay rows (1,011 rows), 254 steps, with loss on the last turn only.",
      "! Stacking rounds on the same LoRA adapter worked fine. Each round continued the previous adapter instead of starting over, and the gains added up (+6.8 after round 2, +11.5 after round 3).",
      "The adapter is merged into the ablated base and the MTP head files are copied back."
    ],
    set: [
      ["framework", "LLaMA-Factory (git 97d479fa), stage sft, finetuning_type lora, Liger kernels"],
      ["hardware", "1× NVIDIA RTX PRO 6000, 96 GB, local"],
      ["method", "LoRA r=32, alpha=64, dropout 0.05, target all linear layers"],
      ["template", "qwen3_5_nothink, think text inside content"],
      ["learning rate", "1e-5, cosine schedule, max_grad_norm 1.0"],
      ["batch", "1 per device; grad accumulation 8 (round 1)"],
      ["cutoff_len", "32,768 (round 1), 24,576 (round 3)"],
      ["epochs", "2 (round 1), 1 (round 2), 2 (round 3)"],
      ["round 3 loss", "mask_history: true"],
      ["precision", "bf16, sdpa attention, gradient checkpointing"],
      ["recovery filter", "one valid tool call with thinking under 1,500 characters, or a gold-matching answer"],
      ["leak scan", "0 overlaps with GAIA-145 and the held-out 400"]
    ] },
  { name: "GRPO", tag: "Learns from its own tries",
    title: "Let the model practise, and reward what works",
    why: "Copying a teacher only goes so far. In this stage Ajax tries each task eight times by itself, and learns from the difference between its right and wrong tries.",
    out: "GAIA 54.7% over 4 passes, against 50.3% before this stage (one pass) and 39.7% for the untrained base.",
    how: [
      "Method: GRPO, a form of reinforcement learning. A try is rewarded when its final answer matches the checked answer; no teacher is involved.",
      "Six rounds, each continuing the last: four with 48 tasks, then two with 72. That is 336 tasks and 2,688 tries.",
      "Tasks are synthetic, like the earlier ones: web, research papers, wiki pages, video and files.",
      "Every task was tested before training: an earlier version of Ajax tried each one four times, and only tasks it solved one to three times (25–75%) were kept. A task it always or never solves teaches nothing.",
      "In the first four rounds, tries with 24 or more tool calls were left out, so it did not learn to run on or to give up early. In the last two, right tries that stopped soon after finding the answer earned slightly more.",
      "! It took patience: after two rounds the gain was invisible, after four it was +5.1 ±5.1 paired on GAIA.",
      "! Going further did not help. Three later attempts scored between 51 and 53%, so this version is the one released.",
      "! The adapter is loaded beside the model, not merged into 16-bit weights, because rounding removes much of what it learned.",
      "GAIA was used to compare versions, never as training data."
    ],
    set: [
      ["method", "GRPO, 8 tries per task, temperature 1"],
      ["rounds", "4 × 48 tasks, then 2 × 72 tasks"],
      ["adapter", "LoRA r=32, alpha=64, dropout 0"],
      ["learning rate", "1e-5 (rounds 1–4), 2e-5 (rounds 5–6), constant"],
      ["loss", "clipped ratio, eps 0.2; KL to the fine-tuned model, beta 0.05"],
      ["reward", "answer matches the checked answer; rounds 5–6: up to 20% less for searching on after finding it"],
      ["hardware", "local RTX 4090 D cards (48 GB)"]
    ] },
  { name: "Quantize", tag: "4-bit, mixed precision",
    title: "Quantize to 4-bit without losing performance",
    why: "The full model is 19.3 GB. A 4-bit build fits smaller GPUs, but plain 4-bit cost 4 to 8 GAIA points, so the sensitive parts stay at 16-bit.",
    out: "11.9 GB instead of 19.3 GB, each plus a 0.35 GB adapter. GAIA 52.2% over 3 passes, against 54.7% at full size: −2.5 ±4.3, within the margin of error. BrowseComp 35.3% against 31.0%, WideSearch 49.3 against 51.3 (3 passes each).",
    how: [
      "GPTQ weight quantization to 4 bits with 16-bit activations, applied to every linear layer except 74 that stay bf16.",
      "7 standard exclusions: output head, vision tower, token embeddings, the small linear-attention gates (in_proj_a, in_proj_b, in_proj_ba) and the MTP head.",
      "67 sensitive modules found by a per-module sensitivity sweep: all 48 linear-attention in_proj_qkv and in_proj_z, plus every linear layer in decoder layers 0, 1, 30 and 31.",
      "! Calibrated on 256 long solved runs from the training data (4,096–17,835 tokens, mean 6,048). Long contexts mattered: short calibration rows lost 6.8 GAIA points.",
      "! Pure 4-bit builds lost 4.4 points (group 128) and 7.8 points (group 64). The proxy KL did not predict GAIA, so every build was judged by its own paired GAIA run.",
      "Result: 133 modules at 4-bit; the build takes about 13 minutes on one H100.",
      "For smaller cards and Macs there is a GGUF 4-bit version for llama.cpp: 49.7% on GAIA (one pass)."
    ],
    set: [
      ["scheme", "GPTQ W4A16, symmetric, group size 128"],
      ["ordering", "actorder static, block_size 128"],
      ["dampening_frac", "0.01"],
      ["kept at bf16", "--keep16-families linear_attn.in_proj_qkv,linear_attn.in_proj_z --keep16-layers 0,1,30,31"],
      ["calibration", "--num-samples 256 --max-seq-len 8192, batch 1, sequential by decoder layer"],
      ["tooling", "llmcompressor 0.15.0, compressed-tensors 0.20.1, torch 2.11.0"],
      ["proxy check", "KL 0.0128, top-1 agreement 98.5% on 16k-token trajectories"],
      ["serving", "same vLLM flags as full precision; MTP and prefix caching on; --enable-lora for the adapter"]
    ] }
];

const INK = "#16191b", MID = "#8b8e8a", LT = "#d9d6cc";
const VIZ = [
  // 1 base model: text + image in, tools unknown
  `<svg viewBox="0 0 320 150" role="img" aria-label="Text and images go into the 9B model"><g transform="translate(50 0)">
    <rect x="18" y="32" width="62" height="28" rx="4" fill="none" stroke="${MID}"/><text x="49" y="50" text-anchor="middle">text</text>
    <rect x="18" y="90" width="62" height="28" rx="4" fill="none" stroke="${MID}"/><text x="49" y="108" text-anchor="middle">image</text>
    <path class="flow" d="M82 46 H128" stroke="${INK}" fill="none"/><path class="flow" d="M82 104 H128" stroke="${INK}" fill="none"/>
    <rect x="130" y="30" width="74" height="90" rx="6" fill="${INK}"/><text x="167" y="72" text-anchor="middle" class="t-big" style="fill:#faf9f5">9B</text><text x="167" y="92" text-anchor="middle" style="fill:#c9c7bf">Qwen 3.5</text>
    </g>
    <text x="160" y="140" text-anchor="middle" style="font-size:11px">strong and small, but never trained to use Odysseus tools</text></svg>`,
  // 2 ablation: one direction removed from the weights
  `<svg viewBox="0 0 320 150" role="img" aria-label="Many directions in the weights stay; the refusal direction is projected out">
    <g stroke="${MID}" stroke-width="1.5" fill="none"><path d="M110 78 L60 40"/><path d="M110 78 L52 92"/><path d="M110 78 L88 128"/><path d="M110 78 L150 124"/><path d="M110 78 L170 102"/></g>
    <g class="fade"><path d="M110 78 L182 34" stroke="${INK}" stroke-width="3"/><path d="M182 34 l-12 1 l6 9z" fill="${INK}"/><text x="188" y="32" class="t-ink">refuse</text></g>
    <circle cx="110" cy="78" r="4.5" fill="${INK}" stroke="#faf9f5" stroke-width="1.5"/>
    <path d="M128 22 L200 98" stroke="${INK}" stroke-dasharray="2 4" fill="none"/>
    <text x="228" y="74">direction found</text><text x="228" y="90">and edited out</text><text x="228" y="106">of the weights</text>
    <text x="160" y="144" text-anchor="middle">no training: the rest of the model is kept (KL 0.042)</text></svg>
  <svg viewBox="0 0 320 122" role="img" aria-label="KL divergence on harmless prompts by row normalization: full 0.042, pre-normalization 0.113, none 0.246. Lower means the model changed less." style="border-top:1px solid #dcd9cf">
    <text x="160" y="20" text-anchor="middle" class="t-ink">KL divergence on harmless prompts</text>
    <text x="160" y="35" text-anchor="middle" style="font-size:11px">lower = the model changed less</text>
    <g style="font-size:11px" text-anchor="end"><text x="96" y="57" class="t-ink">full normalization</text><text x="96" y="79">pre-normalization</text><text x="96" y="101">none</text></g>
    <rect x="102" y="47" height="14" rx="2" fill="${INK}" width="34"><animate attributeName="width" from="0" to="34" dur="1.2s" fill="freeze"/></rect>
    <rect x="102" y="69" height="14" rx="2" fill="${MID}" width="92"><animate attributeName="width" from="0" to="92" dur="1.2s" fill="freeze"/></rect>
    <rect x="102" y="91" height="14" rx="2" fill="${MID}" width="200"><animate attributeName="width" from="0" to="200" dur="1.2s" fill="freeze"/></rect>
    <g style="font-size:11px"><text x="142" y="58" class="t-ink">0.042, used</text><text x="200" y="80">0.113</text><text x="296" y="102" text-anchor="end" style="fill:#faf9f5">0.246</text></g>
  </svg>`,
  // 3 tool router: ~100 tools -> top 8, plus think on/off
  `<svg viewBox="0 0 320 130" role="img" aria-label="The router scores about 100 tools, passes the top 8 to the model and decides whether to think">
    <g>${Array.from({ length: 50 }, (_, k) => { const cx = 16 + (k % 10) * 9, cy = 22 + Math.floor(k / 10) * 13; const top = [3, 11, 17, 24, 28, 36, 41, 47].includes(k); return `<circle cx="${cx}" cy="${cy}" r="3" fill="${top ? INK : LT}"${top ? ` class="blink d${k % 7 + 1}"` : ""}/>`; }).join("")}</g>
    <text x="56" y="94" text-anchor="middle">~100 tools</text>
    <path class="flow" d="M104 46 H136" stroke="${INK}" fill="none"/>
    <rect x="138" y="38" width="30" height="16" rx="8" fill="none" stroke="${INK}"/><text x="153" y="20" text-anchor="middle" class="t-ink" style="font-size:11px">router 0.8B</text>
    <path class="flow" d="M170 46 H238" stroke="${INK}" fill="none"><animate attributeName="opacity" values="0.1;0.1;1;1;0.1" keyTimes="0;0.45;0.5;0.95;1" dur="5s" repeatCount="indefinite"/></path>
    
    
    <circle cy="46" r="5.5" fill="${INK}"><animate attributeName="cx" values="146;146;160;160;146" keyTimes="0;0.45;0.5;0.95;1" dur="5s" repeatCount="indefinite"/></circle>
    <path class="flow" d="M153 56 V94 H238" stroke="${INK}" fill="none"><animate attributeName="opacity" values="1;1;0.1;0.1;1" keyTimes="0;0.45;0.5;0.95;1" dur="5s" repeatCount="indefinite"/></path><text x="204" y="87" text-anchor="middle" class="t-ink">think?<animate attributeName="opacity" values="1;1;0.2;0.2;1" keyTimes="0;0.45;0.5;0.95;1" dur="5s" repeatCount="indefinite"/></text>
    <text x="153" y="118" text-anchor="middle" class="t-ink">think first<animate attributeName="opacity" values="1;1;0;0;1" keyTimes="0;0.45;0.5;0.95;1" dur="5s" repeatCount="indefinite"/></text>
    <text x="153" y="118" text-anchor="middle" class="t-ink" opacity="0">answer directly<animate attributeName="opacity" values="0;0;1;1;0" keyTimes="0;0.45;0.5;0.95;1" dur="5s" repeatCount="indefinite"/></text>
    <rect x="240" y="22" width="64" height="92" rx="6" fill="${INK}"/><text x="272" y="62" text-anchor="middle" class="t-big" style="fill:#faf9f5">9B</text>
    <text x="272" y="84" text-anchor="middle" style="fill:#c9c7bf;font-size:11px">thinking…<animate attributeName="opacity" values="1;1;0;0;1" keyTimes="0;0.45;0.5;0.95;1" dur="5s" repeatCount="indefinite"/></text>
    <text x="272" y="84" text-anchor="middle" style="fill:#c9c7bf;font-size:11px" opacity="0">acts now<animate attributeName="opacity" values="0;0;1;1;0" keyTimes="0;0.45;0.5;0.95;1" dur="5s" repeatCount="indefinite"/></text></svg>`,
  // 5 synth: answer derived by code twice, LLM only phrases
  `<svg viewBox="0 0 320 150" role="img" aria-label="A real source feeds two independent code derivations that must agree; a language model only phrases the question">
    <rect x="14" y="52" width="56" height="40" rx="4" fill="none" stroke="${INK}"/><path d="M24 64 H60 M24 72 H60 M24 80 H50" stroke="${MID}"/><text x="42" y="106" text-anchor="middle">real source</text>
    <path class="flow" d="M72 62 C96 62 100 40 122 40" stroke="${INK}" fill="none"/><path class="flow" d="M72 82 C96 82 100 104 122 104" stroke="${INK}" fill="none"/>
    <rect x="124" y="28" width="70" height="24" rx="4" fill="none" stroke="${INK}"/><text x="159" y="44" text-anchor="middle" class="t-ink">code → answer</text>
    <rect x="124" y="92" width="70" height="24" rx="4" fill="none" stroke="${INK}"/><text x="159" y="108" text-anchor="middle" class="t-ink">code → answer</text>
    <path d="M196 40 C216 40 216 72 232 72 M196 104 C216 104 216 72 232 72" stroke="${MID}" fill="none"/>
    <circle cx="244" cy="72" r="12" fill="${INK}" class="blink"/><text x="244" y="77" text-anchor="middle" style="fill:#faf9f5;font-size:14px">=</text>
    <text x="262" y="68" class="t-ink">must</text><text x="262" y="82" class="t-ink">agree</text>
    <text x="160" y="140" text-anchor="middle">a language model only words the question, never the answer</text></svg>`,
  // 6 teacher: a stronger model solves the tasks; wins become rows
  `<svg viewBox="0 0 320 150" role="img" aria-label="Synthetic tasks go to the teacher model, which solves them inside the Odysseus harness; correct runs become training rows and wrong ones are dropped">
    <g style="font-size:11px">${[0, 1, 2].map(k => `<g><rect x="8" y="${36 + k * 26}" width="58" height="20" rx="3" fill="none" stroke="${MID}"/><text x="37" y="${50 + k * 26}" text-anchor="middle">task</text></g>`).join("")}</g>
    <path class="flow" d="M68 72 H104" stroke="${INK}" fill="none"/>
    <rect x="106" y="36" width="98" height="72" rx="6" fill="${INK}"/><text x="155" y="62" text-anchor="middle" style="fill:#faf9f5">teacher</text><text x="155" y="80" text-anchor="middle" style="fill:#c9c7bf;font-size:11px">DeepSeek Flash</text><text x="155" y="96" text-anchor="middle" style="fill:#c9c7bf;font-size:11px">in Odysseus</text>
    <path class="flow" d="M206 58 C228 58 228 44 248 44" stroke="${INK}" fill="none"/><path d="M206 86 C228 86 228 102 248 102" stroke="${LT}" stroke-dasharray="3 4" fill="none"/>
    <rect x="250" y="34" width="64" height="20" rx="3" fill="none" stroke="${INK}" class="blink"/><text x="282" y="48" text-anchor="middle" class="t-ink" style="font-size:11px">✓ kept</text>
    <rect x="250" y="92" width="64" height="20" rx="3" fill="none" stroke="${LT}"/><text x="282" y="106" text-anchor="middle" style="font-size:11px;fill:#8b8e8a">✕ dropped</text>
    <text x="160" y="142" text-anchor="middle">only correct runs become training rows; one per task is enough</text></svg>`,
  // 7 fine-tune: three LoRA rounds stacked on the base
  `<svg viewBox="0 0 320 150" role="img" aria-label="A ball for the model gets a thin LoRA shell each round; the shell merges into the ball, which darkens, three times; GAIA rises from 39.7 to 50.3">
    <circle cx="100" cy="72" r="34"><animate attributeName="fill" values="${LT};${LT};${INK};${INK}" keyTimes="0;0.78;0.88;1" dur="9s" repeatCount="indefinite"/></circle>
    <circle cx="100" cy="72" fill="none" stroke="${INK}" stroke-width="5" stroke-dasharray="3 3"><animate attributeName="r" values="44;44;34;34" keyTimes="0;0.78;0.88;1" dur="9s" repeatCount="indefinite"/><animate attributeName="opacity" values="0.25;0.25;0.6;0.6;1;1;0;0" keyTimes="0;0.26;0.27;0.52;0.53;0.84;0.88;1" dur="9s" repeatCount="indefinite"/><animate attributeName="stroke-width" values="2;2;4;4;6;6" keyTimes="0;0.26;0.27;0.52;0.53;1" dur="9s" repeatCount="indefinite"/></circle>
    <text x="100" y="130" text-anchor="middle" class="t-ink">round 1<animate attributeName="opacity" values="1;1;0;0" keyTimes="0;0.26;0.27;1" dur="9s" repeatCount="indefinite"/></text>
    <text x="100" y="130" text-anchor="middle" class="t-ink" opacity="0">merged<animate attributeName="opacity" values="0;0;1;1" keyTimes="0;0.79;0.8;1" dur="9s" repeatCount="indefinite"/></text>
    <text x="100" y="130" text-anchor="middle" class="t-ink" opacity="0">round 2<animate attributeName="opacity" values="0;0;1;1;0;0" keyTimes="0;0.26;0.27;0.52;0.53;1" dur="9s" repeatCount="indefinite"/></text>
    <text x="100" y="130" text-anchor="middle" class="t-ink" opacity="0">round 3<animate attributeName="opacity" values="0;0;1;1;0;0" keyTimes="0;0.52;0.53;0.78;0.79;1" dur="9s" repeatCount="indefinite"/></text>
    <text x="236" y="92" text-anchor="middle" class="t-big">39.7 → 50.3%</text><text x="236" y="110" text-anchor="middle" style="font-size:11px">GAIA</text></svg>`,
  // 7 GRPO: eight tries at one task, right ones rewarded
  `<svg viewBox="0 0 320 150" role="img" aria-label="The model tries one task eight times; right tries are rewarded, wrong ones count against, and the model updates; GAIA rises from 50.3 to 54.7">
    <rect x="14" y="40" width="58" height="58" rx="6" fill="${INK}"/><text x="43" y="68" text-anchor="middle" class="t-big" style="fill:#faf9f5">9B</text><text x="43" y="86" text-anchor="middle" style="fill:#c9c7bf;font-size:11px">8 tries</text>
    <path class="flow" d="M74 69 H104" stroke="${INK}" fill="none"/>
    ${[1, 0, 1, 1, 0, 0, 1, 0].map((ok, k) => { const x = 110 + (k % 4) * 26, y = 44 + Math.floor(k / 4) * 28; return `<g class="blink d${k % 7 + 1}"><rect x="${x}" y="${y}" width="22" height="22" rx="4" fill="${ok ? INK : "none"}" stroke="${ok ? INK : MID}"/><text x="${x + 11}" y="${y + 15.5}" text-anchor="middle" style="fill:${ok ? "#faf9f5" : MID};font-size:13px">${ok ? "✓" : "✕"}</text></g>`; }).join("")}
    <path class="flow" d="M161 98 V118 H43 V102" stroke="${INK}" fill="none"/><text x="102" y="134" text-anchor="middle">learn from the difference</text>
    <text x="267" y="70" text-anchor="middle" class="t-ink" style="font-size:15px">50.3 → 54.7%</text><text x="267" y="87" text-anchor="middle" style="font-size:11px">GAIA</text></svg>`,
  // 8 quantize: weights shrink to 4-bit, sensitive ones stay 16-bit
  `<svg viewBox="0 0 320 150" role="img" aria-label="Most weight blocks shrink to 4-bit while the sensitive ones stay 16-bit; 19.3 GB becomes 11.9 GB">
    <g>${Array.from({ length: 36 }, (_, k) => { const x = 20 + (k % 9) * 22, y = 22 + Math.floor(k / 9) * 22; const keep = [0, 8, 13, 22, 27, 35].includes(k); return `<rect x="${x}" y="${y}" width="18" height="18" rx="2" fill="${keep ? INK : MID}"${keep ? "" : ` class="shrink"`}/>`; }).join("")}</g>
    <text x="236" y="48" class="t-big">19.3 GB</text><text x="236" y="68">↓</text><text x="236" y="90" class="t-big">11.9 GB</text>
    <rect x="20" y="118" width="10" height="10" rx="2" fill="${INK}"/><text x="36" y="127">sensitive layers stay 16-bit</text>
    <rect x="190" y="121" width="5" height="5" rx="1" fill="${MID}"/><text x="200" y="127">the rest go 4-bit</text>
    <text x="160" y="146" text-anchor="middle" style="font-size:11px">GAIA 52.2%, against 54.7% at full size</text></svg>`
];
const flow = document.getElementById("flow"), panel = document.getElementById("panel");
let current = 0;
function esc(s) { return s; }
function renderPanel(i) {
  const s = STAGES[i];
  panel.setAttribute("aria-labelledby", "stage-" + i);
  panel.innerHTML =
    '<div><div class="viz">' + (VIZ[i] || "") + '</div><p class="step">Stage ' + String(i + 1).padStart(2, "0") + " of " + String(STAGES.length).padStart(2, "0") + "</p><h3>" + s.title + '</h3><p class="why">' + s.why +
    '</p><p class="out"><b>' + (s.outLabel || "Result") + '</b>' + s.out + '</p></div><div><p class="lab">How it was made</p><ul>' +
    [...s.how.filter(h => !h.startsWith("! ")), ...s.how.filter(h => h.startsWith("! "))].map(h => h.startsWith("! ") ? '<li class="ll"><span class="ll-tag">Lesson learned</span>' + h.slice(2) + "</li>" : "<li>" + h + "</li>").join("") + '</ul><p class="lab lab2">Settings</p><dl class="set">' +
    s.set.map(r => "<dt>" + r[0] + "</dt><dd>" + r[1] + "</dd>").join("") + "</dl></div>";
}
function select(i, focus) {
  current = (i + STAGES.length) % STAGES.length;
  [...flow.children].forEach((b, k) => { b.setAttribute("aria-selected", k === current ? "true" : "false"); b.tabIndex = k === current ? 0 : -1; });
  renderPanel(current);
  if (focus) flow.children[current].focus();
}
STAGES.forEach((s, i) => {
  const b = document.createElement("button");
  b.type = "button"; b.className = "stage"; b.id = "stage-" + i; b.setAttribute("role", "tab"); b.setAttribute("aria-controls", "panel");
  b.innerHTML = '<span class="num">' + String(i + 1).padStart(2, "0") + '</span><span class="name">' + s.name + '</span><span class="tag">' + s.tag + "</span>";
  b.addEventListener("click", () => select(i, false));
  flow.appendChild(b);
});
flow.addEventListener("keydown", e => {
  if (e.key === "ArrowRight" || e.key === "ArrowDown") { e.preventDefault(); e.stopPropagation(); select(current + 1, true); }
  else if (e.key === "ArrowLeft" || e.key === "ArrowUp") { e.preventDefault(); e.stopPropagation(); select(current - 1, true); }
});
select(0, false);

