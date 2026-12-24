import json, datetime
from pathlib import Path
root=Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition'); d=root/'scratch/lpi206_ml_campaign'
rows=json.loads((d/'lxe_author_graph_full.json').read_text())
high={'inference-optimization','mgx','ferrite','m5x','dsx','dsx-metal','q4x','nbx','qfnx','switchyard','pocket-engine','inference-optimization-playbook','HyperQwen','volta','dsx-calibration','superharness','ferrite-userland','wasm-gpt','simple-llm-finetuner','open-gpu-kernel-modules'}
terms=('model','agent','inference','quant','llm','gpu','cuda','machine learning','tensor','whisper','diffusion','sandbox','finetun','neural')
lines=['# lxe public repository metadata triage','', 'Snapshot of all 301 public repositories; labels are metadata-based routing, not a source-code audit. OTHER means no match to this limited routing rule, not a judgment that the project has no value. License is GitHub metadata, not a full dependency or model-weights license review.','', '| Repository | Triage | License | Description |','|---|---|---|---|']
for x in rows:
 name=x['name']; desc=(x.get('description') or '').replace('|','/').replace('\n',' '); cat='HIGH' if name in high else ('REVIEW' if any(t in (name+' '+desc).lower() for t in terms) else 'OTHER'); lic=(x.get('licenseInfo') or {}).get('key','unknown');lines.append(f'| [{name}]({x["url"]}) | {cat} | {lic} | {desc} |')
(d/'LXE_PORTFOLIO_TRIAGE_W18.md').write_text('\n'.join(lines)+'\n')
report='''# W18 lxe author-graph: research notes — INCOMPLETE

Snapshot 2026-12-21 UTC. The exact requested `gh repo list ... --limit 200` is retained as `lxe_author_graph.json`: 200 rows and explicitly truncated. A second listing with limit 1000 contains 301 public rows in `lxe_author_graph_full.json`, agreeing with `gh api users/lxe` public_repos=301 at capture. The 301-row metadata routing table is `LXE_PORTFOLIO_TRIAGE_W18.md`; GitHub descriptions are not evidence of authorship, provenance, or performance. Full individual source triage, all branches of all siblings and a zero-skim review of both target repositories remain open. GitHub counts can change and a single matching count does not make a non-atomic snapshot immutable.

## Portfolio routing

Prioritize `mgx`, `m5x`, `dsx`, `dsx-metal`, `q4x`, `nbx`, `qfnx`, `volta`, `pocket-engine`, `switchyard`, `inference-optimization-playbook`, `HyperQwen`, and `inference-optimization`; other relevant paths include `superharness`, `ferrite-userland`, `wasm-gpt` and `open-gpu-kernel-modules`. Clones under `scratch/portals/lxe/`: ferrite, mgx, dsx, m5x, q4x, nbx, switchyard, pocket-engine. The latter six are shallow clones and have not been deeply audited. GitHub metadata identifies MIT for ferrite/mgx and most named engines, CC0 for inference-optimization, and no license metadata for dsx-metal. MIT requires its notice in substantial copies; model weights, vendor components, datasets, third-party files and code under other licenses require separate review. No source copied into our products here.

## Ferrite — observed and source-reported

`lxe/ferrite` master commit `6b761b943e8fc91caedb82bbff1878d5ed60f4c6`; fetched remote branch origin/master only. MIT root license. It is a Rust no_std x86-64 OS implementing a Linux userspace ABI, not an ML tensor kernel. `docs/ARCHITECTURE.md` describes per-CPU run queues/work stealing, per-process VMAs with demand paging/COW, buddy allocator plus per-CPU sheaf slabs, native NVMe queues, CUDA/NVIDIA integration and differential ABI testing; `README.md` and architecture documents claim hardware operation. These are design/source statements, not our independent runtime results. PR snapshot: 35 total, 30 merged, none open; 17 issues total, two open (#22, #23). Recent merged #24–#52 include direct-map bounds, xHCI error handling and data lifetime, O_SYNC/flush and boot parser fixes. Do not re-propose as new findings. `docs/BENCHMARKS.md` reports QEMU null syscall 39.2 ns vs tuned Linux 54.4 ns; this is a source-reported benchmark with different security scope, not an independent result or general GPU speedup. No KPTI/speculation mitigations or multi-user isolation according to README; avoid untrusted workloads.

## mgx — code-backed observations and boundaries

`lxe/mgx` main `60410b4a762b904dab4ec1d7f61ae7ce469cc287`; origin/main only, zero PRs and zero issues at snapshot. MIT root license. `quant/pack_mgx.py:162` packs FQ4 values as row-major bytes (even column in low nibble) followed by separately 64-byte-aligned FP16 scale and offset arrays, group size 256. `crates/mgx-cuda/src/weights.rs` converts eight nibbles into a different 32-bit layout and transposes scale/offset metadata into group-major `[K/256,N]`; it retains both metadata layouts. `crates/mgx-metal/shaders/01_fq4_gemm.metal:430` extracts each nibble as binary16 by ORing `0x6400` and subtracting 1024, then computes `fma(q, sc, scm)`; confirm metadata conventions before substituting `scm` for an upstream offset. Shape-specialized decode/verify paths and mixed prefill/decode topology are described in README and visible dispatch; detailed device-level performance and numerical correctness not independently tested.

README reports dual RTX 3090 CUDA `M=1` 14.31 ms and `M=16` 22.48 ms, 1,952 tok/s prefill at 512; M5 Ultra Metal `M=16` 19.11 ms. These are author-reported measurements, with different devices and workloads. It reports Q4 exchange reduced verify latency (22.71→20.32 ms) while end-to-end generation fell (235.1→222.8 tok/s) due to lower draft acceptance. Exactness of ZE and parity values remain unverified. README explicitly says MZE trades strict distributional exactness for speed; do not label it lossless in distribution. Compare acceptance, output quality and complete end-to-end paths rather than only kernel latency.

## Candidate transfers and obstructions

1. **Moissanite inference / SiliQuant / SiliKernels / stack / weft / glimmer / gemma / qwen / inkling:** evaluate shape-specific packed 4-bit multiply with groupwise scales and a metadata-transpose versus on-the-fly unpack baseline. Exact transfer requires same q-to-weight affine formula, group size, nibble order, layout, accumulation type, shape and target instruction support; CUDA SM86 and Metal NAX cannot be assumed interchangeable. Measure decode, prefill, throughput, memory and output drift including realistic strong existing kernels.
2. **Interp:** paired baseline and quantized activations/logits with same model, inputs and cache position; measure causal interventions before and after quantization, not similarity alone. Fused kernels may hide activations; expose opt-in debug captures and verify they do not change arithmetic. No causal circuit conclusion follows from a fast kernel.
3. **math0:** groupwise affine reconstruction and matrix multiplication are explicit operators, but quantization error and finite precision mean this is not an exact Brent identity. The reported 1,245 exact schemes / 29 Pareto candidates remain finite corpus results in `REPORT_W16C_FULL_1245_PARETO_AND_SYNC.md`; no implication of GPU speed, packing optimality, or superior error bounds. A valid experiment composes a chosen bilinear decomposition with a specified finite-precision error model and measures extra additions/traffic. Packed bits are not automatically a geometric covering or packing theorem.
4. **Ferrite → scheduler/stack:** ownership, per-core queues and wait/wake test discipline can inform host-side scheduling. OS thread scheduling is not a GPU warp scheduler, and running an experimental OS is not required to apply these ideas.

## Outbound opportunities (all QUEUED_FOR_PI_SIGNOFF)

- mgx `crates/mgx-core/src/vision.rs:82`, server `server.rs:169,220`: 31-bit tags are called collision-free yet necessarily collide. Independent Python transcription produced tag `0xdeaaf14d` for distinct bytes `f2770000` and `d63a0100`; those bytes are not demonstrated valid images, so this demonstrates the tag function's non-injectivity, not an end-to-end image regression. Require byte-identity/unique handle verification before reuse and add valid-image collision regression.
- mgx `format.rs:86,110`: unchecked `16 + hdr_len`, `data_base + offset`, and `start + nbytes` allow overflow/panic or wrapped bounds on malformed files; use checked conversions/additions, validate tensor sizes and shapes, add truncated/overflow fixture tests. Static inspection only; no exploit or executable repro claimed.
- `inference-optimization`: contribute a source-attributed experimental note about communication precision versus speculative acceptance only after reproducing a controlled workload and verifying no overlap against live PRs; current values are author-reported, not new Moissanite measurements.

## SOP-26 root cause and partial fix

`~/.gemini/config/plugins/aletheia-research/scripts/portal_repo_excavate.py` `_expand_author` requests `paginate=False`, per_page at most 100, then truncates to default `max_author_repos=30`. `verify_receipt_integrity` checks only nonnegative count and thus can approve incomplete author data. Added standalone `tools/author_graph_coverage_gate.py`, which requires an independently captured expected count, explicit public flags and unique names; 301 PASS, original 200 rejected. It is NOT wired into the active plugin or K-11 and cannot independently guarantee snapshot completeness, manual triage, PR review or source depth. Full systemic enforcement remains open: paginate, expose truncation/errors, fail closed on coverage evidence, add >100 regression tests, and wire into portal closure. This report is partial; source files, all branches/PRs of other high-signal repos, hardware tests and broad operator mapping remain unfinished.
'''
(d/'REPORT_W18_LXE_FERRITE_MGX.md').write_text(report)
peel='''# W18 recursive why-peel — provisional, not complete

T1 = observed representation/behavior; T2 = mechanism and assumptions; T3 = alternative or experiment; T4 = scoped verdict. Source claims are not measurements by this audit.

## mgx: packed arithmetic and batch-dependent kernel
T1: 4-bit codes, group metadata, M-specific GEMV/GEMM and a group-major metadata mirror. T2 why: reducing stored bytes makes additional unpack arithmetic potentially worthwhile when reads dominate; multiple input rows can reuse a weight tile. Assumptions: adequate coalescing, supported tile shapes, bounded numerical error, and no overriding instruction or synchronization bottleneck. T3 compare strong existing implementations with identical weights, output tolerance, shape, warmup and clocks; record bytes, occupancy, throughput and end-to-end tokens. Test offsets and tails independently. T4: 4 bits per code before metadata is arithmetic accounting, not a universal speed lower bound; actual bandwidth saturation and winning tile are OPEN_BOUNDARY.

## mgx: asymmetric topology and speculation
T1: source describes PP prefill, TP decode and draft verification with different transfer precisions. T2: batch shape changes reuse and latency sensitivity; transfer quantization saves bytes but perturbs logits and potentially draft acceptance. T3 grid transfer precision × prompt/context × batch × acceptance; compare exact sampler distribution, non-spec baseline and accuracy. T4: reported Q4 faster kernel but lower throughput is source-reported, NOT independently certified. MZE distributional exactness is expressly disclaimed upstream; ZE exactness remains OPEN_BOUNDARY pending proof and implementation validation.

## Ferrite: ABI without legacy OS internals
T1: no_std standalone kernel implements Linux x86-64 userspace ABI and avoids historical hardware support. T2: preserving the ABI lowers software porting cost, dropping compatibility surfaces reduces engineering work but leaves hardware, concurrency, driver and semantic obligations. T3: Linux differential tests and cross-hardware stress with matched kernel settings and security posture; check features before hard assumptions. T4: ABI compatibility is not complete Linux equivalence; source-reported microbenchmark is not a hardware lower bound. Multi-user isolation and mitigation parity are absent by design. Real-world reliability, correctness and transfer to inference performance remain OPEN_BOUNDARY.

## Cache identity and file-format guards
T1: 31-bit image tag, checked only by equality in prefix token sequence; unchecked metadata arithmetic. T2: compact tags speed comparisons but finite tag space cannot uniquely represent arbitrary byte strings. T3: retain equality-verifiable identity, regression with valid colliding images; checked arithmetic and malformed fixtures. T4: non-injectivity is CERTIFIED by distinct byte witness, but these witness bytes are not valid-image execution; actual wrong-image cache reuse is OPEN_BOUNDARY. Arithmetic guards are static concerns, not a demonstrated failure.

## Meta: author census
T1: 200-row requested command truncates 301 public repos; active portal tool defaults to 30 and one API page. T2: limit interpreted as completeness lets a valid-looking receipt omit evidence. T3: paginate, verify count/uniqueness, propagate snapshot errors, wire coverage and per-repo disposition into closure. T4: 200 vs 301 and standalone preflight rejection VERIFIED in this snapshot; comprehensive workflow enforcement OPEN_BOUNDARY.
'''
(d/'SOP27_WHY_PEEL_W18_LXE_FERRITE_MGX.md').write_text(peel)
receipt='''# W18 lxe — PARTIAL receipt
- Snapshot: 301 public repos; requested 200-row raw listing truncated; full listing saved separately.
- Top siblings: dsx, m5x, q4x, nbx, qfnx, volta, switchyard, pocket-engine.
- Ferrite: Rust no_std x86-64 Linux-ABI OS; per-CPU scheduling, VM and GPU driver interfaces.
- mgx: FQ4 group-256 pack, shape-specific CUDA/Metal kernels and speculative inference.
- Inbound 1: shape-specific low-bit matmul; match layout, dimensions and numeric tolerances.
- Inbound 2: benchmark communication precision vs acceptance and total throughput.
- Inbound 3: paired quantized/unquantized causal activation probes; fused capture needs validation.
- Outbound 1: mgx image-prefix tags: exact identity check + valid-image collision regression.
- Outbound 2: mgx malformed tensor metadata checked arithmetic and tests.
- Outbound 3: inference-optimization benchmark note only after independent reproduction.
- All upstream ideas QUEUED_FOR_PI_SIGNOFF; none submitted.
- T4: 31-bit tag is non-injective; image-level failure and performance claims unverified.
- SOP-26: standalone census gate passes 301 / rejects 200; global wiring remains open.
- LPI-219 ALIVE; full source, sibling-branch excavation and hardware testing remain open.
'''
(d/'RECEIPT_W18_LXE_FERRITE_MGX.md').write_text(receipt)
now=datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
inbox=root/'cartography/PI_INBOX.jsonl'; prior=[json.loads(x) for x in inbox.read_text().splitlines() if x.strip()]
if not any(x.get('id')=='LPI-219' for x in prior):
 rec={'id':'LPI-219','kind':'portal_excavation_and_sop26','ts_utc':now,'text':'Excavate lxe public author graph, ferrite and mgx; correct SOP-10 author-graph enforcement. Partial: 301-repo census and standalone coverage preflight; full source audit and enforcement wiring remain open.','status':'ALIVE','active_operators':['SOP-9','SOP-10','SOP-19','SOP-26','SOP-27'],'pointers':['scratch/lpi206_ml_campaign/REPORT_W18_LXE_FERRITE_MGX.md','tools/author_graph_coverage_gate.py']}
 with inbox.open('a') as f:f.write(json.dumps(rec)+'\n')
ledger=root/'cartography/PI_IDEAS_LEDGER.md'
with ledger.open('a') as f:f.write('\n### LPI-219 · lxe portfolio and author-graph enforcement — ALIVE\n\n301 public repo census (200-limit result truncated); ferrite/mgx initial code inspection and interposition. Standalone coverage preflight implemented, global gate wiring and zero-skim source/branch work remain OPEN. See `scratch/lpi206_ml_campaign/REPORT_W18_LXE_FERRITE_MGX.md`.\n')
portal=root/'cartography/frontier_portals.md'
with portal.open('a') as f:f.write('\n### LPI-219 · lxe author graph, ferrite, mgx (partial)\n\n- [lxe public portfolio](https://github.com/lxe?tab=repositories): 301-public-repo snapshot; metadata triage and full JSON in `scratch/lpi206_ml_campaign/`. Deep review pending.\n- [ferrite](https://github.com/lxe/ferrite) `6b761b943e8f`: no_std Linux-ABI OS; source/benchmark audit incomplete.\n- [mgx](https://github.com/lxe/mgx) `60410b4a762b`: FQ4 inference, CUDA/Metal; code review and runtime validation incomplete.\n')
queue=root/'cartography/UPSTREAM_PR_QUEUE.md'
with queue.open('a') as f:f.write('\n### LPI-219 · candidate cross-pollination (2026-12-20)\n\n- **QUEUED_FOR_PI_SIGNOFF — mgx:** collision-safe image prefix identity, with valid-image regression; 31-bit tag non-injectivity demonstrated on arbitrary bytes only.\n- **QUEUED_FOR_PI_SIGNOFF — mgx:** checked model-file length/offset arithmetic and malformed fixtures; static concern pending reproducer.\n- **QUEUED_FOR_PI_SIGNOFF — inference-optimization:** acceptance-vs-communication-precision note, contingent on independent reproduction and live overlap check.\n')
print('created triage and records; receipt lines',len(receipt.splitlines()))
