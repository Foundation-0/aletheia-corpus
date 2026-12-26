**VERDICT: `BLOCK_PRE_GPU`**

Static inspection and exact arithmetic only. No GPU execution or filesystem modifications.

### BLOCKERS

- **B1 — AMP dtype mismatch.** `architecture.py:631,663,686` — `ret_views` is FP32 under autocast, while `slow_mem_out` returns BF16. Boolean indexed assignment requires matching dtypes. Use `ret_views[sel] = self.slow_mem_out(m_bi).to(ret_views.dtype)`.
- **B2 — Guaranteed VRAM cap violation.** `architecture.py:533-535,688-689`, `train_and_falsify_stage1.py:288-290,784-793` — FP32 evaluation at `B=64,T=1024` requires two simultaneous 2,960 MiB compiler activations plus 256 MiB for `views,x_in`. That's **6,176 MiB minimum**, exceeding the 6,144 MiB guard before other allocations. Microbatch evaluation, e.g. `B=8`, accumulating identical metrics.
- **B3 — Disconnected surprise BCE.** `architecture.py:703-716` — `clk_f` is created inside `no_grad`, severing BCE gradients to clock parameters. Move line 714 outside `no_grad`. Test BCE-only gradients independently of anchor CE.
- **B4 — Noncausal auxiliary supervision.** `architecture.py:705-713` — frame median includes future prediction errors and ignored targets encoded as zero. Use a causal valid-only running surprise statistic. This affects supervision, although forward logits remain causal.
- **B5 — Llama cached prefill leaks future context.** `architecture.py:842-855`, `train_and_falsify_stage1.py:346-349` — passing an empty cache disables causal SDPA for the entire 4K prefill. Use causal masking for fresh multi-token prefill and offset-aware masking for populated caches.
- **B6 — Invalid equal-time checkpoints.** `train_and_falsify_stage1.py:755-794,818` — evaluation consumes training slots, training can extend to 175 seconds, and missing equal-work results silently inherit equal-time metrics. Synchronize and time training separately, snapshot at 140 seconds, and reject missing checkpoints.
- **B7 — FLOP parity is approximate.** `architecture.py:1256-1301` — identical charges for K=1/K=4 omit equilibrium work, clock auxiliaries and actual release-dependent attention. Qwen charges sparse attention despite dense score computation at `1120-1122`. Define and log consistent algorithmic and executed-work ledgers.
- **B8 — KG-V1-1 and KG-V1-6 incomplete.** `train_and_falsify_stage1.py:405-453,776-779` — KG1 ignores equal-time quality. KG6 is absent. Require both quality checkpoints, finite losses/gradients/parameters, active tensors, trained contraction bounds and leakage checks. Reject missing gates.
- **B9 — KG-V1-3 confounded.** `train_and_falsify_stage1.py:797-810` — in-place BF16 conversion irreversibly rounds the K=8 evaluation weights. Evaluate K=8 before conversion using the identical FP32 checkpoint. Require finite metrics explicitly.
- **B10 — Teardown and JSON integrity.** `train_and_falsify_stage1.py:770,824-833` — `pg`, logits, loss and batch references survive deletion. No zero-allocation assertion or `EXIT_VRAM_MIB` measurement exists. Scope each arm separately, synchronize, release references, assert zero allocated bytes and measure post-child exit VRAM `<50 MiB`. Persist partial JSON after every arm.
- **B11 — Runtime overrun risk.** `architecture.py:339-359`, `run_stage1_gpu.sh:24` — diffuse sparse 4K prefill can execute **2,024,064–2,027,088** individual block-addition iterations with GPU synchronization. Vectorize cumulative mass selection. The 3,600-second guard also exceeds the 2,400-second protocol.
- **B12 — KG-V1-5 throughput bias.** `train_and_falsify_stage1.py:386-399,443-451` — median individual-byte latency can exclude every expensive compiler release. Compare repeated complete 128-byte decode-window throughput medians and validate sparse quality against dense decoding.

### NON-BLOCKING IMPROVEMENTS

- `architecture.py:135-158` — autocast can downcast delta-rule matrix products despite FP32 operands. Disable autocast inside the UT recurrence. No definite in-place autograd failure identified.
- `architecture.py:1148-1155` — Qwen materializes 384 MiB of FP32 expert weights per layer at training dimensions before autocast copies. Use grouped expert dispatch. Training-only peak below 7.5 GiB remains unverified.
- `architecture.py:429-430,521-528` — exact arithmetic gives nonexpansive HD transitions and `||J||₂ ≤ 0.75 max σ(g) < 0.75`. Floating-point saturation and rounded reflections require explicit FP32 monitoring.
- `architecture.py:1107-1116` — Qwen top-k ties can change support across prefix lengths. Use deterministic block-index tie-breaking and test beyond 64 tokens.
- `architecture.py:781-799`, `ROUND2_UNIFIED_SYNTHESIS.md:63-64` — no asynchronous prefetch pipeline exists. Learned release offsets yield reuse gaps `4B−3…4B+3`, requiring worst-case `B ≥ ceil((L+4)/4)` when issued at release.
- Stage-2 diagnostic — `log(min(b[i+B]-b[i]-L-1 for i in range(len(b)-B)), N*(B/P-1) if L==1 and B>P else None)`; require nonnegative slack. The 16 views are distinct from buffer depth.
- `architecture.py:265-301,333-365` — PTE triples share `(3,0,14)` but differ in extrema and third moments `−18,+18`. Retained KV rows plus box/ball bounds avoid moment reconstruction. HD state alone has no injectivity guarantee.
- `architecture.py:299-301,345-365` — mathematical pruning proof holds in exact arithmetic. TF32 rounding and BF16 output conversion lack outward error allowances. Test adversarial enclosures and include rounding error in the certificate.
- `train_and_falsify_stage1.py:154-202` — teacher-forced state answers reset effective tracking difficulty every 16 bits. Arithmetic widths saturate at 64/24 for both evaluation lengths. Add genuinely extrapolating strata.

### FAIRNESS & CAUSALITY PROOF SKETCH

Common AdamW, warmup, clipping, seeded data prefixes, masked next-byte CE and evaluation samples are matched. Auxiliary objectives differ. Parameter parity meets tolerance, not exact equality. No hidden trainable buffers identified.

| Arm | Parameters | Static finding |
|---|---:|---|
| `llama` | 962,944 | Causal training and ordinary evaluation. Cached prefill fails B5. |
| `qwen4_mini` | 962,944 | Causal convolution, delta recurrence and visible-block mask. Labels enter auxiliary supervision only. |
| `fc_net` | 963,046 | Left convolution, triangular HD, archive `<t`, compiler `≤b`, cumulative releases and no forced tail. B1–B4 apply. |
| `fc_rigid` | 963,046 | Same causal path, fixed offset 3. Learned anchor scaling remains active. |
| `fc_k1` | 963,046 | Same causal path with one equilibrium iteration. FLOP accounting conflates K values. |
| `fc_static` | 963,001 | Causal fast memory and tokenwise SwiGLU. Also removes slow semantic retrieval, confounding compiler-only attribution. |

**Do not launch the preregistered run.** The current harness can abort before writing results or produce a false PASS.
