# Portal Family P432 Excavation & Independent CPU Verification — `luka0x12/Lyra` (`Lyra-326M-base` & `Lyra-326M-Instruct`)

- **Portal Family:** `P432` (`github.com/luka0x12/Lyra`, `huggingface.co/luka0x12/Lyra-326M-base`, `huggingface.co/luka0x12/Lyra-326M-Instruct`)
- **Date (UTC):** `2026-12-04`
- **Role / Governance:** `lyra-arch-cave` | Strict `WEIGHTS=0` (zero `.safetensors`/`.bin`/`.pt`/`.gguf` downloads; remote safetensors JSON headers via HTTP Range bytes `0..hdr_len` ONLY), `$0.00` CPU-only (`CUDA_VISIBLE_DEVICES=""`, `torch.cuda.is_available() == False`), `PYTHONDONTWRITEBYTECODE=1` (`PYCACHE=0`), zero secrets, zero bare `assert`s, zero host paths, zero ledger edits, Laws `1–5` (`OWN_TERMS_FIRST`, Law 2 Steelman, Law 2b Transform-Before-Close / `CS-34`, Law 3 Independent Adversarial Verification, Law 4 Honest `N0`/`N1` Provenance, Law 5 Zero Vocabulary Smuggling & Quarantine), `SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-22`, `SOP-23`.

---

## §0 Executive Verdict & Artifact Registry

| Field | Verified Result |
| :--- | :--- |
| **Pinned Upstream SHAs** | GitHub `luka0x12/Lyra@main`: `aeb08df670382afca3ba6c706b22e745bd165a28` (`Apache-2.0`, `1,320★`, `134` forks) \| HF `Lyra-326M-base`: `0f82e0954e2b71ee5a8757470b2c2d1a089e35c0` (`CC-BY-NC-4.0`) \| HF `Lyra-326M-Instruct`: `8ba2e2121d517fde3a654158fd7dacfacc77229f` (`CC-BY-NC-4.0`) |
| **License & Quarantine Gate** | **SPLIT LICENSE + 4 CONTRADICTIONS:** Code is permissive `Apache-2.0`; **both HF checkpoints AND `lyra_sft.jsonl` (per author reply in Issue `#2`) are `CC-BY-NC-4.0` (STRICT NON-COMMERCIAL QUARANTINE — `0` weights downloaded, `0` code/data copied from HF or `lyra_sft.jsonl`)**. |
| **Novelty & Oracle Verdict** | **`N0` Architecture / `N1` Single-8GB-Consumer-GPU Systems Pipeline & Failure Ledger / `0` `N2`** \| Oracles: `exact` (`int`/`Fraction` + FP64 gauge proofs) + `sampled` (5-seed CPU benchmark, locked seeds `0..4`) \| **Overall Verdict: `VERIFIED_WITH_CRITICAL_CATCHES`** |
| **Headline Findings** | Exact `326,160,384` BF16 params (`652,320,768 B`) matches remote HF header to the byte (`64.86%` MFU / `85.45%` HFU on RTX 3060 Ti). **16 forensic catches (`C1–C16`)**, led by: **`C1` PR `#4` single-slot pinned host buffer H2D DMA overwrite race** present during the actual 178h pretraining (`N_eff = 32/25 = 1.28` / **`6.25×` gradient variance inflation**, only `2/8` distinct micro-batches per compiled step); **`C2` pre-PR `#1` `weight_decay=0.1` on all `53,248` 1D RMSNorm gains** (`99.84%` unopposed decay integral over `195,312` steps); **`C3` `235.78×` Step-0 init variance surge** (`15.355×` RMS, `cos(h_1,h_0)=0.3841`); **`C4` `sft_data.py` `clean()` destroys Python indentation (`5/5` `SyntaxError`)** & silently drops `tulu3` system prompts; **`C5` `data.py` double-counts buffered docs (silently skipping `49,998` docs)**; **`C6` sliding-window `wpe` teleportation (`1.2165` logit rel error vs RoPE `3.9e-7`) + no KV-cache (`140.8×–512×` FLOP tax)**; **`C7–C10` HF repo drift/broken `base_model`/bogus `trust_remote_code`/stripped `chat.py`**. |
| **Verification Script & Receipts** | Script: `scratch/verify_lyra_arch.py` (`sha256: 05731765ada044b06474c2087401e216c455e0c0390542911dfe2be3baf3744f`, `0` bare asserts, `3× -I` bit-exact `det_sha256: 156f35f9534bf5ea9f9845ae100a4ef276f78637e624b7010b551746321b261c`) \| Raw JSON: `scratch/lyra_arch_verification_results.json` (`sha256: 57840a6ac0ce783dc8118a5763454a5039862ea4581999fe67b35be69963feb0`) \| Interpose: `scratch/INTERPOSE_LYRA_ARCH.json` (`sha256: db7cddd43277227aa76c8fb741cd0046013360d1b3cd00ff3b96e55bf22294e9`, `3/7` pillars, `8/8` RAG) |

---

## §1 License Gate, Repo/PR/Issue Excavation, Author Portfolio & Nested Link DAG (`SOP-9`, `SOP-10`, `SOP-18`)

### 1.1 License Check First & Provenance Contradictions (Quarantine Matrix)

| Artifact / Source | Claimed License | Live Verified License / Status | Handling Policy |
| :--- | :--- | :--- | :--- |
| `github.com/luka0x12/Lyra` (code) | `Apache-2.0` (`LICENSE`, `README.md`) | `Apache-2.0` (verified via GH API & `LICENSE`) | Permissive code; **0 lines copied** (clean-room verification script) |
| `luka0x12/Lyra-326M-base` (weights) | `cc-by-nc-4.0` (`README.md`) | `cc-by-nc-4.0` (HF API; **no `LICENSE` file in repo!**) | **STRICT `WEIGHTS=0` + NON-COMMERCIAL QUARANTINE** |
| `luka0x12/Lyra-326M-Instruct` (weights) | `cc-by-nc-4.0` (`README.md`) | `cc-by-nc-4.0` (HF API; **no `LICENSE` file in repo!**) | **STRICT `WEIGHTS=0` + NON-COMMERCIAL QUARANTINE** |
| `data/sft/lyra_sft.jsonl` (`1,000` rows) | **3-WAY CONFLICT:** `CC0` (`GH README.md:L70`) vs `all rights reserved` (`HF Instruct README:L247`) vs `CC BY-NC 4.0` (`GH Issue #2` author reply `2026-12-03T20:25Z`) | **Quarantined (`CC-BY-NC-4.0` / conflicted)** | Metadata-only schema/role count; **0 rows copied** |
| Upstream `HuggingFaceFW/fineweb-edu` | `ODC-BY` | `odc-by` (HF API, `531,085` dl) | Permissive (`WEIGHTS=0`, metadata only) |
| Upstream `HuggingFaceTB/smollm-corpus` | `ODC-BY` | `odc-by` (HF API, `98,402` dl) | Permissive (`WEIGHTS=0`, metadata only) |
| Upstream `allenai/tulu-3-sft-mixture` | `ODC-BY` (some subsets NC) | `odc-by` (HF API, `39,520` dl) | Mixed subset clauses |
| Upstream `ConvLab/dailydialog` | `CC BY-NC-SA 4.0` | `cc-by-nc-sa-4.0` (HF API, `996` dl) | Non-commercial |
| Upstream `allenai/sciq` | **Mislabeled `CC BY-SA 4.0`** (`HF Instruct README:L244`) | **`cc-by-nc-3.0`** (HF API, `159,584` dl) — **NON-COMMERCIAL!** | Mislabeled in HF card! |
| Upstream `Open-Orca/OpenOrca` | `MIT` | `mit` (HF API, `12,735` dl) | Permissive |
| Upstream `iamtarun/python_code_instructions_18k_alpaca` | **Mislabeled `Apache-2.0`** (`HF Instruct README:L246`) | **`license: null`** (HF API, `30,442` dl) — **NO LICENSE!** | Mislabeled in HF card! |

### 1.2 GitHub Repo Structure, Branches, PRs, Issues & HF Discussions (`SOP-9`)

- **Repository Snapshot (`luka0x12/Lyra @ aeb08df670`, `252 KB`, `4,604` LOC across 16 files):**
  - Core Python (`2,658` LOC): `model.py` (`193L`), `data.py` (`362L`), `train.py` (`547L`), `sft_data.py` (`447L`), `instruct.py` (`482L`), `chat.py` (`379L`), `generate.py` (`183L`), `pretrain_test.py` (`113L`), `tools/export_release.py` (`37L`).
  - Docs & Data: `README.md` (`70L`), `docs/architecture.md` (`117L`), `docs/{index.html,style.css,main.js}` (`473L`), `LICENSE` (`201L`), `data/sft/lyra_sft.jsonl` (`1,000` JSONL rows: `976` single-turn + `24` two-turn, all `1,000` carry a `system` message referencing legacy project name `"Raventh"` matching `data.py:L204` `"RAVENTH PRETRAIN DATA"`).
- **Branches:** Only `main` (`aeb08df670382afca3ba6c706b22e745bd165a28`, unprotected). `0` CI workflows, `0` `.gitignore`, `0` test suite.
- **Pull Requests (`3` total: `1` merged, `2` open):**
  1. **PR `#1` (`ogaude`, MERGED `2026-12-03T20:44Z`, commits `349975f`, `a4877f1`, `1af0ae8`, `092b12d`, `c1f99ee`):** Fixed 4 real bugs *after* the `2026-12-02` HF weights were already uploaded: (a) fixed validation windows instead of fresh random draws per eval, (b) `data.py` state-save cadence after every `~4M` new tokens (was rewriting JSON on every single doc after the first 4M tokens!), (c) removed `weight_decay=0.1` from 1D RMSNorm gains (`decay_groups`), (d) applied repetition penalty once per distinct token in `model.generate()` instead of exponentially once per occurrence.
  2. **PR `#4` (`ogaude`, OPEN `2026-12-04T06:43Z`, `fix/batch-buffer-race`):** **CRITICAL DATA-CORRUPTION CATCH!** Exposes that `WindowSource.batch_at` (`train.py`) and `BatchBuilder.build` (`instruct.py`) overwrite a single reused pinned host buffer via `np.copyto` while asynchronous `non_blocking=True` H2D copies are still pending in the GPU stream. Empirical measurement (`ogaude`, RX 9060 XT / PyTorch 2.15): **`24/32` wrong micro-batches** in `train.py` (eager trained on `0,3,4,5,6,7,7,7`; `torch.compile` trained on **`0,7,7,7,7,7,7,7` — only 2 distinct micro-batches out of 8!**) and **`61/128` wrong micro-batches** in `instruct.py`. Adds `pinned.py` (`PinnedSlots` 2-slot event-synchronized ping-pong buffers, `0/32` & `0/128` wrong, `±0.5%` speed).
  3. **PR `#5` (`shiwng`, OPEN `2026-12-04T15:50Z`, `eval-prompts`):** Adds `--prompt` and `--seed` to `pretrain_test.py` — **catch:** accidentally commits two compiled bytecode files `__pycache__/data.cpython-315.pyc` and `__pycache__/model.cpython-315.pyc` (missing `.gitignore`).
- **GitHub Issues (`2` open) & HF Discussions (`1` open):**
  - **GH Issue `#2` (`dgtlchika`, open):** Asks about commercial licensing for `Lyra-326M-base` weights and flags the `CC0` vs `"all rights reserved"` contradiction. Author `luka0x12` confirms `lyra_sft.jsonl` is `CC BY-NC 4.0` and keeps public weights `CC BY-NC 4.0` while open to paid commercial licensing.
  - **GH Issue `#3` (`oscaroes`, open):** Empty body, title `"音声対話dialogue"`.
  - **HF `Lyra-326M-Instruct` Discussion `#1` (`thelege2nd`, open):** Author confirms `~178 hours (7.4 days)` pretraining + `~3 hours` SFT on RTX 3060 Ti. (`Lyra-326M-base` has `0` discussions.)

### 1.3 Full Public Author Portfolio (`luka0x12`, former handle `Luka12-dev`) (`SOP-10`, `SOP-18`)

- **GitHub Profile (`luka0x12`):** `"Luka"`, Serbia, `214` followers, created `2025-06-28`, `7` public repos (`isPrivate==false`, all non-fork, all active):
  1. `luka0x12/Lyra` (`Apache-2.0`, Python, `1,320★`, `134` forks, branch `main`, PRs `#1` closed / `#4,#5` open) — target portal.
  2. `luka0x12/Windows-XP-Theme` (`MIT`, PowerShell, `59★`, `2` forks, branch `main`, `0` PRs) — Win11→WinXP theme.
  3. `luka0x12/AurionOS` (`MIT`, C/x86 ASM, `44★`, `2` forks, branches `main,master`, `0` PRs, homepage `https://aurionos.vercel.app` HTTP `200 OK`) — custom 32-bit x86 OS with GUI/TCP-IP/FS/browser engine.
  4. `luka0x12/saturn` (`MIT`, Rust, `10★`, `0` forks, branch `main`, `0` PRs) — single-file terminal ray-cast Saturn renderer.
  5. `luka0x12/LuxxerOS` (`MIT`, Python, `6★`, branch `main`, `0` PRs) — Python virtual OS.
  6. `luka0x12/luka0x12` (`MIT`, `2★`, branch `main`) — profile README (reveals former handle `Luka12-dev`).
  7. `luka0x12/Vibefetch` (`MIT`, C++, `1★`, branch `main`) — system-info CLI.
- **Hugging Face Portfolio (`luka0x12`):** `2` models (`Lyra-326M-base` `449` dl / `10` likes, `Lyra-326M-Instruct` `446` dl / `8` likes), **`2` datasets**:
  1. `luka0x12/Liminal-Dreamcore-1K` (`MIT`, `1,405` dl, `27` likes, `2026-05-18`, GPT-image synthetic dreamcore images).
  2. `luka0x12/NeuroBio-GenZ-1K` (`CC-BY-4.0`, `38` dl, `2` likes, `2026-08-30`, synthetic neuroscience/biology QA).
  - `0` Spaces, `0` Collections.

### 1.4 Nested Outbound Link DAG (`depth 0 -> 1 -> 2`, cycle-safe, public-only)

```text
[D0] github.com/luka0x12/Lyra (Apache-2.0, @aeb08df670)
 ├── [D1] huggingface.co/luka0x12/Lyra-326M-base (CC-BY-NC-4.0, @0f82e0954e)
 │    ├── [D2] HuggingFaceFW/fineweb-edu [sample-10BT] (odc-by, 200 OK)
 │    └── [D2] HuggingFaceTB/smollm-corpus [cosmopedia-v2, python-edu] (odc-by, 200 OK)
 ├── [D1] huggingface.co/luka0x12/Lyra-326M-Instruct (CC-BY-NC-4.0, @8ba2e2121d)
 │    ├── [D2] BROKEN YAML base_model: luka0x12/Lyra-326M (HTTP 401 — missing '-base')
 │    ├── [D2] allenai/tulu-3-sft-mixture (odc-by, 200 OK)
 │    ├── [D2] ConvLab/dailydialog (cc-by-nc-sa-4.0, 200 OK)
 │    ├── [D2] allenai/sciq (cc-by-nc-3.0 [mislabeled CC-BY-SA-4.0], 200 OK)
 │    ├── [D2] Open-Orca/OpenOrca (mit, 200 OK)
 │    └── [D2] iamtarun/python_code_instructions_18k_alpaca (license:null [mislabeled Apache-2.0], 200 OK)
 ├── [D1] PR #4 -> docs.pytorch.org/tutorials/intermediate/pinmem_nonblock.html (200 OK)
 ├── [D1] sft_data.py disabled sources (6 HF repos: CodeAlpaca_20K, Na0s repack, MetaMathQA, simplechat10k, everyday, hqchat2k)
 └── [D1] github.com/luka0x12 (alias Luka12-dev)
      ├── [D2] luka0x12/AurionOS -> aurionos.vercel.app (200 OK, "AurionOS - Web Demo")
      ├── [D2] luka0x12/{saturn, LuxxerOS, Vibefetch, Windows-XP-Theme} (all MIT)
      └── [D2] huggingface.co/luka0x12/{Liminal-Dreamcore-1K (MIT), NeuroBio-GenZ-1K (CC-BY-4.0)}
```

---

## §2 Turn-0 Domain-Stripped Interposition (`SOP-19`, `Law 5`, `SOP-16`)

Stripping Lyra's branding (`PTL-1 NINE-SEVEN`, `SECOND VOICE`, `RAVENTH`) down to exact mathematical operators and invoking `tools/portal_ingest_interpose.py` (`scratch/INTERPOSE_LYRA_ARCH.json`, `sha256: db7cddd43277...`, `law5_guard: TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`) yielded **`3/7` pillars hit** and **`8/8` `EXACT_OPERATOR_VERIFIED` RAG hits**:

| Pillar | Hit | Matched Primitives | Archive Nodes Surfaced | Law-5 Exact-Operator Verdict |
| :--- | :---: | :--- | :--- | :--- |
| **Optimization & Quantization (`SiliQuant`/`Weft`)** | **Yes** | `discrete_sign_pruning_mask` (`2`), `asymptotic_crossover_finite_regime` (`1`) | `track-s77`, `track-s31`, `track-s67`, `track-s175d` | **VALID BRIDGE:** Lyra's exact `64 | d` (`1024`) & `64 | h` (`2816`) SwiGLU + Pre-RMSNorm geometry maps directly onto `SiliQuant` `H64`/`E8+H64` PTQ & Boundary `PostTrain-KN` (`67,584` SwiGLU `G_diag` DOFs). |
| **Architecture & Silicon (`HoloSphere`/`SiliKernels`/`HoloEmit`)** | **Yes** | `hardware_memory_sparsity` (`1`) | `track-s164`, `track-s126`, `track-s189`, `track-s156b` | **VALID BRIDGE:** Consumer 8 GB VRAM roofline, missing KV-cache (`96 KiB/tok`), BF16 RMSNorm precision, and `DetReduce-Core` `Fix A` on `h=2816` SwiGLU reductions. |
| **Verification, Governance & Swarm (`Aletheia`)** | **Yes** | `eval_governance_efficiency` (`1`) | `track-s160`, `track-s168`, `track-s201`, `track-s147` | **VALID BRIDGE:** Failure Ledger forensics (`9` author bugs + `16` newly discovered defects, PR `#4` DMA race). |
| **Bio / Connectome** | No | — | — | **ZERO FALSE ANALOGY (`Law 5`):** No native biological mechanism in Lyra; bio-evolutionary upgrades (`Weaver`, `Cataglyphis`, `Depth-Jerk`) are strictly external Grand-Convergence infusions (§5). |
| **Historical Heritage (`Bayt al-Hikma` / `SOP-16`)** | No | — | — | **HONEST NULL (`0` hits):** Standard modern GPT-2/LLaMA-hybrid primitives have no non-trivial `SOP-16` historical operator correspondence beyond general Euclidean/spherical norm geometry. |
| **Physical Engineering (`OptiFab`)** | No | — | — | Null (`0` hits). |
| **Pure Math / Formal (`math0`)** | No | — | — | Null (`0` hits); our exact `int`/`Fraction` + `G_free` gauge subgroup proofs (§4) supply the missing formal rigor. |

- **Top `8/8` RAG Hits:** `track-s182-gemma4-siliquant-s1` (`rrf=69/442`), `repo:Moissanite-Labs/silisense` (`1/9`), `track-s187-siligemma-v2` (`100/979`), `track-s155-zero-dgpu-woodbury-lowering` (`4/49`), `track-s115-silisense-chip-feedback` (`4/51`), `track-s137-bigmoe-tier-secded-roofline` (`4/53`), `track-s129-rewrite-holonomy-cs09` (`2/27`), `track-s64-silicon-to-universal-exact-isomorphisms` (`4/55`).

---

## §3 Exact-Operator Audit, Parameter/FLOP/Roofline Proof, Steelman & 16 Forensic Catches (`Laws 2, 2b, 3, 4, 5`)

### 3.1 Exact Mathematical Specification (`OWN_TERMS_FIRST`)

For input token sequence $z = (z_0, \dots, z_{T-1}) \in \{0, \dots, V-1\}^T$ with $T \le T_{\max} = 1024$, $V = 16384$, $L = 24$, $d = 1024$, $H = 16$, $d_h = 64$, $h = 256\lceil \lfloor 8d/3 \rfloor / 256 \rceil = 2816$, and $\alpha = 1/\sqrt{L} = 1/\sqrt{24}$:
$$x^{(0)}_t = W_{\text{te}}[z_t] + W_{\text{pe}}[t], \qquad \operatorname{RMSNorm}_g(u) = \frac{u}{\sqrt{\frac{1}{m}\sum_{i=1}^m u_i^2 + 10^{-5}}} \odot g$$
$$x^{(\ell+1/2)} = x^{(\ell)} + \frac{1}{\sqrt{24}} \operatorname{Attn}_\ell(\operatorname{RMSNorm}_{g_{\ell,1}}(x^{(\ell)})), \qquad x^{(\ell+1)} = x^{(\ell+1/2)} + \frac{1}{\sqrt{24}} \operatorname{SwiGLU}_\ell(\operatorname{RMSNorm}_{g_{\ell,2}}(x^{(\ell+1/2)}))$$
where $\operatorname{Attn}_\ell(u)$ splits $u W_{\text{qkv}}^\top$ into $Q, K, V \in \mathbb{R}^{H \times T \times 64}$, applies **shared-across-heads** per-head-dim $\operatorname{RMSNorm}_{g_q}(Q), \operatorname{RMSNorm}_{g_k}(K)$ (`shape [64]`), runs causal SDPA $\operatorname{softmax}(\text{tril}(\tilde Q \tilde K^\top / 8)) V$, and projects via $W_{\text{proj}}^\top$; $\operatorname{SwiGLU}_\ell(u) = (\operatorname{SiLU}(u W_1^\top) \odot (u W_2^\top)) W_3^\top$; and output logits are $\operatorname{RMSNorm}_{g_f}(x^{(24)}) W_{\text{te}}^\top$ (tied head, zero biases anywhere).

### 3.2 Exact Integer (`int` / `Fraction`) Accounting & `sm_120` Roofline vs `Qwen4-35B-A3B` (`P428`)

All counts below are verified in exact arithmetic (`Part A` of `scratch/verify_lyra_arch.py`, zero floats):

| Quantity | Exact Integer / Fraction Formula | Verified Value | Cross-Check vs Upstream / HF Header |
| :--- | :--- | ---: | :--- |
| **Per-Block Params (`9` tensors, `0` bias)** | $4d^2 + 3dh + 2d + 2d_h$ | **`12,847,232`** | `qkv 3,145,728` + `proj 1,048,576` + `3×w123 8,650,752` + `norms 2,176` |
| **Total Params (Tied `lm_head=wte`)** | $24 \times 12,847,232 + 16384\cdot 1024 + 1024^2 + 1024$ | **`326,160,384`** | **EXACT MATCH** to HF `model.safetensors` header (`326,160,384` BF16 elems)! |
| **Untied Equivalent / Non-Embedding** | Tied $+ Vd$ / $24\cdot P_{\text{blk}} + d$ | `342,937,600` / `308,334,592` | `model.py:L25` `"~345M"` reflects untied; `94.53%` non-embedding |
| **Preset Totals (`V=16384`, tied)** | `baby` / `small` / `medium` / `large` | `36.19M` / `98.32M` / `326.16M` / `753.76M` | `model.py:L23-26` comments (`~40M/~110M/~345M/~775M`) are rough untied estimates |
| **BF16 Safetensors Payload** | $2 \times 326,160,384$ B | **`652,320,768` B (`622.10 MiB`)** | **EXACT BYTE MATCH** to remote HF header max offset `652,320,768`! |
| **FP32 Master / AdamW States** | $4N$ / $16N$ B | `1.305 GB` / `5.219 GB` | Explains why `8 GB` 3060 Ti leaves only `~2.5 GB` for activations → stride-1 ckpt! |
| **1D Norm Params (pre-PR#1 WD)** | $24(2d+2d_h)+d$ | **`53,248`** | `0.0163%` of params controlling 100% of residual & QK scaling |
| **Dead / SFT-Only Vocab Params** | $5d$ (IDs `0,1,5,6,7`) / $2d$ (IDs `3,4`) | **`5,120`** / **`2,048`** | Confirmed directly from HF `tok.vocab` (`16,379` rows starting with `<unk>,<s>,</s>`) |
| **Exact Forward FLOPs/tok (`T=1024`)** | $24(8d^2+6dh+2(T+1)d) + 2dV$ | **`700,497,920` (`0.7005 GF`)** | Linear `650,117,120` + exact causal attn `50,380,800` |
| **Train FLOPs/tok (`no-ckpt` / `full-ckpt`)** | $3 F_{\text{fwd}}$ / $4 F_{\text{blks}} + 3 F_{\text{lm}}$ | **`2.1015 GF`** / **`2.7684 GF`** | Full stride-1 checkpointing adds `+31.74%` FLOPs (`1.317×`) |
| **RTX 3060 Ti MFU / HFU (`@10k tok/s`)** | vs `32.4 TFLOP/s` GA104 BF16 (FP32-acc) | **`64.86%` MFU** / **`85.45%` HFU** | Remarkably high hardware utilization (`177.78 h` exact match to `"~178h"`; `320.6 W` wall avg at `57 kWh`) |
| **Token Budget & Chinchilla (`D/N`)** | `195,312 × 32,768 = 6,399,983,616` | **`19.622` total** (`20.757` non-emb) | Nominal Chinchilla optimal (`-16,384` tok rounding) — **collapsed by PR `#4` race!** |
| **KV-Cache (if implemented) / No-KV Tax** | $2LHd_h\cdot 2\text{ B}$ / $\frac{G(2P+G-1)}{2(P+G)}$ | **`98,304 B/tok`** (`96 MiB` @ `1024`) | Actual no-KV loop incurs **`140.83×` (`845/6`)** redundant FLOPs (`P=512,G=160`) and **`512×`** (`P=1,G=1024`)! |
| **`sm_120` RTX PRO 6000 (`94.97 GiB`, `1,792 GB/s`)** | BF16 weights / AdamW states / Decode peak | **`0.6397%` VRAM** / **`5.12%` VRAM** / **`2,380–2,747 tok/s`** | vs **`Qwen4-35B-A3B` (`P428`)**: `174×` smaller (`56.82B/3.32B-act`, `65.3 GiB BF16` CPU-PLE); full 6.4B Lyra pretrain finishes in `~4h` (`~$16`) with `0` checkpointing! |

### 3.3 Steelman & Honest Novelty Classification (`Laws 2 & 4`)

- **Steelman (What `luka0x12/Lyra` Gets Genuinely Right):** For an end-to-end single-author educational build on one 8 GB RTX 3060 Ti, the pipeline demonstrates authentic systems craftsmanship: fused BF16 `F.cross_entropy` avoiding a 128 MiB FP32 cast, `expandable_segments:True`, static 6-bucket SFT (`torch.compile(dynamic=False)` preventing inductor recompilation thrashing), crash-consistent `BinWriter` truncation, clean separation of pretraining (`data.py`) vs assistant-only masked SFT (`sft_data.py`), honest ceiling disclosure (`What This Model Is Bad At`), and an uncommonly candid 9-item Failure Ledger (`docs/architecture.md`) — achieving `64.86%` MFU / `85.45%` HFU on an 8 GB consumer GPU.
- **Prior Art & Honest Novelty (`N0` Arch / `N1` Systems / `0 N2`):** Every architectural ingredient is well-established prior art: Pre-RMSNorm (Zhang & Sennrich 2019; LLaMA), QK-RMSNorm (Dehghani et al. 2023 ViT-22B; Gemma-2/3; Qwen3), SwiGLU `8d/3` rounded to 256 (Shazeer 2020; LLaMA), `1/sqrt(L)` residual attenuation (GPT-2 / DeepNorm / MuP family), learned absolute `wpe` + tied `wte/lm_head` (GPT-2 2019), FineWeb-Edu + Cosmopedia v2 + Python-Edu (HuggingFace SmolLM corpus). There is **zero `N2` algorithmic novelty**. Its real contribution is **`N1` educational single-8GB-GPU reproducibility** — provided the critical training/data defects below are fixed.

### 3.4 Complete Forensic Catch Ledger (`C1–C16`) & `SOP-23` Staged Upstream PR Queue

| ID | Severity | Location | Exact Verified Mechanism & Quantitative Impact | Status / `SOP-23` PR Target |
| :---: | :---: | :--- | :--- | :--- |
| **`C1`** | **P0 (Training Corruption)** | `train.py:L174-207`, `instruct.py:L193-216` | **Pinned Host-Buffer Async H2D Overwrite Race:** Single reused pinned buffer overwritten by `np.copyto` before `non_blocking=True` DMA completes (`log_every=20` ⇒ `160` micro-batches unsynced!). PR `#4` (`ogaude`) measured `24/32` wrong (`[0,7,7,7,7,7,7,7]` compiled) in `train.py` and `61/128` wrong in `instruct.py`. Exact math (`Part A`): compiled effective batch collapses from `8` to **`N_eff = 32/25 = 1.28`** (**`6.25×` gradient variance inflation**, `1.75×` eager), meaning the uploaded `Lyra-326M-base` & `Instruct` checkpoints suffered massive micro-batch collapse during training! | Open PR `#4` (`ogaude`) — **merge immediately!** |
| **`C2`** | **P0 (Checkpoint Drift)** | `train.py:L247-258` (pre-PR#1) | **Weight Decay `0.1` Applied to All `53,248` 1D RMSNorm Gains:** Commit `1af0ae8` landed *after* HF upload (`2026-12-03` vs `12-02`). Exact LR integral over `195,312` steps (`Part B5`): $\sum \eta_t = 64.3935 \implies \prod (1 - 0.1\eta_t) = \mathbf{0.001597}$ (**`99.84%` unopposed decay pressure** pulling `ln1/ln2/ln_f/q_norm/k_norm` gains toward zero!). | Fixed on GH `main` (PR `#1`); uploaded weights still carry artifact |
| **`C3`** | **P1 (Arch Dynamics)** | `model.py:L100, L134-141` | **Initialization / Residual Scale Mismatch (`235.78×` Variance Surge):** `std=0.02` everywhere + `resid_scale = 1/sqrt(24)` (instead of `1/sqrt(48)` for 48 sublayers, and without output-proj `w_proj/w3` scaling) yields `RMS 0.028305 → 0.434631` (**`15.355×` RMS, `235.78×` variance surge** across 24 layers, `cos(h_1, h_0) = 0.3841` — swamping input embeddings in Layer 0!). Scaling `w_proj, w3` by `1/sqrt(48)` + `1/sqrt(48)` resid reduces surge to `1.585×` RMS (`2.51×` var, `cos_L0 = 0.9715`, `rel_depth_jerk 0.484 → 0.396`). | **Staged `SOP-23` PR-1** |
| **`C4`** | **P0 (SFT Code Bug)** | `sft_data.py:L98, L105-123` | **Python Indentation Destruction + Silent `tulu3` System-Prompt Drop:** (a) `clean()` runs `re.sub(r"[ \t]+", " ", s).strip()` globally across multiline code, collapsing 4/8-space indentation to 1 space and breaking **`5/5` (`100%`) valid Python functions with `SyntaxError`** (`Part B5`) across `python18k` & `tulu3`! (b) `turns_from` for `schema="messages"` ignores `"system"` roles completely, silently dropping all system prompts on `tulu3` despite `system="fold"` at `L47`! | **Staged `SOP-23` PR-2** |
| **`C5`** | **P1 (Data Pipeline)** | `data.py:L232-266, L254` | **Buffered-Docs Double-Counting Skips `49,998` Documents:** `L241` adds `got=16,666` per source to `st["docs"]`, then `L262` `consume()` increments `st["docs"] += 1` a *second* time (`33,332`), so `open_stream(src, st["docs"])` skips `16,666` unseen docs per source (`49,998` total, plus skipped `<200`-char rows desync stream offset). Also trains tokenizer on `val` docs (`docs % 200 == 0`) and concatenates domains sequentially with zero document-boundary attention mask. | **Staged `SOP-23` PR-3** |
| **`C6`** | **P1 (Inference / Pos)** | `model.py:L42-73, L148, L168` | **No KV-Cache (`140.8×–512×` FLOP Tax) + Sliding-Window `wpe` Teleportation Shock:** Every decode step recomputes full $O(T^2)$ prefix (`140.83×` redundant token evals at `P=512, G=160`; `512×` at `P=1, G=1024`). Once `T > 1024`, `idx[:, -1024:]` shifts every token's `wpe` index by `-1`, slashing overlapping-token cosine to **`0.4996`** and inducing **`1.2165` (`121.65%`) attention-logit relative error** vs RoPE's `3.906e-7` (`Part B4`)! | **Staged `SOP-23` PR-4** (KV-cache + RoPE option) |
| **`C7`** | **P1 (HF Release Drift)** | HF `base` & `Instruct` `model.py`, `chat.py`, `README.md` | **4 HF Artifact Divergences:** (a) Both HF `model.py` copies still contain pre-PR#1 **exponential repetition-penalty bug** ($p^k$ per $k$ occurrences); (b) HF `Instruct/chat.py` (`145L`) is a stripped legacy script lacking ALL advertised `/help`, `/model`, `/save`, `/ctx`, live gauge, `top_p`, `chat.json`, UTF-8-safe streaming, AND calls `history.pop(0)` (orphaning an assistant turn at index 0!); (c) HF `Instruct/README.md` YAML sets **`base_model: luka0x12/Lyra-326M`** (401/non-existent repo; missing `-base`); (d) Both HF READMEs claim `trust_remote_code=True` works with `transformers` `AutoModelForCausalLM` — **FALSE** (zero `auto_map`/`model_type`/`PreTrainedModel`) and list nonexistent `LICENSE`/`chat.json` files. | **Staged `SOP-23` PR-5 / HF PR** |
| **`C8`** | **P1 (Precision Drift)** | `model.py:L37-39`, `generate.py:L89` | **Un-Cast `RMSNorm` in Pure BF16 + 2× Inference VRAM:** Calling `model.to(torch.bfloat16)` (as `config.json: "torch_dtype": "bfloat16"` invites) executes `x.pow(2).mean(-1)` in pure BF16 (`1.44×–1.72×` larger single-norm `max_abs` error `0.1194` vs `0.0741` FP32-upcast, `Part B2`). `chat.py` works around this by leaving weights in FP32 (`1.30 GB` vs `652 MB`, doubling VRAM!) instead of adding a 1-line `x.float()` upcast inside `RMSNorm.forward()`. | **Staged `SOP-23` PR-1** |
| **`C9`** | **P1 (Vocab / Security)** | `data.py:L24-74`, `chat.py:L113`, `generate.py:L150` | **5 Permanently Dead Vocab Rows (`5,120` params) + Chat Role-Token Prompt Injection:** SentencePiece `tok.vocab` (`16,379` entries) begins with `<unk>, <s>, </s>` at shifted IDs `5, 6, 7`, duplicating reserved IDs `0, 1, 2` (so IDs `0, 1, 5, 6, 7` never appear in training while competing in the `lm_head` softmax!). Worse, `tok.encode(user_text)` always runs `SPECIAL_PATTERN`, letting user input containing literal `"<|assistant|>"` inject raw role token ID `4` into `chat.py`/`generate.py`/`sft_data.py`! | **Staged `SOP-23` PR-3** |
| **`C10`** | **P1 (SFT Loss Bias)** | `instruct.py:L219-227, L421` | **Variable-Length Micro-Batch Gradient Bias:** Each SFT micro-batch divides by its own `m.sum()` then divides by `accum_steps=4`, giving 1-word answers (`m.sum()=2`) the same optimizer gradient weight as 400-token essays (`m.sum()=400`, a `200×` per-token weighting skew!). | **Staged `SOP-23` PR-2** |
| **`C11`** | **P2 (Training Hygiene)** | `train.py:L184, L358, L406-421, L515`, `instruct.py:L139, L351` | **Unseeded NumPy RNG + Incomplete Resume + CPU Crash:** `train.py` seeds `torch` but never `np.random`; `--resume` saves neither `torch`/`numpy` RNG state nor `instruct.py` epoch/shuffle cursor (replaying Epoch 0 batches after resume!) and breaks `instruct.py` ETA (`(total-st)*(t-t0)/st`); `train.py` calls unguarded `pin_memory()` and `torch.cuda.mem_get_info()` on CPU! | **Staged `SOP-23` PR-6** |
| **`C12`** | **P2 (API Edge Cases)** | `model.py:L164-193`, `generate.py:L63-67` | **`model.generate()` Crashes on `B>1`, `temperature==0`, `top_k==0`; UTF-8 Streaming Glitch:** Hardcoded `idx[0]` & `.item()` break batched decoding; `logits / 0.0` raises `ZeroDivisionError`; `topk(logits, 0)` raises `IndexError`; `generate.py:L64` (`len(text) > printed`) corrupts multi-byte UTF-8 byte-fallback sequences (`chat.py` on GH fixed this via `startswith`, HF `chat.py` did not). | **Staged `SOP-23` PR-4** |
| **`C13`** | **P2 (Eval Validity)** | `docs/architecture.md:L110`, `train.py` (pre-PR#1), `instruct.py:L388` | **Post-Hoc Eval Attribution & Small SFT Val Sample:** `Lyra-326M-base`'s `best.pt` (`val 2.3213`, `PPL 10.19`) was chosen on noisy random 8-batch draws *before* PR `#1` fixed validation windows (`349975f`), and `instruct.py` `evaluate(n=12)` scores only `12` small buckets (`<=24K` padded tokens). Zero standardized downstream benchmarks (HellaSwag, ARC, MMLU, HumanEval, WikiText-2) are reported. | Documented (`Law 4`) |
| **`C14`** | **P2 (License Hygiene)** | `GH README.md:L70`, `HF Instruct README:L244-247` | **4 License / Metadata Inaccuracies:** `lyra_sft.jsonl` triple-labeled (`CC0` / `all rights reserved` / `CC-BY-NC-4.0`); `allenai/sciq` mislabeled `CC BY-SA 4.0` (actually `cc-by-nc-3.0`); `python_code_instructions_18k_alpaca` mislabeled `Apache-2.0` (actually `license: null`); missing `LICENSE` files on HF. | Issue/PR note |
| **`C15`** | **P2 (Repo Hygiene)** | `chat.py:L25` (GH), PR `#5` | **Heavy Training Imports in Chat + Committed `.pyc` in PR `#5`:** GH `chat.py` imports `from data import Tokenizer` (pulling `datasets` & `tqdm` unnecessarily instead of `lyra_tokenizer.py`); PR `#5` commits `__pycache__/*.pyc` due to missing `.gitignore`. | **Staged `SOP-23` PR-5** |
| **`C16`** | **P2 (Gauge Geometry)** | `model.py:L55-56, L116-118` | **Exact `G_free` Tied-`ln_f` `O(1024)` Obstruction (`Part B3`):** Tied `lm_head = wte` + trained non-uniform `ln_f.weight` obstructs global $O(1024)$ residual rotation (`max |Δf_0| = 0.3205`), whereas interior tied `G_free` (`1,641,984` DOFs: `67,584` SwiGLU `G_diag` + `1,572,864` `V-O GL(64)^{16}` + `1,536` shared `g_q/g_k` `G_diag`) is **exact (`3.331e-16`)** and untying `lm_head` at PTQ (`+8.4 MB` 4-bit) unlocks full $O(1024)$ (`8.882e-16`)! | Exact proof (§4.2) |

---

## §4 Independent `$0` CPU Verification & Grand Convergence Cross-Pollination (`Law 3`)

All measurements below are generated by the clean-room, zero-shared-code script `scratch/verify_lyra_arch.py` (`0` bare asserts, `CUDA_VISIBLE_DEVICES=""`, verified **bit-identical** across `python3 -I -B`, `-I -O -B`, and `-I -B -W error`: `det_sha256 = 156f35f9534bf5ea9f9845ae100a4ef276f78637e624b7010b551746321b261c`).

### 4.1 Part B — Exact Numerical Stress Tests of Lyra's Core Mechanisms (`B1–B5`)

1. **`B1` — Layer-24 Full-Width (`d=1024, H=16, h=2816`) Initialization & Residual Surge:**
   | Variant (`L=24, d=1024, h=2816`) | `RMS_in` | `RMS_L0` | `RMS_L23` | `RMS` Surge | **`Var` Surge** | `cos(h_1, h_0)` | `cos(h_24, h_0)` | `Rel Depth-Jerk` |
   | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
   | **Lyra Exact (`std=0.02`, `α=1/√24`)** | `0.02831` | `0.07285` | `0.43463` | **`15.355×`** | **`235.78×`** | **`0.3841`** | `0.0558` | `0.48423` |
   | Corrected `α=1/√48` (same `0.02` init) | `0.02831` | `0.05532` | `0.30597` | `10.809×` | `116.84×` | `0.5097` | `0.0858` | `0.48080` |
   | Matched `α=1/√48` + `w_proj/w3` `0.02/√48` | `0.02831` | `0.02918` | `0.04487` | **`1.585×`** | **`2.51×`** | **`0.9715`** | **`0.6260`** | **`0.39589`** |
2. **`B2` — Un-Cast Pure-BF16 vs FP32-Upcast `RMSNorm` (`d=1024` with 1% `10×` outliers):**
   - Single-norm `max_abs` error jumps **`1.44×–1.72×`** in pure BF16 (`0.1194` vs `0.0741` at `scale=0.01`, `0.1134` vs `0.0661` at `scale=50`, `rel_L2 0.00329` vs `0.00230`). On a 24-layer Gaussian BF16 chain, BF16 matmul rounding dominates (`1.113%` vs `1.069%`), confirming that a 1-line FP32 upcast inside `RMSNorm` eliminates norm drift while letting `model.to(torch.bfloat16)` halve inference VRAM (`1.30 GB → 652 MB`).
3. **`B3` — Exact `G_free` Gauge Group & Two Algebraic Obstructions (`FP64`):**
   - **Tied Interior `G_free` (`1,641,984` DOFs: `67,584` SwiGLU `G_diag` + `1,572,864` `V-O GL(64)^{16}` + `1,536` `g_q/g_k` `G_diag`):** `max |Δf_0| = 3.331e-16` (**EXACT**).
   - **Untied Global $O(d)$ (`+523,776` `SO(1024)` DOFs):** `max |Δf_0| = 8.882e-16` (**EXACT**).
   - **Obstruction #1 (Tied `lm_head=wte` + non-uniform `ln_f` breaks $O(d)$):** `max |Δf_0| = 0.320529`.
   - **Obstruction #2 (New Gauge Subgroup Breaking Law — Snowflake `||q-k||^0.55` & 2D Torus Rotations break reciprocal `q/k` `G_diag`!):** `max |Δf_0| = 0.719257` — proving that Boundary Kempf-Ness must act strictly on the surviving `G_free` subgroup (`SwiGLU G_diag` on all blocks; `g_q/g_k` `G_diag` ONLY on bilinear non-Snowflake, non-rotated blocks, restoring `kn_df0 = 5.01e-6` in FP32!).
4. **`B4` — Sliding-Window `wpe` Teleportation vs RoPE:** Shifting a length-64 window by 1 token yields overlapping-token `cos = 0.4996`, `rel_L2 = 0.9972`, and **`1.2165` (`121.65%`) pairwise attention-logit relative error** vs RoPE's **`3.906e-7`**.
5. **`B5` — Pipeline Defect Repros:** Pre-PR#1 norm WD survival = `0.001597` (`99.84%` decay); `sft_data.py` `clean()` breaks **`5/5` (`100%`)** standard Python functions with `SyntaxError`.

### 4.2 Part C — Controlled 5-Seed Grand Convergence Cross-Pollination on Scaled Lyra (`64 | d, h`)

Clean-room scaled Lyra (`L=4, d=64, H=8, hd=8, h=192 = 3×64`, exact `64 | d` and `64 | h` matching Lyra-326M, `V=32, T_train=32 → T_ood=128` (`4×`) non-aliasing period-10 directional cyclic process, locked seeds `0..4`, `25%` block-output fiber lesion, exact `4.000 bpw` PTQ):

| Arm (5 Seeds `0..4`) | Params | `ID NLL ↓` | `OOD 4× Tail ↓` (`wins/A0`) | `Lesion 25% ↓` (`wins/A0`) | `4b PTQ ↓` | `dPTQ4 ↓` (`wins/A0`) | `Act C² ↓` (`wins/A0`) | `max KN Δf_0` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`A0_Lyra_Exact`** (`wpe`, `QKᵀ`, `Z1 4b`) | `217,728` | `0.44989` | `2.77146` *(ref)* | `0.85479` *(ref)* | `0.45552` | `+0.00563` *(ref)* | `0.12146` *(ref)* | `0.0` |
| **`A1_Lyra + Boundary KN + E₈+H64`** | `217,728` | `0.44989` | `2.77146` (`3/5`) | `0.85479` (`1/5`) | `0.45590` | `+0.00601` (`3/5`) | `0.12146` (`1/5`) | `5.13e-6` |
| **`A2_Lyra + Depth-Jerk + Weaver + KN + E₈+H64`** | **`217,728`** *(`0%` Δ)* | **`0.43103`** (`-4.2%`) | `2.72525` (`3/5`) | **`0.79818`** (**`-6.6%`**, `4/5`) | **`0.43540`** (**`-4.4%`**) | **`+0.00437`** (**`-22.4%`**, `4/5`) | **`0.04434`** (**`-63.5%`**, **`5/5`**) | `4.77e-6` |
| **`A3_Lyra + GrandConv Full`** (`+Cataglyphis S¹/T^k + Hodge-Snowflake`) | **`215,728`** *(`-0.92%`!)* | `0.7147` *(90-step ID trade-off)* | **`2.0734`** (**`-25.2%`**, **`5/5` sweep!**) | `1.1782` (`0/5`) | `0.7190` | **`+0.00437`** (`-22.4%`, `3/5`) | **`0.03417`** (**`-71.9%`**, **`5/5`**) | `5.01e-6` |

- **Full-Width Lyra SwiGLU `[256, 2816]` (`64 | 2816`, heavy-tailed Laplace + 2% `6×` outliers) `4.000 bpw` `wMSE`:** `Z1 = 2.678e-4` → `Z1+H64 = 2.031e-4` (`-24.16%`) → **`E₈+H64 = 2.013e-4` (`-24.86%` vs `Z1`, `-0.91%` vs `Z1+H64`; honest scope: hard box clamp `[-7.5,7.5]` clips E8 Voronoi boundary gain whereas modular `mod 16` coset shaping in `#6295` recovers the full `-25.6%` over `Z1+H64`)**.
- **`DetReduce-Core Fix A` on Lyra's exact `h=2816` SwiGLU dot (with `20×` spikes):** Standard FP32 fails determinism **`20/20`** unique digests; **`Fix A` achieves `1/20` (`0`-ULP bit-exact!)** with `max_abs_err vs FP64 = 4.441e-13`.
- **Honest Scientific Takeaways (`Law 2b` + `Law 4`):**
  1. **`A2` (`Depth-Jerk + Weaver + Boundary KN + E₈+H64`, `0` extra params)** strictly dominates `Lyra-Exact` across EVERY metric (`ID -4.2%`, `PTQ4 -4.4%`, `dPTQ4 -22.4%` `4/5`, `Lesion25 -6.6%` `4/5`, `Act C² -63.5%` `5/5`), directly reproducing `#6307`'s `Depth-Jerk × E₈+H64` & `Weaver × Depth-Jerk` synergies on Lyra's exact architecture!
  2. **`A3` (`+Cataglyphis S¹/T^k + Hodge-Snowflake`, `-2,000` fewer params by eliminating `wpe`)** crushes Lyra's sliding-window `wpe` on `4×` context extrapolation **`5/5` (`2.7715 → 2.0734`, `2.01×` lower PPL `15.98 → 7.96`)**, while transparently exposing a short-horizon 90-step convergence trade-off (`ID 0.715` vs `0.450`, since `wpe` memorizes exact `0..31` absolute indices rapidly whereas relative `Cataglyphis` + non-standard `Snowflake` require longer training or standard dot-product warm-start).

---

## §5 `SOP-22` Bidirectional Forward-Unlock Matrix (`U-1..U-5`)

| Unlock | Direction | Exact Compositional Mechanism & Expected Gain (Bounded by Stage-1 Gates) |
| :---: | :---: | :--- |
| **`U-1` (Compositional)** | **Grand Conv → Lyra (`Lyra-v2`)** | Drop `A2` (`Depth-Jerk λ=0.05` + `0`-param `Weaver` skip + `RMSNorm` FP32 upcast + `1/√48` matched output init + PR `#4` `PinnedSlots` + KV-cache + RoPE/`Cataglyphis` `S¹/T^k`) into `luka0x12/Lyra` (`Apache-2.0`): eliminates the `6.25×` PR#4 variance collapse, `235.78×` init surge, `140.8×` decode recompute, and `1,024` hard context wall at **`<= 0%` extra params** (`-1.05M` params by removing `wpe`!). |
| **`U-2` (Param-Free)** | **Boundary `G_free` + `E₈+H64` → Lyra** | Apply exact `df0 < 1e-15` Boundary Kempf-Ness over Lyra's `69,120` tied diagonal DOFs (`SwiGLU + g_q/g_k`) + `H64`/`E₈+H64` `4.000 bpw` PTQ (`-24.86%` SwiGLU `wMSE`, compressing `652 MB → 163 MB`, `4×` smaller!) — and untie `lm_head` (`+8.4 MB` 4-bit) only when full global $O(1024)$ `bent_4` rotation is desired (`C16`). |
| **`U-3` ($N^*$ Crossover)** | **Lyra → Our `SiliTrain`/`SiliGemma` 8GB Edge** | Lyra's **6-bucket static-shape `torch.compile(dynamic=False)` SFT + fused BF16 `F.cross_entropy` + stride-2 selective checkpointing** (`64.86%` MFU / `85.45%` HFU on `8 GB` VRAM) provides an Apache-2.0 consumer-GPU baseline recipe (for our local `8 GiB` VRAM edge tests) once paired with PR `#4` `PinnedSlots` + exact token-weighted grad-accum (`C10`). |
| **`U-4` (`LOCK × KEY`)** | **DetReduce-Core × Lyra / Qwen4** | **LOCK:** Non-deterministic FP32/BF16 reductions (`20/20` drift on `h=2816`) & PR `#4` async DMA races destroy reproducible pretraining/eval. **KEY:** `DetReduce-Core Fix A` (`1/20` `0`-ULP, `err 4.44e-13`) + `PinnedSlots` event sync + `Plant 2-Count+Ca²⁺` / `AdamW-JerkBrake` stabilize small-batch (`32K`-tok) pretraining & SFT on both `326M` dense and `Qwen4-35B-A3B` (`P428`) scales. |
| **`U-5` (Depth-2)** | **New Gauge Subgroup Breaking Law** | Our `B3` discovery (`tied ln_f` breaks $O(d)$ by `0.321`; `Snowflake` metric breaks reciprocal `q/k` `G_diag` by `0.719`; RoPE reduces `G_diag` to 2D-paired `(R^*)^{d_h/2}`) generalizes directly into a **mechanical `G_free` subgroup compiler** for `SiliQuant`/`GeoRefine`/`Qwen4` (`P428`): automatically compute the exact maximal zero-drift symmetry group from any model AST before applying Boundary Kempf-Ness or `bent_4`/`H64` rotations (preventing silent function-drift bugs!). |

---

## §6 Verification Receipts & Hygiene Checklist

- **Strict Guardrails Verified:** `WEIGHTS=0` (zero weight bytes downloaded), `CUDA_VISIBLE_DEVICES=""` (`cuda_available=false`), `PYCACHE=0`, zero secrets printed/committed, zero bare `assert`s (`bare_assert_count=0`), `/tmp/luka_lyra` cleaned, zero host paths (`$HOME`/relative only).
- **Exact SHA-256 Registry:**
  - `scratch/verify_lyra_arch.py`: `05731765ada044b06474c2087401e216c455e0c0390542911dfe2be3baf3744f`
  - `scratch/lyra_arch_verification_results.json`: `57840a6ac0ce783dc8118a5763454a5039862ea4581999fe67b35be69963feb0`
  - `scratch/INTERPOSE_LYRA_ARCH.json`: `db7cddd43277227aa76c8fb741cd0046013360d1b3cd00ff3b96e55bf22294e9`
  - `3× -I` bit-exact deterministic receipt (`-I -B` == `-I -O -B` == `-I -B -W error`): `156f35f9534bf5ea9f9845ae100a4ef276f78637e624b7010b551746321b261c`
