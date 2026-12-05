# Portal P438 Deep Excavation & Independent Verification — `Goedel-Prover-V3`

- **Portal ID:** `P438` (`https://princeton-pli.github.io/Goedel-Prover-V3/`)
- **Date:** `2026-12-05` (`Law 4: N0` excavation + live adversarial verification; `H4` zero-Claude; `WEIGHTS=0`, `$0` CPU + live Lean `4.36.0`)
- **Primary Authors / Orgs:** Simon Park, Tomas Ortega, Rodrigo Porto, Jui-Hui Chung, Yoonsang Lee, Yikai Wu, Qishuo Yin, Ayush Khaitan, Alex Kontorovich (Rutgers), Sanjeev Arora, Danqi Chen, Liam Fowl (Princeton Language and Intelligence / PLI); DARPA `expMath` + Renaissance Philanthropy.
- **Verification Artifacts (3x `-I` Bit-Exact):**
  - Independent verifier: `scratch/verify_goedel_prover_v3.py` (`sha256:ad137295a610111572edf1031f593878bd477023385738b8609b97a3599f4fdf`, `0` bare `assert`s, `12/12` R5 negative controls PASS)
  - Verification receipt: `scratch/goedel_prover_v3_verify.json` (`file sha256:a7e088968d5ee5b2d6b25132aeb8bc9bfa76876f0f08a84274b233d51c236a7e`, `payload_sha256:385648e93e7d1dab6c58f174778e78ae4ea17ed31bf6e61d2c8ff93930ed74f8`, identical across `-I -B`, `-I -O -B`, `-I -B -W error`)
  - Turn-0 `SOP-19` interpose receipt: `scratch/INTERPOSE_GOEDEL_PROVER_V3.json` (`sha256:765cc67adc43a7647230b9bf2f5edb6559d6e550196729d5af1d86691cfbc2d6`)

---

## 1. Own-Terms Technical Overview (`SOP-16` / `SOP-18`)

`Goedel-Prover-V3` is an open-weight **27.36B dense hybrid Gated DeltaNet (`GDN`) + Grouped-Query Full-Attention Lean 4 theorem-proving agent** fine-tuned from `Qwen/Qwen3.8-27B` (`Qwen3_5ForConditionalGeneration`, `Apache-2.0`). Its paper is currently marked *"Paper forthcoming"*; the project page, full harness/evaluation repository (`princeton-pli/Goedel-Prover-V3`), BF16 & FP8 Hugging Face checkpoints, and SFT trajectory dataset are live.

### 1.1 Exact Architecture (Zero-Diff Integer Audit vs HF Safetensors Metadata)

Independent integer reconstruction from `config.json` matches HF `model.safetensors.index.json` metadata to **`0` parameters** (`27,356,728,560`) and **`0` bytes** across both BF16 (`54,713,457,120 B` = `50.956 GiB`) and FP8 (`30,392,433,120 B` = `28.305 GiB`):

| Component | Exact Parameters | Share | BF16 Size | FP8 Release Storage |
|---|---:|---:|---:|---|
| `48` `linear_attention` (GDN) layers (`16K×128`, `48V×128`, `conv=4`, `SwiGLU I=17408`) | `18,397,112,832` | `67.25%` | `34.267 GiB` | `288` block-128 FP8 mats + `48×` BF16 gates/conv/norms |
| `16` `full_attention` layers (`24Q/4KV`, `head_dim=256`, Swish `attn_output_gate`, `25%` RoPE) | `5,956,083,712` | `21.77%` | `11.094 GiB` | `112` block-128 FP8 mats + `16×` BF16 norms |
| Text `embed_tokens` + untied `lm_head` (`V=248,320`, `H=5,120`) | `2,542,796,800` | `9.295%` | `4.736 GiB` | Unquantized BF16 (`4.736 GiB`) |
| `final_norm` | `5,120` | `0.00%` | `0.01 MiB` | Unquantized BF16 |
| **Unused 27-layer ViT (`model.visual.*`, `333` tensors)** | **`460,730,096`** | **`1.684%`** | **`878.77 MiB`** | **Unquantized BF16 (`878.77 MiB` dead weight!)** |
| **Total (`400` FP8 matrices = `24,326,963,200` params; `1,484,800` FP32 scales = `5.66 MiB`)** | **`27,356,728,560`** | **`100.00%`** | **`50.956 GiB`** | **`28.305 GiB` (`diff = 0 B`)** |

All `400` quantizable text linear matrices have dimensions drawn strictly from `{1024, 5120, 6144, 10240, 12288, 17408}`, with **`gcd = 1024`** — 100% zero-padding aligned to `E_8`, `D_4`, `Had_16`, `H_64`, `H_128`, and `H_256` lattice/Hadamard codebooks.

### 1.2 Training Regime & Agent Loop (Pure 2-Iter Adaptive SFT — Zero Online RL)

- **No RLVR / PPO / GRPO:** `Goedel-Prover-V3` is trained purely by **two iterations of rejection-filtered supervised fine-tuning** (`4` epochs on `iter1` trajectories from `DeepSeek-V4.1-Flash`, then `4` epochs on `iter2` from `DeepSeek-V4.1-Flash-1017`).
- **Adaptive Curriculum (`<= 6/8` rule):** Before each iteration, tasks where the student passes `>= 7/8` attempts are discarded (`P(keep) = 1 - p^8 - 8 p^7 (1-p)`: `99.96%` at `p=1/4`, `96.48%` at `p=1/2`, `63.29%` at `p=3/4`, `26.37%` at `p=7/8`, `18.69%` at `p=9/10`), and up to `4` proved teacher attempts per task are retained.
- **Exact Dataset Accounting (`PrincetonPLI/Goedel-Prover-V3-train`):**
  - `iter1` train: `2,733` segments (`1,815` attempts, `536` tasks) = `1,029` Numina + `948` Nemotron + `216` Palomar `prefix` + `540` Palomar `synthetic`; `362,907,119` tokens (`233,652,590` trained assistant tokens, **`64.38%` loss ratio**, `199,948` tok/attempt).
  - `iter2` train: `4,693` segments (`2,861` attempts, `750` tasks) = `1,538` Numina + `2,338` Nemotron + `147` Palomar `prefix` + `670` Palomar `synthetic`; `636,013,347` tokens (`338,071,939` trained assistant tokens, **`53.15%` loss ratio**, `222,304` tok/attempt).
  - Totals: `7,426` train + `132` val (`7,558` segments, `4,759` attempts, `1,016,713,600` total tokens, `2,286,898,116` trained tokens across `4` epochs; `72` additional rows withheld from public release due to `CC BY-SA 4.0` redistribution incompatibility). `ATTRIBUTION.md` lists `109` Palomar registry entries (`1,595` rows = `1,573` train + `22` inferred val; `91 Apache-2.0`, `16 MIT`, `1 CC-BY-4.0`, `1 CC0-1.0`).
- **Agent Loop (`mini-Lean-agent`, `arXiv:2610.17331`):** Single `bash` tool inside offline Apptainer container (`Lean 4.34.0` + `Mathlib v4.34.0`), `MAX_TOKENS=32,768`, `TEMPERATURE=0.7`, Qwen3 forced-close (`+8,192` tokens) with cut-reasoning dropped from later turns (`DropForcedThinkingModel`), structured `<summary>` context compaction at `180,000` tokens (`SUMMARY_MAX_TOKENS=16,384`), and `FEEDBACK=1` unlimited statement-guard retries on submission.

### 1.3 Benchmark Claims & Compute Budgets (Verified Exact Fractions)

| Benchmark | Claimed | Exact Fraction | Exact % | Pass@k & Token Budget | Notes / Omissions |
|---|---:|---:|---:|---|---|
| **PutnamBench** (wsolution, `672`) | `99%` | `665/672` (`95/96`) | `98.9583%` | `pass@4`, `2M`/attempt (**`8M` max/prob**), `FEEDBACK=1` | `6` Lean 4.34 overrides (`overrides/putnam_*.lean`) |
| **FATE-H** (`100`) | `95%` | `95/100` (`19/20`) | `95.0000%` | `pass@1`, `2M`/attempt, `FEEDBACK=1` | `4` overrides; `5` FATE-H problems overlap Nemotron AoPS (excluded from SFT) |
| **FATE-X** (`100`) | `59%` | `59/100` | `59.0000%` | `pass@1`, `2M`/attempt, `FEEDBACK=1` | `3` overrides (`fate_x_038` switches quotient to `AdjoinRoot`) |
| **ArXivLean 0626** (June 2026, `46`) | `37%` | `17/46` | `36.9565%` | `pass@1`, **`4M`/attempt** (`2x` Putnam/FATE!), `FEEDBACK=1` | Proof-only split; `1` override (`0626_30`) |
| **ArXivLean 0926** (Sept 2026, `53`) | **Omitted** | — | — | Default split in `eval/arxivlean/prepare.py` (prove-or-disprove) | **Not reported on website** (teacher `DeepSeek-V4.1-Flash` scored `3/53`) |

---

## 2. Full Portfolio & Strict License Quarantine Matrix (`SOP-9/10`, `WEIGHTS=0`)

Audited `10` GitHub repos (`princeton-pli`, `Goedel-LM`, `TomasOrtega`), `35` HF repos (`PrincetonPLI`, `Goedel-LM`), plus `3` linked upstream HF anchors. Zero weights downloaded locally (`WEIGHTS=0`).

| Asset / Repo | Revision / Tag | License | Verdict | Notes |
|---|---|---|---|---|
| `github.com/princeton-pli/Goedel-Prover-V3` | `main @ 9157fcfd789d` (`0` PRs/issues, `1` branch) | `Apache-2.0` + mixed `NOTICE` | **PERMISSIVE** (scoped) | `eval/arxivlean/overrides/` & `website/index.html` are **`CC BY-SA 4.0`**; `eval/fate/overrides/` `MIT`; fonts `OFL-1.1` |
| `github.com/TomasOrtega/mini-lean-agent` | `main @ 7911810e626c` (`1` branch, `3` closed PRs) | `MIT` | **PERMISSIVE** | Pinned harness dependency |
| `hf/PrincetonPLI/Goedel-Prover-V3` (BF16, `54.74 GB`) | `a3c768ef80fa` (`WEIGHTS=0`) | `Apache-2.0` | **PERMISSIVE** | Base `Qwen/Qwen3.8-27B` (`37561816e66b`, `Apache-2.0`) |
| `hf/PrincetonPLI/Goedel-Prover-V3-FP8` (`30.42 GB`) | `88630c2b8013` (`WEIGHTS=0`) | `Apache-2.0` | **PERMISSIVE** | Contains `319` ghost config entries & `878.77 MiB` dead ViT |
| `hf/datasets/PrincetonPLI/Goedel-Prover-V3-train` | `2205e1931100` (`601 MB`) | **`CC BY-SA 4.0`** | **COPYLEFT-SA SCOPED** | Inherited from `nvidia/Nemotron-Math-Proofs-v1` (`CC BY-SA 4.0`); `72` rows removed; **license-split note**: `Apache-2.0` weights trained on `CC BY-SA 4.0` trajectories |
| `hf/datasets/project-numina/NuminaMath-LEAN` | `51fa67f1f647` | `Apache-2.0` | **PERMISSIVE** | Upstream statement source |
| `Goedel-LM/Goedel-Prover`, `LLaMA-Factory-oss`, `princeton-pli/{AggAgent,agentslack}`, `Goedel-LM/*` models (`9`) & `V2` datasets (`3`), `PrincetonPLI/{MeCo,WebGraphMix,SkillMix,LongProc,QRHead,cc-centrality}` | Verified via API | `MIT` / `Apache-2.0` | **PERMISSIVE** (`22` HF + `6` GH) | Clean permissive tier |
| `Goedel-LM/Goedel-Prover-V2` (GH), `Goedel-LM.github.io`, `princeton-pli/{AdaptMI,competitive-programming-agents}` | Verified via API | `None` / `NOASSERTION` | **QUARANTINED (`4` GH)** | Missing/ambiguous license — do not ingest |
| `Goedel-LM/{Lean-workbook-proofs,Goedel-Pset-v1}`, `PrincetonPLI/DySCO`, `8x PrincetonPLI/Eagle-X2-Llama3-8B*`, `PrincetonPLI/Llama-3-8B-Instruct-SkillMix` | Verified via API | `None` / `CC-BY-NC-SA-4.0` / `llama3` | **QUARANTINED (`12` HF)** | Missing license or non-commercial/non-permissive terms |

---

## 3. Forensic & Live Lean `4.36.0` Adversarial Audit (`C1–C10`, `Law 2/3`)

Every exploit (`C1`, `C2`, `C4`) was independently executed against **live Lean `4.36.0`** (`611c117bfaf7`, Release) with zero code shared with `princeton-pli/Goedel-Prover-V3`:

| ID | Severity | Target & Mechanism | Verified Evidence |
|---|---|---|---|
| **`C1`** | **CRITICAL** | `mini_lean/guard.py:9-11,26-29,171` — **Total `guard.check()` Bypass with ZERO Forbidden Tokens (`ADV-3`)** | Docstring claims a candidate cannot forge the random `MARKER.txt`. Disproved **live on Lean 4.36.0 (`RC=0`, `2/2` distinct dynamic nonces)**: `#eval` is omitted from `FORBIDDEN` and `Check.lean = source + SNIPPET` is written to `/work` before `lean -j1 Check.lean` runs. A 9-line candidate with `forbidden(source) == []` runs `#eval forge`, reads `Check.lean`, extracts `guard-<32hex>`, writes forged `<marker>.txt` claiming `theorem target : False` has expected hash `12346872860079934512` and `axioms=[]`, and calls `IO.Process.exit 0` -> **`guard.check()["ok"] == True` on unproved `False`!** Directly breaks `COMPARATOR=""` scoring and `FEEDBACK=1` `submit_check`. |
| **`C2`** | **HIGH** | `mini_lean/guard.py:54-83` — **Total Lexical Guard Blinding (`ADV-1`, `ADV-2`)** | `code(source)` ignores Lean 4 char literals (`'...'`) and raw strings (`r#"..."#`). Both `private def _q : Char := '"'` and `private def _r : String := r#"\"#` compile **`RC=0`** in live Lean 4.36.0 while flipping `string = True` through EOF, causing `guard.forbidden()` to return `[]` on trailing `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `run_cmd`, `elab`, `macro`, `syntax`. |
| **`C3`** | **HIGH** | `mini_lean/comparator.py:19-20` & `scripts/setup_comparator.sh:34` — **Host `AF_UNIX` Escape + Unpinned `landrun`** | Comparator runs directly on the **host** (outside Apptainer), explicitly omits `systemd-run` `AF_UNIX` isolation (known Landlock sandbox escape on Linux `< 7.1`), omits the optional `nanoda` second kernel, and clones `Zouuup/landrun` at **unpinned `origin/main`**. |
| **`C4`** | **MEDIUM** | `scripts/comparator-module-names.patch:11-12,72` — **Refuted `_@` Claim & Non-Injective `constMap` Overwrite (`ADV-4`)** | Patch claims *"Source code cannot write the numeric `0` or a `_@` component"*. Disproved **live on Lean 4.36.0 (`RC=0`)**: `def Foo.«_@».Solution.bar : Nat := 1` produces `(``Foo.«_@».Solution.bar).components.contains (.str .anonymous "_@") == true`. Also `constMap.fold ... m.insert (f n)` silently overwrites on collision. *(Honest scope: `checkAxioms` and kernel replay run on unrenamed `solution`, so Lean kernel soundness is preserved; impact is restricted to `compareAt` namespace aliasing.)* |
| **`C5`** | **HIGH** | `PrincetonPLI/Goedel-Prover-V3` & `-FP8` — **Dead `878.77 MiB` ViT + `319/938` Ghost FP8 Config Entries** | Text-only prover ships `language_model_only: false` and `333` unused ViT tensors (`460,730,096` params = `878.77 MiB` unquantized BF16 in **both** BF16 and FP8!). FP8 `modules_to_not_convert` (`938` entries) contains **`319` non-existent ghost names**: `128` MoE (`mlp.gate`/`shared_expert_gate`), `114` unprefixed `visual.*`, `48` `in_proj_ba` (model uses `in_proj_a`/`in_proj_b`), `18` `deepstack_merger_list`, `10` `mtp.*`, `1` `model.embed_tokens`. |
| **`C6`** | **MEDIUM** | `scripts/run_local.sh:45` vs `scripts/vllm_server.sh:13` — **Resume-Breaking Case Mismatch** | `run_local.sh` writes `model=${SERVED_NAME:-Goedel-Prover-v3}` (lowercase `v3`) into `OUT/setup.txt` before sourcing `vllm_server.sh` (`Goedel-Prover-V3`, uppercase `V3`), causing resume checks to reject `SERVED_NAME=Goedel-Prover-V3`. |
| **`C7`** | **MEDIUM** | `mini_lean/comparator.py:154,168-169` — **Misleading `reason()` Return** | `ok` requires `returncode == 0 and "Your solution is okay!" in output`, but `reason()` returns `"accepted"` whenever `returncode == 0`, reporting `"accepted"` when `ok == False`. |
| **`C8`** | **MEDIUM** | `mini_lean/local_model_compaction.py:142` — **Premature Compaction after Forced Close** | `_reply_tokens` reads `reply.usage` (which includes up to `32,768` cut-thinking tokens), even though `DropForcedThinkingModel` strips that cut thinking on the very next turn, triggering premature compaction at `~148K` real context instead of `180K`. |
| **`C9`** | **MEDIUM** | Website vs `README.md:184` & `eval/arxivlean/README.md` — **1x 80GB GPU & `0926` Omission Audit** | BF16 weights (`50.956 GiB`) + 1x `262K` BF16 KV (`16.000 GiB` exact = `65,536 B/tok`) + GDN state (`146.81 MiB`) holds **at most `1` concurrent `262K` stream** on 1x 80 GiB H100 (`2` in FP8); practical evaluation required `TP_SIZE=4` (`4x` 80 GiB H100, `14` streams theoretical / `16` run with prefix sharing, `12 h`/2M attempt). ArXivLean `0926` default split is omitted from the site. |
| **`C10`** | **LOW** | `eval/*/overrides/*.lean` (`16` files) & Adaptive-SFT Selection Shift | All `16/16` overrides pass anti-slop `G1..G6` static checks (`0` non-`sorry` forbidden tokens, exact `1` `sorry`; minor `putnam_1966_a4` `= True` PutnamBench quirk). **Honest `P431` boundary:** because Goedel-V3 uses pure SFT (no online PPO/GRPO), `D^3` gradient-variance collapse does *not* directly apply — however, `<=6/8` adaptive rejection filtering shifts `iter1 -> iter2` attempts longer (`199,948 -> 222,304` tok/attempt) and lowers assistant-token ratio (`64.38% -> 53.15%`, increasing tool-output noise share). |

---

## 4. Exact Integer 8 GiB RTX 3080 `SiliQuant` Fit Budget (Oracle B)

Stripping the `878.77 MiB` dead ViT, offloading `embed_tokens` (`1.271B`) to CPU-mmap (`TokenPage`, `0 GiB` GPU), quantizing `lm_head` (`1.271B`) to `4.125 bpw` (`0.611 GiB`), keeping `26.24M` norms/GDN-gates in BF16 (`0.049 GiB`), adding the **`O(1)` context-independent FP32 GDN recurrent state (`146.81 MiB` = `0.143 GiB`)** and `0.500 GiB` CUDA/activation scratch against our `7.700 GiB` usable cap on an `8.00 GiB` RTX 3080:

| Scenario (`B=1`, ViT Stripped, CPU-mmap `embed_tokens`) | Backbone | KV Cache | Context `T` | Total VRAM | Headroom vs `7.700 GiB` | Verdict |
|---|---:|---:|---:|---:|---:|---|
| **`SiliGoedel-V3` (`2.0625 bpw` + `Had_16` `2.0625 bpw` KV)** | `5.841 GiB` | `264.0 MiB` | `32,768` | **`7.402 GiB`** | **`+305.50 MiB`** | **FITS** |
| **`SiliGoedel-V3` (`2.0625 bpw` + `Had_16` `2.0625 bpw` KV)** | `5.841 GiB` | `528.0 MiB` | `65,536` | **`7.659 GiB`** | **`+41.50 MiB`** | **FITS** |
| `SiliGoedel-V3` (`2.125 bpw` + `Had_16` `2.0625 bpw` KV) | `6.018 GiB` | `264.0 MiB` | `32,768` | `7.579 GiB` | `+124.25 MiB` | **FITS** |
| `SiliGoedel-V3` (`2.0625 bpw` + BF16 KV) | `5.841 GiB` | `512.0 MiB` | `8,192` | `7.644 GiB` | `+57.50 MiB` | **FITS** |
| `SiliGoedel-V3` (`2.0625 bpw` + BF16 KV) | `5.841 GiB` | `1024.0 MiB` | `16,384` | `8.144 GiB` | `-455.50 MiB` | **FAIL (OOM)** |
| `SiliGoedel-V3` (`2.0625 bpw` + `Had_16` KV @ **native `180K`**) | `5.841 GiB` | `1450.2 MiB` | `180,000` | `8.560 GiB` | `-881.30 MiB` | **OBSTRUCTION** |
| Any `>= 2.5 bpw` (`2.5` / `3.0 bpw` + `Had_16` KV @ `8K`) | `7.080 / 8.496 GiB` | `66.0 MiB` | `8,192` | `8.447 / 9.863 GiB` | `-766.75 / -2216.75 MiB` | **HARD OBSTRUCTION** |

**Exact Throughput & Obstruction Boundary (`CS-06`):** Active GPU weights at `2.0625 bpw` (`backbone + small + 4.125-bpw lm_head`) equal `6,979,836,928 B` (`6.500 GiB`), giving an RTX 3080 memory-bandwidth ceiling of **`108.9 tok/s` peak (`760 GB/s`) / `78.8 tok/s` effective (`550 GB/s`)**, or **`~7.05 hours`** for a full `2M`-token attempt. Two real obstructions bound local 8 GiB viability: (1) native `180K` compaction exceeds `8 GiB` and must be lowered to `<= 64K` (or KV paged to host RAM), and (2) formal Lean 4 syntax sensitivity at `2.0625 bpw` requires empirical `D_4+H`/`E_8+H` calibration validation before claiming parity.

---

## 5. Turn-0 Interposition (`SOP-19`) & Law-5 Cross-Pillar Bridges (`4/7` Hit)

`portal_ingest_interpose.py` hit `4/7` pillars (`optimization_quantization [5]`, `architecture_silicon [3]`, `pure_math_formal [1]`, `verification_swarm [1]`) and returned `0` on `bio_connectome`, `historical_heritage`, and `physical_engineering`:

1. **`HALO` Flagship #1 (*Proof-Carrying Loom* + `gVisor` `Oracle-Lock` + `T1`):**
   - *Verified Bidirectional Bridge:* Catches `C1` (`#eval` `Check.lean` forgery), `C2` (lexer bypass), and `C3` (host `AF_UNIX` Landlock escape) provide live adversarial proof that HALO's out-of-band, read-only **`gVisor` `Oracle-Lock`** (`SHA256(K_0)`) is structurally superior to in-container append-and-compile guards. Conversely, Goedel-V3's `SummaryModel` (forced-close + drop-forced-thinking + `180K` structured `<summary>` compaction) and `Palomar` `prefix`/`synthetic` dual-task synthesis transfer directly to HALO's long-horizon proving loop; upgrading Goedel-V3's pure SFT into online RLVR directly motivates `T1` (`J_q-CISPO` + `AdamW-JerkBrake` + `Plant Ca2+`).
2. **`Foundation-0/aletheia` (`P435` Anti-Slop `G1..G6`):**
   - *Exact Operator Transfer:* `C1`, `C2`, and `C4` directly validate `aletheia`'s `probe.md` Lean 4.36 lexer (`'...'` + `r#"..."#` + `keep_literals=True`) and `P435` Gate `G3` (`#assert_no_compiler_overrides` + `#eval`/`initialize`/`set_option` bans). `verify_goedel_prover_v3.py`'s `hardened_lean_code_lexer` closes `C1` and `C2` with `3/3` R5 catches.
3. **`SiliQuant` / `SiliQwen-4`:**
   - *Exact Arithmetic Bridge:* `Goedel-Prover-V3` shares the exact Qwen3.5/3.8 hybrid `3:1` GDN/Full-Attn architecture (`48` GDN + `16` Full-Attn, `O(1)` `146.81 MiB` recurrent state, `gcd(dims) = 1024`) — enabling an exact `7.402–7.659 GiB` 8 GiB RTX 3080 `SiliGoedel-V3` budget via `Strip-ViT` + `2.0625 bpw` + `TokenPage` + `Had_16` `2.0625 bpw` KV (`S219/S223`).
4. **`Foundation-0/math0` & `incentre-lattices`:**
   - *Scoped Utility (No Proof Dumps Released):* Neither GitHub nor HF ships Goedel-V3 benchmark proof dumps (`0` Putnam/FATE/ArXivLean solutions published). Value is strictly the `Apache-2.0` `mini-lean-agent` + `Comparator` harness and `Palomar` `prefix`/`synthetic` extractor for future Lean `4.36.0` benchmark testing after closing `C1..C4`.
5. **`Foundation-0/bayt-al-hikma` (`SOP-16`), `bio_connectome`, `physical_engineering`:**
   - **`NO_FORCED_BRIDGE`.** Zero genuine structural operator transfer; left strictly `N/A`.

---

## 6. Forward-Unlock Frontier (`SOP-22`, `U-1..U-5`)

| Level | Unlock | Exact Gate / Bound |
|---|---|---|
| **`U-1`** | **Compositional (`SiliGoedel-V3-8GB`):** `Strip-ViT` (`-878.77 MiB`) $\otimes$ `SiliQuant 2.0625 bpw` (`D_4+H`/`E_8+H`, `gcd=1024`) $\otimes$ `TokenPage` CPU-mmap `embed_tokens` $\otimes$ `Had_16` `2.0625 bpw` KV (`S219/S223`) $\otimes$ `<=64K` compaction | Fits `7.402 GiB` (`32K`) / `7.659 GiB` (`64K`) on 8 GiB RTX 3080; gated by `KG-1` Lean tactic/compilation retention vs BF16 |
| **`U-2`** | **Parameter-Free (`Oracle-Lock` + `Guard-v2`):** Close `C1/C2/C4` + `P435` `G1..G3` (`#assert_no_compiler_overrides`, `omega` hyp-contradiction) with `0` model weights/params | `100%` block on `ADV-1..ADV-4` + `0` false positives on `16/16` benchmark overrides |
| **`U-3`** | **$N^*$ Crossover (8 GiB Memory/Context Wall):** Exact integer phase boundary at `T* = 64K` (`7.659 GiB`, `Had_16` KV) vs `T* = 8K` (`7.644 GiB`, BF16 KV) and `bpw* <= 2.18` at `32K` | Above `T*` or `2.25 bpw`, mandatory crossover to host-paged KV or `>=24/80 GiB` GPU |
| **`U-4`** | **Dual `LOCK x KEY` (`HALO` Flagship #1 $\times$ Goedel-V3 Loop):** `LOCK` = `gVisor` `Oracle-Lock` + `T1` (`J_q-CISPO` + `AdamW-JerkBrake` + `Plant Ca2+`) $\times$ `KEY` = `SummaryModel` + `Palomar` `prefix`/`synthetic` curriculum | Turns off-policy SFT into tamper-proof online RLVR without `C1/C3` reward hacking |
| **`U-5`** | **Depth-2 (Autonomous Local 8 GiB Self-Auditing Prover):** `U-1` (`SiliGoedel-V3-8GB`) $\otimes$ `U-2` (`aletheia` `G1..G6` + `Oracle-Lock`) | `$0/hr` local RTX 3080 prover discharging pure-`Init` Lean `4.36.0` lemmas for `math0` / `HoloEmit` |

---

## 7. Reciprocal Upstream `SOP-23` Catches (Held Pending PI Sign-Off — Zero External PRs Opened)

1. **`PR-1` (`princeton-pli/Goedel-Prover-V3` — CRITICAL):** Harden `mini_lean/guard.py` (`C1`+`C2`): handle `'...'` char literals and `r#"..."#` raw strings in `code()`; add `#eval`, `#reduce`, `initialize`, `builtin_initialize`, `set_option`, `notation`, `prefix`/`infix`/`postfix`, `opaque`, `Lean.ofReduceBool`, `Lean.trustCompiler` to `FORBIDDEN`; isolate `Check.lean`/marker outside writable `/work` so candidate code cannot self-read `MARKER`.
2. **`PR-2` (`princeton-pli/Goedel-Prover-V3` — HIGH):** Harden `mini_lean/comparator.py` & `scripts/setup_comparator.sh` (`C3`+`C7`): pin `Zouuup/landrun` to an exact commit SHA, gate `AF_UNIX` isolation (`systemd-run` or Apptainer), and fix `reason()` when `returncode == 0` with `ok == False`.
3. **`PR-3` (`princeton-pli/Goedel-Prover-V3` — MEDIUM):** Patch `scripts/comparator-module-names.patch` (`C4`): correct the false `_@` unforgeability comment and fail-closed on `constMap` collision in `renameModule`.
4. **`PR-4` (`princeton-pli/Goedel-Prover-V3` — MEDIUM):** Fix `scripts/run_local.sh:45` case mismatch (`Goedel-Prover-v3` -> `Goedel-Prover-V3`, `C6`) and subtract dropped forced-close cut-thinking tokens in `mini_lean/local_model_compaction.py:142` (`C8`).
5. **`PR-5` (`PrincetonPLI/Goedel-Prover-V3` & `-FP8` — HIGH Efficiency):** Strip the unused `333`-tensor (`878.77 MiB` BF16) vision encoder (`language_model_only: true`) and prune the `319` ghost entries from `Goedel-Prover-V3-FP8/config.json` `modules_to_not_convert` (`C5`).
