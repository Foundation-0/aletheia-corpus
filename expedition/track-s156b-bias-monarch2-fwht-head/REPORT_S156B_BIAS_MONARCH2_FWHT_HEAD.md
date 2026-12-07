# Track S156b (`EXP-Q39b`): `+512 B` Byte-Unigram Bias + 2-Stage Monarch-`16x16` Ahead of `FWHT_256 x bent4`

- **Protocol ID:** `PREREG-S156B` (`PREREG_S156B.md`, pre-run SHA-256: `9a5551fb96fb28b7d501e3b386a3d8220ebef0637fafcaf88ad837d0abe6c3d4`)
- **Law-4 Verdict:** **`CONFIRMED`** (`G1_bpb_bias_and_lowrank_beat = True`, `G2_sm86_zero_spill_latency_parity = True`)
- **Result Digest (`result_sha256`):** `c9e269bc07492509fb2ef5735871cf0f0d8b4dca8dc5e103b5169b68c42b0025`
- **Verification Summary Digest (`summary_sha256`):** `11f6619a8ae9849db8acdb8fa6546963143af490da8c5839b166c7be1845aa06`
- **Hardware & Compiler:** `NVIDIA GeForce RTX 3080 Laptop GPU` (`sm_86`), `nvcc` `Cuda compilation tools, release 13.4, V13.4.92`
- **Telemetry Scope (`energy_power_status`):** `UNCONTROLLED_LAPTOP_NOT_CLAIMED` (zero uncontrolled mobile power/energy claims; latency and exact numerical/BPB receipts only).

---

## 1. Executive Result

In `Track S156`, adding 1-stage structured pre-mixers (`2 KiB` diagonal+Hadamard `arm5` and `8 KiB` 1-stage Monarch-`16x16` `arm7`) ahead of the `0 B` HBM-table `FWHT_256 x bent4` output head closed `47.13%` of the gap to a `262 KiB` dense head (`4.5017 BPB` vs `5.3706` baseline and `3.5267` dense), leaving two mechanistic hypotheses tested in `Track S156b`:

1. **Zero-mean byte bias gap:** `FWHT_256 x bent4` is strictly linear in `h`, whereas natural UTF-8 byte frequencies span orders of magnitude. Adding a `256`-entry FP16 byte-unigram bias (`+512 B`, `0 B` HBM vocab table) removes this structural ceiling.
2. **All-to-all bipartite mixing gap:** 1-stage Monarch `B_1 P_{16x16}` only couples coordinates within `16`-element blocks (reaching `16` of `256` input coordinates per output before `FWHT_256`), whereas 2-stage Monarch `B_2 P_{16x16} B_1 P_{16x16}` achieves **complete `16 x 16 = 256` all-to-all bipartite connectivity** (certified exact in pure `Z` by `verify_s156b_bias_monarch2_fwht.py`) while storing only `8,448` FP16 parameters (`16,896 B = 16.5 KiB`) — **100% resident in CTA shared memory (`20,480 B`) with `0 B` HBM vocab table**.

**Outcome (`CONFIRMED` on both preregistered gates):**
- **`arm9_monarch2_bias_16p5KiB` (`16,896 B`, `0 B` HBM table, `15.5x` smaller than `262 KiB` dense)** reaches **`3.6617 BPB`** across all `3/3` preregistered seeds (`3.6516`, `3.6595`, `3.6742`):
  - **`+1.7088 BPB`** improvement over `Track S156` `arm2b` (`5.3706 BPB`), smashing the `>= 1.20 BPB` `G1` threshold by `+0.5088 BPB`.
  - **`+1.3224 BPB`** improvement over `arm2b_bias_514B` (`4.9841 BPB`), smashing the `>= 0.40 BPB` `G1` threshold by `+0.9224 BPB` on `3/3` seeds.
  - **`+0.8623 BPB`** ahead of exact matched-byte `arm8a_lowrank16_bias_16p9KiB` (`4.5241 BPB`, identical `8,448` head params / `16,896 B`) on `3/3` seeds.
  - Closes **`92.63%`** (`180551279087702192967471693765303799329 / 194917223122264608259266884821571558389`) of the entire `1.8448 BPB` gap to the `262,658 B` dense+bias ceiling (`3.5258 BPB`), sitting just **`0.1360 BPB`** behind the `15.5x` larger dense head.
- **Bare-Metal `sm_86` Silicon (`G2 PASS`):** All `4/4` fused CUDA kernels compile with **`0 B` stack, `0 B` spill loads/stores, `0` `LDL`/`STL` SASS instructions**, `1` CTA barrier, FP64 max error **`<= 1.69e-7`** (`< 1e-5`), and live P0-warmed CUDA-Graph latency **`2.6656 us/tok`** (`<= 3.0 us/tok`) on `arm9_monarch2_bias_16p5KiB`.

---

## 2. Six-Arm x Three-Seed UTF-8 BPB Showdown (Exact FP16 Head Eval)

Corpus: `holosphere-v3-flagship-corpus` (`train.bin` SHA-256 `528c6c792d2a563d82d21ce213b26209441b39fa5e76b8595607bab2ca853b7b`, `eval.bin` SHA-256 `31fd132d888a21ecebe9e907b6c4b82e3e68e42b5a29e2839584447dcca631a0`), identical `4`-layer / `d_model = 512` / `d_ff = 800` / `16`-head backbone, `300` steps x `8 x 512 = 1,228,800` tokens/seed, evaluated on `64 x 512 = 32,768` bytes under exact FP16 head weights (matching `sm_86` kernel inputs). Reference baseline from `Track S156`: `arm2b` (no bias, `2 B`) = `399633111796751/74411611509180` (`5.3706 BPB`).

| Arm | Head Params | Head FP16 Bytes | HBM Table Bytes | Seed 42 BPB | Seed 137 BPB | Seed 2026 BPB | Mean BPB | Lift vs S156 `arm2b` | Lift vs `arm2b_bias` | Max FP16 Quant Diff |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `arm2b_bias_514B` (`alpha * FWHT + b`) | `257` | `514` | `0` | `4.9695` | `4.9963` | `4.9866` | **`4.9841`** | `+0.3864` | `0.0000` | `0.011390` |
| `arm5_bias_2p5KiB` (`D_1 H_256 + b`) | `1,280` | `2,560` | `0` | `4.3025` | `4.3012` | `4.3453` | **`4.3163`** | `+1.0542` | `+0.6678` | `0.000137` |
| `arm7_bias_8p5KiB` (1-stage Monarch + `b`) | `4,352` | `8,704` | `0` | `4.2948` | `4.2813` | `4.3035` | **`4.2932`** | `+1.0774` | `+0.6909` | `0.000214` |
| `arm8a_lowrank16_bias_16p9KiB` (Rank-16 + `b`) | `8,448` | `16,896` | `16,896` | `4.4172` | `4.5355` | `4.6195` | **`4.5241`** | `+0.8465` | `+0.4600` | `0.000749` |
| **`arm9_monarch2_bias_16p5KiB`** (2-stage Monarch + `b`) | **`8,448`** | **`16,896`** | **`0`** | **`3.6516`** | **`3.6595`** | **`3.6742`** | **`3.6617`** | **`+1.7088`** | **`+1.3224`** | **`0.000275`** |
| `arm4_dense_bias_262KiB` (Dense `256x512` + `b`) | `131,329` | `262,658` | `262,658` | `3.5239` | `3.5123` | `3.5411` | **`3.5258`** | `+1.8448` | `+1.4583` | `0.000001` |

### Mechanistic Decomposition
1. **Pure `+512 B` bias attribution:** Moving from `Track S156` `arm2b` (`5.3706`) to `arm2b_bias_514B` (`4.9841`) delivers **`+0.3864 BPB`** for just `512 B` of bias.
2. **Full-rank structured pre-mixing vs low-rank bottleneck:** Even `2.5 KiB` `arm5_bias` (`4.3163`) and `8.5 KiB` `arm7_bias` (`4.2932`) beat `16.9 KiB` rank-16 low-rank `arm8a` (`4.5241`) on `3/3` seeds by `0.2077` and `0.2308 BPB` respectively. A rank-16 bottleneck caps logits in a 16-dimensional subspace of `R^256`, whereas `FWHT_256 x bent4` preserves full `256`-dimensional rank.
3. **Why 2-stage Monarch (`arm9`) unlocks the nonlinear jump (`4.2932 -> 3.6617`, `-0.6315 BPB`):** Adding the second `16x16` block stage (`+8 KiB`, total `16,896 B`, exact `1:1` parameter parity with `arm8a`) completes the radix-16 butterfly graph (`reach = 256/256`), giving every output byte an independent learned path from every folded hidden coordinate before `FWHT_256 x bent4`. That single algebraic transition jumps gap closure from `58.4%` (`arm7_bias`) to **`92.63%`** (`arm9`), outperforming matched-byte `arm8a` by **`0.8623 BPB`** (`3/3` seeds) with `0 B` HBM vocab table.
4. **FP16 quantization fidelity:** `arm9_monarch2_bias_16p5KiB` exhibits tiny BF16-vs-FP16 head quantization drift (`<= 0.000275 BPB` across all seeds), confirming direct deployability on FP16 `sm_86` kernels.

---

## 3. Bare-Metal `sm_86` PTXAS / SASS / FP64 Parity / Live Latency

Compiled with `nvcc -O3 -std=c++17 -arch=sm_86 --ptxas-options=-v --shared -Xcompiler -fPIC,-Wall,-Wextra,-Werror` (`ptxas_s156b_zero_spill_receipt.json`, `receipt_sha256 = b9b08089192a058cae81365767b5691241deddb9544953c20a3d807e5c9b9513`), measured live on RTX 3080 Laptop (`sm_86`) using P0-warmed `3`-trial interleaved CUDA-Graph replay (`2000` launches/trial, `1` CTA x `256` threads/token) against independent FP64 host references:

| Kernel (`s156b_bias_monarch2_heads_sm86.cu`) | Regs | Barriers | SMEM (B) | Stack / Spills | `LDL` / `STL` | FP64 Max Err | Live Latency (`us/tok`) | Gate (`<= 3.0 us`, `< 1e-5`) |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `s156b_arm2b_bias_514b_sm86` | `18` | `1` | `3,072` | `0 / 0 / 0` | `0 / 0` | `1.4137e-7` | `1.6328` | `PASS` |
| `s156b_arm5_bias_2p5kib_sm86` | `22` | `1` | `3,072` | `0 / 0 / 0` | `0 / 0` | `1.3427e-7` | `1.8039` | `PASS` |
| `s156b_arm7_bias_8p5kib_sm86` | `25` | `1` | `12,288` | `0 / 0 / 0` | `0 / 0` | `1.4565e-7` | `2.1963` | `PASS` |
| **`s156b_arm9_monarch2_bias_16p5kib_sm86`** | **`26`** | **`1`** | **`20,480`** | **`0 / 0 / 0`** | **`0 / 0`** | **`1.6907e-7`** | **`2.6656`** | **`PASS`** |

All four kernels execute `H_256` and `FWHT_256 x bent4` with warp-shuffle butterflies + a single CTA barrier, using coalesced `uint4` (`128`-bit) loads for the `16x16` Monarch tiles, achieving `0` local/stack spills and `26` registers on the flagship `arm9` kernel.

---

## 4. Verification Receipts & Honest Scope Boundaries

- **Pure-`Q` Verifier (`verify_s156b_bias_monarch2_fwht.py --check --json`):** `PASS`, `0` floats, `0` `ast.Div`, `0` `ast.Pow`, `0` bare `assert`s, strict `object_pairs_hook` duplicate-key rejection, raw-byte canonical JSON check, closed key allowlists, extended `74/74` bad / `50/50` good energy-policy guard, exact `Z` `H_256` involution + `FWHT_256 x bent4` Parseval (`2568 -> 657408`) + 2-stage Monarch full `256/256` reachability oracle, and exact `Fraction` gate recomputation.
- **`3x -I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** Byte-identical CLI digest `d8085af8cac6816883d277a57006b6abbdd2e2fe9965e98e8660a642e2207865` x3; `test_s156b_r5.py` `5/5 OK` x3.
- **Mutation & `BoolOp` Coverage:** `aletheia mutate` default **`139 / 139 = 100.0%`**, `--guards require_ok` **`139 / 139 = 100.0%`** (`null_mutant = passed`, `truncated = False`); whole-file AST `BoolOp` sweep **`46 / 46 = 100.0%`** (`0` survived).
- **Honest Scope Boundaries:** Results are established at `9.1M` parameters (`d_model = 512`, `V = 256` UTF-8 bytes) and `300` steps (`1.23M` tokens/seed) on `holosphere-v3-flagship-corpus`; scaling to larger vocabularies (e.g., BPE `V = 4096..32768` via factored radix-`64`/`128` Monarch-FWHT) and longer training horizons remains an open next experiment, and `arm9` trails the `262 KiB` dense ceiling by `0.1360 BPB` while cutting head bytes by `15.5x` and HBM vocab table bytes to `0`.
