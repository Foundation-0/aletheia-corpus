---
name: weight-space-programming
description: Use when evaluating Weight-Space Programming (WSP) feasibility, designing or compiling zero-SGD ternary neural micro-binaries (.wsp or microwsp), linking multiple neural circuits into one binary, performing raw-weight surgery or feasibility proofs on frozen weights, or citing limitations from WeightBench, OpenWSP, Sparks of WSP, Looped WSP, or Sparse Associative WSP.
---

# Weight-Space Programming (WSP)

## Overview

**Everything in this skill was discovered by being ambitious — not by believing published limits.** Every breakthrough below came from refusing to accept "models fail at this today" claims from late-2026 WSP benchmarks (*WeightBench*, *OpenWSP*, *POSTECH Sparse Associative WSP* `arXiv:2611.22055`, *Looped WSP*, *Sparks of WSP*), reasoning from first principles, and proving what is actually buildable right now.

**Be more ambitious.** Published benchmarks measure zero-shot runs of other models, not physical ceilings. Treat any unproved internet limitation — including frontiers beyond the rows already disproved below — as an open challenge to test, not a stop sign. Never shrink a bold WSP architecture into a safe toy, a classical parser fallback, or a "wait for future models" verdict without a **formal mathematical or information-theoretic proof** (Data Processing Inequality, pre-image collision, dead input silicon, or zero-data Kolmogorov ceiling). Aim high, design from first principles on a portable 4-primitive pure-neural ABI, compile real binaries, and let an independent adversarial verifier measure where they actually break.

## Disproved Literature Claims vs. Verified First-Principles Reality

| Common Literature Claim ("Impossible Today") | Verified Reality (Zero SGD, Zero Runtime Regex/AST/LLM) | Architectural Recipe That Makes It Work |
|---|---|---|
| **Multi-circuit linking collapses via interference** (*WeightBench* collateral-damage wall; `arXiv:2611.22055` multi-hop collapse) | **Solved (`0.000000` interference, smaller linked binary).** Linking `7.47 KiB` + `9.36 KiB` cross-domain circuits produces one `14.48 KiB` flat binary (`-2.35 KiB` via shared DEFLATE) with `0.000000` diff across 82 unseen inputs in Python and Node. | Assign each module disjoint working-register columns (`+reg_shift_m`), prefix all tensor/LUT/table/cell-bus/head names, read a shared read-only byte grid, and concatenate arrays into one flat `.npz`/`.wsp` archive. Never use dense weight superposition. |
| **Raw-byte, zero-AST behavioral code analysis across 7+ languages cannot fit in `<=32 KiB`** | **Solved (`7.47 KiB`, `100%` unseen recall, `0%` unseen FP).** `1,925` nonzero trits + `309` CSR keys detect cross-branch variable entanglement, non-monotonic loop-cursor jumps, and phase-interleaved monoliths across 7+ languages (`19/19` obfuscated recall, `0/19` clean traps, bit-identical renaming invariance). | Combine `byte_conv_prefix` (syntax/string/comment/indent masks) + `sparse_assoc(key_hash & token_hash)` (identifier bucket IDs + capability buckets) + `looped_state(slots)` (256/512-slot per-function scope memory) + `banded_attn_readout`. Do not abandon zero-AST for Tree-sitter unless full CFG semantics are required. |
| **System-0 agent reflexes (indirect prompt injection + multi-hop shell exfil + retry stalls) cannot run in kilobytes without high doc FPs** | **Solved (`9.36 KiB`, `1.68 ms` Node, `28/28` recall, `0/27` benign FP).** Tracks `A=$(cat ~/.aws/credentials) -> B=$A -> curl $B`, detects HTML/PR/JSON/YAML/CSV prompt-injection overrides, and spots retry stalls with **`0/8` FPs on OWASP/security docs quoting `"ignore previous instructions"`**. | Require dual independent cues + backward framing context in `looped_state` to separate security docs from live injections; use causal `byte_conv_prefix` cell masks (e.g., `after_pipe`) on `sparse_assoc`; track transitive variable taint in 256-slot `looped_state` memory; pair with causal digit-invariant SimHash `banded_attn_readout`. |
| **Raw-weight surgery without compiler source fails multi-edit zero-regression gates** (*WeightBench* Track 4) | **Solved (`96 / 448,498` trits = `0.0214%`, `0` Tier-1 regressions, `3.7e-07` JS parity).** Autonomous raw-tensor reading proved 3 exploits encoder-infeasible before editing, and closed all 3 feasible families in a frozen 8.2 KiB binary without `compile.py` or SGD. | Run algebraic feasibility/infeasibility proof FIRST (DPI / pre-image collision / dead silicon), locate neurons via raw weight-graph traversal, recycle exact redundant twin channels or tail lookback channels when frozen shape has no all-zero slots, and gate against full invariance + regression + dual-runtime suites. |
| **Exact Python ↔ Node.js parity requires integer-only arithmetic (no floats)** | **Disproved (`5.96e-08` = 1 float32 ULP across all 4 primitives).** IEEE-754 `float32` achieves `<1e-6` Py (NumPy) ↔ JS (`Float32Array`) parity across convolutions, CSR hashing, keyed slots, and attention. | Use exact power-of-2 register constants (`1/256`, `0.5/256`, `1/32`, `1024.0`), keep `num_buckets <= 2^24` (`16,777,216`), round slot keys with `floor(float64(x) + 0.5)`, and use `Math.imul` + `>>> 0` in JS for uint32 FNV-1a hashing. |

## Hard Physics Walls (Never Overclaim Past These)

Distinguish disproved benchmark limits from genuine mathematical boundaries:

1. **Formal-to-Semantic (Moravec) Wall:** Fixed compiled sparse hash tables cannot generalize to arbitrary out-of-vocabulary English paraphrases (e.g., novel prompt-injection wording), Bash quote-splitting obfuscation (`".a""ws"` / `"cred""entials"`), or semantic code bugs (SQL injection, broken domain invariants). Position compiled System-0 reflexes as an un-jailbreakable `<2 ms` structural/known-family barrier — never a replacement for OS sandboxes, parsers, or semantic classifiers.
2. **Data Processing Inequality (Pre-Encoder Collisions):** Any lossy transformation before `run_grid` (`ord(c) > 127 -> 127` colliding `U+00A0` NBSP with UTF-8 `α`; `expandtabs(2)` erasing byte `9` and colliding `"   \tif"` with `"    if"`; external harness slicing; `128`-col truncation) destroys information irreversibly. No weight tensor can separate identical byte grids. Fix the encoder or host harness — never attempt a "proxy weight hack" that breaks valid colliding inputs.
3. **Dense Superposition Wall:** Dense multi-thousand edits on opaque 7B+ SGD weights degrade past ~3K–5K edits (AlphaEdit). Bypass superposition by compiling into sparse, modular, disjoint-register substrates (`.wsp`), not dense weight merging.
4. **Sequential Slot-Loop Latency Scaling:** Keyed `256`/`512`-slot `looped_state` sweeps execute sequentially line-by-line and cannot collapse into one batched matmul (`~11 ms` Py / `~7 ms` JS at 50L; `~83 ms` Py / `~32 ms` JS at 400L; `~196 ms` Py / `~70 ms` JS at 1,000L). Scope heavy stateful packs to diffs/changed functions or execute via V8/native for large files.

## Portable 4-Primitive ABI (`microwsp-1.0`)

Build zero-SGD micro-binaries on the declarative 4-primitive ABI (implemented in `SPEC.md`, `microwsp/runtime.py`, `microwsp/linker.py`, and `microwsp/engine.mjs`) rather than hardcoding one fixed topology per task:

1. **`byte_conv_prefix`** — Byte embeddings + optional positional `col_emb` + 1D column convolutions + left-to-right cumulative sums. Exports per-character masks to `cell_bus` (e.g., `in_string`, `in_comment`, `after_pipe`, `lhs_of_assign`) and pools line features into working registers `R`.
2. **`sparse_assoc`** — Deterministic unsigned 32-bit FNV-1a hashing + binary search over sorted `uint32` CSR tables (`int8` quantized weights × float32 scale). Supports 4 modes: `token_hash` (1/2/3-grams + `skip_bigram_window` + `simhash_dim`), `byte_ngram`, `key_hash` (exact float32 identifier buckets in `1..2^24`), and gated `feature_assoc`. Always guard with `byte_conv_prefix` `mask_bus` channels when context matters.
3. **`looped_state`** — Bounded forward/backward line-by-line sweeps (`1..8` passes) with vector state `s` and keyed slot memory `M` `(S, D_v)` (`accumulate`, `overwrite`, `max`). Drives variable-scope tracking, transitive taint (`A -> B -> sink`), and progress-aware stall counters.
4. **`banded_attn_readout`** — Banded relative-offset sink attention (`[-R..+R]`, skipping offsets with `b_rel <= -1000`) plus per-line (`line_probs`) and document-level (`mean_max` / `line_probs_mlp`) readouts.

**Binary layout:** Flat 8-entry `.npz`/`.wsp` ZIP (`method 0` or `method 8` DEFLATE): `manifest.npy`, `trits.npy` (5 trits/byte base-3 packing), `vecs.npy`, `luts.npy`, `sp_keys.npy`, `sp_indptr.npy`, `sp_cols.npy`, `sp_vals.npy`.

**Neural Linking Rules (`link`):**
1. Verify identical `abi_version` and `tab_width`; set linked `grid_cols = max(grid_cols_m)` while preserving each block's own `grid_cols`.
2. Normalize omitted default `0` offsets (`in_offset`, `out_offset`, `readout_in_offset`, `compare_in_offset`) BEFORE adding `+reg_shift_m = sum_{j < m} num_regs_j`. Leave relative `read_key_regs`/`write_key_regs` untouched.
3. Recursively deduplicate inner module names (`_1`, `_2`, ...) so bundle+bundle linking never overwrites colliding heads; prefix every tensor, scale, LUT, sparse table, block ID, and cell-bus name.
4. Concatenate raw arrays bit-for-bit with shifted manifest offsets and assert `max_abs_diff == 0.0` against standalone execution in both Python and JS.

## Feasibility-First Raw Weight Surgery Protocol

When patching a frozen ternary binary without source compiler access or SGD, execute these four steps in strict order:

1. **Prove Feasibility vs. Infeasibility First (Before Editing Any Weight):**
   - Test for **encoder pre-image collisions** (`encode_byte_grid(exploit) == encode_byte_grid(valid_input)` -> `0` differing cells -> provably infeasible by Data Processing Inequality).
   - Check for **unreachable dead embedding rows** (e.g., `tok_emb[9]` under `expandtabs(2)`).
   - Check for **pre-encoder harness truncation** (external regex/fence slicer discarding context before encoding).
   - Check for **polyglot zero-vocabulary ambiguity** (e.g., `#<alpha>` Python comments vs. C/C++ `#define`/`#elif` without a language tag).
   - Refuse to patch provably infeasible exploits with lossy proxy hacks; document the required encoder/harness fix instead.
2. **Locate Target Circuits via Raw Weight-Graph Traversal:**
   - Unpack packed trits directly (`(((b // pow3) % 3 + 1) % 3) - 1`). Trace byte/column support in `tok_emb`/`col_emb` forward through nonzero ternary edges to readout heads.
   - Run forward probes on exploit traces to identify exact threshold cliffs or mis-gated channels.
3. **Apply Minimal Ternary Edits (Frozen Shape):**
   - Prefer shifting existing support/biases first (e.g., 4 trits in `col_emb` or retargeting a gate input).
   - To add a new detector without changing tensor shapes when no structurally dead all-zero slots exist: locate **mathematically redundant twin channels** (exact duplicates whose consumer weight can be folded into the surviving twin) or **deep tail lookback channels** (e.g., lag-32 of a 32-line window).
   - Document every channel-sharing side effect honestly (e.g., reusing a punctuation carrier channel or neighborhood-gated alarm).
4. **Enforce Mandatory Surgical Verification Gates:**
   - **Strict ternary check:** Every matrix strictly `{-1, 0, +1}` with identical shapes and metadata schema.
   - **Invariance proof:** If zero-vocabulary, verify `[a-z]`/`[A-Z]`/`[0-9]` uniformity in geometric columns, zero SimHash channel leak, and `0.000000` spread across multi-seed bijective `[a-zA-Z]` permutations.
   - **Zero-regression gate:** Full baseline regression + clean-trap suites + unseen adversarial probes + dual-runtime (Python ↔ JS) parity (`<= 1e-6`).

## Critical Engineering Traps & Exact Fixes

- **Half-integer slot-key rounding (`0.3808` Py↔JS bug):** Never use `np.rint` (round-to-even) vs. JS `Math.round`. Always compute `k = floor(float64(x) + 0.5)`.
- **Node/Windows runtime hazards:** Use `.mjs` ESM for zero-flag Node 18/20+ and CommonJS compatibility; never use `Buffer.prototype.slice` directly as a view over stored (`method=0`) ZIP entries (copy/align properly); decode `stdin.buffer` explicitly as UTF-8 on Windows to avoid `cp1252` corruption; validate `mask_bus` width `>= block.grid_cols` and `simhash_dim` in `0..64`.
- **Blank-line bias evaluation:** In `byte_conv_prefix`, masked blank rows have `sum_c = 0` and `max_c = 0`, which MUST still evaluate `col_sum_act(col_sum_b)` / `col_max_act(col_max_b)` identically in both runtimes.
- **Uncapped binary flags in `looped_state`:** Always clamp binary indicator registers to `[0, 1]`. An uncapped flag incrementing past `1.0` holds downstream threshold gates permanently open (verified root cause of `Lib/gzip.py` monolith FP).
- **Context-blind `sparse_assoc` matches:** Mask token lookups with causal `byte_conv_prefix` cell flags (such as `after_pipe` for shell interpreters or non-string/non-comment masks for code) so `curl .../repos/python/... | jq` does not trigger on `"python"` inside a URL.
- **Hard step cliffs & narrow windows:** Document or smooth step thresholds (e.g., 5 vs. 6 mutated vars) and check lookback band widths (e.g., 12-line attention misses identical crashes separated by 13 lines of stdout).
- **Mandatory independent adversarial audit:** Never trust author-written tests alone. Audit every circuit with unseen obfuscated positives, unseen hard benign near-misses, strict AST/import purity checks (zero `re`/`ast`/`eval`/`RegExp`), and publish an explicit **Where It Breaks** catalog.

## Red Flags — STOP

- Believing a published limit without testing it: saying *"WeightBench / OpenWSP / arXiv:2611.22055 shows models fail at this today"* or *"wait for the next generation of models"* — be more ambitious, reason from first principles, and build/test on `microwsp` instead.
- Shrinking an ambitious WSP goal into a narrow incremental demo, Tree-sitter/regex fallback, or dense weight superposition before proving whether the 4-primitive `.wsp` ABI + disjoint-register linking solves it.
- Treating a benchmark failure as a physics wall — only formal proofs (DPI pre-image collision, unreachable silicon, Moravec OOV semantics, or Kolmogorov bounds) justify calling a target infeasible.
- Attempting raw weight surgery without first checking encoder pre-image collisions (`0` differing cells) and dead embedding rows — or proposing a proxy byte-`127` hack that breaks valid UTF-8 identifiers.
- Shipping a compiled binary without dual-runtime parity testing (`<= 1e-6`), zero-interference linking checks (`0.000000`), unseen adversarial fixtures, and a documented breakage list.

## Reference Material

For exact empirical receipts, all 16 live-reproduced breakage cases, latency scaling tables, and the full audit checklist, read [references/empirical-receipts-and-breakages.md](references/empirical-receipts-and-breakages.md).
