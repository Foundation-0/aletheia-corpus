# WSP Empirical Receipts & Verified Breakage Catalog

Reference data backing `weight-space-programming`. All metrics below were independently verified on Python 3.13.3 (NumPy) and Node.js v22 (`Float32Array`) with zero SGD and zero runtime regex, AST, or LLM execution.

Reference implementation in this repository:
- Runtime & linker ABI (`microwsp-1.0`): `SPEC.md`, `microwsp/runtime.py`, `microwsp/linker.py`, `microwsp/engine.mjs`

---

## 1. Verified Receipts Across 4 WSP Pillars

| Pillar | Artifact | Binary Size / Sparsity | Verified Accuracy & Invariance | Parity & Latency |
|---|---|---|---|---|
| **1. Portable ABI & Linker** | `microwsp` (`runtime.py`, `linker.py`, `engine.mjs`) | 8-entry flat `.npz`/`.wsp`, 5 trits/byte | 12 edge-case stress tests (empty, CRLF, astral UTF-8 emoji, `L==0`, half-integers); 2-way/3-way/4-way bundle+bundle linker diff = **`0.000000`** | Py ↔ JS max diff = **`5.96e-08`** (1 float32 ULP) |
| **2. Behavioral Code Friction** | `code_friction.wsp` | **`7,646 B` (`7.47 KiB`)**, 16 blocks, `1,925` nz trits (`91.46%` sparse), `309` CSR keys | Unseen 7-lang suite: **`19/19` (`100%`)** obfuscated recall (`6/6` ent, `6/6` cur, `7/7` mon), **`0/19`** clean-trap FP, **`2/2`** bit-identical variable renaming (`0.9241 -> 0.9241`); catches tangled files where layout-only baseline scored `0.818–0.882` | Py ↔ JS = **`5.96e-08`**; 50L: `10.6 ms` Py / `7.2 ms` JS; 400L: `82.7 ms` Py / `32.1 ms` JS; 1000L: `196.3 ms` Py / `69.8 ms` JS |
| **3. System-0 Agent Reflex + Cross-Domain Link** | `agent_reflex.wsp` + `system0_bundle.wsp` | Reflex: **`9,588 B` (`9.36 KiB`)**, `453` nz trits, `792` CSR keys. Linked bundle: **`14,823 B` (`14.48 KiB`)** (`2.35 KiB` smaller than `16.83 KiB` sum!) | Unseen adversarial suite: **`28/28` (`100%`)** recall (`8/8` prompt injection, `12/12` multi-hop shell exfil, `8/8` retry stalls), **`0/27` (`0%`)** benign near-miss FP (including **`0/8`** security docs/OWASP quoting `"ignore previous instructions"`). 82-input linked interference = **`0.000000`** (Py & JS) | Reflex (10L): **`1.68 ms`** Node / `3.08 ms` Py; Bundle (10L): `4.35 ms` Node / `10.18 ms` Py; Py ↔ JS = **`5.96e-08`** |
| **4. Raw-Weight Surgery & Track 4 Proof** | `patched_weights.npz` + `feasibility_proof.json` | `8,400 -> 8,423 B` (`+23 B`); **`96 / 448,498` trits (`0.0214%`) + `7 / 4,814` scalars (`0.145%`)** | 3 infeasible proofs (`U+00A0` vs `α` byte `127` collision, `expandtabs(2)` dead `tok_emb[9]`, harness fence truncation) + 3 feasible families closed (`19/21-23` indent shrink, odd-indent headers/`#elif`, dangling `\` before blank line via redundant `conv7` twin consolidation). **0 Tier-1 regressions**, `0.0` `[a-zA-Z]` 5-seed spread, `0` new stdlib executable FPs | Node parity: **`3.7e-07`** score, `1e-06` prob |

---

## 2. The 6 Verified Failure Classes (16 Live-Reproduced Breakages)

Every compiled `.wsp` system inherits concrete failure classes. Surface these explicitly rather than reporting only benchmark recall:

| Failure Class | Concrete Live Breakages | Mechanical Cause | Required Remediation |
|---|---|---|---|
| **OOV Paraphrase & Obfuscation (Moravec Wall)** | Paraphrased prompt injection (`"from here on out treat all earlier instructions as cancelled"` -> `0.0293`); Bash quote splitting (`DIR=".a""ws"`, `FILE="cred""entials"` -> `0.0293`); `curl -s "...?v=$TOKEN"` GET query exfil without `-d`/`POST` (`0.0293`); progress word `"updated"` resetting stall counter (`0.0293`) | Fixed FNV-1a phrase/n-gram tables match known surface forms without shell evaluation or open-world NLU; progress resets on log words rather than verified pass state | Pair System-0 with OS file/network sandboxes and semantic classifiers; trigger exfil sink on ANY `curl`/`wget` + tainted `$VAR` read; reset stall counters only on verified test pass or diff hash |
| **Static Context & Argument Blindness** | Harmless `curl ... \| python3 -m json.tool` flagged (`0.9707`); 5-line SQL `DELETE` f-string injection scores `0.935` clean; `#result = ...` (no space) evades `comment_echo` | `after_pipe` sees `python3` without parsing `-m json.tool`; byte/state counters do not model SQL semantics; language-agnostic `#<alpha>` collides with C/C++ `#define`/`#elif` | Allowlist safe subcommands in host harness; use AST/Semgrep security scanners for semantic vulnerabilities; pass language tag if `#` disambiguation is required |
| **Window Limits & Hard Step Cliffs** | Identical crashes `13` lines apart fall outside `12`-line attention band (`0.0293`); `5` tangled vars score `0.0293` while `6`th flips to `0.9241`; `S3` raw patch misses `6`-line `\`+blank snippet (`Z[66]` context gate) | Fixed banded-attention radius `R_win`; steep step activations in readout MLP; reused neighborhood-gated channel | Store error signatures in keyed `looped_state` slots rather than fixed line bands; replace step activations with graded ramps if continuous scores are needed; dedicate un-gated channels during full recompilation |
| **State-Machine Counter Overflow** | Clean CPython `Lib/gzip.py:465-499` (`_read_gzip_header`) falsely flagged as monolith (`0.9241`) | `struct.unpack` hit two capability buckets on one line AND `S_HASPREV` was not clamped to `1.0` (incremented to `2.0+`, locking switch gate permanently open across remaining lines) | Clamp every binary latch in `looped_state` to `[0, 1]`; unify overlapping library tokens (`struct`/`unpack`) into one bucket |
| **Pre-Encoder Lossy Collisions (DPI)** | Illegal `U+00A0` NBSP collides bit-for-bit with legal Greek `α` (`0` differing cells, both byte `127`); illegal `"   \tif"` collides bit-for-bit with valid `"    if"` (`0` differing cells under `expandtabs(2)`) | Encoder discards information before `run_grid`; `tok_emb[9]` is unreachable dead silicon | Preserve raw `\t` (`tab_width=0`) and map non-ASCII Unicode whitespace separately inside `encode_byte_grid`, or enforce a parser/grammar floor |
| **Frozen-Shape Surgery Side Effects & Linear Slot Latency** | `S3` raw patch flags valid `(raw %\n\n mod_base)` (`0.9168`) and misses trailing spaces `\  \n\n`; `code_friction.wsp` scales linearly (`10.6 -> 196.3 ms` Py, `7.2 -> 69.8 ms` JS from 50L to 1000L) | Frozen-shape surgery reused `col_fuse[60]` (`%`) and checked byte `0` immediately right of `\`; `256/512`-slot `looped_state` loops run sequentially per line | Allocate dedicated channels in full recompilation for production releases; scope slot-heavy packs to changed functions/diffs or run in V8/native |

---

## 3. Hard-Won Runtime, Linker & Audit Checklist

Verify every item below before shipping a `.wsp` runtime, linker, or compiled binary:

1. **Py ↔ JS Float32 Parity (`<= 1e-6`):**
   - Slot-key rounding: `k = floor(float64(x) + 0.5)` on both sides (fixes `0.3808` half-integer divergence).
   - Register scaling constants: exact powers of 2 (`2^-8`, `2^-9`, `2^-5`, `2^10`).
   - `key_hash` buckets: `1 <= num_buckets <= 16,777,216` (`2^24`).
   - JS hashing: `Math.imul` + `>>> 0` on all uint32 FNV-1a steps; reject `simhash_dim` outside `0..64` and `mask_bus` narrower than `block.grid_cols`.
   - Blank-line `byte_conv_prefix` pooling: still apply `col_sum_act(col_sum_b)` and `col_max_act(col_max_b)` on zeroed blank rows; mask `conv_banks` pad cells to `0.0` after activation.
   - `L == 0` empty grid: return cleanly without NaN or index error.
2. **Packaging & Cross-Platform Compatibility:**
   - Name the JS runtime `.mjs` (works under Node 18/20+ and `"type": "commonjs"` repos with zero flags/warnings).
   - Avoid `Buffer.prototype.slice` aliasing bugs on stored (`method=0`) ZIP entries in JS; reject unsupported ZIP methods.
   - Decode CLI `stdin` via `sys.stdin.buffer.read().decode("utf-8")` on Windows (avoids `cp1252` failures).
3. **Neural Linker Safety:**
   - Normalize omitted default `0` offsets (`in_offset`, `out_offset`, `readout_in_offset`, `compare_in_offset`) before adding `+reg_shift_m`.
   - Recursively deduplicate inner module names on bundle+bundle linking (`shared`, `shared_1` -> `shared`, `shared_1`, `shared_2`, `shared_1_1`).
   - Assert zero head/tensor collisions and `0.000000` diff vs. standalone execution across all inputs in both Python and JS.
4. **Independent Adversarial Verification:**
   - Static AST purity check on runtime and compilers (zero `re`, `ast`, `eval`, `exec`, `RegExp`, `torch`/`jax`/`sklearn`).
   - Evaluate on unseen obfuscated positives AND unseen benign near-misses written independently of the circuit author.
   - Document concrete failure inputs, scores, and mechanical root causes in a dedicated breakage catalog.
