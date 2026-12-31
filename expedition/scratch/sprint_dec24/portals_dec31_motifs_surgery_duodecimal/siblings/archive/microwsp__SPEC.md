# microwsp ABI v1.0 Specification

This document defines the exact `.wsp` file format, byte-grid encoder, 4 neural block primitives, and neural linker rules for `microwsp-1.0`.

Use this spec to build a matching runtime in another language (Rust, Go, C, Zig, Swift) without guessing edge cases.

---

## 1. Execution rules and parity target

1. **Single input boundary:** Raw text enters `encode_byte_grid(text, cols, tab_width)` and turns into a `(L, C)` `uint8` UTF-8 byte grid. Forward execution (`run_grid`) takes only that `(L, C)` `uint8` grid and the unpacked weights.
2. **Allowed forward operations:**
   - Float32 matrix multiplication, 1D column convolutions, left-to-right column prefix sums, L2 row normalization, and 8 elementwise activations (`linear`, `relu`, `sigmoid`, `tanh`, `clamp01`, `step`, `abs`, `hard_tanh`).
   - Unsigned 32-bit FNV-1a hashing over raw byte IDs with sorted-key CSR table lookups.
   - Bounded recurrent/slot register updates and banded relative-offset sink attention (`[-R..+R]`).
3. **Forbidden forward operations:** Regular expressions, AST parsers, string keyword/substring checks, and dynamic code execution (`eval`, `exec`, bytecode).
4. **Numeric precision:** All floating-point runtime math runs in IEEE-754 `float32`. All hashing runs in unsigned 32-bit wraparound arithmetic (`uint32`, `mod 2^32`). Matching runtimes should stay within `max_abs_diff < 1e-5` (reference Python and JS runtimes stay within `< 1e-6`).

---

## 2. Binary `.wsp` archive layout

A `.wsp` file is a NumPy `.npz` (ZIP) archive whose entries use ZIP compression `method 0` (stored / uncompressed) or `method 8` (raw DEFLATE). Runtimes must reject any other ZIP compression method and must require all 8 `.npy` entries listed below:

| Entry | Dtype | Shape | What it stores |
| :--- | :--- | :--- | :--- |
| `manifest.npy` | `uint8` | `(B_json,)` | UTF-8 JSON manifest with ABI metadata, tensor offsets, module list, and block pipeline. |
| `trits.npy` | `uint8` | `(B_trits,)` | Concatenated 5-trit-per-byte packed `{-1, 0, +1}` weight tensors. |
| `vecs.npy` | `float32` (`<f4`) | `(N_vecs,)` | Concatenated float32 scales, biases, relative attention biases, and initial states. |
| `luts.npy` | `uint8` | `(N_luts * 256,)` | Concatenated 256-byte character normalization tables (`0` = separator). |
| `sp_keys.npy` | `uint32` (`<u4`) | `(N_keys,)` | Concatenated strictly ascending `uint32` hash keys for sparse lookup tables. |
| `sp_indptr.npy` | `int32` (`<i4`) | `(N_indptr,)` | Concatenated CSR row pointers (`num_keys + 1` entries per table). |
| `sp_cols.npy` | `uint16` (`<u2`) | `(NNZ,)` | Concatenated CSR output column indices (`0 .. out_dim - 1`). |
| `sp_vals.npy` | `int8` (`\|i1`) | `(NNZ,)` | Concatenated quantized CSR weights in `[-127, +127]` (multiplied by float32 `scale` at runtime). |

### 5-trit ternary packing

A ternary weight tensor only holds values in `{-1, 0, +1}` (called **trits**).

To pack:
1. Flatten the tensor in row-major (C) order.
2. Map each value `t` to a base-3 digit `d = t mod 3` (`0 -> 0`, `+1 -> 1`, `-1 -> 2`).
3. Zero-pad the end so the length is a multiple of 5.
4. Pack every group of 5 digits `(d0, d1, d2, d3, d4)` into one `uint8` byte:

```text
byte = d0 + 3*d1 + 9*d2 + 27*d3 + 81*d4
```

To unpack:
1. For slot `k` in `0..4`, recover `d_k = floor(byte / 3^k) mod 3` and `t_k = ((d_k + 1) mod 3) - 1`.
2. Truncate to `prod(shape)`, reshape to `shape`, and cast to `float32`.
3. If the manifest entry has `"scale": "<vec_name>"`, multiply elementwise along the last axis by that 1D float32 scale vector (length `shape[-1]` or `1`).

---

## 3. Byte grid encoding (`encode_byte_grid`)

Given UTF-8 text `s`, grid width `C` (default `128`), and `tab_width` (default `2`):

1. Encode `s` to raw UTF-8 bytes `B`. If `B` is empty, return a `(1, C)` all-zero grid.
2. Split `B` into lines on `0x0A` (`\n`), `0x0D 0x0A` (`\r\n`), or standalone `0x0D` (`\r`). If `B` ends with a line break, omit the trailing empty segment. If splitting yields 0 lines, emit 1 empty line (`L = 1`).
3. On each line, if `tab_width > 0`, expand each tab (`0x09`) into `tab_width - (col % tab_width)` space bytes (`0x20`). If `tab_width == 0`, keep `0x09` as-is. Map NUL bytes (`0x00`) to `0x20`.
4. Truncate each line at `C` bytes and right-pad shorter lines with `0x00` (inactive cell sentinel).
5. Output shape is `(L, C)` `uint8`.

### Empty `L == 0` grid rule

`run_grid` also accepts a literal zero-line `(0, C)` grid without error:
- `byte_conv_prefix` exports an empty `(0, C_blk, D_cell)` tensor to `cell_out` if configured, then returns.
- `sparse_assoc` and `looped_state` return immediately.
- `banded_attn_readout` skips attention, sets each `line_probs[name]` to an empty `float32[0]` array, sets each `line_w` score to `0.0`, and evaluates any `doc_heads` on an all-zero pooled vector (`act(doc2(act(doc1(0))))`).

---

## 4. Manifest JSON schema and runtime state

```json
{
  "abi_version": "microwsp-1.0",
  "grid_cols": 128,
  "tab_width": 2,
  "num_regs": 64,
  "modules": [
    {
      "name": "alerts",
      "reg_offset": 0,
      "reg_dim": 64,
      "heads": ["alert"],
      "local_heads": ["alert"],
      "doc_scores": ["doc_alert"],
      "local_doc_scores": ["doc_alert"]
    }
  ],
  "tensors": {
    "trits": [
      {"name": "b0.tok_emb", "shape": [128, 8], "byte_offset": 0, "packed_bytes": 205, "scale": "b0.tok_emb__scale"}
    ],
    "vecs": [
      {"name": "b0.tok_emb__scale", "shape": [8], "offset": 0, "length": 8}
    ],
    "luts": [
      {"name": "lut.words", "shape": [256], "offset": 0, "length": 256}
    ],
    "sparse_tables": [
      {
        "name": "sp.alerts",
        "num_keys": 5,
        "nnz": 5,
        "out_dim": 2,
        "keys_offset": 0,
        "indptr_offset": 0,
        "indptr_len": 6,
        "cols_offset": 0,
        "vals_offset": 0,
        "scale": "sp.alerts__scale"
      }
    ]
  },
  "blocks": []
}
```

### Runtime state during one forward call

- **Working columns (registers) `R`:** `float32` array of shape `(L, num_regs)`, zero-initialized.
- **Cell bus `cell_bus`:** map from string bus name to `float32` array of shape `(L, C_blk, D_cell)`. Used by `byte_conv_prefix` to pass per-character masks to later `sparse_assoc` blocks.
- **Outputs:**
  - `scores`: map from output head name to scalar float.
  - `line_probs`: map from line head name to `float32[L]`.
  - `modules`: per-module view mapping each module name to its local `scores` and `line_probs`.
  - `num_lines`: integer `L`.

### Supported activations

Every activation string must be one of these 8 exact float32 ops:

| Name | Formula |
| :--- | :--- |
| `linear` | `x` |
| `relu` | `max(x, 0)` |
| `sigmoid` | `1 / (1 + exp(-clip(x, -30, 30)))` |
| `tanh` | `tanh(clip(x, -15, 15))` |
| `clamp01` | `clip(x, 0, 1)` |
| `step` | `1.0 if x > 0.0 else 0.0` |
| `abs` | `abs(x)` |
| `hard_tanh` | `clip(x, -1, 1)` |

### L2 row normalization

Used by `sketch_slices` and `simhash_dim`:
- Compute `sq = sum(x_i^2)` in float32.
- If `sq <= 0.0`, keep the row all zeros.
- Otherwise divide every entry by `sqrt(sq + 1e-6)`.

---

## 5. The 4 declarative block primitives

Every block reads and writes slices of `R` using `in_offset` / `in_dim` and `out_offset` / `out_dim`. When `residual` is `true`, the block adds its output to `R[:, out_offset : out_offset + out_dim]` instead of overwriting it.

### 5.1 `byte_conv_prefix`

Processes raw bytes along each line with embeddings, 1D column convolutions, and left-to-right running sums, then optionally exports cells and pools each line into `R`.

- **Config fields:** `grid_cols` (default manifest `grid_cols`), `mask_pad` (default `true`), `out_offset` (default `0`), `out_dim` (default `0`), `residual` (default `false`), optional `cell_out` (string bus name).
- **Grid slice:** Slice or zero-pad the input grid to `C_blk = grid_cols` columns. When `mask_pad` is `true`, cells where `grid == 0` are zeroed out after every stage.
- **Stage 1 (Embedding):** `tok_emb` `(V, D_e)` (`V <= 256`, bytes clamped to `min(b, V - 1)`). Optional `col_emb` `(C_blk, D_e)`. `H = tok_emb[codes] + col_emb`.
- **Stage 2 (Optional pre-conv):** `pre_conv_w` `(K, D_e, D_pre)`, optional `pre_conv_b`, `pre_conv_act` (default `"relu"`), `pre_conv_causal` (default `false`). Padding is `pad_l = K - 1` if causal, else `floor((K - 1) / 2)`. Tap `k` reads column `c + (k - pad_l)` (out-of-bounds columns are 0). Concatenate `X1 = [H, P]` (or `X1 = H` if omitted).
- **Stage 3 (Optional prefix 1 + gate 1):**
  - If `pref1_w` is set: `raw1 = X1 @ pref1_w`, left-to-right cumulative sum `C1 = cumsum_col(raw1)`. If `pref1_exclusive` (default `true`), subtract `raw1` so each column sees only columns strictly to its left.
  - If `gate1_w` is set: `G1 = act([X1, C1] @ gate1_w + gate1_b)` (`gate1_act` default `"relu"`).
- **Stage 4 (Optional prefix 2 + fuse):**
  - If `pref2_w` is set: `src2 = G1` (or `X1`), `C2 = cumsum_col(src2 @ pref2_w)` (subtract `raw2` if `pref2_exclusive` is `true`, default `false`).
  - If `fuse_w` is set: `Cells = act([X1, G1, C2] @ fuse_w + fuse_b)` (concatenating only present terms, `fuse_act` default `"relu"`). Otherwise `Cells = G1` if present else `X1`.
- **Stage 5 (Optional cell bus export):** If `cell_out` is set, save `Cells` (shape `(L, C_blk, D_cell)`) into `cell_bus[cell_out]`.
- **Stage 6 (Line pooling and MLP, skipped when `out_dim == 0`):**
  - Optional `col_sum_w`, `col_sum_b`, `col_sum_act` (default `"linear"`): computes `col_sum_act(sum_c(Cells) @ col_sum_w + col_sum_b)`. On blank rows where `mask_pad` is `true`, `sum_c(Cells) = 0`, so blank rows still evaluate `col_sum_act(col_sum_b)` (or `col_sum_act(0)` when `col_sum_b` is omitted).
  - Optional `col_max_w`, `col_max_b`, `col_max_act` (default `"linear"`): computes `col_max_act(max_c(Cells) @ col_max_w + col_max_b)` (including `0.0` for masked padding columns). On blank rows where `mask_pad` is `true`, `max_c(Cells) = 0`, so blank rows still evaluate `col_max_act(col_max_b)` (or `col_max_act(0)` when `col_max_b` is omitted).
  - Optional `conv_banks`: list of `{w: (K, D_cell, D_b), b, act ("relu"), pool ("sum"|"max"), causal (false)}`. Applies 1D conv to `Cells`, masks pad cells to `0.0` after activation (so blank rows always pool to `0.0`), then sums or takes max across columns.
  - Concatenate all enabled pooled outputs (or raw `sum_c(Cells)` if none were set).
  - Optional two-layer line MLP: `mlp1_w`/`mlp1_b`/`mlp1_act` (`"relu"`), `mlp2_w`/`mlp2_b`/`mlp2_act` (`"linear"`).
  - Optional `sketch_slices`: list of `[start, end]` column ranges to L2-normalize.
  - Write or residual-add into `R[:, out_offset : out_offset + out_dim]`.

### 5.2 `sparse_assoc`

Fast sparse lookup memory supporting 4 modes (`"mode"`). For byte-grid modes (`token_hash`, `byte_ngram`, `key_hash`), `grid_cols` defaults to manifest `grid_cols` and slices or zero-pads the input grid to `C_blk = grid_cols` columns.

#### Deterministic 32-bit FNV-1a hash formulas

All hash operations use unsigned 32-bit wraparound arithmetic (`mod 2^32`):

```text
FNV_OFFSET        = 0x811C9DC5 (2166136261)
FNV_PRIME         = 0x01000193 (16777619)
HASH_COMBINE_SALT = 0x9E3779B9
SKIP_BIGRAM_SALT  = 0x517CC1B7
SIMHASH_MIX_XOR   = 0x85EBCA6B
SIMHASH_MIX_MUL   = 0xC2B2AE35

fnv1a(bytes):
  h = FNV_OFFSET
  for b in bytes:
    h = ((h ^ b) * FNV_PRIME) mod 2^32
  return h

hash_combine(a, b):
  x = ((a ^ HASH_COMBINE_SALT) * FNV_PRIME) mod 2^32
  return ((x ^ b) * FNV_PRIME) mod 2^32

hash_skip_bigram(a, b):
  return hash_combine(a, b ^ SKIP_BIGRAM_SALT)
```

#### Optional cell mask (modes `token_hash`, `byte_ngram`, `key_hash`)

A cell `(l, c)` is active iff `grid[l, c] != 0` and, when `mask_bus` is set, `bus[l, c, mask_channel] > mask_threshold` (or `<=` when `mask_invert` is `true`). Defaults are `mask_channel = 0`, `mask_threshold = 0.5`, and `mask_invert = false`.

The referenced `mask_bus` tensor must have width `bus.cols >= block.grid_cols`. Runtimes must reject any `mask_bus` narrower than `block.grid_cols`.

#### Mode 1: `token_hash`

1. Map each active cell byte through `lut` (256-entry `uint8`). Inactive cells become `0`.
2. Each maximal contiguous run of non-zero mapped bytes on a line forms one token. Hash its first `min(len, max_tok_len)` bytes with `fnv1a` (`max_tok_len` default `64`).
3. Emit query keys per line for each order in `ngram_orders` (default `[1]`, supporting `1`, `2`, `3` via left-to-right `hash_combine`). If `skip_bigram_window > 0` (default `0`), also emit `hash_skip_bigram(tok[i], tok[i + d])` for every same-line token index `i` and offset `d` in `1..skip_bigram_window` (so `d = 1` pairs adjacent tokens `tok[i], tok[i + 1]`, and `d = 2` skips 1 token between `tok[i]` and `tok[i + 2]`).
4. If `table` is set: binary-search each query key in `table.keys`, scale CSR `int8` entries by `table.scale` (defaults to `1.0` when omitted, length `1` or `out_dim`), aggregate per line using `reduce` (`"sum"`, `"max"`, or `"clamp01"`), add optional `out_b`, apply `out_act` (default `"linear"`). Note: `"max"` starts from `0.0`, so it never outputs negative values before `out_b`.
5. If `simhash_dim > 0`: `simhash_dim` must be in `0..64` (runtimes must reject values outside `0..64`). For each query key `h`, set `h1 = h` and `h2 = ((h ^ SIMHASH_MIX_XOR) * SIMHASH_MIX_MUL) mod 2^32`. Add `+1` if bit `k` is 1 else `-1` (bits `0..31` from `h1`, bits `32..63` from `h2`), then L2-normalize each line.
6. Concatenate table output and SimHash output (if both enabled) and write/residual to `R[:, out_offset : out_offset + out_dim]`.

#### Mode 2: `byte_ngram`

Slides windows of lengths `ngram_lens` (default `[3]`) across each line (optionally mapped through `lut`). The first byte of a window must always be active/non-zero. When `require_contiguous` is `true` (default), every byte in the window must be active/non-zero. When `require_contiguous` is `false`, trailing inactive bytes inside the window are hashed as `0`. Hashes each valid window with `fnv1a` and aggregates into `table` and/or `simhash_dim` (`0..64`) exactly like `token_hash`.

#### Mode 3: `key_hash`

1. Extracts token hashes per line using `lut` and optional cell mask (same as `token_hash`).
2. Picks up to `num_keys` (default `1`) hashes according to `select`:
   - `"first"`: first `num_keys` tokens.
   - `"last"`: last `num_keys` tokens.
   - `"unique_first"`: first `num_keys` distinct bucket IDs.
3. Maps each chosen hash `h` to an exact integer bucket stored in float32: `float32((h mod num_buckets) + 1)`. `num_buckets` defaults to `65536` and must be in `1..16777216` (`2^24`) so every bucket ID is exact in IEEE-754 float32. Unused key slots stay `0.0`.
4. Output width `out_dim` is `num_keys + int(emit_count) + int(has_compare)`: chosen keys occupy columns `0..num_keys - 1`, followed by the optional count column, followed by the optional match flag column.
5. If `emit_count` is `true`, appends total token count on the line as `float32(cnt)`.
6. If `compare_in_offset` and `compare_in_dim` are set (`has_compare`), appends `1.0` iff any chosen bucket `bf = float32(bk)` matches any reference value `rv` in `R[l, compare_in_offset : compare_in_offset + compare_in_dim]` with `rv > 0.5` and `abs(bf - rv) < 0.5`, else `0.0`.

#### Mode 4: `feature_assoc`

Small gated associative layer over `X = R[:, in_offset : in_offset + in_dim]`:
- `H = key_act(X @ key_w + key_b)` if `key_w` present (default `key_act = "relu"`), else `H = X`.
- `Y = out_act(H @ val_w + val_b)` if `val_w` present (default `out_act = "linear"`), else `Y = H`.
- If `gate_w` present: `Y = Y * gate_act(X @ gate_w + gate_b)` (default `gate_act = "clamp01"`).

### 5.3 `looped_state`

Bounded recurrent sweep over lines (`direction` is `"forward"` or `"backward"`, `num_passes` in `1..8`, default `1`) with a vector state `s` (`state_dim >= 0`) and optional keyed slot memory `M` configured under `"slots"` with shape `(S, D_v)` where `S = slots.num_slots` and `D_v = slots.slot_dim`.

- **Reset rule between passes:** If `carry_state_across_passes` is `false` (default), reset `s = init_state` (default zeros) and `M = 0` at the start of each pass.
- **Slot key rounding rule (critical for cross-runtime parity):**
  Whenever reading or writing a slot key from a register value `x`, round half-up in float64:
  ```text
  k = floor(float64(x) + 0.5)
  ```
  If `k <= 0`, the key is inactive (reads `0`, skips write). Otherwise slot index is `idx = (k - 1) mod S`.
- **Slot feature vector `m` (`m_prev` before updates, `m_post` after updates):**
  1. If `read_key_regs` is non-empty (indices relative to `in_offset`): look up each active key `k > 0` in `M[idx]` and combine using `read_reduce` (`"max"`, `"sum"`, or `"concat"`).
  2. For each summary in `slot_summary` (default `["sum", "max"]`, supporting `"sum"`, `"max"`, and `"nonzero_count"` where nonzero means `> 0.5`): append the `D_v`-element reduction across all `S` slots.
- **Per-line step `t`:**
  1. Read `x_t = R[t, in_offset : in_offset + in_dim]` and compute `m_prev` from `M`.
  2. Form `cell_in = concat([x_t, s, m_prev])`. Compute `h_t = h_act(cell_in @ h_w + h_b)` if `h_w` present (`h_act` default `"relu"`). When `h_w` is omitted, `h_t = cell_in` with width `in_dim + state_dim + m_dim`.
  3. Update slot memory `M` (if `slots` configured with `slots.num_slots > 0`):
     - If `slot_keep_w` present: compute `sk = slot_keep_act(h_t @ slot_keep_w + slot_keep_b)` (default `"clamp01"`, output width `1` broadcasts across `D_v`, or width `D_v` applies per channel) and multiply every slot in `M` by `sk`.
     - If `write_key_regs` non-empty and `slot_val_w` present: compute `w_val = slot_val_act(h_t @ slot_val_w + slot_val_b)` (`"relu"`, width `D_v`) and `w_gate = slot_gate_act(h_t @ slot_gate_w + slot_gate_b)` (`"clamp01"`, output width `1` broadcasts across `D_v`, or `1.0` if omitted), `gv = w_gate * w_val`. For each active write key `k > 0`, update `M[idx]` by `slot_mode`:
       - `"accumulate"` (default): `M[idx] += gv`
       - `"overwrite"`: `M[idx] = M[idx] * (1 - w_gate) + gv`
       - `"max"`: `M[idx] = max(M[idx], gv)`
       Clamp `M[idx]` to `[slot_min, slot_max]` if set.
     - Recompute `m_post` from updated `M`.
  4. Update state `s` (if `state_dim > 0`):
     - `g_keep = keep_act(h_t @ keep_w + keep_b)` (default `1.0`, `keep_act = "clamp01"`, output width `1` broadcasts across `state_dim`).
     - `u_t = upd_act(h_t @ upd_w + upd_b)` (default `0.0`, `upd_act = "linear"`, output width `1` broadcasts across `state_dim`).
     - `s = clamp(g_keep * s + u_t, state_min, state_max)`.
  5. Concatenate `out_sources` (subset of `["x", "state", "m_prev", "m_post", "h"]`, default `["state", "m_post"]` with slots else `["state"]`), apply optional `out_w`/`out_b`/`out_act` (`"linear"`), and write/residual the full pass output into `R[:, out_offset : out_offset + out_dim]` at the end of each pass.

### 5.4 `banded_attn_readout`

Optional banded relative-offset sink attention plus optional per-line and whole-document readout heads.

#### Attention section (runs when `wv` is present and `L > 0`)

- Reads `X = R[:, in_offset : in_offset + in_dim]`.
- `num_heads = H`, `radius = R_win` (default `16`), window size `W = 2 * R_win + 1`.
- `wv` `(D_in, H * D_v)`, `wo` `(H * D_v, D_out)`, optional `wq` and `wk` `(D_in, H * D_k)`, `b_rel` `(H, W)`, `b_sink` `(H,)`, optional `attn_b` `(D_out,)`.
- For head `h`, line `i`, and offset `off in [-R_win..+R_win]`:
  - Skip if `j = i + off` is out of `[0, L - 1]` or `b_rel[h, off + R_win] <= -1000.0`.
  - Logit is `b_rel[h, off + R_win]` plus `(q[i, h] . k[j, h]) / sqrt(D_k)` when `wq` and `wk` are present.
- Add one extra **sink** slot with logit `b_sink[h]` and value `0`.
- Softmax over active offsets plus sink slot, take the weighted sum of `v[j, h]`, project through `wo + attn_b`, and write/residual to `R[:, out_offset : out_offset + out_dim]`.
- Optional FFN on `R[:, out_offset : out_offset + out_dim]`: `ffn1_w`/`ffn1_b`/`ffn1_act` (`"relu"`), optional `ffn2_w`/`ffn2_b`/`ffn2_act` (`"linear"`), added residually when `ffn_residual` is `true` (default).

#### Readout section (runs when `line_w` or `doc_heads` is present)

- Reads `Z = R[:, ro_off : ro_off + ro_dim]`, where manifest keys `readout_in_offset` (`ro_off`) and `readout_in_dim` (`ro_dim`) default to `out_offset` and `out_dim` if attention wrote `out_dim > 0`, else `in_offset` and `in_dim`.
- **Per-line heads (`line_w`):** `P = line_act(Z @ line_w + line_b)` (`line_act` default `"sigmoid"`). Store column `h` under `line_probs[head_names[h]]`, and pool a scalar into `scores[head_names[h]]` via `doc_pool`: `"max"` (default), `"mean"`, or `"topk_mean"` (mean of top `min(L, topk)` values, `topk` default `3`). When `L == 0`, store empty array and score `0.0`.
- **Document heads (`doc_heads`):** Each entry `{name, pool_mode, ...}` builds a vector `doc_vec` and runs two optional layers:
  - Layer 1 (if `doc1_w` is set): `h = doc1_act(doc_vec @ doc1_w + doc1_b)` (`doc1_act` default `"relu"`), else `h = doc_vec`.
  - Layer 2: `out = doc2_act(h @ doc2_w + doc2_b)` if `doc2_w` is set, else `out = doc2_act(h)` (`doc2_act` default `"sigmoid"`). Store scalar `out[0]` in `scores[name]`.
  - `pool_mode = "mean_max"` (default):
    - Optional line gate `g = sigmoid(Z @ pool_gate_w + pool_gate_b)` where `pool_gate_w` has shape `(ro_dim, 1)` (defaults to `g = 1.0` when omitted).
    - `doc_mean = sum(Z * g) / (sum(g) + prior_lines)` (`prior_lines` default `1.0`).
    - `doc_max = max(relu(Z) * g)`.
    - `doc_vec = [doc_mean, doc_max]` (zeros of length `2 * ro_dim` when `L == 0`).
  - `pool_mode = "line_probs_mlp"`: `doc_vec = [max_l(P), mean_l(P)]` (zeros of length `2 * n_heads` when `L == 0`).

---

## 6. Neural linker rules (`link`)

`link(wsp_paths, out_path, module_names=None)` merges `M >= 2` `.wsp` binaries (single modules or previously linked bundles) into one flat `.wsp` archive:

1. **Front-end compatibility:** All inputs must have the same `abi_version` and `tab_width`. The linked archive sets `grid_cols = max(grid_cols_m)` while preserving each block's own `grid_cols`.
2. **Disjoint working columns:** Assign each input `m` a shift `reg_shift_m = sum_{j < m} num_regs_j`. Add `+reg_shift_m` to every `in_offset`, `out_offset`, `readout_in_offset`, and `compare_in_offset` in module `m`'s blocks. Slot key register indices (`read_key_regs`, `write_key_regs`) are already relative to `in_offset` and stay unchanged.
3. **Collision-free names:**
   - Assign every inner module a unique name (appending `_1`, `_2`, ... on collision, including when linking two already-linked bundles that share inner names).
   - Assign each input a unique internal prefix `<pfx>__` and prefix all tensor names, scale refs, LUT names, sparse table names, block IDs, and cell-bus names.
   - Rename every output head and document score to `<unique_module_name>.<local_name>`, and assert zero collisions across all relocated blocks.
4. **Flat binary concatenation:** Concatenate all raw `trits`, `vecs`, `luts`, and `sp_*` arrays bit-for-bit with updated manifest offsets into one flat 8-entry `.wsp` archive.
5. **Zero cross-module interference:** Every module reads only the read-only input byte grid and touches only its own disjoint working-column slice and prefixed cell-bus entries. Linked execution produces exact `0.000000` difference compared to standalone execution.
