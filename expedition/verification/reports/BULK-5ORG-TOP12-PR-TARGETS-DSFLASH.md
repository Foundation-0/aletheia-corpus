Scan complete. All 12 citations below were read directly at the cited line. Coverage note: I audited `siliconcordat/weft`, `Moissanite-Labs/{weft,spliceware}`, and `aska-physical/optifab` myself; my `bendlang/bend` and `weft-loom` agents hit their deadlines returning nothing, so nothing from those two repos is claimed below — `slab_wire.py`, `quant.py`, `bcp_codec.py` and `weft_invariants.h`'s distance accumulator were checked and came back clean (details at the end).

## Ranked Top 12

| # | Org / Repo | File:Line | Bug Class | Concrete Impact | Minimal Fix |
|---|---|---|---|---|---|
| 1 | Moissanite-Labs/weft | `weft/runtime/invariants/weft_invariants.h:211` | Integer overflow (uint64) | 15/85 royalty split wrong for any transfer > 0.0018 ETH | 128-bit mul, or split-mul by 10000 |
| 2 | siliconcordat/weft | `src/weft/certificate.py:138` + `src/weft/slab_wire.py:359` | Fail-open verifier | Crafted slab raises `KeyError` out of the fail-closed `verify_slab_wire` | Add `KeyError` to the caught tuple |
| 3 | siliconcordat/weft | `src/weft/anchors.py:106` | Fail-open default | Unc ertified adapter promoted to TIER1 | Default `certificate_ok: bool = False` |
| 4 | Moissanite-Labs/spliceware | `substrates/c11/v3_evogenesis.c:209-210` | Uninitialized memory (UB) | Every inbound cell hashes an indeterminate 32-byte stack buffer | `hash_cell(&incoming, h);` before lookup |
| 5 | siliconcordat/weft | `src/weft/gguf_lora.py:331` | Silent data-loss codec | Invalid UTF-8 tensor names → U+FFFD → tensor silently dropped | `.decode("utf-8")` strict |
| 6 | siliconcordat/weft | `src/weft/anchors.py:62` | Canonical-JSON divergence | `suite_digest` identical for suites with different expected answers | Hash `expected_output`/`prompt_or_input` too |
| 7 | Moissanite-Labs/spliceware | `substrates/extiroh/runtime_loop.rs:53-58` | Resource / DoS | Untrusted Wasm with no fuel/timeout, called under a held `Mutex` | Add extism manifest timeout to the trial run |
| 8 | Moissanite-Labs/spliceware | `substrates/c11/v1_genesis.c:231,234` | OOB read (UB) | `resolve()` → -1 gives `&arena[-1]`, `sacred_splice` reads ~1 KiB out of bounds | `if (c_slot >= 0 && b_slot >= 0)` guard (v2 has it) |
| 9 | siliconcordat/weft | `src/weft/gguf_lora.py:378-379` | Resource / DoS | ~12 KiB nested-array GGUF → `RecursionError` from public geometry probe | Add `depth` cap (32) on the recursive call |
| 10 | siliconcordat/weft | `src/weft/compiler.py:626` | Float non-determinism | "Leakage" subtracts BLAS `dgemm` from Ozaki-exact product → nonzero noise floor, not bit-reproducible | Subtract `ozaki_exact_matmul(self._w0, k64)` |
| 11 | siliconcordat/weft | `src/weft/anchors.py:293-296` | NaN → crash / wrong winner | NaN error empties `survivors` → `IndexError`, or the diverged candidate wins | Reject non-finite errors before the shuffle |
| 12 | aska-physical/optifab | `formal/tests/run_tests.py:222-224` | Lean-verifier escape | One-sided `zip` + `len(out) < len(want)`: extra stdout lines still report "Failures: 0" | Require `len(out) == len(want)` |

## Detail

**1 — uint64 overflow in `weft_royalty_split_u64`** (`weft_invariants.h:211`)
```c
uint64_t up = (gross_wei * upstream_bps) / 10000ULL;
uint64_t wv = gross_wei - up;
```
`gross_wei` is wei. Overflow begins at `gross > 2^64/10000 = 1.8446744e15` wei = 0.0018 ETH, so essentially every real settlement wraps and `up` is garbage; `wv = gross - up` then can exceed `gross` if `up` wrapped below the true share. The Python twin (`invariants.py:307`) uses arbitrary precision, so C and Python disagree on the same input — a consensus split, not just a rounding difference. It is untested: all four `royalty_vectors` in `vectors.json` use gross ≤ 10000 wei.
Fix: `uint64_t up = (uint64_t)(((unsigned __int128)gross_wei * upstream_bps) / 10000);`
Test: add `{"gross_wei": 2000000000000000000, "upstream_bps": 1500}` to the royalty vectors — the C runner fails today.

**2 — `KeyError` escapes the fail-closed slab verifier** (`certificate.py:138`, `slab_wire.py:359`)
```python
# certificate.py:138
radix_scale_exp2=_require_strict_int("radix_scale_exp2", data["radix_scale_exp2"]),
# slab_wire.py:358-360
try:
    container = read_slab_wire(source)
except (OSError, ValueError, TypeError) as exc:
```
`from_dict` guards only `factor_digest`/`quant_dtype`; the six integer fields are read with `data[...]`. A header whose `certificate` is `{"factor_digest": ..., "quant_dtype": ...}` yields `KeyError`, which is not in the caught tuple, so it propagates out of `verify_slab_wire` instead of returning `(False, [...], None)`. The attacker owns the whole file, so recomputing the trailer is trivial.
Fix: `except (OSError, ValueError, TypeError, KeyError) as exc:` — and `data.get(k)` → `TypeError` inside `from_dict`.

**3 — the certificate tier defaults to pass** (`anchors.py:106`)
`certificate_ok: bool = True` in `evaluate_adapter_gate`. Tier 1 is documented as requiring the `FixedRadixCertificate` to pass, but a caller that omits the argument promotes an adapter whose certificate was never verified — and that is the call shape used in `tests/test_anchors.py`. Fix: default `False`.

**4 — uninitialized `h[32]` fed to `arena_lookup`** (`v3_evogenesis.c:207-211`)
```c
Cell incoming;
memcpy(&incoming, buf, CELL_BYTES);
uint8_t h[32];
bool existed = (arena_lookup(h) >= 0);
arena_put(&incoming, h);
```
`h` is read before it is written (`arena_lookup` → `memcmp(names[slot], h, 32)`), so `existed` is indeterminate and gossip propagation becomes non-deterministic. Any 1088-byte datagram reaches this.
Fix: `uint8_t h[32]; hash_cell(&incoming, h);` on the line above the lookup.

**5 — `errors="replace"` in GGUF string decode** (`gguf_lora.py:331`)
`_read_exact(fh, slen).decode("utf-8", errors="replace")` turns bad bytes into U+FFFD, so `read_gguf_model_geometry` builds `tensors[tname]` under a mangled key; a caller filtering by the real name gets the tensor silently dropped instead of an error. Fix: strict decode.

**6 — `suite_digest` does not commit to answers** (`anchors.py:62`)
```python
h.update(f"{c.case_id}|{c.kind}|{c.difficulty_rung}\n".encode("utf-8"))
```
Two suites whose `expected_output` differ completely ("SAFE"/"YES"/"42" vs "DIFFERENT"/"NO"/"0") hash identically, so the digest stamped into every `VerifyResult` cannot prove which verifier answers were used — the commit-before-probes guarantee is vacuous. Fix: fold a canonical hash of `prompt_or_input` + `expected_output` into each per-case line.

**7 — untrusted Wasm under a held mutex, no timeout** (`runtime_loop.rs:53-58`)
`Plugin::new(&manifest, [], false)` sets no fuel or timeout, and `splice_capability` runs the candidate *before* `invariant_check`; `plugin.call` then holds `cell.lock()` for its whole duration. One `loop {}` blob permanently wedges that capability's `dispatch` for every caller. Fix: set a manifest timeout on both the trial run and the warm plugin.

**8 — `&arena[-1]` when `resolve()` misses** (`v1_genesis.c:231,234`)
```c
int c_slot = resolve(champ), b_slot = resolve(ancestor_b);
...
sacred_splice(&arena[c_slot], &arena[b_slot], seed, fork_h);
```
`resolve` returns -1 for an absent hash or a full probe table, and the -1 is used unchecked, so `sacred_splice` reads roughly 1 KiB before the array. `v2_adaptive_loop.c:355` already carries the correct `c_slot >= 0 && b_slot >= 0` guard — this is a backport.

**9 — unbounded GGUF array recursion** (`gguf_lora.py:378-379`)
Per-level `count` is capped at 1e6 and string length at 16 MiB, but element type 9 recurses with no depth limit; ~1000 nested `count=1` array headers (~12 KiB) reach `RecursionError`, which the surrounding handlers do not catch. Fix: pass `depth` and raise `ValueError` past 32.

**10 — BLAS-free vs BLAS mix in the leakage metric** (`compiler.py:626`)
```python
drift = self.effective_matvec(k64, slot_scales=slot_scales) - (self._w0 @ k64)
```
`effective_matvec` computes the base term through `ozaki_exact_matmul` in deterministic mode, but the subtraction here uses BLAS `@`. The two differ by ~1 ulp of `‖W0·K0‖`, so with zero committed slots the true leakage of 0 reads as ~1e-14 and the value is not bit-identical across BLAS kernels — contradicting the pinned digests in `tests/test_cross_isa_golden.py`. Fix: use the same exact matmul on the subtracted term.

**11 — NaN in lexicase selection** (`anchors.py:293-296`)
`min(...)` returns NaN, every `<= nan` is `False`, so `survivors` empties and the next iteration raises `ValueError: min() arg is an empty sequence`; if the NaN candidate is finite on the surviving case, `min` propagates NaN and the diverged candidate wins. Fix: reject non-finite errors up front.

**12 — one-sided output-length check** (`run_tests.py:222-224`)
```python
failures = [(c, got) for c, w, got in zip(cases + designs + loops, want, out) if got != w]
if len(out) < len(want):
```
`zip` truncates to the shorter side, and only *fewer* lines are flagged. A binary printing extra trailing lines (a stray banner, a doubled row) still reports "Failures: 0", so a `Main.lean` that no longer speaks the documented protocol passes. Fix: require exact equality after dropping the trailing empty split element.

## Checked and clean (do not re-investigate)

- `bcp_codec.py` — capacity bounded before the arena allocation (`DEFAULT_MAX_BCP_CAPACITY`), `count` ↔ `capacity` ↔ exact byte-length cross-checked, arity/reciprocity validated before allocation, peer-port bits 6-7 rejected.
- `slab_wire.py` `read_slab_wire` — exact-length arithmetic and `b_byte_len + a_byte_len == payload_len` make both slices exact; duplicate-key hook present.
- `quant.py` INT4/INT8 packing — `q+8 ∈ [1,15]`, odd-length nibble padding round-trips, every dtype branch length-checks before `np.frombuffer`.
- `weft_invariants.h` distance accumulator — Laplace-scaled Neumaier in `double`, `nextafterf` budget monotonicity, and the `KeyError`-adjacent argument validation all correct.
- `optifab` `PlantGate/Spec.lean` full of `sorry` — intentional challenge file; `Proofs.lean` has no `sorry`/`admit`/`native_decide`/`implemented_by`/`partial`/`unsafe`/`axiom`.

Two caveats: I have not executed any test suite in this environment, so the "proving test" lines are derived from the existing test files, not from a run. And `bendlang/bend` produced nothing verifiable — its 8.6 kloc C runtime (`window.c`'s `calloc(w*h,4)`, `file_write.c`'s partial-write loop, `chan.c`'s waiter ring) read correct on inspection, and the compiler lives in 10 kloc of TypeScript I only spot-checked; treat that repo as unaudited rather than clean.
