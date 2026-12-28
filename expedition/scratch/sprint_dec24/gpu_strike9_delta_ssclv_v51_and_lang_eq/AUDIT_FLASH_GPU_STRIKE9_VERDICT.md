# AUDIT FLASH — GPU STRIKE 9 — BLINDED VERDICT

**VERDICT: PASS**

Inline metadata: independent blinded systems/CUDA/empirical-ML audit, CPU-only
(`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1` throughout; no GPU use, no
background processes, no writes to the source deliverable).

**Defect counts:** `R1_critical = 0` · `R2_major = 0` · `R3_minor = 2` (see §8)

Target: `scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/deliverable/`
(read-only source; all execution in a `cp -a` copy at `/tmp/audit_g9_sandbox`, since
deleted). Cross-checked against `GPU_STRIKE9_RECEIPT.md` for consistency only — the
receipt's numbers match the deliverable's public files; no internal receipt names appear
inside any public deliverable file.

---

## 1. Gate 1 — Manifest, size, weights, hygiene, apros: PASS

| Check | Result |
|---|---|
| `sha256sum -c SHA256SUMS` | **112/112 OK**, 0 failures (112 entries) |
| Total size | 11,436,653 bytes = **10.91 MiB** (~10.9 MiB as claimed) |
| Model weights (`*.pt/*.pth/*.bin/*.safetensors/*.gguf/*.ckpt/*.npy/*.npz`) | **0** |
| `.lake/`, `__pycache__/`, `*.pyc` | **0 / 0 / 0** |
| `.log` entries in SHA256SUMS | **0** |
| `/home/` host paths in SHA256SUMS, README.md, RESULTS.md | **0** |
| Internal IDs (`GPU_STRIKE*`, `OPUS56_*`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `Track S*`) anywhere in deliverable | **0 matches** |
| Secrets (api keys, tokens, passwords, bearers) | **0** (only the word "token" in NLP prose) |
| Uncontrolled-laptop board-only NVML disclaimer | present in **README.md** (line 55), **RESULTS.md** (line 158), and **all 19 `*.nvml.json`** files (verbatim string match) |
| `verify_apros_gate.py README.md RESULTS.md --dupes --strict` | `PASS README.md` / `PASS RESULTS.md` / `summary: 0 failure(s), 0 warning(s)`, exit 0 (**0/0**) |

Vendor/model/agent names: none in prose or claims. Instrumentation provenance strings
(`pynvml`, `nvml_*`, `pytorch_peak_mib`, `torch_version` in telemetry metadata) are
measurement-library field names required for board-telemetry provenance, not vendor
claims — noted as R3_minor #2 (§8), not counted as a hygiene breach.

## 2. Gate 2 — CPU-only 3-mode byte-identical replay: PASS

Command (in `/tmp/audit_g9_sandbox`, `CUDA_VISIBLE_DEVICES=""`):
`bash reproduce_cpu.sh` → **exit 0** in 7.6 s. The script itself runs the verifier
under `-I -B`, `-I -O -B`, `-I -B -W error` and `cmp`s each mode's output against the
sealed `results/summary.json`, `results/pareto.svg` and `RESULTS.md` (all identical,
`set -e` would abort otherwise). Printed per-mode stdout SHA-256, all three identical:

```
plain      e7014a00b542452438c3160f61729fbcfdc672e1200ed8dd6c9746793e3a7af9
optimized  e7014a00b542452438c3160f61729fbcfdc672e1200ed8dd6c9746793e3a7af9
warnings   e7014a00b542452438c3160f61729fbcfdc672e1200ed8dd6c9746793e3a7af9
```

This digest equals `sha256sum results/summary.json` — the replay reproduces the sealed
summary byte for byte in all three interpreter modes. No `__pycache__`/`.pyc` written
into the sandbox (verified: 0).

## 3. Gate 3 — Python & CUDA static hygiene: PASS

- **AST scan, all 21 `src/*.py`** (independent script, not the deliverable's own
  verifier): **0** bare `assert`, **0** dangerous `eval`/`exec` calls, **0** shadowed
  nested loop variables (CodeQL-style outer/inner loop-target intersection).
- **CUDA:** zero occurrences of `cuGraph*` / `cuGraphInstantiateWithFlags` /
  conditional-node APIs in `chunk.cu`, `chunk_gemv_bf16.cu`, `dispatcher.cu`,
  `project.cu`, `uniform.cuh`, `build.sh`. Dispatch uses two static graph execs with
  host-side polling (`dispatcher.cu`) — no experimental conditional nodes.
- **Compile-only check (no GPU execution),** same flags as `build.sh`
  (`-std=c++17 -O3 -arch=sm_86 -Xcompiler -Wall,-Wextra,-Werror,-Wconversion
   -Werror all-warnings`), objects written only to the sandbox:

| Unit | Result |
|---|---|
| `chunk.cu` | RC=0, zero warnings |
| `chunk_gemv_bf16.cu` (plain) | RC=0, zero warnings |
| `chunk_gemv_bf16.cu` (`-DUNIFORM_TREE`) | RC=0, zero warnings |
| `dispatcher.cu` | RC=0, zero warnings |
| `project.cu` | RC=0, zero warnings |

  Explicit casts present at all narrowing conversions (`static_cast`,
  `__float2bfloat16_rn`, `__bfloat1622float2`); host-side argument validation with
  early error returns in every `extern "C"` entry point; no UB patterns observed.

## 4. Gate 4 — Zero-shared-code numerical cross-check: PASS (28/28)

Independent throwaway script `/tmp/audit_g9_zsc.py` (since deleted) read **only** raw
files in `deliverable/results/` — no deliverable source, no `summary.json` trust —
and recomputed every headline claim:

| Claim | Recomputed | Result |
|---|---|---|
| SSCLV exact tokens | **13,824/13,824** (108 paired runs x 128 tokens, ids compared elementwise, fixed vs speculative arm) | PASS |
| SSCLV cache hashes | **108/108** (final state hashes equal per paired run) | PASS |
| Fixed control vs earlier reference | **54/54** (ids + state vs `reference.json`) | PASS |
| Best paired speed | **0.51608x** at setting 24 fresh (median of per-round paired ratios; rounds pool 3 prompts as total-tokens/total-duration) — all 12 setting x set medians match the RESULTS.md table to 5 decimals | PASS |
| All SSCLV settings below 1.15x target (honest FAIL) | max 0.51608x | PASS |
| gemv mismatches | **0 / 37,306,368** values (231 rows), **0 ULP** max | PASS |
| First-version library diff | **5,645** (sum of `native_diff` in `columns-bf16.json`) — matches the disclosed probe | PASS |
| gemv speedups W=4/6/8 | **2.395009 / 2.244677 / 2.891785** (median of 5 per-round paired tps ratios) | PASS |
| Timing-control parity | diff 0 at widths 4/6/8 (`columns-timing.json` parity) | PASS |
| KL v5.1 / v4 / NF4 | **0.048625 / 0.051950 / 0.060461**, correctly ordered | PASS |
| Top-1 v5.1 / v4 / NF4 | **88.671875 / 87.988281 / 85.595703 %**, correctly ordered | PASS |
| Raw PPL v5.1 vs v4 | **21.100988 > 21.016333** (NO-GO, keep v4) and < NF4 21.205797 | PASS |
| NF4 vs v4 speed | **24.7226 vs 19.6018 tok/s** (medians over 6 paired rounds) | PASS |
| v5.1 speed ratio vs v4 | **0.994866** (median of per-round paired ratios) < 0.995 threshold; vs original loader **0.996911** — both exactly as published | PASS |
| Language seeds 11/22/33: C80 vs B | PPL **-12.67% / -14.78% / -12.63%**, speed **1.5502x / 1.5443x / 1.5414x** | PASS |
| Language: dedicated 2-pass A beats C80 | A PPL **71.7517 / 71.8259 / 72.1549** vs C80 **74.4286 / 74.9852 / 75.1453** (honest FAIL) | PASS |
| Per-loop independence | `max_abs_diff` **0.0** at depths 2 and 3 | PASS |
| NVML file completeness | **19 `*.nvml.json` + 19 `*.mib`** | PASS |
| Peak board memory | **4291.1875 MiB** <= 5.8 GiB | PASS |
| Post-exit memory | **2 MiB** in all 19 `.mib` files | PASS |
| Live tensor bytes at exit | `cleanup_bytes = 0` in all 19 stages | PASS |
| NVML disclaimer in metadata | present in all 19 `*.nvml.json` | PASS |
| Telemetry totals | **476,869** samples, **96.2326 Wh** (sums over stages) | PASS |

Methodology note: two of my first-pass recomputations initially disagreed (0.50382 vs
0.51608; 0.995202 vs 0.994866) because I paired per-prompt instead of per-round. Under
the deliverable's documented method ("each round pools time and energy over three
prompts"; "ratios are medians of paired ratios") both reproduce **exactly**. This is
recorded as R3_minor #1 (§8): the exact pooling formula (total tokens / total wall
duration per round) is inferable from raw data but not written out in README/RESULTS.

## 5. Gate 5 — Honest framing & claim discipline: PASS

- **README.md headline** states all three negative outcomes in one paragraph: decoder
  "kept every token and cache intact, but discarded too much of each draft" (SSCLV
  speed FAIL); four-bit fit "assigned less probability to the text than v4" (NO-GO);
  early stopping "beat four passes, yet training it for two passes gave better
  predictions at a lower cost" (Adaptive FAIL vs A).
- **RESULTS.md headline**: "Exact decoding passed parity and failed the speed and
  energy targets" · "**Keep v4**" · "**Two passes won on all three seeds**".
- Wins reported alongside: gemv **2.395x/2.245x/2.892x bit-exact (0 ULP)**; per-loop
  independence **0.0** max abs diff; **384/384** tokens per round and **108/108**
  cache hashes; adaptive **1.541x–1.550x** speed vs 4-pass B via the two-graph
  batch-1 dispatcher (which "matched direct execution on 16 checks per policy and
  seed").
- Uncertainty honestly disclosed: v5.1 speed margin "leave[s] the size of any hardware
  penalty uncertain"; energy disclaimer in both public files; window-level win counts
  (4/8, 3/8) shown so aggregate decisions can be audited.
- `summary.json` gate vector is `[false, false, false]` — the machine-readable gates
  agree with the prose.

## 6. Gate 6 — SOP-27 retroductive peel: PASS (document written)

`SOP27_WHY_PEEL_GPU_STRIKE9.md` (this directory) contains: Stage A->B bare-operator
extraction (reduction-tree associativity equivalence; weight-read bandwidth
amortization vs `Commit/(t_draft+t_verify)`; diagonal second-moment vs cross-entropy
tail curvature; depth-monotonicity precondition `L(K_deep) < L(K_shallow)`); a
future-back inversion from the next strike's desired endpoint; a 5-layer recursive
"Why?" peel for each of the four outcomes with an explicit T1–T4 false-bedrock sieve
(tautology / teleology / untestable residue / false bedrock) applied at every layer;
and three concrete bare-operator transfers (`chunk_lut4_gemv` single-weight-read LUT4
kernel vs NF4 with zero-ULP suffix verification; zero-weight suffix verification for
the speculative decoder; depth-essential damped-residual benchmarks with an a-priori
monotonicity gate).

## 7. Gate 7 — Teardown: PASS

- `/tmp/audit_g9_sandbox` (copy + compiled objects): **deleted**.
- `/tmp/audit_g9_zsc.py` (throwaway ZSC script): **deleted**.
- `/tmp/audit_g9_replay_out.txt`, `/tmp/audit_g9_replay_err.txt`: **deleted**.
- Source deliverable re-verified after all runs: `sha256sum -c --quiet SHA256SUMS`
  -> **112/112 intact**, no new/modified files, 0 `__pycache__`/`.pyc`/`.o`.

## 8. Defect register

| ID | Severity | Finding |
|---|---|---|
| — | R1_critical | **0** |
| — | R2_major | **0** |
| D1 | R3_minor | Round-pooling formula (pooled rate = total tokens / total wall duration across the round's three prompts, then median of per-round paired ratios) is not written explicitly in README.md/RESULTS.md; it had to be inferred from raw data to reproduce 0.51608x / 0.994866 exactly. Documentation-completeness minor only; the stated method ("pools over three prompts", "medians of paired ratios") is accurate. |
| D2 | R3_minor | Telemetry provenance strings (`pynvml`, `pytorch_peak_mib`, `torch_version`) appear in public metadata field names. These are measurement-library identifiers required for NVML provenance, not model/vendor/agent claims; listed for awareness, not counted as a hygiene breach. |

## 9. Key SHA-256 digests (source deliverable, post-audit)

```
9e3d7165e3e6a52cd54335a60970376b771d69efc3f582900ee64728f70aa363  SHA256SUMS
2b7d4cb3f838c0c9eab9ae11430abdf1d454ad41dbdd1f9257e103033018701d  README.md
2c36d6a121cb291240d83f2f40732b45d1cb8af067e79997e1131d177f226428  RESULTS.md
e7014a00b542452438c3160f61729fbcfdc672e1200ed8dd6c9746793e3a7af9  results/summary.json
4b8a43ae94f8ff1813810de55e760a418d25e89c00cd8a7e141a8327bb1fc701  reproduce_cpu.sh
```

Replay stdout (all 3 modes, byte-identical):
`e7014a00b542452438c3160f61729fbcfdc672e1200ed8dd6c9746793e3a7af9`

## 10. Command receipts (abridged, all synchronous, CPU-only)

```
cd deliverable && sha256sum -c SHA256SUMS                     -> 112 x ": OK", 0 FAILED
find deliverable -name '*.pt' -o '*.pth' -o '*.bin' -o ...    -> 0
python3 -I -B scripts/verify_apros_gate.py README.md RESULTS.md --dupes --strict
                                                               -> PASS/PASS, 0 failures, 0 warnings
cp -a deliverable /tmp/audit_g9_sandbox
cd /tmp/audit_g9_sandbox && CUDA_VISIBLE_DEVICES="" bash reproduce_cpu.sh
                                                               -> exit 0; 3 modes, identical SHA-256
nvcc -std=c++17 -O3 -arch=sm_86 -Xcompiler -Wall,-Wextra,-Werror,-Wconversion \
     -Werror all-warnings -c <each .cu> -o /tmp/audit_g9_sandbox/obj/...
                                                               -> RC=0 x5, zero warnings
python3 -I -B /tmp/audit_g9_zsc.py                             -> 28/28 PASS, exit 0
rm -rf /tmp/audit_g9_sandbox /tmp/audit_g9_zsc.py ...          -> confirmed gone
cd deliverable && sha256sum -c --quiet SHA256SUMS              -> 112/112 intact
```

**Bottom line:** the sealed deliverable is internally consistent, byte-reproducible on
CPU in three interpreter modes, statically clean in Python and CUDA, free of weights
and hygiene leaks, and every headline number — including all three honestly-reported
failures and the one 2.892x bit-exact kernel win — reproduces exactly from raw
telemetry under zero-shared-code recomputation. **VERDICT: PASS.**
