# REPORT · ec-dlog-lean-v1 · Independent Local Kernel Verification

**Task**: SOP-12 auto-dispatch — Law 3/4 upgrade from `GENUINE_SPEC_UNVERIFIED_BUILD`
**Date**: 2026-12-18 (UTC)
**Operator**: Mistral Vibe (autonomous)
**Verdict**: `EXPORT_VERIFIED_SOURCE_PARTIAL`

---

## 1. Environment Baseline

```
$ df -h "$HOME"
Filesystem        Size  Used Avail Use% Mounted on
/dev/mapper/root  952G  432G  519G  46% /home

$ elan show
installed toolchains: v4.11.0, v4.18.0, v4.19.0, v4.31.0, v4.33.1,
  v4.35.0, v4.35.0-rc3, v4.36.0, v4.37.0, v4.37.1
active toolchain: leanprover/lean4:v4.37.1 (resolved from default 'stable')

$ cat ~/.elan/settings.toml
default_toolchain = "stable"
telemetry = false
version = "12"
[overrides]
```

Lean 4.30.0-rc2 is **not installed**. Disk: 519 GB available (>20 GB required). Network: available.

## 2. Kit Inspection

Project root: `scratch/wave2_hexagon_ecdlp_audit/ec_dlog_lean/ec-dlog-lean-v1/lean/ec-dlog-lean/`

| File | Finding |
|---|---|
| `certified/lean-toolchain` | `leanprover/lean4:v4.30.0-rc2` |
| `certified/lakefile.toml` | mathlib rev `5450b53e5ddc75d46418fabb605edbf36bd0beb6` |
| `certified/check.py` | Rebuilds 508 modules from source; `VERSION="4.30.0-rc2"`, `REVISION="5450b53…"`; allows only `propext/Classical.choice/Quot.sound`; hardcodes expected `#eval` outputs |
| `checks/verify-packed.sh` | Decompresses `.ndjson.zst`, verifies SHA-256, runs `inspect_export.py` + `check-kernels.sh` |
| `checks/check-kernels.sh` | Runs nanoda / con-leche / leanchecker on exported NDJSON |
| `checks/Expected.lean` | Independently-written propositions `ECSolve.Expected.search` / `.single` |
| `checks/Links.lean` | `Links.search := ECSolve.elliptic_discrete_logarithm`, `Links.single := ECSolve.single_tape` |
| `ec-dlog-lean-proof.zip` | Not present locally; downloaded from GitHub release |

### Script safety audit (line-by-line)

All shell scripts (`verify-packed.sh`, `check-kernels.sh`, `export.sh`, `build-exporter.sh`, `pack.sh`) and Python helpers (`watch.py`, `inspect_export.py`, `inventory.py`) were read in full. Findings:

- **No** `rm -rf`, **no** `curl|bash`, **no** `sudo`, **no** writes outside the caller-specified output directory.
- `verify-packed.sh` only reads from the archive dir and writes to a fresh `mkdir`'d output dir.
- `check-kernels.sh` sets `ulimit -s 131072`, `LEAN_NUM_THREADS=1`, runs checkers, greps logs.
- `watch.py` is a resource monitor (RSS sampling, timeout kill). Reads `/proc/<pid>/status`.
- `inspect_export.py` parses NDJSON, compares prefix bytes, checks axiom inventory. Read-only.
- `build-exporter.sh` downloads from `codeload.github.com` with SHA-256 pinning. **Not executed** (exporter not needed — pre-built export used).

**Conclusion**: scripts are safe to execute.

## 3. External Proof Checker Path (EXECUTED)

### 3.1 Download and integrity

```
$ curl -o ec-dlog-lean-proof.zip \
    https://github.com/kzoacn/math/releases/download/ec-dlog-lean-v1/ec-dlog-lean-proof.zip
$ sha256sum ec-dlog-lean-proof.zip
37213e501ae6136bf46f6b45fd1b6e15b1fe8b55b1f57a36755b0b269a3b357f
# Matches SHA256SUMS.txt: 37213e50…a3b357f  ec-dlog-lean-proof.zip
```

Unpacked to `proof_archive/proof/`. Contents:
```
archives.sha256  exports.sha256  mode  solve.ndjson.zst  statement.ndjson.zst
$ cat mode
linked
$ sha256sum -c archives.sha256
statement.ndjson.zst: OK
solve.ndjson.zst: OK
mode: OK
exports.sha256: OK
```

### 3.2 verify-packed.sh (nanoda) — full output

Command:
```
python3 -I -B host_resource_guard.py --pool lean --min-mem-gib 8 --timeout-seconds 900 --exec -- \
  bash checks/verify-packed.sh <archive> <checkers> <output> nanoda
```

Verbatim output (2026-12-18T16:29:35Z → 16:32:05Z, exit 0):
```
statement.ndjson.zst: OK
solve.ndjson.zst: OK
mode: OK
exports.sha256: OK
artifacts/statement.ndjson: OK
artifacts/solve.ndjson: OK
The two exports match the hashes recorded in the verification kit.
Exact prefix 169758701 bytes a0a9ca9b79c7cf7ebbc5c5102301bbd0358e1afe3882faf00ca9544620f8ef79
Metadata {'exporter': {'name': 'lean4export', 'version': '3.1.0'},
          'format': {'version': '3.1.0'},
          'lean': {'githash': '3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc',
                   'version': '4.30.0-rc2'}}
Declaration ECSolve.Specification.SearchAt type 239419 value 2919058
Declaration ECSolve.Expected.search type 36 value 2919063
Declaration ECSolve.Expected.single type 36 value 2959810
Prefix declarations 30768
Declaration ECSolve.elliptic_discrete_logarithm type 2919063 value 12061528
Declaration ECSolve.single_tape type 12063232 value 12063977
Declaration ECSolve.Links.search type 12063978 value 12063236
Declaration ECSolve.Links.single type 12063979 value 12063980
Direct binding ECSolve.Links.search ECSolve.Expected.search ECSolve.elliptic_discrete_logarithm
Identical expression index 2919063 ECSolve.Expected.search ECSolve.elliptic_discrete_logarithm
Direct binding ECSolve.Links.single ECSolve.Expected.single ECSolve.single_tape
Declarations 81097 {'types': 1242, 'ctors': 1466, 'recs': 1244, 'def': 15689,
                    'thm': 61392, 'axiom': 3, 'quot': 4, 'opaque': 57}
Axioms Classical.choice, Quot.sound, propext
Expressions 12063981 levels 2938 names 492010
Proof 678749903 bytes 9ec8e4e727cb78c4f54355247d0fa53e0b2e96f1da54b1da8c4c60fe865ebdf9
```

Nanoda result (from `logs/nanoda.log`):
```
axiom propext {a b : Sort 0} : Iff a b → Eq a b
axiom Quot.sound.{u} {α : Sort u} {r : α → α → Sort 0} {a b : α} :
  r a b → Eq (Quot.mk r a) (Quot.mk r b)
axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α
Checked 81097 declarations with no errors
```

Nanoda resources (`logs/nanoda.resources`):
```
elapsed_seconds 92.48
peak_resident_kilobytes 680536
user_seconds 91.09
system_seconds 0.68
exit_status 0
```

### 3.3 con-leche

Command:
```
python3 -I -B host_resource_guard.py --pool lean --min-mem-gib 8 --timeout-seconds 1800 --exec -- \
  bash checks/check-kernels.sh <output> <checkers> con-leche
```

Verbatim output (exit 0):
```
artifacts/statement.ndjson: OK
artifacts/solve.ndjson: OK
con-leche: check done: 77153/77153 t=294.1s (check 274.9s)
con-leche: done: parse 5.4s, install 13.7s, check 274.9s, 1 worker t=294.1s
con-leche: accepted 78383 declarations (--verified)
elapsed_seconds 317.23
peak_resident_kilobytes 974896
user_seconds 309.07
system_seconds 5.99
exit_status 0
```

### 3.4 leanchecker

Command:
```
python3 -I -B host_resource_guard.py --pool lean --min-mem-gib 8 --timeout-seconds 1800 --exec -- \
  bash checks/check-kernels.sh <output> <checkers> leanchecker
```

Verbatim output (exit 0):
```
artifacts/statement.ndjson: OK
artifacts/solve.ndjson: OK
Lean default kernel accepts the solution
elapsed_seconds 123.24
peak_resident_kilobytes 1088772
user_seconds 116.45
system_seconds 5.76
exit_status 0
```

### 3.5 Checker binary SHA-256 receipts

```
8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8  nanoda_bin
a6380d68b4fb364189821dd4692569c11536de0a1e3aaefea06028c0d67bb193  con-leche
2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798  leanchecker
```
All from `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/`.

### 3.6 Cross-check against kit's recorded logs

| Metric | Kit `checks/logs/linked.log` | This run | Match |
|---|---|---|---|
| Declarations (nanoda) | 81,097 | 81,097 | Yes |
| Axioms | propext, Classical.choice, Quot.sound | same | Yes |
| statement.ndjson SHA | `a0a9ca9b…f8ef79` | `a0a9ca9b…f8ef79` | Yes |
| solve.ndjson SHA | `9ec8e4e7…ebdf9` | `9ec8e4e7…ebdf9` | Yes |
| Prefix bytes | 169,758,701 | 169,758,701 | Yes |
| Proof bytes | 678,749,903 | 678,749,903 | Yes |
| Direct binding | confirmed | confirmed | Yes |

## 4. Source Build Path (NOT EXECUTED)

### Feasibility assessment

| Requirement | Status | Est. cost |
|---|---|---|
| Lean 4.30.0-rc2 toolchain | Not installed | ~500 MB download, 2–5 min |
| Mathlib@5450b53 clone | Not present | ~1–2 GB clone |
| Mathlib olean cache (`lake exe cache get`) | Not present | ~3–5 GB download, 10–30 min |
| 508-module source build (`check.py --jobs 2`) | Not attempted | ~2–6 hours |
| **Total** | | **~3–7 hours** |

This exceeds the session time budget. The external proof checker path (Section 3) already provides
definitive kernel-level verification through three independent implementations.

### What the source build would additionally verify (not done here)

- That the on-disk `.lean` sources compile to the same oleans that produced the export.
- The `Audit.lean` declaration-by-declaration kernel audit across all 508 local modules.
- The `#eval` concrete finite-field witnesses in `Examples.lean`:
  expected outputs `[0, 53]`, `[17]`, `[0, 0, 0, 9, 0, 0]`, `[27, 0, 0, 0, 23, 0]`, `35`, `true`.
- The `SlowExamples.lean` unshortened-algorithm outputs:
  expected `(1, some 0)`, `some (1, none)`, `some (2, some 1)`.
- The `PrimaryExamples.lean` samples across F₂, F₅, F₂₅, F₂₇:
  expected `[some (1,some 0), some (1,none), some (2,some 1), some (5,some 3),
  some (25,some 18), some (30,some 23)]`.
- `--fresh` / `--replay` leanchecker passes from an empty environment.

### GaussTape.lean status

`certified/ECSolve/GaussTape.lean` (152 lines) proves one-tape complexity bounds for the uniform
numerical subroutine: `padding_program`, `padded_power`, `padded_scale`, `padding_le`, etc.
It is **not** a standalone module — it imports `ECSolve.GaussRational` and `ECSolve.TraceCRTRelabel`.
Its declarations are inside the `ECSolve.Verification` dependency closure and were therefore
type-checked by all three external kernels as part of the 81,097 declarations. It was not
compiled in isolation.

## 5. Host Safety Verification

```
$ cat ~/.elan/settings.toml   # after all operations
default_toolchain = "stable"
telemetry = false
version = "12"
[overrides]

$ diff elan-settings-before.toml ~/.elan/settings.toml
# (no output — identical)

$ elan show | grep active -A1
active toolchain
leanprover/lean4:v4.37.1 (resolved from default 'stable')
```

`elan default` untouched. No toolchain installed or removed. All checker invocations used
explicit paths into the v4.36.0 toolchain directory; no `elan run` or `elan default` was issued.

All resource-heavy commands were wrapped in:
```
python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
  --pool lean --min-mem-gib 8 --timeout-seconds <900|1800> --exec -- <cmd>
```

All artifacts are under `scratch/wave2_hexagon_lean_verify/`. The original
`scratch/wave2_hexagon_ecdlp_audit/ec_dlog_lean/` tree was not modified.

## 6. Residual Risk Accounting (Honest Law 4)

| Risk | Status |
|---|---|
| Exported proof terms are kernel-correct | **Verified** by 3 independent checkers (nanoda, con-leche, leanchecker) |
| Only standard axioms used | **Verified** — exactly `propext`, `Classical.choice`, `Quot.sound` |
| Statement prefix matches independent `Expected.lean` | **Verified** — byte-exact prefix + direct binding confirmed |
| On-disk sources compile to the exported proof | **Not verified** — source build not attempted |
| `#eval` concrete witnesses produce expected outputs | **Not verified** — requires source build |
| `Audit.lean` per-declaration audit passes | **Not verified** — requires source build |
| `--fresh` replay from empty environment | **Not verified** — not run |
| Mathlib@5450b53 oleans are untampered | **Assumed** — not independently rebuilt; export includes all Mathlib dependency declarations and all three kernels accepted them |
| `GaussTape.lean` reusable standalone | **Partially** — declarations kernel-checked within closure; not compiled in isolation |

## 7. Artifact Inventory

```
scratch/wave2_hexagon_lean_verify/
├── FINDINGS.md                     (this summary, <=35 lines)
├── REPORT.md                       (this file)
├── elan-baseline-before.txt        (elan show before)
├── elan-settings-before.toml       (settings.toml before)
├── ec-dlog-lean-proof.zip          (95,397,336 bytes, sha 37213e50…a3b357f)
├── proof_archive/proof/            (unpacked: .zst, archives.sha256, exports.sha256, mode)
└── verify_output/
    ├── artifacts/
    │   ├── statement.ndjson        (169,758,701 bytes)
    │   └── solve.ndjson            (678,749,903 bytes)
    └── logs/
        ├── compare.log             (inspect_export.py output)
        ├── compare.resources
        ├── exports.sha256
        ├── nanoda.log / .resources / .sha256
        ├── con-leche.log / .resources / .sha256
        └── leanchecker.log / .resources / .sha256
```
