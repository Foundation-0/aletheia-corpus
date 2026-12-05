# Kindelia 3-PR Build & Verification Receipt (Pre-Audit Stage)

- **Date:** `2026-12-05`
- **Upstream Base:** `kindelia/Kindelia` `main @ 9ea000c48b4fcb9496a3960213c89840b2289180` (`0` duplicate open PRs `#292..#325`; `0` upstream PRs opened by `ahrazzle` — staged on fork for blinded pre-submission audit)
- **Fork:** `ahrazzle/Kindelia` (all work performed strictly inside `$HOME/.cache/aletheia-snaps/kindelia_pr_work/Kindelia`; `0` upstream files copied into `$HOME/Projects/expedition/`)
- **External Prose Gate (`apros`):** Applied to `lean/README.md` and `$HOME/Projects/expedition/scratch/KINDELIA_PR_DRAFTS.md` (`sha256: c5c35ad39cf7627f7c1857981681679649997f1bf46ad19d190cceffecfb3d2c`)
- **License Directive:** Zero license issues filed and zero mentions of `LICENSE` across all 3 branches and drafts.

---

## Fork Branches & Commit SHAs (`git ls-remote origin` Verified)

| PR | Branch on `ahrazzle/Kindelia` | Commit SHA | Diff Stat | Status |
|---|---|---|---|---|
| PR 1 | `fix/diff-at-overflow-and-type-root-oob` | `67604bff1154fc3b33ad3c0d1a9afdee5c2b6283` | `2 files (+7/-4)` (`clang/block.c`, `clang/nanobend.c`) | Pushed & verified |
| PR 2 | `fix/net-recv-part-spoof-kind` | `32a2e2a504f8f2e708b07e59b883f580f05e33f6` | `4 files (+231/-80)` (`clang/net.c`, `bend/net.bend`, `bend/LAWS.bend`, `bend/PROOF.bend`) | Pushed & verified |
| PR 3 | `feat/lean4-consensus-laws` | `61b4ee6d4c8007ce7383310f560823550a0bb999` | `13 files (+1961)` (`lean/` Pure-`Init` Lean `4.36.0`) | Pushed & verified |

---

## Per-PR Before/After Repro & Verification Verdicts

### PR 1 — `fix/diff-at-overflow-and-type-root-oob` (`67604bff1154fc3b33ad3c0d1a9afdee5c2b6283`)
- **Compiler:** `gcc (GCC) 16.2.1`, flags `-O1 -g -Wall -Wextra -fsanitize=address,undefined,pointer-overflow -fno-sanitize-recover=all` and `-O2 -Wall -Wextra`.
- **R5 Before (`upstream/main @ 9ea000c4`):**
  - `diff_at(0, 2^63 - 1022)` (`START=0, LEVEL=21`) under ASan+UBSan: **ABORT (`RC=1`)** at `clang/block.c:91:43` (`runtime error: signed integer overflow: 1023 - -9223372036854774786 cannot be represented in type 'long int'`).
  - Under uninstrumented `-O2`: **SILENT CONSENSUS SPLIT** (`got=(mant=3070, expo=9007199254741002, work=2^127)` vs Bend `exp=(mant=2046, expo=-9007199254740981, work=1)` — `2^127x` divergence and invalid `mant > 2047`).
  - `type_root` during `body_load` after `vm_init()`: for `@0` Hash (`t=65542 < L.types_from=65565`), `(u32)(t - L.types_from) = 4,294,967,273` formed `&SAME[4294967273]` (`+16.00 GiB` past `SAME`, C11 §6.5.6p8 UB) before evaluating `type_own(t)`.
- **After (`67604bff`):**
  - `diff_at` exhaustive boundary suite (`196,656` cases across `ux` around `-2^63`, `0`, `2^63 - 1`, `6` `START` values × `4` `LEVEL` values including `0, 21, 32, UINT32_MAX`): **`PASS` (`0` mismatches vs Bend `Diff.at`, `diff_work >= 1`, `stderr = 0 B`)** under both ASan+UBSan+pointer-overflow and `-O2`.
  - `type_root`: passes `body_load` on `@0/@1/@2`, local alias equality, negative type-mismatch rejection, and direct `SAME = NULL` guard test (`stderr = 0 B`); `-O0` disassembly confirms `type_own(t)` returns `t` before touching `SAME`.
  - Full `clang/kindelia.c` build: `RC=0`, `0` new warnings in `block.c` or `type_root`.

### PR 2 — `fix/net-recv-part-spoof-kind` (`32a2e2a504f8f2e708b07e59b883f580f05e33f6`)
- **R5 Before (`upstream/main @ 9ea000c4`):**
  - Real loopback UDP reproducer (`127.0.0.1`) sending the 3-packet sequence `(kind='b', name=42, idx=0, count=2)` -> `(kind='b', name=42, idx=1, count=3)` -> `(kind='t', name=42, idx=0, count=2)` into a recycled slot (`part->last=500`): **EXPLOITED (`RC=10`, delivered spoofed `kind='t'`, `size=1517`)**.
- **After (`32a2e2a5`):**
  - C `clang/net.c`: `u8 kind` placed inside existing 4-byte padding of `Part` (`0 B` added to `sizeof(Part)`), `part->last = 0` on slot open, early `return 0` before mutating `net->seen`/`part->seen`/`have`/`data`/`last` on `count`/`kind` mismatch. All `7/7` loopback UDP tests **PASS** (`stderr = 0 B`) under both ASan+UBSan+pointer-overflow and `-O2`: recycled-slot 3-packet spoof rejected + honest recovery, fresh-slot 3-packet spoof rejected, direct final-packet kind spoof rejected + honest recovery, out-of-order 5-packet reassembly, max `count=32` (`32,544 B`) reassembly, and 0-byte final chunk on recycled slot.
  - Bend2 (`bendlang/bend` Apache-2.0 runner under Bun `1.4.4`):
    - `bend/net.bend` & `bend/node.bend`: **`ALL PROOFS CHECK` (`RC=0`)**.
    - Standalone Bend2 proof exercising `Net.recv` on the exact 3-packet spoof + stale-`last` + honest recovery + symbolic `Net.recv.part.go` drop: **`ALL PROOFS CHECK` (`RC=0`)**.
    - `bend/PROOF.bend`: updated `laws.net_whole` AND new `laws.net_mismatch` (added in `bend/LAWS.bend`) both check cleanly past line `18,050` (with a local Base `Nat.div` shim in the temporary `bend_tool/` checkout; `bendlang/bend` `main` hits an unrelated Base `Map.seek.go` drift at line `27,508`, identical to unmodified `upstream/main`).

### PR 3 — `feat/lean4-consensus-laws` (`61b4ee6d4c8007ce7383310f560823550a0bb999`)
- **Toolchain & Deps:** `leanprover/lean4:v4.36.0`, Pure-`Init`, `lake-manifest.json` `"packages": []` (`0` Mathlib).
- **Live `lake clean && lake build`:** `19/19` jobs **PASS**, **`0` warnings**.
- **`VerifyAxioms.lean` (`#print axioms`):** **`35/35` public theorems literally `[]` (`does not depend on any axioms`)** — `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `Lean.ofReduceBool`.
- **`leanchecker --fresh`:**
  - `lake env leanchecker --fresh KindeliaLaws` -> **`RC=0`**
  - `lake env leanchecker --fresh VerifyAxioms` -> **`RC=0`**
- **Scope & R5 Controls:** Covers `SignGuard` (antichain + 32-chain opening + non-vacuity witness), `DiffAt` (exact `2^64` Euclidean floor + Bend `Diff.at.q` parity + mantissa/`int64_t` expo bounds + `1 <= diffWork <= 2^127` + `ux = 2^63+1022` witness), `RewardSupply` (era-24 zeroing + `1,342,176,743,129,088 < 2^53 < 2^64` + era-23 nonzero control), `TxCoinFork` (step-1 fee + step-2 `Send`/`Inst`/rollback conservation + saturating `u128` monotonicity/strict growth + wrapping inversion witness), and `StackBound` (inductive linear frame bound + `< 2^33` headroom, with explicit scope boundary on `clang/nanobend.c` codegen).

---

## Hygiene & Containment Audit

- **Forbidden-token scan (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`, `P447`, `Aletheia`, host paths, tokens, `LICENSE`, internal `R*` labels):** `0` hits across all 3 branch diffs, commit messages, `lean/`, and `KINDELIA_PR_DRAFTS.md`.
- **`aletheia audit-check`:**
  - `KINDELIA_PR_DRAFTS.md`: **`PASS`** (`leaks=0`, `crlf=0`)
  - Branch 1 (`fix/diff-at-overflow-and-type-root-oob`, 36 files): **`PASS`** (`leaks=0`, `crlf=0`, `pycache=0`)
  - Branch 2 (`fix/net-recv-part-spoof-kind`, 36 files): **`PASS`** (`leaks=0`, `crlf=0`, `pycache=0`)
  - Branch 3 (`feat/lean4-consensus-laws`, `lean/` with `--lean-audit --allow-project-import KindeliaLaws`, 13 files / 8 `.lean`): **`PASS`** (`lean_findings=0`, `lean_notices=0`, `leaks=0`)
- **Workspace Cleanliness:** All temporary build/test/bend_tool artifacts removed; `$HOME/.cache/aletheia-snaps/kindelia_pr_work/Kindelia` left clean on `main` (`git status --ignored --short` empty); `0` upstream source files in `$HOME/Projects/expedition/`.
- **PR Drafts Artifact:** `$HOME/Projects/expedition/scratch/KINDELIA_PR_DRAFTS.md` (`sha256: c5c35ad39cf7627f7c1857981681679649997f1bf46ad19d190cceffecfb3d2c`).
