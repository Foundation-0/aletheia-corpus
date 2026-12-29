# Blinded Independent 7-Gate Audit: `QldpcKunneth` (`Init`-Only Lean 4.37.1)

Perform a strict, independent, blinded audit of the Lean package staged at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_kunneth_lean/deliverable/`

This package is proposed as Commit 2 (`studies/qldpc-p127-and-product-scaling/lean/`) on open PR `Foundation-0/math0#441`. Do NOT trust any summary report — verify every gate directly from source files, commands, and clean build outputs.

## Strict Audit Rules
- **Isolated Audit Copy:** Create `$HOME/.cache/aletheia-snaps/qldpc_kunneth_audit/` (if it exists, `chmod -R u+w` and remove it first). Copy ONLY the files listed in `deliverable/SHA256SUMS` plus `deliverable/SHA256SUMS` itself into the audit copy. Do NOT modify anything inside `deliverable/`.
- **Lean Pool & Synchronous Execution:** Wrap EACH Lean command separately in the Lean pool guard:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --pool lean --wait-seconds 600 -- <cmd>`
  Execute `lake build --wfail` (cold build takes ~9 min), `lake env lean AxiomAudit.lean`, and `lake env "$HOME/.local/bin/leanchecker" --fresh QldpcKunneth` as **THREE SEPARATE SYNCHRONOUS COMMANDS** (do NOT background them or poll with `sleep`).
- Set `PYTHONDONTWRITEBYTECODE=1`.

## The 7 Mandatory Audit Gates
1. **Checksum & Manifest Integrity:**
   - Run `(cd deliverable && sha256sum -c SHA256SUMS)` and verify 100% OK.
   - Verify `deliverable/lean-toolchain` is `leanprover/lean4:v4.37.1`, `deliverable/lake-manifest.json` has `"packages": []`, and `deliverable/` has ZERO `.lake/`, `__pycache__/`, `*.pyc`, or ELF binaries.
   - Copy ONLY checksummed files + `SHA256SUMS` into `$HOME/.cache/aletheia-snaps/qldpc_kunneth_audit/` and verify `sha256sum -c SHA256SUMS` passes inside the audit copy.
2. **Clean Build & Independent Kernel Checker (in audit copy):**
   - Command 1: `lake build --wfail` (require `BUILD_RC=0`).
   - Command 2: `lake env lean AxiomAudit.lean` (require `AUDIT_RC=0`).
   - Command 3: `lake env "$HOME/.local/bin/leanchecker" --fresh QldpcKunneth` (require `LEANCHECKER_RC=0`).
3. **Axiom & Trust Boundary Audit:**
   - Read `AxiomAudit.lean` line-by-line to confirm it genuinely inspects EVERY declaration in the `QldpcKunneth` namespace via `Lean.collectAxioms`, rejects any axiom outside `{propext, Quot.sound}`, and errors on zero declarations.
   - Grep every `*.lean` file in the audit copy for `sorry`, `admit`, `axiom `, `unsafe`, `implemented_by`, `native_decide`, `ofReduceBool`, `trustCompiler`, `Classical.choice`, `@[extern` (require zero actual hits outside comments/audit allowlist checks — inspect any grep hit explicitly).
4. **Mathematical Non-Vacuity & Soundness Review:**
   - Read the core definitions and main theorem statements across the modules (`Poly`, `Cyclic`, `LiftedProduct`, `Bicycle`, `Hypergraph`, `Layered`, `Smith`, `Instances`, `QldpcKunneth.lean`) to verify:
     - `H_X H_Z^T = 0` CSS orthogonality and logical dimension `k = n - rank(H_X) - rank(H_Z)` are genuine, non-vacuous linear-algebraic definitions over `F_2` (not stubbed or tautological).
     - The two-block cyclic law `k = 2 deg gcd(a, b, t^L - 1)` holds for all `L >= 1` (odd and even).
     - The general diagonal/SNF lifted-product Künneth theorem `k = 2 * sum_{i,j} deg gcd(d_i, e_j, t^L - 1)` and layered `2K` theorem have honest hypotheses (no hidden vacuity).
     - Both explicit counterexamples refuting general `k_LP = 2K` (`L = 7` equal-kernel `K=3, k=0` and `L = 3` diagonal `K=2, k=8`) genuinely exhibit non-empty bases satisfying the negated hypotheses.
     - Hypergraph product theorem `k = dim ker A * dim ker B^T + dim ker A^T * dim ker B` and concrete `P=127` (`n=1270, k=254, ranks 508/508`), `[[254,28]]`, `[[126,28]]`, `L=12`, and study factor instances (`K=40 -> k=3200`, `K=41 -> k=3362`) match `deliverable/README.md` with zero overclaiming.
5. **External Prose Gate (`apros`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` -> require `0` failures and `0` warnings.
6. **Hygiene & PR Compatibility:**
   - Scan all files in `deliverable/` for `/home/`, `shahid`, secrets, em dash `—`, broken `../`, or internal IDs (`Track S`, `LPI-`, `SOP-`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`, `PLAY1`, `PLAY2`) -> require ZERO hits.
   - Run `gh pr view 441 --repo Foundation-0/math0 --json state,files` to verify PR #441 is `OPEN` and has zero path conflict with `studies/qldpc-p127-and-product-scaling/lean/`.
7. **Cleanup & Source Re-Check:**
   - `chmod -R u+w "$HOME/.cache/aletheia-snaps/qldpc_kunneth_audit"` and remove it cleanly (`rm -rf` + verify absent).
   - Re-run `(cd deliverable && sha256sum -c SHA256SUMS)` to confirm source deliverable is unmodified.

## Deliverable Output
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_kunneth_lean/BLINDED_AUDIT_QLDPC_KUNNETH.md` (<= 35 lines) starting with:
`## VERDICT: PASS` or `## VERDICT: FAIL`
followed by a 7-row Markdown table with exact observed command RCs, runtimes, counts, and any non-blocking notes or blocking defects.
