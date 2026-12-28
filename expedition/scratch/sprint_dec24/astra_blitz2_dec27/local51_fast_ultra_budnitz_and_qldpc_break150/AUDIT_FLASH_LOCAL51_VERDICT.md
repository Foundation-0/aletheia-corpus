# Blinded Independent Audit — Budnitz Excavation & Break-65/150 qLDPC Deliverable

Auditor: independent adversarial review. Source tree untouched; all builds/runs in isolated temp copy. Zero GPU, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`.

## 1. Manifest & File Integrity — PASS
- `sha256sum -c SHA256SUMS`: **99/99 OK**. 100 files total (99 + SHA256SUMS). Zero extra/unverified files, zero `__pycache__`, zero `.o`/binaries.
- Forbidden-string grep (`/home/`, `sprint_dec`, `local51`, `LOCAL51`, `LPI-`, `EXP-Q`, `SOP-`, `CS-`, `Track S`, `.html`, `Co-Authored-By`): **zero matches** for `sprint_dec/local51/LOCAL51/LPI-/EXP-Q/SOP-/Track S/Co-Authored-By`. All `.html`/`CS-`/`/home/` hits are benign external URL strings inside `data/portal/links.jsonl` + `data/portal/catalog.jsonl` (e.g. `ymchee66.github.io/home/...`, `CS-78-32.pdf`, `DMTCS-`, `LMCS-`). No internal workspace paths leaked.

## 2. Clean Rebuild & Exact Verification — PASS
- `reproduce.sh quick`: all 13 result files byte-identical (portal_audit/maps/catalog, replay.jsonl, codes.csv, rank_defect, products, search_audit, tamper, search, orbits, search_cofactors, cofactor_403).
- `replay.py` under `-I -B`, `-I -O -B`, `-I -B -W error`: all three reproduce `results/replay.jsonl` exactly.
- All 13 replayed codes present incl. `[[990,110,22]]` w=6 score 484/9=53.78. Break-65 `[[6660,740,25]]` w=6 625/9=69.44444 + cyclic product 69696/841=82.87277. Break-150 `[[6448,1616,26]]` w=8 5252/31=169.41935 + cyclic product 13924/81=171.90123. All match.
- Independent re-computation: CSS orthogonality `H_X H_Z^T = 0` holds; exact GF(2) ranks give `k = n − rankX − rankZ` (990: 440/440→110; 6660: 2960/2960→740; 6448: 2416/2416→1616); check weights exactly {6},{6},{8}.
- Budnitz catalog: exactly **626 entries** (`catalog.jsonl`); 5+ independent audit checks in `portal_audit.json`, all reproduced.
- Caveat: `reproduce.sh schema` needs `jsonschema` (not installed here); README discloses this dependency. Not a deliverable defect.

## 3. Adversarial Tamper & Negative Tests — PASS
- `tests/tamper.py`: rejects **124 altered certificates + unpaired reflection**, byte-identical to `results/tamper.txt`.
- **Zero bare `assert`** in `tests/` + `src/python/`; all verification via explicit `ValueError`/`RuntimeError('damaged certificate accepted')` — no vacuous passes.
- Independent single-bit-flip on `990-110-22` check matrix breaks orthogonality (confirmed externally).

## 4. Lean 4.37.1 Fresh Replay & Axiom Audit — PASS
- Toolchain `v4.37.1`; `lake build --wfail` succeeds (17 jobs). All 4 modules pass `leanchecker --fresh -v` (exit 0).
- **0 `sorry`, 0 `axiom`**, sole import `Init` (zero Mathlib). **95 theorem declarations** (Pairs 50, Twists 26, Products 14, Portal 5) — matches `results/lean.txt`.
- `#print axioms`: only `propext`, `Classical.choice`, `Quot.sound` (standard kernel base). No custom axioms.

## 5. Mathematical & Claims Honesty — PASS
- README discloses schema `n ≤ 1000`; independently confirmed only `[[990,110,22]]` (n=990) fits — other 20 files exceed. All 8 required schema fields present in 990 file.
- Honest disclosures verified: "No file was submitted"; "Neither threshold reached at 1,600 qubits or fewer"; "formal proofs do not establish exhaustive lower bounds"; "equivalence under general changes of generators remains open."
- Every headline number in README/breakthrough doc matches verified code output exactly.

## 6. Prose & Privacy Gate (apros) — PASS
- `verify_apros_gate.py --dupes --strict` on all 3 markdown files (README, QLDPC_RECTANGULAR_BREAKTHROUGH, BUDNITZ_PORTAL_AUDIT): **0 failures, 0 warnings** each.

## 7. Ship-Readiness & Target Repo — PASS (one caveat)
- `[[990,110,22]]` (w=6, 53.78) is the **only schema-compatible code** (n=990≤1000, w=6≤8, all required fields present) — ready for direct `unitaryfoundation/qldpc-challenge` PR submission.
- Caveat: the canonical target `Foundation-0/math0` is **not referenced anywhere inside the deliverable**; the only external repo named is `unitaryfoundation/qldpc-challenge` (schema source). Confirm `Foundation-0/math0` target from external program context, not from this artifact.

## OVERALL VERDICT: PASS (7/7)
