# AUDIT FLASH LOCAL26 — independent blinded verification of Brouwer-67 package

Auditor: independent adversarial pass, zero shared code. Sandbox: `$HOME/.cache/aletheia-snaps/audit_brouwer67/` (created, used, deleted). Env: `CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2` (`LEAN_NUM_THREADS=2` for Lean). Source `deliverable/` never modified.

| # | Check | Result | Key evidence |
|---|---|---|---|
| 1 | Archive & checksum integrity | PASS | `sha256sum -c` 35/35 OK, RC=0, in sandbox copy AND in fresh `deliverable.tar.gz` extract (trees diff-identical); 0 junk (`.lake`/`__pycache__`/`.pyc`/`.o`/`.html`) in copy and in source |
| 2 | Independent math audit, zero shared code | PASS | All 67 certificates re-verified from first principles (32 constant-weight + 35 unrestricted): kernels triple-derived (generating function / explicit formula vs recurrence vs auditor's own Gram-Schmidt) with orthogonality and peak normalization checked; spectral pair-sum nonnegativity brute-forced on 1620 random codes plus at the actual certificate parameters (incl. exact q=2 character identity and odd-size bonus >= (n)_k); D-route and N-route counting identities brute-forced; N-route local inequality verified for EVERY parent load e in [0,m] plus exact recurrence identity; all off-diagonal scores <= limit and all margins > 0; counts confirmed: cw=32, unres=35, routes D=42/N=19/S=6, largest cw decrease 1243 at (2,28,6,11); baselines 658 entries, all old==table upper, lower<=proved<table |
| 3 | Package oracles + tamper tests | PASS | `verify/audit.py` RC=0: `render.py` output byte-identical to `lean/Records.lean`; C++17 (`g++ -O3 -Wall -Wextra -Werror`, GMP) and Python `-I -B`, `-I -O -B`, `-I -B -W error` all RC=0, 67 rows, identical output SHA256 `3e2ace75fd696b25179c574a0853d6d27c870aceec2d4a63f48705e2fd6b5080`; 16/16 corruption tests rejected by all 4 invocations (64 rejections, RC=1); `verify/example.py` RC=0, margin 774334080 matches evidence |
| 4 | Lean 4.37.1 rebuild + fresh kernel check | PASS | `lean-toolchain` = `leanprover/lean4:v4.37.1`; imports `Init` only (no Mathlib), 0 `sorry`/`axiom`/`unsafe`, 0 lake dependencies; `lake build --wfail` RC=0; `lake env lean Audit.lean` RC=0: 127 `#print axioms` lines, only `propext`/`Classical.choice`/`Quot.sound`, byte-identical to `evidence/axioms.log`; `lake env "$HOME/.local/bin/leanchecker" --fresh -v` RC=0 on all 7 modules (Records.Base, Hamming, Johnson, Parity, Dual, Linked, Records), run sequentially, never bare |
| 5 | Honest scope | PASS | README/RESULTS state baselines (fetched 27 Dec 2026) and caveat the 35 unrestricted bounds against earlier literature (auditor parsed all tables: 30 stronger, 5 equal, exactly as claimed); global priority explicitly kept open; all 67 RESULTS rows match `targets.tsv` and `baselines.json` |
| 6 | Prose gate & hygiene | PASS | `verify_apros_gate.py --dupes --strict` on README.md, RESULTS.md, REPLAY.md, WHY_PEEL.md: 4/4 PASS, 0 failures, 0 warnings, RC=0; scan of every file in `deliverable/` for `/home/`, `/Users/`, `LOCAL26`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-<digit>`, secrets: 0 hits |
| 7 | Clean teardown | PASS | sandbox `chmod -R u+w` + `rm -rf` complete (confirmed gone); source `sha256sum -c SHA256SUMS` RC=0, 35/35 OK, re-verified after teardown |

SHA256SUMS digest: `5bd15f53afe75707d4c8040cbf3aa3c278e123708940b6b064738930c9691f74` (file lists 35 of 36 package files, excluding itself).

Defects found: NONE.

Scope notes (not defects): live source re-fetch (`verify/source_check.py`) and the optional full `search.py` replay were not run (network-dependent / not required by the checklist); 2 tiny-parameter true-A cases were budget-skipped in the auditor's supplementary brute force (auditor tooling limit only).

VERDICT: 7/7 PASS — package cleared for repository publication.
