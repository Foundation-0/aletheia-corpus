# Blinded 7-Gate Adversarial Audit — `QldpcHolonomy` Deliverable

You are an **independent adversarial verifier** auditing the `Init`-only Lean 4.37.1 quantum error-correction scheduling deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy/deliverable/`

**DO NOT edit, create, or delete ANY file inside `deliverable/`!** Treat `deliverable/` as strictly read-only. Do ALL scratch work, cold Lean rebuilds, and independent Python oracle runs inside `$HOME/.cache/aletheia-snaps/qldpc_holonomy_audit/` (and delete that entire directory cleanly via `chmod -R u+w` + `rm -rf` + `rmdir` before writing your final verdict).

## Non-Negotiable Rules
- Wrap EVERY `lake` / `lean` / `leanchecker` command in:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --wait-seconds 900 -- <cmd>`
- Zero shared code with `deliverable/search/*.py` — write your own independent exact Python verifier from scratch inside `$HOME/.cache/aletheia-snaps/qldpc_holonomy_audit/`!
- Set `PYTHONDONTWRITEBYTECODE=1` for all Python invocations.
- **NO git push, NO PR, NO GPU usage.**
- Be ruthless: actively try to break, falsify, or find vacuity/definition-gaming/claim-mismatch/leaks in the deliverable. Only return `VERDICT: PASS` if EVERY single one of the 7 gates passes cleanly.

## The 7 Mandatory Audit Gates

### Gate 1 — Manifest, Hygiene & Zero-Leak Scan
1. Run `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy/deliverable && sha256sum -c SHA256SUMS)` -> verify 100% OK and confirm ZERO stray files (excluding `.lake/`).
2. Verify `lake-manifest.json` has `"packages": []` (`Init`-only, zero external dependencies) and `lean-toolchain` is `leanprover/lean4:v4.37.1`.
3. Scan ALL 29 tracked files in `deliverable/` (excluding `.lake/`) for:
   - host/user paths (`/home/`, `shahid`, `aletheia`, `expedition`, `.gemini`, `.agents`)
   - internal IDs (`LPI-`, `SOP-`, `CS-`, `EXP-Q`, `AUDIT-`, `Track S`, `KG-`, `Co-Authored-By`)
   - model/vendor/CLI names or AI authorship fingerprints
   - `sorry`, `admit`, `axiom `, `unsafe`, `implemented_by`, `extern`, `native_decide`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler` in `.lean` files.
   Confirm **0 leaks** and **0 unsafe/cheat Lean constructs**.

### Gate 2 — Cold Snapshot Rebuild & Fresh Kernel Replay
1. Copy `deliverable/` (EXCLUDING `.lake/`) into `$HOME/.cache/aletheia-snaps/qldpc_holonomy_audit/pkg/`.
2. Inside `$HOME/.cache/aletheia-snaps/qldpc_holonomy_audit/pkg/` (using `--pool lean`), run from scratch (no cached `.olean`s!):
   - `lake build --wfail` (confirm RC=0)
   - `lake env lean AxiomAudit.lean` (confirm RC=0, inspect EVERY printed theorem & environment axiom summary -> MUST be ONLY subset of `[propext, Quot.sound]`, ZERO `Classical.choice`, ZERO `Lean.ofReduceBool`, ZERO `sorryAx`!)
   - `lake env "$HOME/.local/bin/leanchecker" --fresh QldpcHolonomy </dev/null` (confirm RC=0)
   - Also write an independent small `IndependentCheck.lean` inside `$HOME/.cache/aletheia-snaps/qldpc_holonomy_audit/pkg/` importing `QldpcHolonomy` and running `#print axioms` on EVERY major theorem named in `README.md` (`holonomy_criterion`, `minimal_obstruction`, `oneQubit_obstructed`, `obstruction_min_general`, `universal_iff_paired`, `universal_depth`, `no_degree_optimal_odd`, `bravyi_universal`, `bravyi_optimal`, `cross_linked_obstruction`, `pullback_gap`, `odd_order_gap`, `gap_family`, `z2_gap`, `z4_gap`, `klein_symmetry_breaking`, `proper_lift_iff`, `strong_lift`, `not_strong_of_parallel`, `strong_lift_iff`, `local_global_dichotomy`) to confirm EVERY ONE exists with the claimed type signature and depends only on `[propext, Quot.sound]` / `[propext]` / `[]`!

### Gate 3 — Anti-Vacuity & Mathematical Fidelity Audit (CRITICAL!)
Read the core Lean definitions in `QldpcHolonomy/Group.lean`, `Tanner.lean`, `Holonomy.lean`, `TwoBlock.lean`, `Depth.lean`, `Twin.lean`, `TwinCover.lean`, `SmallGap.lean`, `Unstructured.lean`, `Local.lean`, `Minimal.lean`, `Witness.lean`, `Summary.lean` directly and check ruthlessly for vacuity or semantic drift:
1. Does `Tanner` / `lift` / `Orth` / `Commutes` / `Proper` / `Strong` / `Depth` / `Schedulable` / `LiftSchedulable` faithfully formalize CSS stabilizer orthogonality ($H_X H_Z^\top = 0 \pmod 2$), exact CNOT schedule commutation (even number of shared-qubit CNOT pairs ordered $X$-before-$Z$ vs $Z$-before-$X$, i.e., Pauli $X$/$Z$ propagation parity!), vertex-disjointness per time slot (`Proper`), and distance-2 strong edge coloring (`Strong`)?
2. Are any hypotheses contradictory/vacuous (`Separated a b`, `CrossLinked`, `twoBlock`, `twin w`, `z2_gap`, `z4_gap`, `klein_symmetry_breaking`, `gap_family`)? Check that every hypothesis is ACTUALLY inhabited by concrete non-trivial CSS codes!
3. Check specifically: does `z4_gap` truly give an `[[8,3,2]]` CSS code (verify $n=8, k=3, d=2$ independently in Python!) whose base has depth 4 and whose lift has NO schedule of depth $\le 4$ (even unstructured)? Does `klein_symmetry_breaking` truly have an unstructured depth-4 commuting schedule over $\mathbb{Z}_2 \times \mathbb{Z}_2$ while having NO pulled-back depth-4 commuting schedule? Does `gap_family` truly work for every even $w$ over $\mathbb{Z}_{w^2+1}$?
4. Check `bravyi_optimal`: does it honestly state its scope (label schedules / pulled-back schedules of 1x1 two-block $m=n=3$ codes, NOT claiming depth 6 is impossible for arbitrary unstructured schedules)?

### Gate 4 — Independent Zero-Shared-Code Pauli Stabilizer-Circuit & Schedule Oracle
Inside `$HOME/.cache/aletheia-snaps/qldpc_holonomy_audit/`, write a brand-new standalone Python verifier from scratch (`indep_oracle.py`, zero imports from `deliverable/search/`!) that implements **explicit binary symplectic Pauli frame propagation** of CNOT gates ($X_c \mapsto X_c X_t$, $Z_t \mapsto Z_c Z_t$):
1. Verify explicitly via full circuit simulation (NOT just the parity shortcut!) that a CSS syndrome-extraction circuit reproduces all $X$- and $Z$-stabilizers without ancilla-to-ancilla $X$/$Z$ cross-leakage IFF the holonomy parity condition (`Holonomy.lean`) holds, on at least 15 distinct test codes (including the 4-qubit witness, 1-qubit parallel-edge witness, `z2_gap`, `z4_gap`, `klein_symmetry_breaking`, `twin w` for $w = 2, 4$, and Bravyi's $[[144,12,12]]$ / $m=n=3$ Gross-code two-block schedule).
2. Independently verify `z2_gap` (`[[4,0]]`), `z4_gap` (`[[8,3,2]]`: verify exact `rank(H_X)`, `rank(H_Z)`, `k = n - rank(H_X) - rank(H_Z) = 3`, exact minimum code distance `d = min(d_X, d_Z) = 2` by exhaustive search over all $2^8$ Pauli errors!), `klein_symmetry_breaking` (explicitly find an unstructured depth-4 commuting schedule AND exhaustively prove no pulled-back depth-4 schedule exists!), and `twin w` ($w=2$ over $\mathbb{Z}_5$, $w=4$ over $\mathbb{Z}_{17}$).
3. Cross-check EVERY numerical claim in `deliverable/README.md` against your independent computations -> report exact claim count checked & mismatches (must be `0`).

### Gate 5 — Deliverable Python Scripts R4 3-Mode Parity
1. Run `deliverable/search/circuit.py` (copied into snapshot dir so `deliverable/` is never touched!) and `py_compile` on all `deliverable/search/*.py` under `-I -B`, `-I -O -B`, `-I -B -W error` with `PYTHONDONTWRITEBYTECODE=1`.
2. Verify `0` bare `assert` statements in `deliverable/search/*.py` and `0` `__pycache__`/`.pyc` inside `deliverable/`.

### Gate 6 — External Writing & Prior-Art Honesty Check
1. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy/deliverable/README.md` -> confirm `0 failure(s), 0 warning(s)`.
2. Verify that `README.md` makes zero overstated novelty claims (explicitly distinguishes known prior art vs new Lean formalizations/results, clearly notes where minimality is computational vs Lean-proved, and accurately notes that `search/*.py` SAT scripts require optional `python-sat`).

### Gate 7 — Teardown & Zero-Mutation Verification
1. Delete `$HOME/.cache/aletheia-snaps/qldpc_holonomy_audit/` completely (`chmod -R u+w` + `rm -rf` + `rmdir` on empty subdir) and verify it no longer exists.
2. Re-run `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy/deliverable && sha256sum -c SHA256SUMS)` and confirm `29/29 OK`, zero mutations, zero new files.

## Output
Write your concise, evidence-backed audit report (`<= 90 lines`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy/BLINDED_AUDIT_QLDPC_HOLONOMY.md`
starting with `## VERDICT: PASS` or `## VERDICT: FAIL`, followed by a 7-gate summary table, exact independent oracle counts, any vacuity/scope findings, and any minor PR scrub notes if applicable.
