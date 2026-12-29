# QldpcHolonomy report (2026-12-28)

Package: `deliverable/` (Lean 4.37.1, `Init` only, `"packages": []`, 15 library modules plus root). No PR, issue or push was made.

## Answer on Theorem D
The forced depth gap is real, for pulled-back schedules and, in some cases, for all schedules.
- **Smallest witness (`z2_gap`, Lean):** 8 CNOTs over Z2, H_X = [1|1], H_Z = [[1+x|1+x],[1|1]]. Base depth 4 = max degree. Lift needs 5 for any schedule. The lift is [[4,0]].
- **With logical qubits (`z4_gap`, Lean):** 8 CNOTs over Z4, H_X = [1+x|1+x], H_Z = [1+x²|1+x²]. Base depth 4, lift [[8,3,2]] needs 5 for any schedule.
- **Symmetry breaking (`klein_symmetry_breaking`, Lean):** over Z2×Z2 the lift has depth 4, but no pulled-back schedule does.
- **Infinite family (`gap_family`, Lean):** every even w, group Z_{w²+1}: base 2w, lift 2w+1 for any schedule.
- **No smaller case:** exhaustive search over all bases with ≤ 7 CNOTs, all groups at once, found no gap. This minimality is computational, not Lean.

## Main signatures (G any finite group, T any finite Tanner graph)
- A `holonomy_criterion : ((T.lift v).Orth ∧ (T.lift v).Commutes (pull G τ)) ↔ ∀ x z k, T.fibre v x z k % 2 = 0 ∧ T.fibreX v τ x z k % 2 = 0`
- B `minimal_obstruction :` the four-qubit witness is `Obstructed … 4`, and any obstruction with `T.Simple` has `4 ≤ T.overlap x z ∧ 8 ≤ T.elems.length ∧ depth ≥ 4 ∧ 2 ≤ |G|`
- B `oneQubit_obstructed` (4 CNOTs, parallel edges), `obstruction_min_general : 4 ≤ T.elems.length ∧ 2 ≤ |G|`
- C `universal_iff_paired (hN : N + 1 = m * n) τ : (Paired τ ↔ ∀ G a b, (twoBlock a b).Commutes (pull G τ)) ∧ (Paired τ ↔ (twoBlock (testA N m) (testB N m n)).Commutes (pull (Cyc N) τ))`
- C `universal_depth m n D : (∃ τ, LabProper τ ∧ Depth τ D ∧ Paired τ) ↔ m + n + m * n % 2 ≤ D`
- C `no_degree_optimal_odd`: mn odd ⇒ no label schedule of depth m+n commutes, for any group; `bravyi_universal`, `bravyi_optimal`: depth-7 cycle is paired and 7 is least for label schedules (so depth 6 is impossible for them)
- D `cross_linked_obstruction (hx : T.checkDeg true x = D) (hz : T.checkDeg false z = D) (hl : CrossLinked T v x z) (hp : T.Proper τ) (hD : Depth τ D) : ¬ (T.lift v).Commutes (pull G τ)` (0 < D)
- D `pullback_gap (hs : Separated a b) : ((twin w).Schedulable (2*w) ↔ w % 2 = 0) ∧ Orth ∧ all degrees 2*w ∧ ∀ D, LiftSchedulable (twin w) (twinVolt a b) D ↔ 2*w+1 ≤ D`; `odd_order_gap`: same bound for all schedules if |G| is odd
- E `proper_lift_iff : (T.lift v).Proper (pull G τ) ↔ T.Proper τ`; `strong_lift (hs : T.Simple) : T.Strong τ → (T.lift v).Strong (pull G τ)`

## Corrections to the brief
- Crosstalk-free colouring does **not** lift unconditionally. With parallel base edges of different voltage it never lifts (`not_strong_of_parallel`). It does lift when the base has no parallel edges.
- "Smallest" in B depends on parallel edges: 8 CNOTs without them, 4 with them.
- Theorem C covers 1×1 two-block codes (all finite groups), not lifted products of larger matrices.
- Commutation is the parity condition. A Python Pauli simulation agrees on 11 circuits; there is no circuit semantics in Lean.

## Prior art
- **N0:** lifting test in orbit language and the B four-qubit example (arXiv:2609.40319); pairing as a sufficient condition and its sandwich schedule (arXiv:2608.19917); no translation-invariant depth-(m+n) schedule for mn odd, and depth 7 for BB codes (arXiv:2509.26494); depth-7 cycle (Bravyi et al. 2024, seen only through later papers); proper colouring lifts.
- **N1:** A for every finite group in Lean; minimality in B; necessity of pairing via one cyclic test group; exact depth for all m, n; crosstalk criterion with parallel edges.
- **N1/N2, no match found in a limited search:** cross-link lemma, infinite family, Z2/Z4 witnesses, 2-colouring criterion. Not claimed as first.
- Not read: Tremblay–Delfosse–Beverland, Delfosse–Beverland, Gehér et al.

## Verification
- `lake build --wfail`: RC=0, "Build completed successfully (35 jobs)."
- `lake env lean AxiomAudit.lean`: RC=0. Audit line: "496 constants (313 theorems) in 16 modules; axioms used: [Quot.sound, propext]". All 41 printed main theorems depend only on `[propext, Quot.sound]`, except `first_round_odd` on `[propext]`. Zero `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`.
- `lake env "$HOME/.local/bin/leanchecker" --fresh QldpcHolonomy </dev/null`: RC=0, no output.
- Sorry scan `rg -n "\b(sorry|admit|axiom)\b" QldpcHolonomy QldpcHolonomy.lean AxiomAudit.lean`: 0 `sorry`, 0 `admit`, 0 `axiom` declarations (the word "axiom" occurs only in audit log strings and two comments).
- Lean counts: 17 `.lean` files (15 modules in `QldpcHolonomy/` plus `QldpcHolonomy.lean` plus `AxiomAudit.lean`), 3378 lines total. Source declarations: 204 `theorem`, 73 `def`, 4 `instance`, 2 `structure`, 1 `inductive`.
- Python: all 8 files in `search/` compile with RC=0 (`python3 -I -B -m py_compile`, bytecode removed after). Bare `assert`s in `circuit.py` and `paired.py` were replaced with explicit `raise AssertionError` checks, and each script importing a local module gained a two-line path bootstrap so it runs under `-I`. `search/circuit.py` then ran with RC=0 under each of `-I -B`, `-I -O -B`, and `-I -B -W error` (with `PYTHONDONTWRITEBYTECODE=1`), producing identical output: 11 examples, including "B four-qubit bad lift: [[n,k,d]]=(8, 4, 2) CSS=True depth=4 contaminated X/Z pairs=4/4" and "D twin w=2 Z4 depth-5 zip: [[n,k,d]]=(8, 3, 2) CSS=True depth=5 contaminated X/Z pairs=0/16". Zero `__pycache__` directories or `.pyc` files remain in `deliverable/`. The SAT-based scripts (`paired.py`, `colouring.py`, `gross.py`, `minimal.py`, `z2gap.py`, via `holo.py`) compile but were not run here because the `python-sat` package is not installed in this environment.
- Prose gate: `verify_apros_gate.py --dupes --strict deliverable/README.md` reports "0 failure(s), 0 warning(s)" (RC=0). `README.md` contained no receipts placeholder, so it was left unchanged.
- Leak scan over all 29 tracked files in `deliverable/` (excluding `.lake/`): 0 hits for local paths, names, internal identifiers, or vendor and model names.
- `deliverable/SHA256SUMS`: 29 entries covering every file except `.lake/**` and `SHA256SUMS` itself, sorted with `LC_ALL=C`. `sha256sum -c SHA256SUMS` reports 29/29 OK, RC=0, with no strays. SHA-256 of `SHA256SUMS` itself: `b0cb9e5f5b75af3ad2ed16016f41fcb7dadfedfd5930e88b6358d4ab560e2041`.
