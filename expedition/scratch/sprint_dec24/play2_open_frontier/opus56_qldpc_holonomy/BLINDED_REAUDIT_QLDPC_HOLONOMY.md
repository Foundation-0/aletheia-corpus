## VERDICT: PASS

Blinded re-audit of `deliverable/` after the 5 README-only precision fixes. The directory was treated as read-only; no file inside it was created, edited or deleted.

| Gate | Result | Evidence |
| --- | --- | --- |
| 1 — Manifest & zero-leak | PASS | `sha256sum -c SHA256SUMS` → 29/29 OK. Inventory: the 29 tracked files plus `SHA256SUMS` itself, 0 strays (excl. `.lake/`). Case-insensitive scan of all 29 files for host paths, `/home/`, scratch/session paths, internal codenames, vendor/model/CLI names and `Co-Authored-By`: 0 hits. Zero `sorry`/`native_decide`/`axiom` bypasses. |
| 2 — 5 fixes + non-README byte-identity | PASS | All 5 fixes verified line-by-line against the Lean declarations (numbered list below); no new mismatch introduced. Non-README files untouched: mtimes 2026-12-28 17:04–17:44 vs `README.md` 18:00:36 and `SHA256SUMS` 18:00:47; 28/28 byte-identical to the state the prior audit verified. |
| 3 — Full claim-vs-Lean reconciliation | PASS | Every theorem name, hypothesis and numerical claim in `README.md` matched against `Depth.lean`, `TwinCover.lean`, `Local.lean`, `Summary.lean`, `Holonomy.lean`, `TwoBlock.lean`, `Minimal.lean`, `SmallGap.lean` (plus `Tanner/Twin/Witness/Unstructured/FirstRound/Group/Sums`) and the prior audit's verified oracle results: 0 mismatches. |
| 4 — External writing gate | PASS | `verify_apros_gate.py --dupes --strict deliverable/README.md` → PASS, `0 failure(s), 0 warning(s)`. |
| 5 — Zero-mutation | PASS | `SHA256SUMS` digest = `c95c1babd7b141626cabf71d47b6fa490c9a787305a9f296108972148bbc8d41`, exact match. All re-audit operations read-only; no post-fix mtimes, no `__pycache__`/`.pyc`. |

Fix-by-fix confirmation (Lean ⇔ README):

1. `cross_linked_obstruction` takes `(hD0 : 0 < D)`; `pullback_gap` and `odd_order_gap` each take `(hw : 0 < w)`. README lines 61–63 now state `D > 0` and `w > 0` in all three rows.
2. `twin_two_iff` takes `(hs : Separated a b)`; README line 68 now states `Separated a b`, and its colouring condition matches `TwoColouring` verbatim (`g·a₀ ≠ g·a₁`, `g·b₀ ≠ g·b₁` for all g).
3. `not_strong_of_parallel` concludes `¬ (T.lift v).Strong (pull G τ)` for every τ from `SameCheck e d`, `qub e = qub d`, `v e ≠ v d`; README line 76 scopes it exactly to pulled-back schedules and parallel base edges with different voltages, with line 79 drawing the correct protograph corollary.
4. README line 99 now carries Li et al.'s distinct-products hypothesis for the unrestricted depth-7 theorem (nine distinct products; depth-6 circuits when products collide) and line 101 scopes `bravyi_optimal` to label schedules of the 1×1 two-block construction with m = n = 3.
5. README line 105 credits `m + n + (m*n mod 2)` as also following from Nguyen et al.'s upper bound plus Li et al.'s odd-product label obstruction, and line 16 clarifies that the circuit reading of `Commutes` requires `Proper`, with `Schedulable`/`LiftSchedulable` enforcing collision freedom and parity and `Orth` reducing multiplicities mod 2.

Residual mismatches: none. Numerical claims ([[8,4,2]], [[4,0]], [[8,3,2]], [[144,12,12]], depth `m + 2⌈n/2⌉`, 48,000 paired schedules, 11 circuit examples, 8-gate minimality, `z2gap.py` encoding zero logical qubits) all agree with the Lean statements and the independently verified oracle.
