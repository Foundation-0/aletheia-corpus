# Verge M3/M9 compression audit

**Basis:** I read the files directly. There was no shell, so I ran nothing. Access to the Lean toolchain source was denied, so Lean-internals claims are flagged as unverified. Node counts for item 2 are hand-derived; the same method reproduces the README's `10241/64` and `8527/36`.

**Two corrections to the premise**
- No pass rewrites proof terms. M3 is a hand-written definition bank plus a measurer, and `README.md:79` puts proof rewriting out of scope.
- `delta_k` counts nodes, not bits (`verge/ef_compression.py:497`). Coefficient bits are a separate ratio (`:500`).

## 1. Architecture map

| Pass | Location | What it does |
|---|---|---|
| M3 synthetic DAG | `verge/ef_compression.py:121-129` | `_add_node` always appends, with no interning |
| M3 baseline / factored | `verge/ef_compression.py:249-312`, `:315-378` | Frege build vs fixed bank `p1, p2, e2, Delta_2` |
| M3 bit cost | `verge/ef_compression.py:99-100`, `verge/exact.py:20-22` | Coefficient bits only; monomials and argument pointers are free |
| M3 nulls | `verge/ef_compression.py:381-437`, `:440-487` | Random and asymmetric controls |
| M3 live interning | `verge/lean_axiom_auditor.py:86-118` | Per-theorem `HashMap Expr Nat` |
| M3 live tree size | `verge/lean_axiom_auditor.py:124-192` | Reverse post-order multiplicity pass with caps |
| M3 live reuse ratio | `verge/lean_axiom_auditor.py:343-474` | Inlining DP and exact ratios |
| M9 live | `verge/lean_axiom_auditor.py:206-229`, `:273` | Dead binders, `collectAxioms` |
| M9 synthetic | `verge/reverse_math.py:25-45`, `:48-74` | Chain checker, footprint, drop-one |
| DI-1 gate | `verge/lean_axiom_auditor.py:495-512`; spec `lean/VergeCore/ReverseMath.lean:94-95` | Axiom-inflation guard |
| Harnesses | `verge/cli.py:25`, `verge/lean_axiom_auditor.py:734`, `.github/workflows/ci.yml:54-77` | Suites, live audit, 3x parity |

`verge_phys_v2/certificates.py:170-183` clears polynomial denominators. It is a separate pipeline, not M3 or M9.

## 2. Ranked improvements

**1. Close the live DI-1 gate. Delta_K gain: none, but it blocks fake gains. Risk: low. Merge first.**
- The Lean spec requires `efTotal < baseTotal` and an axiom subset. The live gate checks only the subset (`lean_axiom_auditor.py:503`), so an empty or larger candidate is admitted.
- It compares module-wide unions (`:500-502`). If baseline theorem A uses choice, a previously pure theorem B can start using it unnoticed.
- The union covers public theorems only (`:661-665`). Taint in unreferenced private or synthesized theorems is reported but not gated.
- Cost can be hidden: only `.thmInfo` is audited (`:254-268`), and only `tv.value` is sized (`:282`). Moving a proof into a `def` makes it a one-node leaf.
- **Fix:** match theorems by name and statement digest, check axioms per theorem, and charge types plus all module-local declarations.

**2. Hash-cons `ProofDAG`. Gain: factored cost falls 12.5% at N=10. Risk: low in code, high for published numbers.**
- The "Frege DAG" emits fresh `VAR` nodes per use (`ef_compression.py:256-257`, `:288-289`), so much of the 160x is ordinary sharing, not definitions.
- Interning on `(op, args)` gives Frege `2N^3 + 8N^2 + 6N + 3N(N-1)/2 - 5` and EF `4N + 16`.

| N | Current ratio | Interned ratio | Current Delta_K | Interned Delta_K |
|---|---|---|---|---|
| 10 | 10241/64 = 160.0x | 2990/56 = 53.4x | 10177 | 2934 |
| 12 | 17054/72 = 236.9x | 4873/64 = 76.1x | 16982 | 4809 |

- The 10x kill gate (`:504`) still passes. The headline drops, but the remainder is attributable to definitions.
- In the same change, charge opcode, pointer and literal bits. `DEF_REF` currently re-charges the whole polynomial (`:175`).

**3. Library-wide interner plus closed-subterm factoring. Gain: potentially the largest real one, unmeasured. Risk: medium.**
- Each theorem starts with an empty table (`lean_axiom_auditor.py:132-137`), so subterms repeated across theorems are paid for each time.
- `stripMData` removes only outer metadata (`:58-60`, `:88`). Nested metadata stays in the parent key and probably splits equal nodes.
- **Fix:** key on `(constructor, child ids, payload)` in one shared table, ignoring binder names. Do not beta-normalize keys, since that can blow up terms.
- For a closed subterm of size `s` in `k` theorems, gain is `(k-1)s - k - c_def`. Pick greedily, recompute after each pick, and emit kernel-checked auxiliary theorems.
- The reuse ratio inlines a full copy per call site (`:363-367`), so 160.882x is not a shared-DAG baseline. Report a shared-closure ratio beside it.
- That formula also undercounts by `cnt - 1` per lemma, because the constant is one DAG node with `cnt` incoming edges.

**4. Make the synthetic oracles falsifiable. Gain: none directly. Risk: low to medium.**
- `check_proof_term` never checks that a step instantiates its axiom (`reverse_math.py:36-42`). `0 = 1` labeled `ADD_COMM` passes.
- Drop-one sharpness therefore holds by construction. P3's `ADD_COMM` step (`:152`) actually refactors squares.
- The S_N check tests one transposition (`ef_compression.py:343-348`), so `x0 + x1` passes at N=3. The current bank is truly symmetric, so this is latent.
- Both nulls set `delta_k = -k_def` by definition (`:415-417`, `:479`). They never try to use the definitions, so they cannot fail.
- **Fix:** use typed terms with axiom matching, check all adjacent transpositions, and run a real bounded factoring search on the nulls.

**Smaller findings**
- **Throughput:** the audit scans every imported constant (`lean_axiom_auditor.py:253`). Iterate target-module data instead (API unverified).
- **CI cost:** the live test launches the Lean audit 11 times, or 33 across the parity runs. Emit several cap configurations per launch.
- **Dead binders:** liveness is single-pass (`:212-213`), so a value used only by a dead hypothesis looks live. Iterate to a fixpoint.
- **Deep chains:** the recursive DP (`:356-386`) can hit Python's recursion limit. Use an iterative topological order.
- **CI diagnostics:** `verify-physics-conservation-braid.yml:76` reads a missing key, `unused_hypotheses`. The job still fails, but with a `KeyError`.

## 3. Required before merge

| Item | Invariants and tests |
|---|---|
| 1 | Reject fixtures: empty candidate, changed statement, larger candidate, B newly using choice, tainted unused private theorem, proof moved to a `def`. The digest must cover local definition bodies. Admit one truly smaller, pure candidate. |
| 2 | No duplicate `(op, args)` keys; interned and raw builds give identical target polynomials; counts match both formulas on the full N grid, recomputed in `tests/test_verge_independent.py`. Bump the schema and update `README.md:25` and `docs/PREREGISTRATION.md:87`. |
| 3 | Fixtures for nested metadata, binder renaming, distinct universe levels and loose bound variables. Library nodes at most the per-theorem sum; result independent of theorem order. After factoring: same statements, per-theorem axiom subset, strict total decrease, `leanchecker --fresh` passes. |
| 4 | Reject `0 = 1`, one mislabeled step per axiom, and `x0 + x1` at N=3. A planted factorable null must yield positive Delta_K, proving the control can fail. |
| All | Existing 3x byte-identical runs, `65/65` empty axiom lines, and all current adversarial fixtures stay green. |

**Merge order:** 1, 2, 4, then 3. Automated factoring should not land until the gate and cost model can reject a bad result.
