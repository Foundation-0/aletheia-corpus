# VERDICT: FAIL

| Gate | Result | Evidence |
|---|---|---|
| 1. Integrity and self-containment | PASS | 31/31 SHA-256 matches. Manifest sorted, unique and self-excluding. Zero strays or caches. Lean 4.37.1 verified. Zero external packages and forbidden Lean constructs. |
| 2. Fresh Lean and axiom audit | PASS | Guarded build, `AxiomAudit.lean` and `leanchecker --fresh QldpcHook` each returned 0. The axiom audit checked 1,105 kernel constants and 629 theorems, including 394 outside Base. Only `propext` and `Quot.sound` occurred. |
| 3. Anti-vacuity and statement alignment | **FAIL** | The key statements use substantive circuit, graph, group and fault predicates. Several README claims omit hypotheses or describe a broader result than the Lean statement. |
| 4. Independent Python oracle | PASS | All five requested cases verified independently. The shipped oracle returned 0 with zero failures in each of `-I -B`, `-I -O -B` and `-I -B -W error`. AST found zero bare asserts. |
| 5. Hygiene | PASS | Scanned all 32 files including the checksum manifest. Zero host-path, username, internal-ID or credential-pattern matches. Zero relative Markdown links. |
| 6. Prose | PASS | `verify_apros_gate.py --dupes --strict deliverable/README.md` returned 0 with zero failures and zero warnings. |
| 7. Post-audit cleanliness | PASS | Removed `.lake/` and the temporary oracle, solver and scanner. Final SHA-256 check returned 31/31 OK with zero strays, symlinks or cache directories. |

## Blocking defects

File references below are relative to `deliverable/`.

- `README.md:24`, `README.md:86` and `README.md:87` omit square pairing or square-freeness and properness. See `QldpcHook/Averaging.lean:452` and `QldpcHook/Bicycle.lean:90`. A proper commuting depth-6 schedule over ℤ₄ with three terms per block has a block-ordered X-check, violating the stated depth-8 bound.

- `README.md:97` omits square-freeness, properness and commutation from `QldpcHook/Bicycle.lean:137`. Over ℤ₂ with both polynomials equal to 1 + x, the proper commuting depth-4 schedule `10/23 32/10 32/10 10/23` has no mixed suffix at X₀. The entries are left/right round pairs by label for X₀, X₁, Z₀ and Z₁.

- `README.md:14`, `README.md:63` and `README.md:70` generalize exact hook support to multigraphs. Two future CNOTs from the same ancilla to the same qubit cancel. `QldpcHook/Hook.lean:24` uses parity and `QldpcHook/Hook.lean:60` requires `T.Simple`. `README.md:12` likewise needs gate-path multiplicity on multigraphs. See `QldpcHook/Base/Tanner.lean:30` and `QldpcHook/Base/Tanner.lean:47`.

- `README.md:68` describes absence of X propagation. `QldpcHook/Circuit.lean:297` tests zero final transfer, which permits intermediate transfers that cancel. `README.md:69` omits properness and the parity test for each X/Z check pair. See `QldpcHook/Circuit.lean:305`.

- `README.md:72` gives the hook bound with check weight under an all-Tanner-graphs scope. `QldpcHook/Hook.lean:249` and `QldpcHook/Hook.lean:286` assume CSS orthogonality and bound incident gate count. With parallel edges that count can exceed Pauli check weight.

- `README.md:18`, `README.md:75`, `README.md:83` and `README.md:84` omit the positive row counts required at `QldpcHook/Averaging.lean:355` and `QldpcHook/Averaging.lean:382`. A zero-by-zero input leaves no gates, so depth zero is possible even with positive row weight in the other input. `README.md:130` discloses the colouring premise.

- `README.md:80` omits `LabProper` from `QldpcHook/LiftedProduct.lean:362`. Putting all gates in one round satisfies pairing and can still collide. `README.md:81` and `README.md:82` likewise omit regularity, pairing and properness from `QldpcHook/Averaging.lean:276` and `QldpcHook/Averaging.lean:318`.

- `README.md:88` gives the generalized bicycle case without the abelian and distinct-product hypotheses of `QldpcHook/Bicycle.lean:57`. The ℤ₄ example shows why distinct products matter.

## Verification details

- `AxiomAudit.lean:16` through `AxiomAudit.lean:34` visits all imported library constants, including private declarations, and rejects dependencies outside the allowlist. The standalone driver is outside that import scope.

- All 34 Lean names in the 30 README table rows occur among the 46 printed checks. All ten Base files match the earlier sources apart from imports.

- The temporary oracle used permutation group tables, Z3 schedule search, GF₂ elimination and gate-by-gate binary Pauli propagation. It found depth-4 witnesses in A₄ and D₄ and zero global characters sending both chosen generators to 1. The ℤ₅ twin had data distance 2 and effective distances 1 and 2 at depths 5 and 6, in both Pauli sectors.

- The non-Abelian S₃ lifted product with weights 1 and 3 was unsatisfiable at depth 4 with independent rounds per gate and satisfiable at depth 5. The gross witness used 864 CNOTs in 7 rounds with 144 data qubits and 12 logical qubits. The ℤ₄ repeated-product witness used 48 CNOTs in 6 rounds.

- For the ℤ₄ counterexample, the zero-based left/right round triples by label are `012/345 342/105 012/435 432/105 105/243 543/012 105/234 534/012` for X₀ to X₃, then Z₀ to Z₃. The labels 0, 1, 2 shift the group index by addition on X and subtraction on Z.

- Li et al. prove the distinct-product 3+3 optimum, including the gross code, and give repeated-product depth-6 examples and an odd-component obstruction. This covers abelian two-block 3+3 codes beyond the bivariate family named at `README.md:102`. [Li et al., §§III–IV](https://arxiv.org/html/2509.26494v5)

- Bravyi et al. give the gross code parameters and seven-layer construction. [Bravyi et al.](https://www.nature.com/articles/s41586-024-07107-7)

- The cited prior work on lifted-product bounds and schedule compilation matches the README descriptions. [Nguyen et al.](https://arxiv.org/html/2608.19917v2) · [Durazo Rocha et al.](https://arxiv.org/abs/2609.40319)

- The cited effective-distance and circuit-distance claims were checked against the papers. [Manes and Claes](https://arxiv.org/html/2308.15520v2) · [Tan and Stambler](https://arxiv.org/html/2409.02193v2) · [Cheng et al.](https://arxiv.org/html/2611.08247v1) · [Strikis et al.](https://arxiv.org/html/2603.05481v1)
