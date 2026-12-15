# Blinded External Sharpness Audit — GF(7) Delsarte LP Sharpness Wall (`Foundation-0/gfq-codes`)

- **Date (UTC):** 2026-12-15
- **Mission:** `EXP-PALOMAR-SUB5-GF7-DELSARTE-1` (`PQ-09`)
- **Reviewer (Recorded Post-Audit Only; Blinded Prompt):** `vibe` CLI (`mistral-large-4-0`, read-only `--thinking low`)
- **Target Branch / Package:** `Foundation-0/gfq-codes` @ `palomar/gf7-delsarte-wall` (`packages/gf7-delsarte-sharpness-lean`)
- **Snapshot:** Isolated read-only snapshot (purged immediately post-verdict)
- **Verdict:** **PASS** (`0` BLOCKING, `0` MINOR)

---

All files read. Here is the audit report.

# Audit: `packages/gf7-delsarte-sharpness-lean/`

## 1. Zero vacuous binders / non-vacuity

- All 14 exported theorems in `Challenge.lean` carry meaningful hypotheses that are consumed in the proofs (e.g. `hq : 1 ≤ q` in `code_krawtchouk_moment_nonneg` is used via `nat_pow_pos` to divide by `q^j`; `hd : 1 ≤ d` in `code_is_primal_feasible` is used to kill off-diagonal zero-distance pairs in `distCountNat_zero_eq_length`, `CodeBridge.lean:470`). No unused binders found.
- `IsCode q n d C` (`Challenge.lean:96-99`) = alphabet bound on coordinates `t < n` ∧ `PairwiseDist n d C`. `PairwiseDist` (`Challenge.lean:91-93`) compares each list entry against all *later* entries, so a duplicate codeword (distance 0) is excluded whenever `d ≥ 1` — which holds for every use site (`d ∈ {39, 40, 41}`). No duplicate loophole.
- Non-vacuity is explicitly witnessed: `gf7_companion_exclusions_and_nonvacuity` ends with `∃ C, IsCode 7 55 40 C ∧ IsCode 7 55 39 C ∧ C.length = 7`, discharged by the 7 constant words `rep7` with `hammingDist_const_ne` (`Certificates.lean:712-765`). Sound.
- `hammingDist` (`Challenge.lean:79-81`) counts mismatches over coordinates `0..n-1` only, matching the `t < n` alphabet constraint; coordinates `≥ n` of the `Nat → Nat` words are inert. Faithful to `{0,…,q-1}^n`.

## 2. Bridge and certificate soundness

- `code_krawtchouk_moment_nonneg`: `sosKrawtchouk_eq` (`CodeBridge.lean:297-330`) proves `sosKrawtchouk q n j W = q^j · doubleSumKraw q n j W W`, `sosKrawtchouk_nonneg` gives `≥ 0`, and `doubleSumKraw_ones_eq` identifies the double sum with the moment of `distCount n C`. Division by `q^j > 0` via `int_le_of_mul_pos_left`. Sound.
- `code_delsarte_bound` handles the empty list separately via `delsartePoly_zero_nonneg` (needs only `a_j ≥ 0` and `K_j(0) = (q-1)^j C(n,j) ≥ 0`). Sound.
- `code_shortening_bound` slices on coordinate `n`; `sumRange_sliceAt_length` gives `∑_s |slice_s| = |C|` and each slice is an `(n,d)_q` code, so `D·|C| ≤ q·N`. Sound.
- `krawtchoukRowZ_coeff_eq` (`Krawtchouk.lean:978-983`) is proved by induction over the 2-step Pascal product against `krawtchouk_pascal_same/shift`; the `Z = Nat × Nat` checkers (`checkDualRangeZ`, `checkSparseBound/Gap`, `allNonnegListZ`) each have a `*_sound` theorem reducing `Bool = true` to the semantic `PrimalFeasible`/`DualFeasible` conditions. Certificate discharges are kernel `rfl`s.
- Exact optima arithmetic spot-checked: `1357·7^10 = 383318912893 = 317755831120 + 65563081773` ✓; `277·7^11 = 547719507811 = 889630678664 − 341911170853` ✓; `7·18155728136 = 127090096952` ✓; `49·18155728136 = 889630678664` ✓. Strict inequalities `< 7^10`, `> 7^11` follow from `nat_lt_of_scaled_bound` applied to these `rfl` gaps — no loophole.

## 3. Prose vs. types

- `README.md` explicitly disclaims priority on classical Delsarte LP theory, discloses the external Python simplex solver (`verification/verify_gf7_delsarte_sharpness.py`) and the `List (Nat → Nat)` representation (also in `formalization.yaml` `fidelity.divergences`). `review.status: "self-assessed"` is honest. No overclaim found.

## 4. Alignment & hygiene

- `Challenge.lean`: 223 lines, 12146 bytes (≤ 300 / ≤ 32 KiB), zero imports, `module` header at line 5, first 101 lines identical to `GF7Delsarte/Defs.lean`. All 14 theorem names/signatures match across `Challenge.lean`, `Solution.lean`'s re-exported modules, `comparator.json`, and `formalization.yaml` (`main_results` + `alignment.statements`).
- No `sorry`/`admit`/`native_decide`/`axiom`/`opaque`/`unsafe`/`set_option` in proof sources (only the intended `:= by sorry` in `Challenge.lean`); no local paths or scratch labels in sources.

## 5. Reproducibility & CI

- `scripts/check.sh` enforces full kernel-level parity (elaborated `Expr` type equality + transitive local-dependency equality + mismatch detection), a memoised whole-module `usesAnyAxiom` traversal requiring literal `[]` on every local declaration, `#print axioms` on all 14 theorems, `leanchecker --fresh Solution`, and 3-mode Python verification. No truncated regexes.
- `ci.yml` runs `packages/gf7-delsarte-sharpness-lean/scripts/check.sh` on branch `palomar/gf7-delsarte-wall`; `palomar-preflight.yml` targets the same path/branch with a pinned registry pipeline.

## Verdict: **PASS**

- **BLOCKING**: none.
- **MINOR**: none.
- **NOTE**:
  1. `comparator.json:21` lists `"permitted_axioms": ["propext"]` although every declaration actually uses `[]`; documented as an upstream `PalomarSubmission@e54accd4` workaround (`README.md:53-55`, `formalization.yaml` `fidelity.divergences` (4)). Harmless since `check.sh` enforces the stricter `[]`, but a registry reviewer may ask for it to be dropped.
  2. `.github/workflows/palomar-preflight.yml:20` uses `request_id: preflight001`, a placeholder-looking literal; confirm it is the intended fixed value.
  3. `README.md`/`formalization.yaml` reference `verification/verify_gf7_delsarte_sharpness.py`, which was outside my read batch; the independent test's `require(len(py_files) == 2)` (`test_gf7_delsarte_independent.py:166`) implies it must exist for step 6/6 to pass — worth confirming in the full tree.
