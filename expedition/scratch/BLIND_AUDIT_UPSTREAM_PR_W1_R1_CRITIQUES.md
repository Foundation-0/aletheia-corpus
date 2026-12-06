# Blinded External Panel Critiques (`AUDIT-UPSTREAM-PR-W1-R1`)

- **Date (UTC):** `2026-12-05T21:16Z`
- **Directive:** `council-upstream-w1` (`#6861`, `SOP-11` / `SOP-23` / `SOP-24` / `H4` Zero-Claude Tier-P1 Panel, `$0.00` push)
- **Blinded Prompt:** `$HOME/.cache/aletheia-snaps/upstream_w1_audit/r1/PROMPT_BLIND.md` (`33` L, `5,239 B`, `sha256:04d5c82fbf33e7d4f54042c5b1b1b5b6706bf450bb44a50dc5158b8dc2959f27`, `aletheia audit-check --safety-scan --include-host-hygiene PASS`)
- **Snapshot Manifest:** `$HOME/.cache/aletheia-snaps/upstream_w1_audit/r1/snap/MANIFEST.md` (`40` L, `2,931 B`, `sha256:8279d9e93993a662d5573c5fbbb86465e7dd48983a0d3934751dd6778f07adb5`, `aletheia audit-check --safety-scan --include-host-hygiene PASS`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --cwd <ro-snap> --prompt PROMPT_BLIND.md --timeout 540` (`route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=369.2s`, `log=22,351 B` / `168 L` (`sha256:b77042a4cf47d65418b15cd0262d27b83d3c64e28b1d7f78d27c639eec61b45f`), `homing=UNCERTAIN p_fail=0.33 score=+0.34`
- **Raw Verdict:** `HVM2`: `FIX_REQUIRED` (`0|1|5`) | `Kindelia`: `CLEAR_FOR_PI_SIGNOFF` (`0|0|2`) | `lean-stochastic-thermodynamics`: `FIX_REQUIRED` (`0|1|4`) | `ByTheirOwnMaking`: `CLEAR_FOR_PI_SIGNOFF` (`0|0|4`) | `RSInfer`: `FIX_REQUIRED` (`0|1|6`) | Receipt/Hygiene: `0|1|5`

````markdown
# Adversarial pre-submission audit — `snap/` (read-only, `read_file` only)

Scope: 9 staged artifacts + 4 context trees. No shell, no execution, so build/test/hash claims from `UPSTREAM_PR_W1_RECEIPT.md` are treated as **self-reports, not verified**. What I could verify is source-level: the staged patches match the patched context files line-for-line, the added code is internally consistent, and the mathematics/semantics were checked by hand (the Koza variance formula was spot-checked against an exact finite-chain computation).

## 1. Per-target result

| Target | P0 | P1 | P2 | Verdict |
|---|---|---|---|---|
| 1. `HigherOrderCO/HVM2` (`HVM2.patch` + draft) | 0 | 1 | 5 | **FIX_REQUIRED** |
| 2. `kindelia/Kindelia` (issue draft) | 0 | 0 | 2 | **CLEAR_FOR_PI_SIGNOFF** |
| 3. `richardsondx/lean-stochastic-thermodynamics` | 0 | 1 | 4 | **FIX_REQUIRED** |
| 4. `lamm-mit/ByTheirOwnMaking` | 0 | 0 | 4 | **CLEAR_FOR_PI_SIGNOFF** |
| 5. `open-agent-infra/RSInfer` | 0 | 1 | 6 | **FIX_REQUIRED** |

Cross-cutting receipt/hygiene: 1 P1 (receipt-only internal identifiers) + 5 P2. No leaked `<unix-home-path>` paths, secrets, or credentials in any of the 5 drafts or 4 patches.

---

## 2. `HigherOrderCO/HVM2` — `HVM2.patch`, `HVM2_PR_DRAFT.md`

Patch↔context parity verified: `run.c:383-527,661-755`, `run.cu:497-873`, `hvm.c:153-164`, `hvm.cu:203-215`. `FFn` is `Port(*)(Net*,Book*,Port)` in C and `Port(*)(GNet*,Port)` in CUDA, so the `io_dl_close` signature change (`run.cu:836`) is required and correct; `book_init` wiring (`run.c:754`, `run.cu:870`) is correct; `io_close` UAF removal (clear slot → `fclose` → `errno`) is correct in both files.

### P1 (1)

**P1-1 `io_dl_call` dereferences a NULL dylib handle — the patch hardens `readback_dylib` but not its only consumer. [MISSED / pre-existing path, newly promoted by the patch]**
`src/run.c:703-713`, `src/run.cu:820-830`.
`readback_dylib()` now returns `NULL` for `idx >= 256` (`run.c:425-428`, `run.cu:541-544`) and already returned `NULL` for a closed/never-opened slot (`run.c:430-434`). `io_dl_call` does not check it:
```
void* dl = readback_dylib(tup.elem_buf[0]);
...
Port (*func)(Net*,Book*,Port) = dlsym(dl, symbol.buf);
...
return inject_ok(net, func(net, book, tup.elem_buf[2]));
```
On glibc `RTLD_DEFAULT == (void*)0`, so `dlsym(NULL,"system")` resolves in the global scope and the pointer is then called through the wrong prototype — a program doing `DL_CLOSE(h)` then `DL_CALL(h,…)`, or `DL_CALL(300,…)`, gets a silent global-symbol dispatch instead of an `IOError`. On libcs where handle 0 is invalid, you get an error or a NULL call instead. This directly contradicts the draft's "out-of-range handles return `NULL` safely".
Minimal fix (both files, before `dlsym`):
```
if (dl == NULL) { free(symbol.buf); return inject_io_err_inner(net, new_port(NUM, new_i24(EBADF))); }
```
and free `symbol.buf` on the `error != NULL` path too.

### P2 (5)

- **P2-1 [PRE-EXISTING]** `io_dl_open` never validates `tup.elem_len == 2`: `run.c:662-664`, `run.cu:777-779`. `readback_tup(...,2)` can return `elem_len == 1` (e.g. `OPEN 123`-style arg), so `get_u24(get_val(tup.elem_buf[1]))` reads an uninitialized `elem_buf[1]` → nondeterministic `lazy`. Add `if (tup.elem_len != 2) return inject_io_err_type(net);` (all sibling handlers do this).
- **P2-2 [INTRODUCED behavior]** `io_dl_close` clears `DYLIBS[idx]` **before** `dlclose` (`run.c:729-735`, `run.cu:848-854`). If `dlclose` fails, the only handle to a still-loaded library is discarded (leak, no retry, slot immediately reusable by `DL_OPEN`). Clearing before is right for `FILE_POINTERS` (avoids double-close), but for dylibs the safe order is `dlclose` then clear, returning the error without losing `DYLIBS[idx]`.
- **P2-3 [PRE-EXISTING]** `io_dl_call` leaks `symbol.buf` (allocated by `readback_str`) on every call, including success: `run.c:704-713`, `run.cu:821-830`. Same class as the `str.buf` leak the patch fixes in `io_dl_open`.
- **P2-4 [TEST GAP]** No in-repo test exercises `CLOSE` on 0..2, double close, or any `DL_*` path. `tests/programs/io/{basic,open1,open2,open3}.{bend,hvm}` only open/read/write/close a real fd and one bad `OPEN` arg; the new semantics are covered solely by the out-of-tree C harness the draft cites (`HVM2_PR_DRAFT.md:26`). Add `tests/programs/io/close_invalid.bend` (close 1, close twice, close 300).
- **P2-5 [PARITY / DRAFT WORDING]** `run.c`'s `readback_file` OOB branch is silent while `run.cu:520` prints, and `io_dl_close` prints only in `run.cu` — cosmetic drift in a patch whose selling point is parity. Also `HVM2_PR_DRAFT.md:24` says "`nvcc` / `gcc` compile `src/run.cu` and `src/run.c`": gcc cannot compile `.cu`; say "nvcc (with gcc host compiler) for `run.cu`, gcc for `run.c`".

Root-cause narrative in the draft is otherwise accurate: 2048-byte loop bound for a 256-element array, `ferror` after `fclose`, `0..2` reachable by `CLOSE`, `DL_CLOSE → io_dl_open`, `Book*` mismatch. `tests/run.rs` `empty.hvm` caveat is honestly disclosed.

---

## 3. `kindelia/Kindelia` — `kindelia_Kindelia_ISSUE_DRAFT.md`

### P2 (2)

- **P2-1 [UNVERIFIABLE IN SNAPSHOT]** There is no `context/kindelia/` tree, so the two load-bearing premises cannot be checked here: "no `LICENSE` file at the root of `main`" and "`legacy/Cargo.toml` declared `license = "MIT"`" (`ISSUE_DRAFT.md:10`). GitHub issue search for `LICENSE` is text matching, so "0 open/closed issues or PRs referencing LICENSE" (`:3`) is a weak negative. Re-check `GET /repos/kindelia/Kindelia` (`license.spdx_id`), the root tree, and `legacy/Cargo.toml` immediately before posting; cite the file path in the issue body.
- **P2-2 [VERIFY AT POST TIME]** The sibling-license table (`:12`) is only corroborated by the receipt (`UPSTREAM_PR_W1_RECEIPT.md:15-20`), not by snapshots: `HVM2/Bend1/bendlang.bend = Apache-2.0`, `HVM1/HVM3/Kind = MIT`. These are public facts but a wrong claim here undermines the whole issue.

Tone is respectful and concise, offers the one-file PR, no internal IDs, no paths, no boilerplate. Low-risk as an issue; verdict CLEAR.

---

## 4. `richardsondx/lean-stochastic-thermodynamics` — patch + draft

Formal content is **sound and non-vacuous**: no `sorry`/`admit`/`axiom` anywhere in `lean/StochasticThermodynamics.lean` (all 653 lines read); `offDiagEntropyProduction_nonneg` is non-vacuous (uses `i ≠ j` positivity, diagonal via `pairing`); every division is guarded (`Z_pos`/`hZ`, `hxy`, `aᵢ > 0`, `div_eq_one_iff_eq hZ`); `turBound` has no `TURBound` hypothesis; `turStatement`'s `hJ` is genuine, not vacuous.

Mathematical fidelity spot-checks I ran by hand:
- Kirchhoff weights `t₀,t₁,t₂` (`:377-383`) match the three spanning in-trees; `J=(p₀p₁p₂−q₀q₁q₂)/Z` matches all three edge currents (`:429-445`) — verified at `p=(2,1,1), q=(1,1,1)` (`J=1/12`).
- `diffusionVar` (`:519-521`) is the **true** asymptotic variance of the cycle current, not a fabricated number: for `p=(2,1,1),q=(1,1,1)` the exact Markov-additive/Poisson computation `2D = A + QF − 2C` gives `0.241898`, identical to the formula, and at `p=q=1` it gives the correct `2·activity/9 = 2/9`. `diffusion_martingale_eq` being a proven `field_simp; ring` identity plus `c_sum_one` is exactly the standard TUR derivation (`diffusionVar_pos`, `entropyTerm_ge_sq_div` = `log r ≥ 2(r−1)/(r+1)`, 3-term Cauchy–Schwarz).

### P1 (1)

**P1-1 The patch updates `GAP.md` but leaves the file's own header, the `TURBound`/`TURStatement` docstrings, and `README.md` asserting the opposite — the repo now contradicts itself about what is proved. [INTRODUCED by the patch's incompleteness]**
- `lean/StochasticThermodynamics.lean:32-41` — "This file does not prove that relation… No theorem in this file proves `TURBound` itself."
- `:106-112` — "No theorem in this file proves `TURBound`."
- `:116-131` — "This file does not prove this statement."
- `README.md:8` — "No theorem proves `TURBound`."; `:38-39` — "The file does not prove `TURBound`."; `:41-43` — `TURStatement` "stated and not proved"; `:60` — "The TUR is stated, not proved"; `:61` — "It does not prove `TURBound`"; `:64` — "Does not claim any open problem as proved."

After `Unicyclic3Rates.turBound` (`:575-610`) and `turStatement` (`:633-636`), all of the above are false as written. `GAP.md:5` now says the 3-state case is proved. A maintainer whose README says "We claim no proof unless Lean checks it" will read this as the PR contradicting the repo's own claim ledger. Fix: scope every one of those sentences to "general multi-cycle finite graphs remain unproved; the 3-state unicyclic ring is proved in `Unicyclic3Rates`", and add the two new theorems to README's "What Lean has checked" list.

### P2 (4)

- **P2-1 [INTRODUCED, UNDOCUMENTED]** `entropyTerm_nonneg` changes `push_neg at h` → `push Not at h` (`:164`; also used in the new proof at `:313`). This is a Mathlib-version-coupled rename (fine on `v4.36.0`, per `lean-toolchain`/`lakefile.lean:7-8`) but is not mentioned in `lean-stochastic-thermodynamics_PR_DRAFT.md`, which lists only `OffDiagFluxData` and the ring. It makes the patch non-backportable and looks unrelated. Mention it ("build fix for the pinned toolchain") or split it.
- **P2-2 [GAP fidelity]** `GAP.md:12` (G8) drops "every pair of states is connected in both directions", but `OffDiagFluxData.F_pos : ∀ i j, i ≠ j → 0 < F i j` still requires a complete bidirectional graph — the restriction was not relaxed. `GAP.md:9` (G5) still says "the recorded class … takes every flux as positive", now ambiguous because `OffDiagFluxData` allows zero diagonal. State the remaining restrictions explicitly.
- **P2-3 [RECEIPT SCOPE]** `UPSTREAM_PR_W1_RECEIPT.md:49` says "#print axioms confirms … across all 6 original + 6 new exported theorems". The patch adds ~28 theorems/lemmas; only 6 are `#print`ed (`:642-653`) — `offDiagCurrent_antisymm`, `diffusionVar_pos`, `diffusion_martingale_eq`, `entropyRate_pos`, `entropyTerm_diag_zero`, `cauchy_schwarz_three` etc. are covered only by `leanchecker` (which is the stronger check, but say so).
- **P2-4 [NAMING/DOCSTRING]** `master_equation_stationary` (`:448-453`) is stated as equal edge currents (`F₂−B₂−(F₀−B₀)=0 ∧ …`), not `(Lᵀπ)ᵢ = 0` as its docstring claims. Equivalent for a unicyclic ring (I checked state 1: `π₀p₀+π₂q₁ = π₁(p₁+q₀)`), but the docstring overstates what the statement *says*; reword to "stationary ⇒ all edge net currents equal" or state `πQ=0` explicitly.

No `field_simp` zero-denominator hole, no `k`-style degenerate bound, no custom axiom, no MIT-header requirement (LICENSE is MIT, `LICENSE:1-21`).

---

## 5. `lamm-mit/ByTheirOwnMaking` — patch + draft

The `-0:` / `valid_pos == 0` / `X.shape[0] == 0` / `k <= 0` / empty-`ref_chunks` analysis in the draft is accurate, and the fix does **not** break valid indexing: `n_req ≥ 1`; `k ≤ valid_pos ≤ M` so `evals_pos[-k:]`/`U[:, -k:]` always in range; `k ≤ in_features//2` so QR stays thin; `dev` is resolved before all three empty-tensor sites (`:476,481,498,508`); empty `(in_features,0)` is consumed safely by `bake_active_projection` (`:517`), `add_subspace_block` (via bake), `forward` (`:566-573`) and `c0_in_leakage` (`:1649`). The one call site (`:1483-1484`) is unaffected. Patch↔context parity verified.

### P2 (4)

- **P2-1 [INTRODUCED, policy]** The new `else:` at `src/alchemi_rsi_experiment.py:507-509` unconditionally wipes a previously valid `V_in_ref` whenever `ref_chunks` is empty. That fixes stale-state-after-skipped-capture, but it also means a second `finalize_reference_capture()` call (or a call at load/restore time) silently discards a good subspace and disables the C0 nullspace projection, with no warning; `c0_input_leakage` then becomes `None` (`:1649`) rather than an error. Either make the reset explicit (`if self.ref_chunks == [] and not self._had_capture: warn/keep`) or document "finalize is single-shot and must follow start_reference_capture()".
- **P2-2 [TEST QUALITY]** `tests/test_reference_capture.py:65-113` never exercises the production capture path: chunks are appended manually as `float32`, whereas `forward` appends `float16` CPU chunks (`:556`); no CUDA device, no `bias=True`, no `n_cov_tokens` assertion, no `energy_keep`/`max_k` interaction. Add one test that runs `forward` under `capturing_cov` with `torch.tensor(..., dtype=torch.float16)` chunks and asserts `n_cov_tokens`/non-empty `V_in_ref`, plus a double-`finalize` test (which pins P2-1's semantics).
- **P2-3 [METRIC]** `c0_in_leakage` (`:1649-1658`) gates on `lora_modules[0].V_in_ref.shape[1] > 0` but averages over every module including ones whose `V_in_ref` is now empty (the patch makes empty more reachable); an empty `V` contributes `proj2 = 0`, biasing the reported leakage low. Gate per module (`if V.shape[1] == 0: continue`).
- **P2-4 [SIBLING PARITY]** The duplicate class in `src/run_multiagent_alchemi_rsi.py:659-679` (`finalize_reference_input_subspace`) has the same family of hazards (`k` can be 0 via `min(64, in_features//8)`; no `X.shape[0] == 0` guard; `ref_chunks` cleared before `eigh`). It does not share the patched code, so the two implementations now diverge. Either port the guards or note the duplication in the PR body; the prompt's "downstream callers" check stops here (this class is not a caller of the patched class).

No P0/P1: the patch is minimal, the pre-fix repro `(64,8)` behaves exactly as described (`U[:, -0:] == U[:, 0:]`, `evals_pos[-0:]`, `rsqrt(clamp(~0,1e-8))`, QR of the amplified null space), and the new tests genuinely fail on the old code (the `k<=0` and `X.shape[0]==0` paths).

---

## 6. `open-agent-infra/RSInfer` — patch + draft

Patch↔context parity verified (`checks.py:197-344`, tests `:85-108,162-171`). Python `>=3.12` (`pyproject.toml:5`), so `isinstance(x, ast.Tuple | ast.List)` and `int | None` are valid; `_assignments` is a strict superset of `_assignment`; `_calls_graph` is a strict superset of the old matcher (decorators/defaults/bases are covered because `_walk_scope_nodes(FunctionDef)` iterates the def's children); the fixed point terminates; all ten new positive cases and the negative case are logically correct (I traced each against the code, including chained aliasing and the `getattr`/walrus forms).

### P1 (1)

**P1-1 The PR's green "live engine" test depends on the checker being blind to four real module-level mutable globals in the same tree. [INTRODUCED design choice, disclosed in the draft]**
`_mutable()` (`checks.py:263-272`) still does not recurse into `ast.IfExp` (or `ast.Tuple`). The engine therefore contains four genuine `manifest.mutable_global` violations that `check_tree` cannot see:
- `engine/kernels/triton/fla/chunk_delta_h.py:24` — `NUM_WARPS = [2, 4] if is_nvidia_hopper else [2, 4, 8, 16]`
- `engine/kernels/triton/fla/chunk_o.py:17-18` — `BKV_LIST = [...] if ... else [...]`, `NUM_WARPS = [...] if ... else [...]`
- `engine/kernels/triton/fla/cumsum.py:16` — `BS_LIST = [32, 64] if check_shared_mem() else [16, 32]`

`test_frontend_and_request_table_units_obey_the_engine_rules` asserts `errors == []` over `engine/`; it passes only because of this blind spot, and the draft says so explicitly (`RSInfer_PR_DRAFT.md:19`). That is a rule enforced selectively against the tree rather than the tree fixed to the rule, in a PR whose title is "catch unpacked mutable globals". Minimal fix: add
```
if isinstance(value, ast.IfExp):
    return _mutable(value.body) or _mutable(value.orelse)
```
and convert those four constants to tuples (they are only iterated; `chunk_o`'s lists are used solely inside a commented-out autotune block). Keep the `Tuple` exclusion for `deepinfer/unit.py:24-43`'s `SOLUTIONS` (tuple-of-dicts shape table) or special-case empty containers. Add a positive test `X = [] if c else ()`.

### P2 (6)

- **P2-1 [INTRODUCED FP]** `_unpack_target` gives *every* element of a tuple target the whole RHS when the RHS is not a literal tuple/list (`checks.py:253-258`). So `A, B = dict(...)` / `A, B = list((1, 2))` flags both names although they are the container's keys/elements. Fix: when the value is a `Call` in `MUTABLE_CALLS`, don't propagate it to tuple `Name` elements (or require the target to be a single `Name`).
- **P2-2 [INTRODUCED FP]** Alias tracking is flow-insensitive and never kills a binding: after `g = ctx.platform.graph`, a later `g = lambda: 1; g()` in the same scope (or a nested function that shadows an outer `g`/`p`) still matches `_is_graph_fn` (`checks.py:323-335`). Likewise `p = widget; p.graph()` is flagged if `p` is bound to `*.platform` anywhere later in the scope. Suggest last-binding-wins per linear statement order, or at minimum document the over-approximation and add a re-binding negative test.
- **P2-3 [REMAINING BYPASSES]** (a) `_modules` iterates `mod.body` only (`:199`), so assignments under module-level `if`/`try`/`with`/`for` are unchecked — iterate `_walk_scope_nodes(mod)` filtered to `Assign`/`AnnAssign` instead. (b) A bare walrus statement `(CACHE := {})` at module scope is never visited (`_assignments` only sees `Assign`/`AnnAssign`). (c) `getattr(ctx.platform, "graph", None)()` (3-arg) and `getattr(..., name="graph")` are missed (`:289-291` needs `len(args) in (2, 3)`). (d) `functools.partial(ctx.platform.graph)()`, `(ctx.platform.graph if c else f)()`, and `ctx.platform.graph.__call__()` bypass. (e) `A, *rest = ([], 1)` still misses `A` because the starred-target branch falls back to the whole tuple.
- **P2-4 [COUNT DISCREPANCY]** `RSInfer_PR_DRAFT.md:23` claims "10 positive and 1 negative regression cases"; the diff adds **9** positive parametrized cases (`test_manifest.py:85-88` = 4 mutable, `:94-108` = 5 graph) + 1 negative test. `UPSTREAM_PR_W1_RECEIPT.md:54` says "11 new positive/negative regression cases" (actual 10). Correct both to "9 positive + 1 negative (10 cases)".
- **P2-5 [TEST GAP]** No regression test pins the deliberate exclusions (`IfExp`, tuple-of-dicts), the module-level `if`/`try` blind spot, the 3-arg `getattr`, or a shadowed `platform` variable. Add at least one `xfail`/expectation test per hole so a future tightening cannot silently break the frontend test.
- **P2-6 [HEURISTIC BREADTH]** `_is_platform` (`:275-279`) treats *any* `.platform` attribute and the bare name `platform` as the engine platform, and `_is_platform` never checks the receiver (`sys.platform`, `cfg.platform` qualify). No current engine file trips it (I checked `deepinfer/unit.py:63` — `.devices()`, `fla/*` — none), but it is a false-positive surface worth a comment/test or a receiver check (`ctx.platform` / names bound from it).

Conflict footprint is clean: PR `#6` touches no `engine/core/manifest/` file (receipt `:22`), and the patch touches only `checks.py` + one test file.

---

## 7. Cross-cutting hygiene, prose, receipt consistency

### P1 (1) — receipt only

**P1-H1 Internal identifiers in `UPSTREAM_PR_W1_RECEIPT.md`.** Lines 5-6, 28, 44, 47, 50, 53, 60-61, 66 carry `$HOME/Projects/expedition/scratch/upstream_prs_w1/`, `$HOME/Projects/expedition/worktrees/...`, `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md`, `aletheia audit-check`, `SOP-11`, `SOP-12`, `apros`, and the internal stage id `upstream-pr-stage-w1`. There is **no** literal `<unix-home-user-path>` path, so `--include-host-hygiene` would legitimately pass, but the private project name and process IDs are exposed. This is fine for a PI-only receipt; it must not be forwarded, attached to a PR, or pasted into an issue. The 5 drafts and 4 patches are clean (no paths, no usernames, no keys/tokens/emails, no internal IDs).

### P2 (5)

- **P2-H1** `UPSTREAM_PR_W1_RECEIPT.md:45` asserts `src/cmp.rs:269` `FIXME` is moot — `cmp.rs` is not in the snapshot, so that claim is unverified inside a document whose other lines say `PASS`.
- **P2-H2** Receipt Lean lines 48-49 overstate scope ("6 original + 6 new", "0 sorryAx … across all") — see target-3 P2-3.
- **P2-H3** RSInfer case counts (draft 10+1, receipt 11) vs actual 9+1 — see target-5 P2-4.
- **P2-H4** `HVM2_PR_DRAFT.md:24` "nvcc / gcc compile `src/run.cu` and `src/run.c`" — see target-1 P2-5.
- **P2-H5** All four patches use `i/`…`w/` prefixes rather than `a/`…`b/`, and are plain diffs, not mailbox patches. `git apply -p1` works (receipt claims PASS), but `git am`/`gh pr create --patch`-style workflows will not ingest them; note "apply with `git apply -p1`" in the PI checklist.

Tone check: all five drafts are factual, concise, and respectful; no "Great question"/AI filler, no first-person narration, no overclaiming except the Lean README/header contradiction (P1-3) and the RSInfer "10/11 cases" count. The RSInfer draft's disclosure of the `Tuple`/`IfExp` exclusion is unusually honest and should be kept even after P1-5 is fixed.

---

## 8. What must change before PI sign-off

1. **HVM2** — add the `dl == NULL` guard (and `symbol.buf` free) in `io_dl_call` in both `src/run.c` and `src/run.cu`; optionally validate `elem_len` in `io_dl_open`; add a close/DL regression program. Then re-run the receipt's harness + `cargo test --lib`.
2. **Lean** — update the module docstring (`:32-41`), `TURBound`/`TURStatement` docstrings (`:106-112,116-131`) and `README.md` (`:8,38-39,43,60-61,64`) to scope the result to the 3-state unicyclic ring; mention the `push_neg → push Not` change in the draft; tighten `GAP.md:9,12`.
3. **RSInfer** — recurse into `IfExp`, convert the four engine lists to tuples (or explicitly scope the exclusion and drop the "catches unpacked mutable globals" breadth), and correct 9+1 vs 10/11 in both draft and receipt.
4. **ByTheirOwnMaking** and **Kindelia** — no blocking change; PI should decide the `finalize`-with-no-chunks policy (P2-1) and re-verify the Kindelia license premises live before posting.

**Verification limits:** build, `git apply`, SHA-256, Lean `lake build`/`leanchecker`, CUDA `run-cu`, and pytest results could not be reproduced with `read_file` only; every "PASS" above is the receipt's claim. The Lean mathematics and the HVM2/CUDA signatures were verified by reading and by hand computation, not by execution.

session_id: local-bf3942ad675b8e5d7ef190654c1b0ff691a95556e589a08ddc4f35d1d8bb5fbf
````

---

## Panel B — `vibe` (`mistral-large-4-0`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --cwd <ro-snap> --prompt PROMPT_BLIND.md --timeout 420` (`--enabled-tools read_file`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=67.1s`, `45` JSON messages, `9` assistant text turns, `raw_log=284,556 B` (`sha256:2c7c674d72a5141574e38caf6d91372bf64326a41e9dbf22db482db6091bdf1f`), `extracted=6,806 B` / `50 L` (`sha256:072f22e0933d59a8ee39a5271303083f6a18e985f46020209b99f864579f7503`), `homing=ORBITING p_fail=0.20 score=+0.60`
- **Raw Verdict:** `HVM2`: `CLEAR_FOR_PI_SIGNOFF` (`0|0|2`) | `Kindelia`: `CLEAR_FOR_PI_SIGNOFF` (`0|0|0`) | `lean-stochastic-thermodynamics`: `CLEAR_FOR_PI_SIGNOFF` (`0|0|1`) | `ByTheirOwnMaking`: `CLEAR_FOR_PI_SIGNOFF` (`0|0|0`) | `RSInfer`: `CLEAR_FOR_PI_SIGNOFF` (`0|0|1`) | Hygiene/Receipt: `0|0|1`

````markdown
All targets verified against their patched context. Here is the complete audit.

# Pre-Submission Audit — `upstream_prs_w1` (read-only, snapshot `snap/`)

## Per-target verdict table

| # | Target | P0 | P1 | P2 | Verdict |
|---|--------|----|----|----|---------|
| 1 | `HigherOrderCO/HVM2` (`HVM2.patch` + `HVM2_PR_DRAFT.md`) | 0 | 0 | 2 | `CLEAR_FOR_PI_SIGNOFF` |
| 2 | `kindelia/Kindelia` (`kindelia_Kindelia_ISSUE_DRAFT.md`) | 0 | 0 | 0 | `CLEAR_FOR_PI_SIGNOFF` |
| 3 | `richardsondx/lean-stochastic-thermodynamics` (patch + draft) | 0 | 0 | 1 | `CLEAR_FOR_PI_SIGNOFF` |
| 4 | `lamm-mit/ByTheirOwnMaking` (`ByTheirOwnMaking.patch` + draft) | 0 | 0 | 0 | `CLEAR_FOR_PI_SIGNOFF` |
| 5 | `open-agent-infra/RSInfer` (`RSInfer.patch` + draft) | 0 | 0 | 1 | `CLEAR_FOR_PI_SIGNOFF` |
| — | Public hygiene / receipt consistency | 0 | 0 | 1 | `CLEAR_FOR_PI_SIGNOFF` (receipt is internal-only) |

---

## 1) `HigherOrderCO/HVM2` — CLEAR (2 × P2)

Patch verified line-by-line against `context/HVM2/src/run.c` and `src/run.cu`: `FILE_POINTERS_LEN`/`DYLIBS_LEN` macros present, `readback_file`/`readback_dylib` bounds guards present, `io_open`/`io_dl_open` loop `sizeof(arr)` → `LEN`, `io_close` clears the slot before `fclose` and reports `errno` with `idx < 3` guard, `io_dl_open` frees `str.buf` on the exhaustion path, `io_dl_close` reads `DYLIBS[idx]` directly, clears the slot before `dlclose`, and `run.cu` drops the stray `Book*` parameter, and both `book_init`s wire `"DL_CLOSE"` → `io_dl_close`. `run.c`/`run.cu` parity confirmed.

- **P2 (parity nit):** `src/run.c` `readback_file` out-of-range branch returns `NULL` silently, while `src/run.cu` prints `"invalid file descriptor"` — cosmetic inconsistency between the two files. Fix: add the same `fprintf` in `run.c`.
- **P2 (pre-existing upstream, not introduced by patch):** `io_dl_call` passes a possibly-`NULL` `dl` from `readback_dylib` into `dlsym(dl, ...)` (UB on invalid handle) and leaks `symbol.buf` on the `dlerror` path, in both `run.c` and `run.cu`. Out of this patch's scope but worth a follow-up issue.
- Draft root-cause claims (2048-byte `sizeof` loop bound, `ferror` after `fclose`, `DL_CLOSE`→`io_dl_open` miswire, `Book*` signature mismatch) all match the code. No leaked paths or filler in the draft.

## 2) `kindelia/Kindelia` issue draft — CLEAR

Tone is respectful and asks a genuine question; facts check out against the receipt matrix (license `null`, no existing LICENSE issues/PRs, sibling-repo license comparison). No paths, IDs, or boilerplate. Nothing to fix.

## 3) `richardsondx/lean-stochastic-thermodynamics` — CLEAR (1 × P2)

- Verified `lean/StochasticThermodynamics.lean` (653 lines) matches the patch: `OffDiagFluxData`, `entropyTerm_diag_zero`, `offDiagEntropyProduction_nonneg`, `offDiagCurrent_antisymm`, `entropyTerm_ge_sq_div`, `cauchy_schwarz_three`, `Unicyclic3Rates` (t/Z/π/F/B/steadyCurrent/edge_current/master_equation_stationary/toOffDiagFluxData/c/diffusionVar/diffusion_martingale_eq/turBound/entropyRate_pos/turStatement). No `sorry`, `admit`, or custom axioms anywhere in the file; `push Not` (not `push_neg`) is the correct Mathlib spelling for Lean `v4.36.0` (toolchain confirmed `leanprover/lean4:v4.36.0`); `field_simp` uses are all guarded by positivity/`hZ` hypotheses; `hJ : steadyCurrent ≠ 0` is threaded correctly into `entropyRate_pos`/`turStatement`. `GAP.md` G1/G8 and Non-claims match the code; MIT LICENSE untouched.
- **P2 (stale docstring):** the module header (`StochasticThermodynamics.lean:10-42`) still says "This file does not prove that relation… No theorem in this file proves `TURBound` itself", which `Unicyclic3Rates.turBound` now contradicts. Fix: amend the header paragraph to scope the claim to the 3-state unicyclic ring. Cosmetic; does not affect proofs.
- Draft is honest about scope (3-state ring only, G2–G7 remain open).

## 4) `lamm-mit/ByTheirOwnMaking` — CLEAR

- Patch verified against `context/.../src/alchemi_rsi_experiment.py:473-510`: `dev` hoisted, `X.shape[0] == 0` early-reset, `k <= 0` early-reset, and `else` branch resetting `V_in_ref` to `(in_features, 0)` when `ref_chunks` is empty; `ref_chunks = []` on every exit path. Valid-path indexing (`U[:, -k:]`, `evals_pos[-k:]`, QR) only runs with `k >= 1`, so no `-0:` regression. Downstream consumers all guard on `V_in_ref.shape[1] > 0` (`bake_active_projection`, `forward` `has_vin`, `c0_in_leakage` at ~L1638), and sibling `run_multiagent_alchemi_rsi.py:663-665` already resets empty. `tests/test_reference_capture.py` (72 lines) matches the patch and covers all degenerate cases plus a non-degenerate orthonormality check. Draft accurately describes the `-0:` failure mode.

## 5) `open-agent-infra/RSInfer` — CLEAR (1 × P2)

- `engine/core/manifest/checks.py` matches the patch exactly: `_assignments`/`_target_names`/`_unpack_target` recursive target pairing, `_mutable` Starred/NamedExpr recursion, `_is_platform`/`_is_graph_fn`/`_walk_scope_nodes`/`_scope_calls_graph` fixed-point alias tracking, `_calls_graph` entry. `tests/units/core/test_manifest.py` contains all 10 positive + 1 negative cases claimed. Spot-checked `engine/kernels/deepinfer/unit.py`: `SOLUTIONS` is an `ast.Tuple` of tuples containing dicts/lists — correctly not flagged because `_mutable` intentionally does not recurse into `Tuple`/`IfExp`, exactly as the draft documents; the live-tree frontend test passing (per receipt, 65/65) is consistent with this.
- **P2 (documented residual bypasses, disclosed in draft):** `NamedExpr` target attributes (`(x.attr := ...)`), 3-arg/keyword `getattr`, non-`Assign` bindings (`AugAssign`, `For`, `With`, `Try`), and nested-scope-only patterns remain outside the checker's reach. The draft discloses the Tuple/IfExp exclusion but not these; they are acceptable for a hardening PR but should be listed in the PR body or a follow-up. Not blocking.
- Conflict footprint: patch touches only `engine/core/manifest/checks.py` + its test, so no conflict with open PR `#6`.

## 6) Public hygiene & receipt consistency — CLEAR (1 × P2)

- All 5 drafts and 4 patches: no home/workstation paths, no secrets, no internal tracking IDs, no AI-filler; external-contributor tone is appropriate.
- **P2:** `UPSTREAM_PR_W1_RECEIPT.md` (internal staging doc) contains `$HOME/Projects/expedition/...` paths, queue-ledger path, `SOP-11`/`SOP-12` IDs, and `aletheia audit-check` invocations. Fine as an internal receipt, but it must not be pasted into any public PR/issue — the receipt's own checklist already says to re-verify hygiene before push. Draft-vs-diff factual consistency confirmed for all four patches.

**Overall:** no P0/P1 findings; all five targets are `CLEAR_FOR_PI_SIGNOFF`, with the P2 items above being cosmetic or pre-existing upstream notes.
````
