VERDICT: PASS_WITH_FIXES | P0:0 | P1:4 | P2:7

**Method and limits.** I read all nine files in full. I had only read and search tools, so I executed nothing. Every statement about runtime behaviour comes from reading the code. I did not recompute the SHA-256 digests, the 13–16 dimensional counts, the witness ranks, or the "40 kills" result.

I re-derived these by hand and found them correct:
- **Rank identity:** `R = dN − C(d+1,2) − c + r`, plus the uncentred-to-centred Gale scaling and the singleton reduction.
- **Deficiency formula:** `max_I(dim W_I − Σa_i)`, including the one-restriction update rule.
- **Triple theorem:** the overlap kernel, the rank `(ℓ−y)(ℓ−x) − C(h,2)`, the polynomial identity, and `h=0` when `t>0`.
- **Star inequality:** its necessity.
- **Family `(9j−1, 6^j)`:** `m=9j`, Maxwell surplus `3j−1`, deficiency exactly 1.
- **Boundary arithmetic:** all five boundary examples.
- **Threshold:** `max(7, C(d+2,2)) ≥ 3d+1`, including the tight cases `d=2` and `d=3`.
- **Small counts:** I enumerated the windows for `d=2` (2 tuples) and `d=3` (9 tuples), and the three pair failures at `d=4`. All match the certificate.

I also traced these pieces of code and found no soundness error:
- **Primary:** the packed GF(8191) arithmetic, the Bareiss elimination, the counting recursions, the grouped deletion shortcut and the `known()` logic.
- **Oracle:** the boundary and inverse-deletion frontier.

The oracle shares no code with the primary and does not read its certificate. It does rest on the same hand lemmas and the same largest-part coordinate quotient. The prose keeps the finite `d ≤ 16` result separate from the all-`d` result for at most three parts.

## P0

None found.

## P1

**P1-1. The mutation suite never tests the oracle or the primary's classifier.**
- **Where:** `mutate_junglew_d16.py:13`, `:82-113`, `:164`.
- **Defect:** Only `PRIMARY` is loaded and mutated. No mutant touches `independent_oracle.py`, so no kill is shown on that side. Every primary mutant targets a small helper through a unit probe. None touches `classify`, which holds `ways`, `tails`, `known`, the deletion shortcut at lines 751-755, the merge step and the generating function. An error in the logic that decides about 49.7 billion tuples is therefore outside the tested surface.
- **Repair:**
  - Add an oracle mutant table covering at least `triangle`, `pair_failure`, `failures` (triple and star terms), `budget_count`, `interval_partitions`, `insert_at_top`, the `lower` bound in `frontier`, `stress_rank` and `column_rank`.
  - Add primary mutants inside `classify`, probed by `classify(8)` or `classify(9)` against counts and exception sets.
  - Report kills for each program separately, and require both to be complete in `run_r4.py:145-151`.

**P1-2. Ten certificate edits are counted as "semantic kills".**
- **Where:** `mutate_junglew_d16.py:130-153`, `:189-192`, `:200`; `run_r4.py:158`; `R4_RECEIPT.json:18`.
- **Defect:** The 10 certificate variants go through `certificate_error`, which is just `stored != expected` on bytes (`verify_junglew_d16.py:120-124`). Any variant with different bytes is "killed" automatically, and no mathematics changes. The receipt's `semantic_kills: 40` is really 30 code mutants plus 10 tamper checks. The `>= 25` floor also counts the tamper checks.
- **Repair:** Keep two result lists. Print and record `semantic_kills=30` and `certificate_refusals=10` separately, and apply the minimum only to code mutants.

**P1-3. `run_r4.py --check` accepts unlisted directories.**
- **Where:** `run_r4.py:55-63`, `:95-104`.
- **Defect:** `inventory` records directories only in `metadata`, then continues. `preflight` receives only `files`, and `manifest` covers only files.
- **Counterexample:** Run `mkdir extra` in the bundle, then `--check`. The directory is in both the "before" and "after" snapshots, so nothing refuses it. The refusal suite (lines 162-216) has no directory case, and no symlink case either, although symlinks are refused at line 58.
- **Repair:** Pass `metadata` to `preflight`. Refuse any directory other than `.` that is not an ancestor of a listed file. Add refusal tests for an empty directory, a nested directory and a symlink.

**P1-4. The bundle has no literature attribution.**
- **Where:** `STUDY_REPORT.md:1-74` (no citation anywhere); `README.md:1`; `verify_junglew_d16.py:2`.
- **Defect:** "Jung-Lew" appears in the README title and the code, but is never explained or cited. The report never uses the name. A reader cannot tell which criterion or question is due to Jung and Lew and which parts are new here. Known ingredients are also presented without credit. These include the stress-space treatment of complete bipartite graphs and the resulting `K_{p,q}` criterion (Bolker and Roth, 1980), and coning, which is the singleton reduction (Whiteley, 1983).
- **Repair:** Add a references section with full citations. Add a short paragraph saying what Jung and Lew stated or proved, what is classical, and what this bundle adds.

## P2

**P2-1. The large-graph step omits a hypothesis check.**
- **Where:** `STUDY_REPORT.md:58`.
- **Defect:** The deficiency formula is introduced under Maxwell, but Maxwell is never checked for the merged pair `K_{p,q}`. The conclusion is still true.
- **Repair:** Add: "Since `p,q ≥ d+1`, both are at most `m`. By convexity `C(p,2)+C(q,2) ≤ C(m,2)+C(d+1,2) ≤ T(m)`, because `N ≥ C(d+2,2)`."

**P2-2. `N` is never defined.**
- **Where:** `STUDY_REPORT.md:5`.
- **Repair:** State that `N` is the number of vertices, and that `N` and `d` mean the reduced values once singletons are removed.

**P2-3. The boundary "lower bound" check points the wrong way.**
- **Where:** `verify_junglew_d16.py:945`.
- **Defect:** It checks `deficiency >= max(tv, excess, 0)`. The rank witness already shows that the generic deficiency is at most the claimed value. Exactness needs the proved obstruction to be at least that value. The five examples are nevertheless correct: equality holds in each by hand, and the oracle uses the right direction.
- **Repair:** Use `deficiency == max(tv, excess, 0)`.

**P2-4. The primary's own check mode follows a symlinked certificate.**
- **Where:** `verify_junglew_d16.py:127-129`.
- **Defect:** Only `--write` tests `is_symlink()` (line 1141). The full gate does refuse symlinks.
- **Repair:** Refuse a symlink or non-regular file in `read_certificate`.

**P2-5. Internal tracking vocabulary remains, and the host-path filter is narrow.**
- **Where:** `run_r4.py:21`, `:26-35`, `:221`, `:287-290`; `R4_RECEIPT.json:3`.
- **Defect:** "R4" is an unexplained internal label in filenames, the format string and the output. The filter also publishes its own list of internal prefixes (`LPI`, `ASTRA`, `VIBE` and others). The host-path pattern covers only `/home`, `/Users` and `/tmp` among Unix paths, so `/root`, `/var` and `/mnt` pass.
- **Repair:** Use neutral names such as `verify_bundle.py` and `RECEIPT.json`. Keep the private prefix list outside the released bundle, and widen the path pattern.

**P2-6. The float and assert scan is partial.**
- **Where:** `verify_junglew_d16.py:810-820`.
- **Defect:** The primary scans only itself. It would also miss `float(...)` calls, or `** -1` applied to a plain integer. I found no float arithmetic or bare assert in any of the four programs by reading them.
- **Repair:** Move the scan into the gate, run it on all four programs, and flag the `float` name.

**P2-7. The refusal count is typed in, not counted.**
- **Where:** `run_r4.py:216`, `:226`, `:280`.
- **Defect:** `refusal_tests` returns `6 + 1 + 4 + 2 + …`, which is compared with a literal `30`. Deleting one of the fixed refusal calls would leave the reported total unchanged.
- **Repair:** Increment a counter inside `refuse()` and record that value in the receipt.
