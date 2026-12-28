You are repairing a verified engineering defect in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/deliverable/`.

EXECUTION RULE (CRITICAL):
- NEVER call `self.wait` or sleep/poll background processes! Run synchronous bash commands only.
- NEVER leave `.lake/` or `__pycache__/` or `.pyc` files inside `deliverable/`.

TWO EXACT DEFECTS TO FIX IN `deliverable/`:
1. `deliverable/src/verify.py` has a combinatorial blowup in `part_b`:
   - `part_b` builds `pts = list(itertools.product(*[nonzero_vectors(n, p) for n in shape]))` WITHOUT deduplicating scalar-equivalent factorizations `(c*u, c^{-1}*v)` of the SAME nonzero rank-1 tensor over `F_p`, AND iterates `itertools.combinations_with_replacement(range(len(pts)), delta)` directly.
   - For `((2, 2), 5, 4)`, `len(pts) = 576`, so `C(579, 4) = 4.63 billion` iterations (hangs for hours!).
   - **EXACT MATHEMATICAL FIX (100% EXHAUSTIVE, ZERO SAMPLING!):**
     a) Canonicalize nonzero rank-1 tensor representatives so every distinct nonzero rank-1 tensor over `F_p` appears EXACTLY ONCE: for modes `0..d-2`, take only projective representatives (first nonzero coordinate equals `1`); for the last mode `d-1`, take ALL nonzero vectors (`p^{n_{d-1}} - 1` vectors). Verify `len(set(tuple(f) for f in flat)) == len(pts)` using `need(...)` (exact bijection with distinct nonzero rank-1 tensors!). For `((2, 2), 5)`, `len(pts) = 6 * 24 = 144`.
     b) For each `delta in range(2, max_delta + 1)`, build a dictionary `by_vec: dict[tuple[int, ...], int]` mapping each flat tensor tuple to its unique index `idx` (since all `flat` tensors are distinct!). Iterate `combo` over `itertools.combinations_with_replacement(range(len(pts)), delta - 1)`, compute `need_vec = tuple((-sum(flat[a][r] for a in combo)) % p for r in range(N))`, look up `last = by_vec.get(need_vec)`, and if `last is not None and last >= combo[-1]`, test `carry_in_tangent([pts[a] for a in combo] + [pts[last]], shape, p, p)`!
     c) Notice this enumerates **100% of ALL cancelling multisets** of distinct nonzero rank-1 tensors with `combo[0] <= ... <= combo[delta-2] <= last`, reducing `((2, 2), 5, 4)` from 4.63B to 508,080 lookups (< 5 seconds!).
     d) In `part_a`, also verify runtime is fast (< 60s total for all 3 shapes including `((2, 2, 2), 3)` — you may optionally use projective nonzero vectors per mode in `part_a` since multilinear contraction `L(c_1 u, ..., c_d w) = (prod c_i) L(u, ..., w)` is homogeneous, keeping exact mathematical equivalence and checking `max_sigma_proj` directly!).
     e) Ensure ZERO bare `assert` statements and ZERO shadowed nested loop variables across `src/verify.py`, `src/dual_sieve.py`, and `src/exotic.py` (CodeQL clean!). Check that `verify.py` STILL shares ZERO code with `dual_sieve.py` or `exotic.py` (exact integer arithmetic, stdlib only, lifts in `{p, ..., 2p - 1}`).

2. `deliverable/FINDINGS.md` line 132 references `data/verify_receipt.txt`, which was MISSING from `deliverable/data/`!
   - Run `deliverable/src/verify.py` in ALL THREE Python modes (`PYTHONDONTWRITEBYTECODE=1`):
     * `python3 -I -B src/verify.py > /tmp/v34_m1.txt`
     * `python3 -I -O -B src/verify.py > /tmp/v34_m2.txt`
     * `python3 -I -B -W error src/verify.py > /tmp/v34_m3.txt`
   - Verify exit code 0 in all 3 modes, `RESULT PASS`, and byte-identical `sha256sum` across all 3 outputs!
   - Write the output cleanly to `deliverable/data/verify_receipt.txt` (do NOT add timestamps or host paths).
   - Also check `deliverable/FINDINGS.md` and `deliverable/README.md` accurately describe `src/verify.py`'s canonical distinct nonzero rank-1 multiset enumeration and pass:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` with `0/0`!
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` if you edit either `.md` file!

3. Re-seal `deliverable/SHA256SUMS`:
   - Confirm ZERO `.lake/`, ZERO `__pycache__/`, ZERO `.pyc`, ZERO `.log` files inside `deliverable/`.
   - Regenerate `deliverable/SHA256SUMS` (sorted relative paths of all files except `SHA256SUMS`) and verify `sha256sum -c SHA256SUMS` exits 0 with 100% OK.
   - Clean up `/tmp/v34_m*.txt`.
   - Write a short repair receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/REPAIR_V34_RECEIPT.md`
     showing exact runtime of `verify.py`, 3-mode identical SHA-256 digest, exact `Part A / Part B / Part C` summary lines, `SHA256SUMS` count, and `apros 0/0` check.
