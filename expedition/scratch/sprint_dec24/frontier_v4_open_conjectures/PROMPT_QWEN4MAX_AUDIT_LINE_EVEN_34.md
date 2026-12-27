# Independent Cross-Family Adversarial Audit: 34-Point Line-All-Even Set in $\mathbb{R}^3$ (`arXiv:2612.11566` Problem 5.1)

You are an independent adversarial mathematical auditor (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`). Zero shared code with the deliverable!

## Deliverable to Attack
- Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v4_open_conjectures/deliverable/`
- Key claims to audit brutally:
  1. The 34-point set $S \subset \mathbb{Z}^3$ (`A` at $z = \pm 1$, `B` at $z = 0$) is strictly nonplanar (4 points with nonzero tetrahedral determinant) AND for EVERY direction $v \in \mathbb{R}^3 \setminus \{0\}$, EVERY affine line parallel to $v$ meets $S$ in an **even** number of points (Wait: check BOTH definitions in `arXiv:2612.11566` / `FormalConjectures/Arxiv/2612.11566/LineAllEvenSets.lean`! Does "line-all-even" mean EVERY direction has all parallel lines even, OR for EVERY line the number of points is even, OR for EVERY direction the number of non-empty parallel lines is even?! CHECK THE EXACT LEAN STATEMENT IN `upstream/` AND `LineEven34.lean` SO THERE IS ZERO DEFINITION MISMATCH!!).
  2. Independently verify `LineEven34.lean` against `upstream/`'s exact theorem statement (`FormalConjectures/Arxiv/2612.11566/LineAllEvenSets.lean`): check for ANY `sorry`, `axiom`, `native_decide`, vacuous hypothesis, wrong predicate, or hidden definition mismatch!
  3. Write a zero-shared-code pure-stdlib Python verifier (`audit/audit_line_even_34.py`, exact integer/`Fraction`, zero floats, zero bare `assert`s) checking:
     - All 34 points distinct & nonplanar (independent 4x4 determinant);
     - Exact definition match from the Lean statement over ALL $\binom{34}{2} = 561$ pairs and all secant directions + nonsecant directions;
     - Independent verification of the higher-dimensional construction $m_d \le \min(16d - 14, 8d + 14)$ for $d = 3, 4, 5, 6$;
     - Independent audit of `DIMENSION_LOWER_BOUND.md` ($m_d \ge 2d + 2$ and $m_d \ge 56(d+1)/25 - 11$ for $d \ge 1000$ — check every single inequality and step for any hidden flaw!);
     - `>= 6` tampered negative controls (e.g., drop 1 point, perturb 1 coordinate, planarized copy, wrong parity) that MUST be rejected!
     - Run under `-I -B`, `-I -O -B`, `-I -B -W error` and confirm byte-identical deterministic output.
  4. Verify `sha256sum -c SHA256SUMS` (26 files) and run `python3 -I -B run_all.py` + `LEAN_AUDIT.txt` / `leanchecker --fresh` (if fast) on `LineEven34.lean`.

## Outputs (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v4_open_conjectures/audit/`)
- `audit_line_even_34.py`
- `AUDIT_REPORT.md` (clear verdict: `PASS`, `PASS_WITH_CAVEATS`, `PARTIAL`, or `FALSIFIED` — especially verifying exact equivalence to upstream `FormalConjectures/Arxiv/2612.11566/LineAllEvenSets.lean`!)
- `FINDINGS.md` (`<=25L` concise summary)
- `SHA256SUMS`
