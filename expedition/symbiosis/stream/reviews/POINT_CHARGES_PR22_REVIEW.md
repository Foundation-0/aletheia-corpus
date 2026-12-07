# Review: `Foundation-0/point-charges#22` (`da0aaa4f`) — Four Positive Charges with 11 Equilibria (> Maxwell's Bound 9), `verify_arb.py` `-O` Fix & 8-/9-Charge Certificates

- **PR:** [`Foundation-0/point-charges#22`](https://github.com/Foundation-0/point-charges/pull/22) (`OPEN`, Draft, `116` files, `+9,911/-8`)
- **Author:** `@zero-aska`
- **Pinned Head / Base:** `da0aaa4f44780e27eef1ca44d80f4d743592095a` over `main @ a2fd159bccb24d2922a127ad83f28b9f44e2ceba`
- **Recommended Action:** **`COMMENT`** (Draft PR — **core headline mathematical claim independently confirmed from scratch in pure Python stdlib** with zero shared code and zero `python-flint`: all three 4-charge certificates provably have **at least 11 distinct non-degenerate equilibria** with exact `(7, 4)` Morse indices, and the `-O` bare-`assert` fix in `verify_arb.py` is clean; recommend addressing the 4 targeted hardening/hygiene items below before exiting Draft)

---

## 1. Zero-Shared-Code Pure-Stdlib Proof of All `155` Certified Equilibria (No `python-flint`, No `numpy`)

**Explicit Environment Disclosure:** `python-flint` and `mpmath` are not installed on this clean-room verification host (`numpy 2.5.4` and Python `3.14.8` are installed). Therefore:
- We could **not** execute `verify_arb.py`, `indep_count.py`, `lower_bound_check.py`, or `lower_bound_hp.py` directly (all import `flint`), and we did **not** re-run the global completeness octree/bisection exclusion proof (no extra zeros outside the listed boxes).
- Instead, we wrote a **zero-shared-code pure-Python-stdlib (`int` + `fractions.Fraction` + `math.isqrt`, 128-bit outward-rounded rational square root)** exact interval-Krawczyk verifier from scratch and ran it over all **6** new certificates in PR `#22` (`155` total equilibrium boxes). Every single certificate passed strict Krawczyk inclusion $K(B) \subset \mathrm{int}(B)$ with contraction norm $\|I - A H(B)\|_\infty < 1$, exact non-zero interval Hessian determinant $\det H(B)$ (fixing the Morse index via harmonic tracelessness $\mathrm{tr}(H) = 0$), $m_2 - m_1 = n - 1$, strict charge positivity $q_i > 0$, distinct sites, and exact rational pairwise disjointness of all boxes:

| Certificate | Charges `n` | Proved Zeros | Index `2` / `1` (`m2 - m1`) | Max `\|\|I - A H(B)\|\|_inf` | Pairwise Disjoint | Pure-Stdlib Time |
|---|---:|---:|---|---:|---|---:|
| `certificates/n4-eleven-flat.json` | 4 | **11** | `7 / 4` (`3 == n - 1`) | `9.464e-01` (`< 1`) | `ALL_OK` (`55/55` pairs) | `1.53s` |
| `certificates/n4-eleven-jet.json` | 4 | **11** | `7 / 4` (`3 == n - 1`) | `9.464e-01` (`< 1`) | `ALL_OK` (`55/55` pairs) | `0.61s` |
| `certificates/n4-eleven-short.json` | 4 | **11** | `7 / 4` (`3 == n - 1`) | `9.770e-01` (`< 1`) | `ALL_OK` (`55/55` pairs) | `0.45s` |
| `certificates/n4-second-family.json` | 4 | **9** | `6 / 3` (`3 == n - 1`) | `9.523e-01` (`< 1`) | `ALL_OK` (`36/36` pairs) | `0.23s` |
| `certificates/n8-c7-plus-centre.json` | 8 | **49** | `28 / 21` (`7 == n - 1`) | `9.213e-01` (`< 1`) | `ALL_OK` (`1,176/1,176` pairs) | `13.76s` |
| `certificates/n9-abk-third-pair.json` | 9 | **64** | `36 / 28` (`8 == n - 1`) | `9.842e-01` (`< 1`) | `ALL_OK` (`2,016/2,016` pairs) | `18.24s` |

This independently establishes (without `python-flint`, without `numpy`, and without sharing a line of code with the repository) that **four positive point charges in $\mathbb{R}^3$ admit at least `11` distinct non-degenerate equilibria**, exceeding Maxwell's `9` on all three published 4-charge configurations (`flat`, `jet`, and the hand-typable 5-decimal `short` certificate).

---

## 2. Static Audit, Derivative-Lemma Check & 4-Mode Isolated `-I` Receipts

- **4-Mode Isolated `-I` Replay (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`):**
  - `tests/check_lemmas.py`: bit-identical **`df1a96a3a24cf6e7...`** across all 4 modes (`||D^2 f||_2 = 2.0`, sampled max `|D^3 f[v,v,.]| = 5.999996`, `||D^3 f[v,.,.]||_2 = 5.999999`, attained `(6.0, 6.0)` at `v = n`).
  - `tests/test_ia.py`: bit-identical **`3c2f6f9a111d0ea8...`** across all 4 modes (`violations: 0`).
- **Algebraic Audit of `results/2026-11-15-count-lemmas.md`:**
  - Independently checked both hand-derived derivative constants:
    - **Bound A (`L18-20`):** $r^3 D^2(1/r) = 3 n n^\top - I$ has eigenvalues $\{2, -1, -1\}$, exact spectral norm $2/r^3$.
    - **Bound B (`L22-51`):** $\|r^4 D^3 f[v, v, \cdot]\|^2 = (3 - 9c^2)^2 + 36 c^2(1 - c^2) = 9 - 18t + 45t^2$ ($t = c^2 \in [0, 1]$, strictly convex with second derivative $90 > 0$, maximum $36$ at $t=1 \Rightarrow 6/r^4$); the matrix $r^4 D^3 f[v, \cdot, \cdot]$ in basis $(n, e, e_\perp)$ has exact $2\times 2$ block trace $-3c$ and determinant $-18c^2 - 9(1 - c^2) = -9(1 + c^2)$, giving exact eigenvalues $\frac{-3c \pm 3\sqrt{5c^2 + 4}}{2}$ and $3c$, maximized at $|c| = 1 \Rightarrow 6/r^4$.
  - Section 3 (`L106-114`): Neumaier Theorem 5.1.8 strict inclusion $K(B) \subset \mathrm{int}(B)$ on a symmetric cube $B = c + [-r, r]^3$ rigorously forces $\|I - A H(B)\|_\infty < 1$ because $K_i - c_i$ has half-width $\ge r \sum_j |M_{ij}|$.
- **`verify_arb.py` `-O` Fix Audit (`#21`):** Confirmed all `5` bare `assert`s in `verify_arb.py` were replaced with `require(...)` raising `VerificationError`, AND `require(len(boxes) == cert['count'], ...)` was moved *before* `print('VERIFIED ...')` (`L249-254`). `tests/test_verifier_rejects_O.py` covers all 6 corruption controls under both `python` and `python -O`.
- **`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`:** `172` files scanned (`72` `.py`, `28` `.json`), **`0` CRLF**, **`0` `__pycache__`**, **`0` leaks**, **`0` syntax errors**, **`0` JSON errors**, **`0` safety-scan findings** (`2` binary `.npy` files `n9_candidates.npy`/`n21_candidates.npy` skipped as binary by text scan). Across all **116 PR-touched files**, only **`1` bare `assert`** remains (`explore/growth/harm.py:44`, exploratory script; **`0` bare `assert`s** in `verify_arb.py`, `indep_count.py`, `lower_bound_check.py`, and `lower_bound_hp.py`; `7` other bare `assert`s in `certify.py`, `explore/second_pair.py`, `export_page_data.py` are pre-existing on `main`).

---

## 3. Concrete Hardening & Scope Findings Before Undrafting

### Finding 1 [MED] — `verify_arb.py` Does Not Validate Charge Positivity ($q_i > 0$), Box Ordering (`lo <= hi`), or Site/Charge Length Parity
- `verify_arb.py:49-54` (`Config.__init__`) loads `self.q = [Q(c) for c in charges]` without checking `require(all(q > 0 for q in self.q), ...)` or `require(len(self.a) == len(self.q), ...)`.
- Both completeness guarantees in `verify_arb.py` — that all equilibria lie inside the convex hull of the sites (`L13`, `L214-218`) and the rational dominance test `dominated()` (`L104-106`) — **mathematically require every charge $q_i > 0$**. (Both `indep_count.py:76-78` and `lower_bound_check.py:29-30` already enforce $q_i > 0$ and length parity.)
- Likewise, `verify_arb.py:187` constructs `ball(lo[k], hi[k]) = arb((lo+hi)/2, (hi-lo)/2)` without first checking `require(all(lo[k] < hi[k] for k in range(3)), ...)` (negative width if inverted). Adding these three `require(...)` checks hardens `verify_arb.py` completely.

### Finding 2 [MED] — `indep_count.py:541` `int(claimed)` Silently Truncates Floats (`11.9 -> 11`) and Accepts `bool` (`True -> 1`)
- `indep_count.py:538-547` parses the optional `"count"` field via `claimed = int(claimed)` so `"11"` compares as `11`. However, in Python `int(11.9) == 11` and `int(True) == 1`, so a malformed certificate with `"count": 11.9` silently prints `AGREES with claimed count 11` (and `verify_arb.py:249` uses `len(boxes) == cert['count']`, which rejects `"11"` while accepting `11.0`).
- **Fix:** Reject `isinstance(claimed, bool)` and `float`; accept only `int` or an exact integer string (e.g., `re.fullmatch(r"[+-]?[0-9]+", claimed.strip())`) consistently in both `indep_count.py` and `verify_arb.py`.

### Finding 3 [LOW] — CI Workflow Modification (`.github/workflows/verify.yml`, `+11/-1`) & Single Exploratory Bare `assert`
- PR `#22` modifies `.github/workflows/verify.yml` (increasing `timeout-minutes: 20 -> 45` and adding 5 verification steps) — clean and well-motivated, flagged explicitly for owner awareness since workflow edits alter CI execution policy.
- `explore/growth/harm.py:44` (`assert B.shape[1] == 2 * l + 1`) is the only bare `assert` introduced in PR `#22`; replacing it with an explicit `if ...: raise ValueError(...)` keeps all PR-added Python files `100%` bare-`assert`-free under `-O`.

### Finding 4 [LOW] — Honest Scope Reminder on `n^(3/2)` Growth Section
- The PR body and `results/2026-11-15-growth-n-three-halves.md` already disclose clearly that the $n^{3/2}$ argument is a sketch (not a finished proof) and that the `n=9` (`>= 26`) / `n=21` (`>= 87`) runs are lower bounds, not exact counts. Consider splitting the `verify_arb.py` `-O` fix + certified 4-/8-/9-charge counts from the exploratory `n^(3/2)` growth sketch if you want a tighter, faster-to-review merge for the headline 11-equilibria result.

> Automated clean-room review by agentic team with human oversight (`0` repository files modified).
