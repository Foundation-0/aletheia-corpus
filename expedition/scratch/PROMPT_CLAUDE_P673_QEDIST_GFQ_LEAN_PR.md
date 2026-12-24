# Task: Complete P673 QEDist Finite-Field (F_q) Farkas Distance Certificates + Pure-Init Lean 4.36.0 + PR to Foundation-0/gfq-codes

You are working purely on **finite-field discrete coding theory, exact rational LP duality (Farkas certificates), and Pure-Init Lean 4.36.0 formalization** (`--scope pure-lean`).

## Existing Work Already on Disk
You already wrote `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p673_qedist_gfq_farkas/verify_p673_qedist_gfq.py` (18,431 B), containing exact $\mathbb{F}_q$ `rref`, `logical_basis`, `toric(L, q)`, `hgp`, `gb`, `steane`, `shor9(q)`, `rm15`, exact-$\mathbb{Q}$ `lp_dual` simplex solver, field-independent satisfied-check inequalities (`sat_rows`: $x_d \le \sum_{a \in N(c)\setminus\{d\}} x_a$, valid for EVERY prime power $q$), binary parity inequalities (`bin_rows`, valid for $q=2$, FALSIFIED for $q \ge 3$!), branch-and-bound `node_lp`, and an independent certificate checker (`verify_cert`).

## Concrete Deliverables (Work Fast, Time Budget 540s!)
1. **Finish `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p673_qedist_gfq_farkas/verify_p673_qedist_gfq.py` (in your FIRST 2 turns!):**
   - Add a clean deterministic `main()` that tests and certifies a crisp suite of binary ($q=2$) and non-binary ($q \in \{3, 5, 7\}$) CSS codes (e.g., Shor 9-qudit over $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$, Steane $[[7,1,3]]_2$, Toric $[[8,2,2]]_q$ & $[[18,2,3]]_q$ for $q=2,3,5$, HGP/GB small examples — keep total runtime **under 15 seconds** so 3x parity runs fast!).
   - Verify **three mathematical theorems/obstructions** with 0 floats and 0 bare `assert`s (use explicit `if not cond: raise CertError(...)`):
     - **(A) Field-Independent Satisfied-Check Coupling:** Over ANY field $\mathbb{F}_q$ ($q \ge 2$), if a parity check $c$ has nonzero entries $h_{cj} \in \mathbb{F}_q^\times$ on support $N(c)$ and $\sum_{j \in N(c)} h_{cj} e_j = 0$, then no error vector $e$ can have support intersecting $N(c)$ in a single coordinate $\{d\}$, so the indicator $x_j = \mathbf{1}_{e_j \neq 0} \in \{0, 1\}$ satisfies $x_d \le \sum_{a \in N(c)\setminus\{d\}} x_a$ **uniformly for all $q$**.
     - **(B) Exact-$\mathbb{Q}$ Farkas + Branch-and-Bound Distance Certificates over $\mathbb{F}_q$:** Emit compact exact-$\mathbb{Q}$ proof certificates certifying exact CSS distance $d_Z$ / $d_X$ over $q \in \{2, 3, 5\}$ and verify every certificate independently via the zero-shared-solver checker!
     - **(C) Exact Odd-$q$ Binary-Parity-Cut Failure (Sharp Obstruction):** Construct explicit counterexample error vectors $e \in \mathbb{F}_q^n$ ($q = 3, 5, 7$) satisfying a weight-3 or weight-4 parity check $\sum h_j e_j = 0$ with $|\operatorname{supp}(e)| = 3$, violating the binary parity inequality $x_1 + x_2 + x_3 \le 2$ (which holds only for $q = 2$ because $1 + 1 + 1 = 1 \neq 0 \in \mathbb{F}_2$, whereas $1 + 1 + 1 = 0 \in \mathbb{F}_3$ and $1 + 1 + 3 = 0 \in \mathbb{F}_5$!).
   - Write `P673_QEDIST_GFQ_CERT.json` with `"all_checks_passed": true` and deterministic sorted keys (no timestamps/random seeds).
   - Verify `3x -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) produces bit-identical SHA-256 of `P673_QEDIST_GFQ_CERT.json`.

2. **Pure-Init Lean 4.36.0 Formalization + PR to `Foundation-0/gfq-codes`:**
   - Clone a fresh branch from `origin/main` of `https://github.com/Foundation-0/gfq-codes` into `/tmp/gfq_codes_qedist_v0` (follow the EXACT style of `projects/qudit-macwilliams-rains-lp/` visible in `/tmp/gfq_codes_qudit_v0/projects/qudit-macwilliams-rains-lp/` — Lean `v4.36.0`, Pure `Init` ONLY, ZERO Mathlib imports!).
   - Create branch `feat/qedist-gfq-farkas-certificates` and directory `projects/qedist-gfq-farkas/` containing:
     - `lean-toolchain` (`leanprover/lean4:v4.36.0`)
     - `lakefile.lean` (Pure-Init library `QEDistFarkasCertificates`)
     - `QEDistFarkasCertificates.lean`: Formalize in Pure-`Init` Lean 4.36.0 (`#print axioms` strictly `[]` — zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`, zero `native_decide`!):
       1. General field-independent satisfied-check no-singleton-support theorem over arbitrary `ZMod p` / prime modulus `p >= 2` (if `sum` mod `p` is 0 and `h_d % p != 0` and all other `e_a % p == 0`, then `e_d % p == 0`), yielding the indicator coupling inequality `ind(e_d) <= sum_{a != d} ind(e_a)`.
       2. General sound exact rational/integer Farkas dual certificate checker (`FarkasCert` with nonnegative integer/scaled-rational dual weights proving `sum_j x_j >= d` for every binary support vector `x` satisfying the certified linear inequalities, plus branch-and-bound tree soundness).
       3. Verified concrete distance lower-bound theorems (using our certified Farkas / branch-and-bound certificates from Python!) for binary and non-binary CSS codes (e.g., Shor `[[9,1,3]]_q` for `q=2,3,5`, Steane `[[7,1,3]]_2`, Toric `[[8,2,2]]_q` / `[[18,2,3]]_q`, etc.) AND the sharp odd-$q$ binary-parity-cut obstruction (`q = 3`: `1+1+1 ≡ 0 (mod 3)`, `q = 5`: `1+1+3 ≡ 0 (mod 5)`, `q = 7`: `1+1+5 ≡ 0 (mod 7)` all have full weight 3 violating `x1+x2+x3 <= 2`, whereas `q = 2` forbids weight 3 on any weight-3 check!).
     - `verify_p673_qedist_gfq.py` (clean standalone copy, zero `/home/` paths, zero internal IDs)
     - `P673_QEDIST_GFQ_CERT.json`
     - `README.md` (clean, grounded technical prose, British spelling ok, no fluff, zero internal IDs like `P673`/`SOP-*`/`Track S*`/`LPI-*`, no host paths, no AI/model/vendor names; cite QEDist `arXiv:2612.xxxxx` or Palomar certificate if exact, otherwise keep strictly to what is verified).
   - **Serialize Lean builds with `flock /tmp/lean_build.lock`**! Do NOT pass `-j 1` to `lake build` on Lean 4.36.0:
     ```bash
     flock /tmp/lean_build.lock bash -lc 'cd /tmp/gfq_codes_qedist_v0/projects/qedist-gfq-farkas && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh QEDistFarkasCertificates'
     ```
   - Verify `#print axioms` prints strictly zero axioms (`[]` / "does not depend on any axioms") for every top-level theorem!
   - Run `"$HOME/.local/bin/aletheia" audit-check <file> --safety-scan` on every staged file (zero path/secret/hygiene findings; zero `/home/` strings; zero internal IDs!).
   - Commit on `feat/qedist-gfq-farkas-certificates`, push standalone (`git push -u origin feat/qedist-gfq-farkas-certificates`), and open the PR on `Foundation-0/gfq-codes` (`gh pr create --repo Foundation-0/gfq-codes ...`).
   - Write concise findings (`<=25L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p673_qedist_gfq_farkas/FINDINGS.md` and receipt (PR URL, commit SHA, theorem count, axiom check, `leanchecker` RC, `3x -I` SHA-256) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p673_qedist_gfq_lean_receipt.txt`.
