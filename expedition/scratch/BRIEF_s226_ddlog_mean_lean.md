# Brief: `probe-s226-ddlog-lean` — Track S226 Pure-`Init` Zero-Axiom Lean `4.36.0` (`EXP-Q110a` DDlog Z-Set Incremental Algebra + `EXP-Q110b` `0hq/mean` Exact CoC/Rational Invariants)

Load your role profile from `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
Work strictly CPU-only (zero PyTorch/GPU loads, zero external CLIs inside probe, zero `unix_home_path` leaks).

## Objective & Scope (`Track S226` -> `$HOME/Projects/expedition/track-s226-ddlog-zset-mean-lean/`)
Build an airtight, self-contained **pure-`Init` zero-axiom Lean `4.36.0`** formalization (`#print axioms` == empty: ZERO `propext`, `Classical.choice`, `Quot.sound`!) + zero-shared-code exact Python oracle (`int`/`Fraction`) + R1–R5 test suite + `100%` mutation-tested verifier + deterministic `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` proving the #1 and #5 Smith-ranked Wave-27 CPU items from `$HOME/Projects/expedition/scratch/WAVE27_CLUSTER_B_INCREMENTAL_ONTO.md` & `WAVE27_UNIFIED_CONVERGENCE_MAP.md` (read in bounded slices).

Follow the exact pure-`Init` Lean `4.36.0` & R4/R5 contract established in `$HOME/Projects/expedition/track-s212-strongly-poly-lp-parity/` (bounded slices).

## Mandatory Pure-`Init` Zero-Axiom Lean `4.36.0` Theorem Families (`>= 20` Theorems, 0 Axioms!)
1. **Differential Dataflow / DDlog Z-Set Incremental Abelian-Group Algebra (`EXP-Q110a`, Smith `7.65`, bridges `epistemic_rag` / `Aletheia` DAG):**
   - Exact finite Z-set representation (sorted/canonical key-multiplicity lists or finite-domain integer vectors over `Int`) with addition, negation, zero, and exact abelian group axioms (`add_comm`, `add_assoc`, `add_neg_cancel`, `zero_add`).
   - Exact bilinear join incremental identity: $\Delta(R \bowtie S) = (\Delta R \bowtie S) + (R \bowtie \Delta S) + (\Delta R \bowtie \Delta S)$ proven algebraically in pure-`Init` Lean!
   - Exact linearity of projection/filter/selection ($\Delta(\sigma_p(R)) = \sigma_p(\Delta R)$) vs **exact nonlinearity obstruction of `distinct` (`threshold`)**: explicit finite Z-set counterexample proving $\mathrm{distinct}(A + B) \neq \mathrm{distinct}(A) + \mathrm{distinct}(B)$ and proving the exact incremental `distinct` delta formula $\Delta\mathrm{distinct}(R, \Delta R) = \mathrm{distinct}(R + \Delta R) - \mathrm{distinct}(R)$ restores exact retraction safety!
   - Exact `DDlog#725` stratification / fixed-point monotonicity witness: explicit non-monotone negative-cycle retraction oscillation counterexample vs stratified DAG exact convergence bound (matching `epistemic_rag` / `Aletheia` acyclic citation/DAG maintenance!).
2. **`0hq/mean` Exact CoC / Rational Estimator & Welford/Online Invariants (`EXP-Q110b`, Smith `6.75`):**
   - Exact integer/rational sum-splitting & associativity (`mean` of partitioned streams equals weighted mean of partition means, exact cross-multiplied integer form without division-by-zero traps).
   - Exact overflow-free / shift-invariant variance decomposition (exact algebraic identity $\sum (x_i - c)^2 = \sum (x_i - \bar{x})^2 + n(\bar{x} - c)^2$ in $\mathbb{Z}$, proving naive float-sum-of-squares catastrophic cancellation witness vs exact rational/shifted form).
   - Exact `0hq/mean` PR#1 C++/integer rounding obstruction witness (truncating integer division breaks exact telescoping mean conservation unless rational numerator/denominator or residual carry is tracked!).
3. **Historical-Corpus Interposition (`SOP-16`, `OWN_TERMS_FIRST`):**
   - Exact Al-Khwārizmī *al-jabr wa-l-muqābala* balanced-cancellation Z-set group-completion equivalence (`a - b = c - d <-> a + d = c + b`) & Al-Kāshī sexagesimal positional carry exactness.

## Strict R1–R5 & Audit-Hardening Contract
- Zero bare `assert`s on trust paths; R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`); `PYTHONDONTWRITEBYTECODE=1`; zero `__pycache__`, zero `unix_home_path` leaks.
- Exact-JSON strict verification (`--check` re-derives every field in `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` from disk, `type(a) is type(b)`, zero hardcoded `True`).
- Verify: `lake build`, live `#print axioms` == empty (`0` axioms), `>= 20` R5 must-fail controls, `aletheia audit-check <DIR> --lean-audit --allow-project-import <Lib> --safety-scan PASS`, `aletheia mutate` `100%` kill rate (`0` survived, `0` skipped), `3x -I --check` bit-identical.
- Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with theorem/axiom/mutation/R5 counts, verdict, SHA-256s) + `swarm_wait` in the SAME final turn.
