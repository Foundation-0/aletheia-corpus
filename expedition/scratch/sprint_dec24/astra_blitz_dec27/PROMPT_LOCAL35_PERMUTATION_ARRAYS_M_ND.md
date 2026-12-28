# Wave-10 Local Astra Strike #35 — Permutation Arrays $M(n, d)$ World Records (Coset Unions & Zero-Axiom Lean 4.37.1)

You are an autonomous frontier mathematical researcher and formal-verification engineer (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Your mission: beat **multiple live published lower bounds** for **Permutation Arrays $M(n, d)$** (maximum cardinality of a subset $C \subseteq S_n$ such that every two distinct permutations $\pi, \sigma \in C$ differ in at least $d$ positions, i.e., Hamming distance $d_H(\pi, \sigma) \ge d$) against the live published tables (Chu–Colbourn–Dukes, Smith & Montemanni, Janiszczak–Staszewski, Bereg–Levy–Sudborough / UTD / Montemanni–Smith tables, and 2024–2026 arXiv updates), and package every verified world record with **zero-axiom `Init`-only Lean 4.37.1 proofs**, dual independent Python oracles, C++17 deterministic replay, and strict prose/hygiene checks.

**TIME BUDGET:** Target completion in **16–22 minutes** so the deliverable is 100% finished, verified, checksummed, and clean before timeout!

## Mandatory Scientific & Engineering Rules
1. **Live Baseline Fetch & Anti-Stale Check (First 2 Minutes):**
   - Fetch the latest published $M(n, d)$ lower-bound tables (e.g., Bereg–Levy–Sudborough UTD table / Smith & Montemanni / Chu–Colbourn–Dukes / recent 2024–2026 arXiv papers on permutation arrays, contraction, parallel partition and extension, cosets of $PGL(2,q)$/$AGL(1,q)$/$PSL(2,q)$, and direct search) so you NEVER claim a beat against a stale baseline. Record exact fetch date (`2026-12-27`), URLs, DOIs, and live bounds in `deliverable/sources.json`.
   - Pick **high-leverage cells** where a compact algebraic representation (union of $m$ cosets of a known finite group $G \le S_n$ of order $|G|$, OR explicit permutation list when $|C| \le 5{,}000$) beats the live lower bound AND allows **100% exact verification** in C++, Python, AND **zero-axiom `Init`-only Lean 4.37.1**!
   - **Prime Mathematical Weapon (Group-Orbit / Coset-Union Distance Theorem):**
     - If $G \le S_n$ is a subgroup of permutations (such as $AGL(1,q)$ of order $q(q-1)$, $PSL(2,q)$ of order $q(q^2-1)/2$, $PGL(2,q)$ of order $q(q^2-1)$, $M_{11}$ of order $7920$, $M_{12}$, or a product/wreath/cyclic/dihedral/Frobenius subgroup) and $C = \bigcup_{i=1}^m G r_i$ (right cosets, or left cosets $r_i G$, or double-coset unions), then by left-invariance (or right-invariance) of Hamming distance on $S_n$:
       $$\min_{g,h \in G} d_H(g r_i, h r_j) = \min_{g \in G} d_H(g r_i, r_j) = n - \max_{g \in G} \mathrm{fix}(g r_i r_j^{-1}).$$
     - This collapses an $O((m|G|)^2)$ verification to just **$m$ group checks + $\binom{m}{2} |G|$ exact fixed-point counts** (and proves the exact size $|C| = m|G|$ whenever $i \neq j \implies d_H(g r_i, r_j) \ge d > 0$ — disjointness of cosets is AUTOMATIC from $d \ge 1$!!).
     - Better yet: **Lean 4.37.1 proves the general left-invariance lemma ONCE** (`∀ g h, d_H (g ∘ r_i) (h ∘ r_j) = d_H ((h⁻¹ ∘ g) ∘ r_i) r_j`, and if every $g \in G$ satisfies $d_H(g \circ r_i, r_j) \ge d$ for all $i < j$ and $d_H(g, \mathrm{id}) \ge d$ for $g \neq \mathrm{id}$, then $|\bigcup_{i=1}^m G r_i| = m |G|$ and minimum distance is $\ge d$!), turning a 50,000-permutation array into a **tiny, blazing-fast ZERO-AXIOM Lean 4.37.1 proof**!
   - Also check **direct non-group / cyclic / wreath / contraction+extension** arrays for small/medium $n \in [8, 18]$ (e.g. `M(9,6)`, `M(10,7)`, `M(10,6)`, `M(11,8)`, `M(11,7)`, `M(12,9)`, `M(12,8)`, `M(13,10)`, `M(13,9)`, `M(14,11)`, `M(14,10)`, `M(15,12)`, `M(15,11)`, `M(16,13)`, `M(16,12)`, `M(17,14)`, `M(18,15)`, etc., checking live baselines first!).
2. **High-Power C++17 Coset-Clique & Simulated Annealing Search (`-O3`, `OMP_NUM_THREADS=2`):**
   - Build a clean deterministic C++17 search engine that:
     - Enumerates candidate coset representatives (via double-coset reduction / orbit pruning / swap-chain exploration / contraction-extension),
     - Builds the exact compatibility graph on cosets ($r_i \sim r_j \iff \min_{g \in G} d_H(g r_i, r_j) \ge d$),
     - Runs fast exact branch-and-bound max-clique + multi-start tabu/ILS clique search + free-coset annealing (`OMP_NUM_THREADS=2`) to find coset-union families strictly larger than the live published lower bound!
   - Target **multiple clean world records** (aim for 3–10+ cells beating every known published lower bound; if a single mega-cell yields a massive jump, certify it completely plus adjacent cells!).
   - Verify deterministic C++17 replay reproduces every winning set of generators and coset representatives byte for byte.
3. **Zero-Shared-Code Independent Verification:**
   - Write **two independent stdlib-only Python verifiers** (`oracle_a.py` and `oracle_b.py`) that independently verify:
     - Subgroup closure & exact size $|G|$ (re-generating $G$ from explicit generators and checking group axioms + exact minimum non-identity Hamming distance $\ge d$ when $G$ is nontrivial),
     - Exact pairwise minimum distance $\ge d$ between every pair of cosets (and directly on the full expanded permutation list when $|C| \le 20{,}000$!),
     - Exact cardinality $|C| = m |G|$ (every element is a valid bijection on $\{0,\dots,n-1\}$, zero duplicates),
     - Identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`,
     - Adversarial tamper-rejection tests (swapping two entries in a representative, duplicating a coset, lowering distance by 1, breaking subgroup closure -> non-zero exit!).
4. **Zero-Axiom `Init`-Only Lean 4.37.1 Formal Proofs (CRITICAL!):**
   - Create `deliverable/lean/` with `lean-toolchain` = `leanprover/lean4:v4.37.1` and **ONLY `import Init`** (NO Mathlib, NO `sorry`, NO custom `axiom`, NO `native_decide`!).
   - Prove the exact finite group / left-invariance coset-union theorem AND every certified lower bound `M(n, d) >= size` cleanly so **`#print axioms` prints ZERO axioms (or standard axioms only if unavoidable — strongly prefer ZERO axioms!)** and both `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` exit 0 cleanly under 2 GiB RAM!
   - **CRITICAL RAM SAFETY RULE:** NEVER run bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` inside `deliverable/lean/`!
   - Delete `.lake/` completely before computing `SHA256SUMS`!
5. **Deliverable Hygiene, `apros` Gate & Packaging:**
   - Place all shippable artifacts cleanly inside:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local35_permutation_arrays_records/deliverable/`
     (zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, `/home/`, `/Users/`, internal IDs like `LOCAL35`/`LPI-`/`SOP-`/`Track S`/`EXP-Q`/`AUDIT-`/`CS-`, model/vendor/CLI names, or em-dashes `—`).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <file> --dupes --strict` (`0` failures, `0` warnings) on ALL public Markdown files (`README.md`, `FINDINGS.md`, `REPORT.md`, `WHY_PEEL.md`).
   - State honest scope: exact known upper bounds vs new certified lower bounds; optimality and priority beyond fetched 27 Dec 2026 sources remain open.
   - Generate `deliverable/SHA256SUMS` (sorted), verify `sha256sum -c SHA256SUMS` RC=0, create archive `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local35_permutation_arrays_records/permutation-arrays-records.zip`, and verify clean extraction matches byte for byte.
6. **Concise Receipt (`<= 35 lines`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local35_permutation_arrays_records/ASTRA_LOCAL35_RECEIPT.md` summarizing every beaten cell (`(n, d)`, live lower bound, new certified lower bound, gain, group/coset structure, upper bound), Lean 4.37.1 build + `leanchecker --fresh` + `#print axioms` summary, C++/Python 3-mode + tamper checks, `apros` gate result, `SHA256SUMS` count & digest, and archive SHA-256.
