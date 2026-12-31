# SOL-24 · Package Complete Strong-Chromatic-Index Classification & Diagonal-Triple Packing Bounds for Double Covers of $K_{p,q}$

## Primary Sources (Read In Full Before Writing Anything)
1. Exact theorem, proof, and next-strike packing bound (Section 6, lines 103-114):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/PROOFS.md`
2. Supporting replay logs & scripts in:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/`
3. Prior OreStrong Lean / report context (read-only lookup for exact definitions & switching normalization; keep this new bundle 100% self-contained with zero internal IDs!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/`
4. External writing discipline (MANDATORY for ALL `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Target Directory
Create a completely self-contained, PR-ready verification bundle inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ore_strong_double_cover_classification/`

## Mathematical Scope (Self-Contained, Rigorous, Exact Arithmetic ONLY!)
Package, prove in full combinatorial detail, and independently verify in exact integer/combinatorial arithmetic (`int`, `fractions.Fraction`, `math.isqrt` ONLY — ZERO `float` anywhere!):
1. **Exact Setup & Switching Normalization:**
   - Define a 2-lift (double cover) $\widetilde{K}_{p,q}(A)$ of $K_{p,q}$ given by binary edge-sign matrix $A \in \mathbb{F}_2^{p \times q}$ (edges $(u_i, \sigma) - (v_j, \sigma \oplus A_{ij})$ for $\sigma \in \mathbb{F}_2$).
   - Define vertex switching and the canonical normalized sign matrix $S \in \mathbb{F}_2^{p \times q}$ (zero first row and zero first column: $S_{ij} = A_{ij} \oplus A_{i,0} \oplus A_{0,j} \oplus A_{0,0}$), proving switching invariance of isomorphism class and of $\operatorname{rank}_{\mathbb{F}_2}(S)$!
2. **Theorem 1 — Complete Classification of $\chi'_s(\widetilde{K}_{p,q}(S)) = pq$:**
   - **Forward direction ($\operatorname{rank}_{\mathbb{F}_2}(S) \le 1 \implies \chi'_s(\widetilde{K}_{p,q}(S)) = pq$):**
     - $\operatorname{rank}_{\mathbb{F}_2}(S) = 0$: disjoint union of two copies of $K_{p,q}$, where every induced matching has size $\le 1$ inside each copy -> $\alpha'(\widetilde{K}_{p,q}) = 2$, so $\chi'_s \ge 2pq/2 = pq$, and $pq$ colors suffice!
     - $\operatorname{rank}_{\mathbb{F}_2}(S) = 1$: $S = u v^\top$ with both $0$ and $1$ entries on both sides. Prove rigorously via the 8-cycle quotient / vertex-class partition that EVERY induced matching has size $\le 2$ (hence $\chi'_s \ge 2pq/2 = pq$), AND exhibit the explicit exact $pq$-coloring using disjoint pairs!
   - **Converse direction ($\operatorname{rank}_{\mathbb{F}_2}(S) \ge 2 \implies \chi'_s(\widetilde{K}_{p,q}(S)) \le pq - 1$):**
     - Prove rigorously that $\operatorname{rank}_{\mathbb{F}_2}(S) \ge 2$ guarantees a witness submatrix / diagonal triple in the base yielding a valid strong edge-coloring of the double cover with at most $pq - 1$ colors (construct the explicit $(pq - 1)$-strong-edge-coloring algorithmically AND verify every strong-coloring axiom — proper edge-coloring + every color class is an induced matching, i.e., no edge joins two edges of the same color!).
3. **Theorem 2 — Edge-Disjoint Diagonal-Triple Packing Bound:**
   - Prove rigorously that if the base $K_{p,q}$ admits $t$ edge-disjoint diagonal-triple witnesses (explicitly state exact signature/parity conditions for a diagonal triple in the normalized matrix $S$!), then each triple uses its own disjoint palette saving one color (even when witness minors share vertices!), yielding an explicit strong edge-coloring with at most $pq - t$ colors:
     $$\chi'_s(\widetilde{K}_{p,q}(S)) \le pq - t.$$
   - Construct explicit families (including $K_{3,3}$, $K_{4,4}$, $K_{5,5}$, $K_{6,6}$, and asymmetric $K_{p,q}$) demonstrating $t = 1, 2, 3, \dots$ strictly improving upon $pq - 1$, AND verify EVERY constructed coloring directly on the full double-cover graph (checking every pair of same-color edges has distance $\ge 2$ in the line graph, i.e. no shared vertex and no bridging edge in $\widetilde{K}_{p,q}(S)$!).
4. **Exhaustive Exact Verification Across Small Dimensions & Structured Families:**
   - Exhaustive check of ALL switching-normalized matrices $S \in \mathbb{F}_2^{p \times q}$ for small $(p, q)$ (e.g. $(2,2)$, $(3,3)$, $(3,4)$, $(4,4)$ up to clean symmetry/full enumeration where fast — e.g. $3 \times 3$ normalized has only $2^4 = 16$ matrices, $3 \times 4$ has $2^6 = 64$, $4 \times 4$ has $2^9 = 512$!):
     - For EVERY matrix with $\operatorname{rank}_{\mathbb{F}_2}(S) \le 1$: compute exact maximum induced matching size $\alpha'_{\mathrm{ind}}(\widetilde{K}_{p,q}(S)) = 2$ exhaustively (proving $\chi'_s = pq$ with zero gap!), and verify the explicit $pq$-coloring!
     - For EVERY matrix with $\operatorname{rank}_{\mathbb{F}_2}(S) \ge 2$: construct the explicit strong edge-coloring with $\le pq - 1$ (and $\le pq - t$ via greedy/exact packing!) colors and verify 100% of strong-coloring axioms directly on the adjacency matrix of $\widetilde{K}_{p,q}(S)$!
   - Also check concrete higher-dimensional witnesses (e.g. $K_{5,5}$, $K_{6,6}$ with multiple packed edge-disjoint diagonal triples saving $t \ge 2, 3, 4$ colors, plus a concrete non-bipartite / switching-invariance test!).

## Clean Public Architecture & All 5 Hardened Verification Rules (Applying Every Recent Audit Lesson!)
1. **Clean Public Filenames (zero internal tracking tokens in filenames, code, or prose!):**
   - `README.md`, `MANUSCRIPT.md`
   - `verify_ore_strong.py` (primary verifier: exact `int`/`Fraction`/`math.isqrt` ONLY, zero self-comparisons, `--check` default read-only, `--write` refreshes certificate)
   - `independent_oracle.py` (genuinely independent algorithms: e.g., independent GF(2) rank via row-space enumeration vs Gaussian elimination, independent induced-matching search via bitmask clique/independent-set vs edge-pair backtracking, independent line-graph-square coloring validator — zero shared helper imports!)
   - `mutate_ore_strong.py` (strictly separates `semantic_mutants` [>= 28 paired source-logic mutations killed by genuine mathematical check rejection in BOTH primary & oracle, NOT stored digest mismatch!] from `certificate_mutants` [>= 8 certificate-tamper refusals], PLUS >= 6 exception crash controls INCLUDING `ValueError`, `TypeError`, `KeyError`, `RuntimeError`, `ZeroDivisionError`, `OSError` injected inside the active verification scope verifying `crash_as_kill == 0`!)
   - `verify_bundle.py` (master runner: `--check` default strictly read-only, `--write` seals; binary `read_bytes` manifest check rejecting CRLF tampering; symlinked `--root` rejection via `os.lstat` BEFORE `.resolve()`; `TMPDIR`-inside-root guard; rejects unlisted files/dirs/dangling symlinks; AST exactness scan across ALL `.py` files catching floats, `float()`, `int / int`, `int ** negative`, `math.sqrt`/inexact APIs; 3-mode parity `-I -B`, `-I -O -B`, `-I -B -W error`; ZERO internal tracking prefix lists embedded in `verify_bundle.py`!)
   - `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`
2. **Mandatory Verification Before Writing Receipt (Under `PYTHONDONTWRITEBYTECODE=1`):**
   - `apros` gate on ALL `.md` files:
     `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> MUST pass **`0` failure(s), `0` warning(s)**!
   - `python3 -I -B verify_bundle.py --write` -> exit 0.
   - `verify_bundle.py --check` under `-I -B`, `-I -O -B`, and `-I -B -W error` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes!
   - Test `--check` on a real `chmod -R a-w` (`0444/0555`) read-only temp copy (then `chmod -R u+w && rm -rf`), relative `--root`, AND symlinked `--root` refusal!
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK covering EVERY file except `SHA256SUMS.txt` itself.
   - Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - Do NOT push branches or open a PR yet (blinded frontier audit runs next!).
3. Write a concise `<= 22`-line receipt with exact file inventory, primary/oracle check counts, separate mathematical `semantic_mutants` vs `certificate_mutants` & `crash_as_kill=0` counts, 3-mode stdout SHA256, `0444` RO + relative + symlink-root checks, `apros 0/0`, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ORESTRONG_DOUBLE_COVER_PKG_RECEIPT.md`
