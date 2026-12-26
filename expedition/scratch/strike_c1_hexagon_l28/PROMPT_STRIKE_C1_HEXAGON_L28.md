# Strike C1 — Independent Exact-$\mathbb{Z}$ & Lean 4 Audit of Hexagon `2612.04215v1` (*Fermat's Exact Polygonal Multiplicity Problem*)

**Output directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/strike_c1_hexagon_l28/` (already exists — NOTE: `hexagon_extracted.txt`, `oeis_A063778.txt`, `oeis_A063778_entry.txt`, and `oeis_A177025.txt` are ALREADY extracted/downloaded right here in the cwd! Use them directly instead of re-fetching!)
**Primary source PDF already downloaded:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23/hexagon_2612.04215v1.pdf`
**Prior summary:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23/SUMMARY_HZ.md`

## Mission
`hexagonmath.org/2612.04215v1` is explicitly flagged **"primarily AI-generated, no human understanding"** and has **NO public code or Lean repo**, yet makes sharp exact number-theoretic claims:
1. $A(2^m) = \tau(m) - 1$ (answering Fermat 1641: $2^{2^k}$ is polygonal in exactly $k$ ways), relying on $2^d - 1 \mid 2^{m-d} - 1 \iff d \mid m$ (or equivalent exact divisibility criterion — verify exact statement from the PDF!).
2. $A(2^m + 1) = \tau(u)$ (check exact definition of $u$ and all hypotheses in the PDF!).
3. Theorem 3.1 (CRT multi-clock synchronizer): every multiplicity $k$ has positive natural density $\ge 1/(8 D^2)$ (kill gate P3: for $k=3$, $D=168$, density $\ge 1/225792$, index set $\{2,4,8\}$).
4. **Headline computational claim:** Exact minimal integer with polygonal multiplicity $28$ is **$L(28) = 14{,}189{,}300{,}403{,}201$** (via a gcd-compatibility graph with max clique 19 + group accumulation).

Because this paper is AI-generated with zero verification artifacts, **either independently confirming it in exact-$\mathbb{Z}$ + Lean OR finding a concrete counterexample / proof gap / smaller $L(28)$ is a high-signal discovery!**

## Concrete Deliverables
1. **Extract & audit every main theorem statement and proof step** from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23/hexagon_2612.04215v1.pdf` (read exact formulas and definitions — e.g. convention for $s$-gonal numbers $P(s, r) = r + \frac{r(r-1)}{2}(s-2)$ with $s \ge 3, r \ge 3$ vs $r \ge 2$! Check the paper's EXACT convention!).
2. **Zero-shared-code exact-$\mathbb{Z}$ Python verifier** (`verify_hexagon_fermat.py`, stdlib `int`/`math.isqrt`/`math.gcd` ONLY, R4 3-mode clean: `-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s):
   - **Test 1 (`A(2^m)` & `A(2^m + 1)`):** Exhaustively compute exact polygonal multiplicity $A(n)$ via exact divisor enumeration for $2^m$ ($m = 1..20$) and $2^m + 1$ ($m = 1..20$), checking every single value against the paper's formulas! Report ANY edge-case discrepancy (e.g. small $m$, $m=1,2$, convention boundary!).
   - **Test 2 (CRT Multi-Clock Synchronizer, Kill Gate P3):** Explicitly construct the $k=3$, $D=168$ CRT class, verify exact polygonal representations for every $n$ in the residue class (and verify exact density $\ge 1/225792$ and index set $\{2,4,8\}$).
   - **Test 3 (Exact `L(28) = 14,189,300,403,201` Audit!):**
     - Factor $N = 14{,}189{,}300{,}403{,}201$ (and $2N$!) completely into exact primes,
     - Enumerate ALL exact valid $(s, r)$ polygonal representations of $N$ (with exact verification $P(s, r) = N$) to determine the **TRUE** multiplicity $A(14{,}189{,}300{,}403{,}201)$! Is it really `28`, or something else?!
     - Check smaller known OEIS A063778 / A177025 values $L(k)$ for $k = 1..15$ AND audit the paper's proof/search bound claiming no smaller integer has multiplicity `28` (verify the gcd-compatibility graph & max clique 19 claim independently in Python!).
3. **Lean 4 formalization** (`HexagonFermat.lean`, standalone zero-Mathlib `lean` check via `lean` on PATH or lightweight Lean file) proving Theorem 1.1's exact algebraic core ($2^d - 1 \mid 2^{m-d} - 1 \iff d \mid m$ and exact polygonal representation count characterization for $2^m$, $m \le 12$ + general theorem if clean; `0` sorry, `0` custom axioms).
4. **Write reports** under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/strike_c1_hexagon_l28/`:
   - `STRIKE_C1_REPORT.md` (dual-layer style: jargon-free first-principles human summary first, then complete exact-$\mathbb{Z}$ receipts, factorizations, every $(s, r)$ witness of $14{,}189{,}300{,}403{,}201$, proof audit of every theorem in the PDF, and explicit `VERIFIED` / `PARTIAL` / `FALSIFIED` verdict per claim!)
   - `SUMMARY.md` (`<= 28` lines, exact verdicts on Thm 1.1, Thm 1.2, Thm 3.1, and `L(28)`).
