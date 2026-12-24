# Law-4 Full-Text Prior-Art & Novelty Audit: Positive-Part Differences (`h(n)`, `h_2(n)`, Erdos #539)

Conduct a rigorous Law-4 full-text prior-art audit (web + arXiv + erdosproblems.com + literature — ZERO title-memory guessing!) on the exact theorems proved in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/pp_combo3_posdiff/REPORT_POSDIFF.md`.

First read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/pp_combo3_posdiff/REPORT_POSDIFF.md` (lines 1-140) to extract the exact statements and constructions.

Remember the exact equivalence: for $A \subset \mathbb{Z}_{>0}$ of size $n$ with prime-exponent vectors $S \subset \mathbb{Z}_{\ge 0}^d$, the quotient set $Q(A) = \{ a / \gcd(a, b) : a, b \in A \}$ has cardinality $|D_+(S)|$, where $D_+(S) = \{ (x - y)_+ : x, y \in S \}$. This is **Erdos Problem #539** (`https://www.erdosproblems.com/539`).

Audit EVERY SINGLE ONE of these 5 results thoroughly against Erdos-Szemeredi (1983), Granville-Roesler (1999), Freiman-Lev (2003), Sanders, Terence Tao / erdosproblems.com #539 discussion, and ALL 2024-2026 arXiv preprints:
1. **Exact exponent $\inf \log|D_+(S)| / \log|S| = 1/2$** via explicit $q = 2^k$-dimensional sets with $m^{2q - 1}$ points and $\le (3^q - 2^q) m^q$ positive-part differences (so $h(n) \le n^{1/2 + o(1)}$!).
   - Compare carefully against Erdos-Szemeredi (1983), Granville-Roesler (1999), Freiman-Lev (2003), and erdosproblems.com #539! What is the CURRENT best known upper bound on $h(n)$ in Erdos #539?! Is it $n^{2/3}$, $n^{1/2 + o(1)}$, or $O(n^{1/2})$?! **Check exact papers and formulas!**
   - **WAIT — CHECK WHETHER OUR CONSTRUCTION IS ACTUALLY VALID FOR $S \subset \mathbb{Z}_{\ge 0}^q$ (OR HAS ANY SUBTLE ERROR!)** by inspecting `PosDiffBounds.lean` and `REPORT_POSDIFF.md`!
2. **Universal lower bound $h(n) \ge \lceil \sqrt{2n - 1} \rceil$** in every dimension $d \ge 1$ (vs $n \le h(n)^2$).
3. **2D exact growth rate $h_2(n) = \Theta(n^{2/3})$** (both upper and lower bounds — i.e., for $2$-smooth numbers $2^a 3^b$!). Is $h_2(n) = \Theta(n^{2/3})$ already known in the literature or new (`N2`)?!
4. **Exact small-$n$ threshold in ALL dimensions:** $h(n) = n$ for all $n \le 6$ and $h(7) = 6$ in every dimension $d \ge 1$.
5. **Zero-import Lean 4 formalization** (`PosDiffBounds.lean`).

## Deliverables (in CWD `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong`)
- `PRIOR_ART_POSDIFF_SUMMARY.md` (STRICTLY `<=30` lines, exact N0/N1/N2 table + exact status of Erdos #539 in literature + whether our $m^{2q-1} \to (3^q-2^q)m^q$ construction actually beats/matches the state of the art!)
- `PRIOR_ART_POSDIFF_FULL.md` (full citations, URLs, theorem numbers, exact comparisons, caveats)
- Zero em dashes (`U+2014`) and zero en dashes (`U+2013`).
