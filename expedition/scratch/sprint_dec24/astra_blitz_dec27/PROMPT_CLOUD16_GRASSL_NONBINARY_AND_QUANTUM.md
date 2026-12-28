# Codex Cloud Frontier Strike #16: Grassl `codetables.de` Non-Binary Linear `[n,k,d]_q` ($q \in \{3,4,5,7,8,9\}$) & Quantum Stabilizer `[[n,k,d]]_q` World Records

## CRITICAL OUTPUT SIZE RULE (READ FIRST!)
Do ALL your C++17 `-O3` quasi-twisted / constacyclic / matrix-product / algebraic-geometry / Construction X search and EXACT minimum-distance certification inside the Cloud sandbox.
In your FINAL assistant message, output **ONLY** a compact, self-contained Markdown block of **AT MOST 6 KB** containing:
1. Exact live `codetables.de` comparison (URL, exact live Dec 2026 best lower/upper bound `[n, k, d_old..d_up]_q` vs your certified `[n, k, d_new]_q`!).
2. Complete, exact, self-contained algebraic witness for EVERY record code (e.g. exact finite-field modulus polynomial + exact quasi-twisted generator polynomials `g_1(x), ..., g_l(x)` + shift constant $\lambda \in \mathbb{F}_q^\times$, OR exact compact generator matrix over $\mathbb{F}_q$ in hex/base-$q$!) so our local machine can deterministically reconstruct the generator matrix, independently verify exact minimum distance `d_new` in C++/Python, and prove it in `Init`-only Lean 4.37.1 in 60 seconds!

## Mission
Markus Grassl's `https://www.codetables.de/` is THE canonical global benchmark for best-known linear codes `[n, k, d]_q` ($q \in \{2, 3, 4, 5, 7, 8, 9\}$) and quantum stabilizer codes `[[n, k, d]]_2`.
(Note: another worker is scanning binary `q=2`, so focus PRIMARILY on **non-binary fields $q \in \{3, 4, 5, 7, 8, 9\}$** AND **quantum stabilizer codes `[[n, k, d]]_2`** on `codetables.de` — especially low-to-moderate dimension `k <= 16` where exact minimum distance over $\mathbb{F}_q$ is 100% exhaustively certifiable in seconds in C++17!!)

## Exactness & Search Strategy
- Fetch live `codetables.de` entries (`q=3, 4, 5, 7, 8, 9`, `k in [6..14]`, `n <= 256` where `d_lb < d_ub`) and identify high-probability quasi-twisted (QT) / multi-twisted / punctured / shortened / Construction X / X3 / Bose-Ray-Chaudhuri gaps!
- Remember: for a `k`-dimensional linear code over $\mathbb{F}_q$ with `q^k <= 10^8` (e.g. `q=3, k<=14` -> `3^14/2 = 2.4M` nonzero codewords; `q=4, k<=12`; `q=5, k<=10`; `q=7, k<=9`; `q=8, k<=8`; `q=9, k<=8`), **100% EXHAUSTIVE Gray-code enumeration of EVERY nonzero codeword in C++17 `-O3` takes `< 0.5 seconds`!!** And for slightly larger `k`, Brouwer-Zimmermann exact minimum-weight certification with multiple information sets proves exact `d` with ZERO heuristic error!
- Target **3 to 15 strict new world-record codes** beating live `codetables.de` (plus any immediate induced shortening/puncturing/extension improvements)!
- Verify `rank(G) = k` AND exact minimum Hamming distance `d_new > d_old` exhaustively (ZERO Monte-Carlo / heuristic estimates!).
- Keep your FINAL message **<= 6 KB** with exact compact witnesses!
