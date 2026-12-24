# Build & Self-Publish `Foundation-0/combinatorial-game-nimber-certs` (Exact Sprague–Grundy, Nim-Sum XOR, Wythoff Quadratic Inequalities, Misère Obstruction & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/combinatorial-game-nimber-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/combinatorial-game-nimber-certs`.

## Mathematical Core (Zero-Shared-Code Exact Integer/Dyadic Combinatorial Game Certificates + Obstructions)
Establish exact integer and dyadic-rational algebraic certificates and obstructions for **combinatorial game theory**:
1. **Exact Sprague–Grundy & Nim-Sum XOR Certificates:**
   - For impartial finite DAG games (multi-heap Nim, subtraction games $S \subset \mathbb{Z}_{>0}$, Kayles, Grundy's splitting game, and disjunctive sums $G_1 + G_2 + \dots + G_k$), certify exact $\operatorname{mex}$ Grundy values $g(v) = \operatorname{mex}\{g(u) : v \to u\}$ via explicit witness transitions for every $0 \le r < g(v)$ and exhaustive non-membership proof for $g(v)$ itself!
   - Certify the exact **Sprague–Grundy disjunctive sum theorem** $g(G_1 + G_2) = g(G_1) \oplus g(G_2)$ by exact DAG isomorphism against direct product-graph $\operatorname{mex}$ evaluation, proving exact P-position ($g = 0$) and N-position ($g > 0$) kernel invariants (every move from P lands in N; every N-position carries an explicit winning move witness to P!).
   - Certify exact **ultimate periodicity** of subtraction-game Grundy sequences ($g(n + p) = g(n)$ for all $n \ge n_0$ verified constructively over exact window proofs!).
2. **Exact Wythoff's Game Beatty-Pair & Fibonacci Certificates (ZERO Irrational Floats!):**
   - Certify exact Wythoff cold (P) positions $(a_n, b_n)$ with $b_n = a_n + n$ using **exact cleared-denominator quadratic inequalities** against $\phi = \frac{1+\sqrt{5}}{2}$:
     $$a_n = \lfloor n \phi \rfloor \iff (2 a_n - n)^2 < 5 n^2 < (2 a_n - n + 2)^2$$
     verified strictly in exact `int` arithmetic (ZERO floating-point $\sqrt{5}$!), alongside exact **Rayleigh/Beatty complementary partition** verification ($\{a_n\}_{n\ge 1} \sqcup \{b_n\}_{n\ge 1} = \mathbb{Z}_{>0}$ on finite prefixes) AND exact recursive P/N table agreement!
   - Construct an explicit **binary32 / binary64 floating-point Beatty-drift witness** showing where floating-point $\lfloor n \cdot \texttt{float}(\phi) \rfloor$ first diverges from exact integer quadratic certification for large $n$!
3. **Exact Misère-Play Sprague–Grundy Obstruction & Partisan Dyadic Hackenbush Certificates:**
   - Construct explicit **misère-play obstruction witnesses** proving normal-play XOR fails on misère Nim whenever a move leaves all remaining heaps of size $\le 1$ (e.g., `(2, 1, 1)` where normal-play XOR wins to `(0, 1, 1)` while misère-play requires `(1, 1, 1)` — exact Bouton misère criterion certified!).
   - Certify exact **dyadic-rational partisan Red-Blue Hackenbush values** ($k / 2^m \in \mathbb{Z}[1/2]$) using exact Conway simplicity / stalk-evaluation rules and disjunctive sum monotonicity ($G + (-G) = 0$ second-player win verified exhaustively!).

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `uint64_t` batched multi-heap nim-sum XOR reduction, winning-move witness extraction (first heap $h_i$ with $(h_i \oplus S) < h_i$), and exact post-move P-position verification (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `uint64_t` bitset-based batched $\operatorname{mex}$ (count-trailing-ones `~mask`) evaluation across batched impartial game positions (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/combinatorial-game-nimber-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/combinatorial-game-nimber-certs` (`gh repo create Foundation-0/combinatorial-game-nimber-certs --public --description "Exact integer, dyadic, and AVX-512F certificates for Sprague-Grundy theory, Wythoff games, and misere obstructions"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8I_COMBINATORIAL_GAME_NIMBER_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
