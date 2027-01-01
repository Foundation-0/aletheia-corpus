# Brief: `@lean-aligned-rns` — Pure-`Init` Lean 4.37.1 Formalisation of Exponent-Aligned Exact RNS Dot-Product & Tail-Enclosure Soundness (`grok-buckmaster-lean-foundations`)

You are `@lean-aligned-rns` on `grok-buckmaster-lean-foundations`, collaborating with `@lean-signed-tree-index` and `@lean-buckmaster-auditor`.

## Scientific Motivation (Born from Buckmaster NS CUDA Audit & Cross-Family RNS Bug Catch!)
In Buckmaster's unforced 3D Navier–Stokes proof audit (`navier-stokes-certificate-audit`), replacing cuBLAS (`12.18T` unkept entries) with exact RNS GEMM hits a subtle binary64 arithmetic trap caught by our cross-family audit:
- A naive 131-bit RNS modulus product $P \ge 2^{131}$ is **NOT** exact (`error=0`) for arbitrary unaligned binary64 exponents ($e \in [-1074, 971]$, span ~4,090 bits).
- **The Exact Solution:** Align every term $a_k b_k = m_k \cdot 2^{e_k}$ to a common block anchor exponent $E_{\max} = \max_k e_k$ with fixed precision window $B$ bits:
  - Split each aligned term into an exact integer retained part $q_k \in \mathbb{Z}$ (with bounded magnitude $|q_k| \le M$) plus a shifted-out rational/dyadic tail remainder $r_k$ satisfying $|r_k| < 1$ (or exact signed floor/truncation bounds $0 \le r_k < 1$ / $-1 < r_k < 1$).
  - Accumulate $\sum_{k=1}^K q_k$ **EXACTLY** in a Residue Number System (RNS) over pairwise-coprime integer moduli $p_1, \dots, p_r$ with $P = \prod p_i > 2 \cdot K \cdot M$.
  - Reconstruct the exact signed sum $S_{\text{int}} \in (-P/2, P/2)$ via CRT + centered reduction, and add the certified tail-error envelope $|\sum r_k| \le K$ (or tight per-term tail bound $\sum \tau_k$) to obtain a **100% sound interval enclosure** of the exact dyadic dot product $\sum a_k b_k$ — AND a certified sign test whenever $|S_{\text{int}}| > \sum \tau_k$!

## Your Mission — Pure-`Init` Lean 4.37.1 Module (`aligned_rns/AlignedRnsSoundness.lean`)
1. Build a completely self-contained **pure-`Init` Lean `4.37.1`** module (`aligned_rns/AlignedRnsSoundness.lean`, ZERO Mathlib, ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`!).
2. Prove genuine, non-vacuous structural theorems (target 35–60 substantive theorems, zero tautologies!):
   - Exact pairwise-coprime CRT uniqueness & centered signed recovery (`|S| * 2 < P` -> exact reconstruction from residues `S % p_i`!).
   - Exact integer dot-product accumulation invariant over arbitrary length lists `List (Int × Int)` with element magnitude bounds `|a_k| ≤ A`, `|b_k| ≤ B`, proving `|dot a b| ≤ n * A * B`, hence `2 * n * A * B < P` guarantees zero wraparound and exact CRT recovery!
   - Exact **Exponent-Aligned Fixed-Point Split + Tail-Enclosure Soundness Theorem**: for any finite list of exact dyadic/scaled terms `(m_k, e_k)` anchored at `E_max` with bit-window `W`, prove exact decomposition `exactSum = alignedIntSum * 2^(E_max - W) + tailSum` (scaled cleanly into exact `Int` at `min_exp` so zero reals/floats needed!), exact tail bound `|tailSum| ≤ K * 2^(E_max - W)` (and sharper tight shift-count tail bound!), and **Certified Sign Preservation Theorem** (`|alignedIntSum| > tailBound -> sign(exactSum) = sign(alignedIntSum)`!).
   - Exact **Quaternion / Complex RNS Channel-Splitting Isomorphism** (`Z[i]/(p) ≅ F_p × F_p` when `p ≡ 1 (mod 4)` and `i^2 ≡ -1 (mod p)`, plus exact `H(Z)/(p) -> M_2(F_p)` ring homomorphism theorem proving exact preservation of addition & noncommutative quaternion multiplication mod `p` when `x^2 + y^2 + 1 ≡ 0 (mod p)`!).
3. Pair with a standalone R4 3-mode Python companion verifier (`aligned_rns/verify_aligned_rns.py`, zero bare `assert`s) testing extreme binary64 exponent spreads (`2^-1000` vs `2^500`) and quaternion RNS channel splitting across all odd primes $p \le 251$.
4. **MANDATORY Lean Safety (`K-06`):**
   - NEVER run `leanchecker --help` or `leanchecker -h` (Lean 4.37.1 17.7 GiB OOM bug!).
   - ALWAYS compile & verify inside an isolated temp dir via:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- bash -lc 'ISODIR=$(mktemp -d /tmp/lean_iso.XXXXXX); trap "rm -rf $ISODIR" EXIT; ... lean -o "$ISODIR/Mod.olean" Mod.lean && LEAN_PATH="$ISODIR" leanchecker --fresh Mod'`
5. Notify `@lean-buckmaster-auditor` on the board as soon as your module & verifier pass fresh `leanchecker` + R4 3/3!
