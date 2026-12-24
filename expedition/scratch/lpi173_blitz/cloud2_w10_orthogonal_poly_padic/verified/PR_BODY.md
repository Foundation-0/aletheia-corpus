## Summary

Adds `studies/reversed-laguerre-dyadic-valuation-law/`: a standalone Pure-`Init` Lean 4.36.0 development (20 public theorems, zero Mathlib imports) together with an exact-integer Python verification script for a sharp dyadic valuation law governing mixed differences of reversed Laguerre polynomials.

## Theorem

For integers $a\ge 0$, $b$ and $R_{a,b}(z)=\sum_{j=0}^{a}\binom{a}{j}b^{\underline j}z^j$, let
$B=\Delta_{h_1}\cdots\Delta_{h_r}[x\mapsto R_{a,b}(2x)]$ for integer steps $h_i$, let $S=\sum_i h_i$, and put $U=(a-r-1)(b-r-1)$ and $n=v_2(2^{r+1}a^{\underline{r+1}}b^{\underline{r+1}}\prod_i h_i)$. For all $x,t\in\mathbb Z$ and $k\ge 0$,
$$
B(x+2^k t)-B(x)\equiv 2^{n+k}t\bigl(1+U(2^k t+S)\bigr)\pmod{2^{n+k+1}}.
$$
Hence $v_2(B(x+d)-B(x))=n+v_2(d)$ for all $x$ and nonzero $d$ if and only if $U$ is even; for odd $U$ every $x$ fails at $d=1$ when $S$ is even and at $d=2$ otherwise. For even $U$ each target $y\equiv B(0)\pmod{2^n}$ has a unique solution class modulo $2^k$ to $B(x)\equiv y\pmod{2^{n+k}}$, computed digit by digit by `lift`. For odd $U$ and even $S$, both parity branches lift uniquely at scale $n+1$ onto the same target ball.

## Verification

- **Lean 4.36.0 (`lean -DwarningAsError=true`):** exit 0, zero warnings, `import Init` only; zero `sorry`, custom axioms, `native_decide` or `partial`.
- **Axiom audit:** all 20 public theorems depend on a subset of `[propext, Classical.choice, Quot.sound]` (`rook` uses only `[propext]`).
- **Kernel replay:** `leanchecker -v` and `leanchecker --fresh` both exit 0.
- **Exact Python (`verify_laguerre_dyadic_law.py`):** zero floats, zero AST `Assert` nodes; output `OK` is byte-identical across `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`.

## Files

- `studies/reversed-laguerre-dyadic-valuation-law/LaguerreDyadicLaw.lean`
- `studies/reversed-laguerre-dyadic-valuation-law/verify_laguerre_dyadic_law.py`
- `studies/reversed-laguerre-dyadic-valuation-law/README.md`
- `studies/reversed-laguerre-dyadic-valuation-law/manifest.json`

## Novelty

Targeted literature searches found no matching result. Publication priority remains unverified; not peer reviewed.
