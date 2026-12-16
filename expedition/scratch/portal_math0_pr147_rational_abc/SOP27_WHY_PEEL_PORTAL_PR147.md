# SOP-27 why-peel · LPI-118 · the rational abc cutoff at $12j+62$

**Peeled: YES** (`BEDROCK_MARKER: YES`). Source: `math0#147` (abu-aska) → reading edition `047631f8` → shipped as `math0#151`.

## Step 1 · What the source says (Law 4, from disk)

- `RationalAbc/Cutoff.lean` L6–11 and `RATIONAL_ABC.md` L80–83: exponent $54+15+1+3q+3h=12j+64$, "one unit of slack" against the published $12j+65$.
- `Cutoff.lean` L37–47: `cutoff_of_height` takes $K=2^{26}(m+1)$ and proves $(100m^3)^{200}3^{100(m+1)^2}\le m^{801}$.
- `Height.lean` L39–41: `HeightBound` gives `cutoffAt ≤ 2^(2^28 j²(j+300)(depth+1)² K)` for any admissible $K$.
- No erratum: the library is correct; the bound is conservative.

## Step 2 · Kill gate and the theorem

Kill gate (stated after the first exploratory computation, before the verifier was written): *if any $j\in[2,400]$ needs $C>62$ with $K=530\cdot759\,g(n)$, or 759 is inadmissible at $n=65$, close as `N0`.* Not triggered.

**Theorem (exact arithmetic, not kernel-checked).** For all $j\ge2$, `cutoffAt (heightEnvelope explicitGrowth) j ≤ tower 2 (12j+62)`; hence `LogGap 12 75` and abc at `tower 3 (12n+87)` under the library's existing named hypotheses. Through `HeightBound` as stated, $12j+61$ is impossible (j=10). With the library's own $K$, the sharp constant is 63.

## Step 3 · Why-peel L0 → L5

| Level | Why? | Answer | Tag |
|---|---|---|---|
| L0 | What was seen? | Library records 1 unit of slack; there are 3 | N1 |
| L1 | Where do 3 units hide? | (a) $(m+1)^3\le2m^3$ costs a full bit; folding $(65/64)^3$ into the block bound costs $0.068$ bits and $j^2(j+300)\le2^{15}$ has $0.080$ bits of room at $j=10$. (b) $K=2^{26}n$ vs $424530\cdot85\,n\approx2^{25.10}n$ needed at exponent 801: 0.895 bits. (c) exponent 801 → 759 (758.5 needed): a further 0.078 bits, so $K\approx2^{25.03}n$ | N1 local |
| L2 | Why does each sub-bit loss cost a whole unit? | The cutoff is $2^{E}$ with $E\le2^{x}$ (`tower 2 x`); $\log_2$ of every multiplicative constant in $E$ adds to $x$, and $x$ is an integer, so each power-of-two rounding costs up to one unit | N0 technique |
| L3 | Why is $j=10$ binding? | $3h=12j-3\lfloor j/11\rfloor-6$ resets every 11 steps; inside block 0 the polynomial $j^2(j+300)$ climbs to $31000=2^{14.92}$ against a fixed cap $2^{15}$, the closest approach of all blocks (block maxima grow $<8\times$) | N1 |
| L4 | Why not 61? | `HeightBound` fixes $E=2^{28}P(j)n^2K$; the growth hypothesis must hold at its threshold $m=2^{n^2}$, forcing $K>530\cdot758.496\,g(n)$, so $E(10)>1.927\cdot2^{181}$ | N1 |
| L5 | Bedrock | Integer exponent arithmetic of a double-exponential envelope; the threshold point of a polynomial-growth hypothesis; $\log_23>1.58496$; $31000<2^{15}$ | **BEDROCK** |

**Law 5 Stage A → B.** Stage A: strip abc, radicals, Witt vectors; keep $E(j)=2^{28}P(j)n(j)^2K(n(j))$, $n=2^{h(j)}+1$, $h$ piecewise-linear with slope $43/11$. Stage B: minimize $\max_j(\lceil\log_2E(j)\rceil-12j)$ over admissible $K$. Transfer to other tower-cutoff chains is a typed map $(P, h, K_{\min})\mapsto C^\ast$; tested only on this chain.

## Step 4 · Neighbour excavation U-1..U-5

| Lens | Result | Evidence |
|---|---|---|
| U-1 slope | the honest slope is $129/11$ (from $3h=12j-3q-6$), not 12; with $A=47/4$ the exponent fits $47j/4+71$ ($j<2500$, binding $j\approx109$); $A=12$ is the least *integer* slope, so `LogGap 12 ·` keeps 12 | exact identity $j\le5000$; bit-length bracket scan |
| U-2 dual readout | `LogGap A (A+C+1)`: the `+1` is base conversion ($\log_2\to\ln$), absorbable by $x\ge n+\delta$; candidate `LogGap 12 (74+ε)` (C is real in `LogGap`) | open, see unlocks |
| U-3 degenerate | small $j$ has huge slack ($j=2$: $E\approx2^{81.8}$ vs $2^{86}$); SizeBound slack 2,151 / 57,322 bits at $j=2,3$ | A10 |
| U-4 cross-pillar | same `heightEnvelope explicitGrowth` in `EffectiveRoth/ExplicitCutoff.lean` and `EffectiveSubspace/BranchA1Helpers.lean`; Stepanov count-vs-dimension (C3); Bruhat–Tits CAT(0) (`hawking#1`, F1) | grep at `047631f8`; C3, F1 |
| U-5 minimal counterexamples | $j=10$ for $12j+62$ under library $K$ and for $12j+61$ under any $K$; $h=X^\delta$ for the binary-form `+2`; $p=2$, $Q=x_1$ for the shift over ℤ ($-1$ vs $1$) and for Hasse | A4, A7, D3, B2/B5 |

## Verification

- `3x -I` byte-identical (`-I -B`, `-I -O -B`, `-I -B -W error`); internal cert `63afdd71…3bab`; shipped `CERT.json` `c63e188d…0fc33` (public subset A/B/D, 53 checks, 7 mutants).
- Internal mutants 8/8; source mutants 5/5 FAIL (claim 61, library K at 62, binary +2, no Witt carries, 801 at 62).
- Independent recomputation by bit lengths agrees (63 library, 62 sharp).
- 0 bare asserts, 0 pycache, 0 host paths; `aletheia audit-check` PASS (study and scratch).

## Novelty accounting (Law 4)

No literature search beyond upstream and our record; no priority claim. N0: the library's own `12j+64` remark; the Frobenius shift (upstream theorem, independently confirmed here); SNF clauses; CN on trees; Artin–Hasse integrality. N1 relative to upstream and our record: `12j+63` with the library's $K$, `12j+62` with exponent 759, the `61` impossibility through `HeightBound`, `LogGap 12 75` / `T₃(12n+87)`, and the sharp `δ+G ≤ 2G'+1`. Value is modest: a tower constant, not new arithmetic. `LAKE_BUILDS=0`.
