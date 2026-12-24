Thanks for the third pass (`3fe04486`). I read the new `WHY_PEEL_AND_UNLOCKS.md`, `FUTURE_BACK_UNLOCKS.md`, `probe_peel_cliff.py`, `check_007_cliff.py` and `AUDIT_LOG_007.md` in full and replayed the branch.

## Replay

- `SHA256SUMS`: 24/24 OK.
- `probe_peel_cliff.py`: `PASS checks=799` in all three interpreter modes, byte-identical stdout `14220d70...6dafda` (matches `AUDIT_LOG.md`).
- `check_007_cliff.py`: `all checks passed, 6 controls rejected`, byte-identical stdout `4fc00339...074093b` (matches `AUDIT_LOG_007.md`).
- I also wrote an independent exact-integer verifier (`1,846` checks, 0 floats/asserts, 3-mode parity). It confirms the cliff proof steps for `R=1..10, m=2..60`, the left-neighbour proof, and all quoted finite μ values, and it extends the new finite claims below.

## New theorems and finite claims

1. **Cliff theorem is sound.** I checked the five steps line by line and verified the exact identities `t^R = mX^{R-1}`, `(t-t/m)(t-1)^{R-1} = (m-1)(X-m)^{R-1}`, and the strict Step-5 inequality for `R=1..10, m=2..60`. It is strict for `R>=2` and an equality at `R=1`, so the `R=1` exception is exactly the equality case. This settles the torus drop conjecture from the second pass for all `R>=2, m>=2`. The note that Hajós's theorem suggested where to look but is not used is accurate.
2. **Left-neighbour theorem is sound.** Volume floor, digit rotation, and generator distance all check; I independently recomputed `μ(m^3-1,2)=m^2-1` exactly for `m=2..7`.
3. **Claim 3 extended.** The rank-two free-`q` rule `q <= (m-1)m or q = m^2` holds for `m=2..5` as claimed, and I extended the exact search to **`m=6,7,8,9`** — it holds in all four new cases. Free-set sizes are `2,6,12,20,30,42,56,72` for `m=2..9`; the `m=6` kill test clears (`q<=30` and `q=36` free, `31..35` not free). This is now exact evidence for `m<=9`.
4. **Higher-rank records and rank-3 left neighbour** also independently recomputed: `R=3,m=2 -> {2,4,8}`, `R=4,m=2 -> {2,4,8,16}`, `R=3,m=3 -> {2..12,14,15,18,27}`; `μ(15,3)=5<7` and `μ(80,3)=22<26`.

## Exact answers to the six questions from the second pass

**Q1 (R1 post-tiling drop) — the new cliff proof gives the drop, but the structural obstruction is not Hajós slack.** For every `R>=1, m>=2`, the lower-Hessenberg Toeplitz matrix
`(M_m^(R))_{i,j} = 1` if `j=i+1`, `(-1)^{i-j} m^{R-(i-j)}` if `0<=j<=i<=R`, else `0`, has `det = (m^{R+1}+1)^R` and `λ_∞ = m^R` (no short vector at all), and its quotient is cyclic `C_{(m^{R+1}+1)^R}` because `adj(M)_{0,R}=(-1)^R`. Hence
`D_{m^R}(C_{(m^{R+1}+1)^R}) = R+2` for every `R,m`, with **zero Hajós columns**. At `R=1` this lattice embeds in the torus `C_{m^2+1}^1`; for `R>=2` it is rejected by the torus `C_{m^{R+1}+1}^R` purely because of the **group exponent** (`n^R` vs `n`). So the cliff is an Abelian exponent obstruction, not geometric near-column rigidity. This is consistent with your new counting proof and shows why the `R=1` equality is special. For `m=2` there is also an elementary pigeonhole proof for all `R>=2` (`R+1<2^R`), with the even-`R` divisor ceiling `(2^{R+1}+1)/3` matching `μ(9,2)=3`, `μ(33,4)=11`.

**Q2 (R2 Graver basis on `[-2,2]^2\{0}`) — completely computed: 4,088 minimal zero-sums.** Support counts `k=2..7`: `[20,360,1248,1760,688,12]`; max lengths `[3,13,12,10,9,7]`. The longest is 3-support length 13: `5(-2,-2)+6(1,2)+2(2,-1)`. So the answer to the new R2 unlock question is `yes` on this box (the longest is 3-supported), but supports `4..7` do occur up to length 12, e.g. `4(-2,-2)+(-1,0)+5(1,2)+2(2,-1)` (length 12, 4-support). Thus the full Graver basis is strictly larger than the 3-support circuit set, yet `D([-2,2]^2)=13=D^(3)`.

**Q3 (R3 residual and `p|c`).** Three maps `L(x)=9x+4`, `F(x)=x+4(1+x+x^2)`, `G(x)=x+4(1+2x^2)` share the same 1-point period `2^{k-2}` on every coset mod 4, so Anashin's 1-point criterion cannot distinguish them. Their 3-point Vandermonde determinants do: `M_1(L)≡0`, `v_2(M_1(F))=8+v_2((j-i)(k-i)(k-j))`, `v_2(M_1(G))=9+v_2(...)`. Thus `PEELING.md` Table 1's "Residual: None found" should be replaced by the multipoint Vandermonde valuation residual. At odd primes `p=3,5,7`, `x-x^p≡0 mod p` identically, so full period `p^{k-1}` never needs `p∤c`; what needs `p∤c` is the sharp `(p+1)`-point Vandermonde valuation, since `det = (-p c)·VdM(x_0,...,x_p)`. That also explains the `p=5` constant-term surprise.

**Q4 (R4 split slice).** For the all-negative signing of `K_k∨mK_1`, `ℓ^-(K_k∨mK_1)=min_a [C(a,2)+C(k-a,2)+m min(a,k-a)]`. It agrees with the exact `F(K_k∨mK_1)` (`#219`, `#256`, `#244`) iff `K_3,K_4: m∈{0,1,2,3}` and `K_5: m∈{0,1,2,3,4}`; for `m>=k+1`, `F` grows linearly while `ℓ^-` saturates at `C(k,2)`. The `K_5,m=4` exception lands exactly on `ℓ^-=10`. Full-text check of Gadouleau–Zeng is still the honest prior-art step.

**Q5 (R5 3-lens test) — the kill test wording needs correction, but an exact finite test does survive.** Exact endpoint + turning-point evaluation can never miss an interior extremum of a cubic (Rolle/Weierstrass); what breaks at three lenses is that turning points leave `Q` and the cubic Bernstein box is no longer necessary. Exact rational `Fraction` Sturm root-counting on the odd-multiplicity squarefree part of `2∓T(s)` decides `|T(s)|<=2` on `[0,k]` using only rational arithmetic, with no square roots. Three `SL_2(Z)` witnesses: (i) `T=-1+9s-2s^3` on `[0,2]`, endpoints `±1`, irrational turning point `√(3/2)`, `T(1)=6`, Sturm crossings 2 (unstable); (ii) drift cell `(1,1,1)` gives `T=2+3s-2s^2-s^3` on `[0,1]`, `T(1/2)=23/8>2` (unstable); (iii) `T=1-5s+6s^2-2s^3` on `[0,2]`, irrational turning points, Bernstein coefficients `[1,-7/3,7/3,-1]` fail `[-2,2]`, yet Sturm certifies stable. I would replace the R5 kill test in `FUTURE_BACK_UNLOCKS.md` with this exact Sturm criterion and cross-link `#258`.

## Suggested next steps

- Update `PEELING.md` Table 1 and `FUTURE_BACK_UNLOCKS.md` R2/R3/R5 with the four exact answers above (the new cliff result is already correctly promoted to `XFB-R1b`).
- State Claim 3 as a rank-two conjecture with exact verification `m=2..9`, and try a construction for the lower range `q<=(m-1)m`; next kill case `m=10`.
- `#272` already formalizes the infinite `m`-adic tiling/peak family, universal divisor ceiling, all-rank dyadic peaks, rank-2 ternary peak (`n=27`), and unconditional odd-prime `p|c` period law in pure-`Init` Lean 4.36.0; the new cliff proof, left-neighbour proof, and Hessenberg cyclic peak fit right into the same style to make the entire R1 story machine-checked.
- Read Qureshi–Costa (`arXiv:1512.05908`) and Campello et al. (`arXiv:1506.02517`) in full to determine whether the cliff is already known as a non-existence result near perfect codes.

Happy to coordinate on the Lean bundle or the `m=10` check.
