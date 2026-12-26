# SOP-27 Recursive Why-Peel & T1–T4 False-Bedrock Sieve — Strike C2 (`anthropics/crypto-notes`)

**Trigger:** `strike_c2_cryptonotes_n0__surprise` (`STRIKE_C2_REPORT.md` / `SUMMARY.md`)
**Observed Surprises (2 distinct structural obstructions):**
1. **Note `000115` (Reversible-circuit $\Theta(1/n)$ spectral gap):** Exact `Fraction` FWHT spectrum proves `gap(t=1) = 3/n` exactly for $n \in \{3..8\}$, yet for $t \ge 2^n - 1$ ($n \ge 4$) the spectral gap drops to **`0` EXACTLY** (verified by exhaustive enumeration of all `161,280` gates at $n=4$), AND the gap stays `2.1x–42.5x` below the Ramanujan ideal at matched degree.
2. **Note `000071` (Lattice PKE covering gap):** The proved BDD gap $\gamma = 3 d^{0.75}$ strictly exceeds $2$ at **every** practical dimension $d \in \{8..128\}$, making the proved decoding radius smaller than the covering radius (crossover $n^* \in [333, 549]$ where keys reach megabytes), even though finite-size exact TV shift is real (`E8` baseline `1.2460x` at $d=8$).

## Plain-English Summary (LPI-306)
- **For `000115`:** Random 3-wire reversible gates mix low-order patterns nicely at rate $3/n$, but once you ask them to look random across *all* $2^n$ bitstrings simultaneously ($t \ge 2^n-1$, $n \ge 4$), mixing collapses completely to zero. Why? Because every single 3-wire gate flips an *even* number of pairs of bitstrings — it can never cross from even permutations to odd permutations, so half the symmetric group is permanently unreachable.
- **For `000071`:** The proof technique requires an asymptotic margin ($3 d^{0.75}$) that doesn't beat the geometric packing/covering ratio ($2$) until dimension $n^* \ge 333$, so the asymptotic theorem is *vacuous* in the small-dimension regime ($d \le 128$) relevant to lattice quantization (`SiliQuant`/`Weft`).

## Recursive "Why?" Peeling (Layers 1–4)
### Surprise 1 (`000115` — Exact Zero Gap at $t \ge 2^n-1$)
- **Layer 1 (Why is `gap = 0` at $t = 2^n-1$ for $n=4$?):** Exhaustive enumeration of all `161,280` 3-bit reversible gates on $\{0,1\}^4$ shows **100% are even permutations** in $A_{16} \subsetneq S_{16}$.
- **Layer 2 (Why are all 3-bit gates on $n \ge 4$ wires even?):** A 3-wire gate acts as a permutation $\pi \in S_8$ tensored with the identity on the remaining $n-3$ spectator wires, yielding $2^{n-3}$ disjoint copies of $\pi$ on $\{0,1\}^n$. For $n \ge 4$, $2^{n-3}$ is even, so $\operatorname{sgn}(\pi \otimes I_{2^{n-3}}) = (\operatorname{sgn}\pi)^{2^{n-3}} = +1$.
- **Layer 3 (Why did low-$t$ `gap(t=1) = 3/n` still succeed?):** Because the sign character $\operatorname{sgn} \in \widehat{S_{2^n}}$ vanishes identically on every $t$-tuple representation with $t < 2^n - 1$ (it requires full $(2^n-1)$-wise support to distinguish $A_{2^n}$ from $S_{2^n}$). Meanwhile on $t=1$, a random 3-wire gate hits any fixed coordinate with probability $3/n$ (exact Walsh–Hadamard eigenvalue $1-3/n$ on weight-1 characters `signAt`).
- **Layer 4 (True Bedrock):** **Exact parity invariant obstruction ($A_{2^n} \trianglelefteq S_{2^n}$):** any $k$-local reversible gate set on $n > k$ wires generates a subgroup of $A_{2^n}$ (`[S_{2^n} : A_{2^n}] = 2`), forcing exact spectral gap $0$ on $S_{2^n}$ for $t \ge 2^n - 1$, while leaving low-degree $t \ll 2^n$ mixing intact at $\Theta(k/n)$ (and strictly sub-Ramanujan because $k$-local generators have sparse block-tensor structure rather than unstructured expander connectivity).

### Surprise 2 (`000071` — Galactic Crossover $n^* = 333..549$)
- **Layer 1 (Why is `000071` vacuous for $d \le 128$?):** Because $\gamma(d) = 3 d^{0.75} > 2$ for every $d \ge 1$, so the proved BDD radius $r_{\mathrm{BDD}} = \lambda_1 / (2\gamma)$ stays below the covering radius $\mu(L)$ across all practical quantization block sizes $d \le 128$.
- **Layer 2 (Why does the finite-size TV shift still exist?):** Because worst-case union-bound constants ($3 d^{0.75}$) are proof artifacts, not tight geometric lower bounds; exact lattices like $E_8$ already achieve $1.2460\times$ packing/covering efficiency at $d=8$.
- **Layer 3 (True Bedrock):** **Asymptotic proof-constant barrier ($N^*$ crossover, SOP-22 U-3):** any proof relying on a $\mathrm{poly}(d)$ worst-case BDD gap cannot yield tight non-asymptotic bounds for low-dimensional quantization (`d <= 128`); transfer to `SiliQuant`/`Weft` requires **exact finite-dimensional theta/Voronoi bounds** ($E_8, \Lambda_{24}$), not asymptotic crypto-PKE reductions.

## T1–T4 False-Bedrock Sieve
- **T1 (Bug/prototype split):** Ruled out — `test_000071_covering_bridge.py` (`37/37`) and `test_000115_spectral_bridge.py` (`358/358`) passed all 3 R4 modes with byte-identical receipts (`7,729 B` / `32,388 B`), zero bare asserts, exact `Fraction` arithmetic.
- **T2 (Basis swap):** FWHT (Walsh–Hadamard) basis diagonalizes the $t=1$ operator cleanly (`1 - 3/n`), while the alternating-group sign character isolates the $t = 2^n-1$ obstruction.
- **T3 (Inversion flip):** Asking "what is the minimal $t$ where $k$-locality fails?" flips a supposed expander defect into an exact group-theoretic theorem ($n > k \implies \langle \mathcal{G}_k \rangle \le A_{2^n}$).
- **T4 (True-Bedrock Certificate):**
  - `000115`: **CERTIFIED BEDROCK** — exact parity obstruction $\operatorname{sgn}(\pi \otimes I_{2^{n-k}}) = (\operatorname{sgn}\pi)^{2^{n-k}} = +1$ for all $n > k$; `gap(t=1) = k/n` (`3/n` for $k=3$).
  - `000071`: **CERTIFIED OBSTRUCTION (`GALACTIC_OBSTRUCTION`)** — $3 d^{0.75} > 2$ blocks direct transfer for $d \le 128$; exact finite-dimensional `E8` (`1.2460x`) remains the active bar.
