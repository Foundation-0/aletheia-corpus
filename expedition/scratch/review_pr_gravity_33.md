The shell-concavity theorem, the 102-galaxy SPARC sweep, and the NGC 1003 gas-map falsification all hold under independent reconstruction, yet the operational thresholds printed in `README.md` cannot serve as decision boundaries because several of them round inward and reject a true $F(b)$ hypothesis inside the stated error budgets.

### What verifies cleanly

(All file references below are relative to the PR's research dossier directory.)

- **Checksums and static hygiene:** all 22 entries in `SHA256SUMS` match, and all seven Python modules (`decide.py`, `diagnostics.py`, `gasmap.py`, `overlap.py`, `score.py`, `shell.py`, `verify.py`) contain zero bare `assert` statements.
- **Catalogue search sweeps:** recomputing the 102 eligible SPARC galaxies from `data/MassModels_Lelli2016c.mrt` and `data/SPARC_Lelli2016c.mrt` reproduces all `31,823` first/second pair tests, `31,823` NFW pair tests, and `481,743` triple tests—yielding `18` positive design triples in NGC 1003, `322` positive NFW design pairs across 11 galaxies, and `0` candidates passing in the wide stress sweep (with closest absolute contrast gaps $\approx 0.184625$ and $\approx 27.18109$ respectively).
- **Overlap witnesses and gas-force reconstruction:** all 4 witnesses in `overlap.json` reconstruct to within $\approx 1.72\times 10^{-7}$ km/s, and an independent complete-elliptic-integral evaluation of the softened ring kernel reproduces all 24 flat-disk gas-map variants for NGC 1003 (`0.35101285847` nominal worst fractional mismatch; `0.34282090511`–`0.36811277879` across variants; `0/24` within 5%).

### Blocking defect: unsafe rounded operational thresholds

`README.md:36–38,112,140` prints rounded thresholds that move inward relative to the computed values in `scores.json:140,150,183–187` and `diagnostics.json:8–9,120–124,201–206`:

| Quantity | Printed in `README.md` | Computed value |
|---|---:|---:|
| UGC 731 separation $m$ (km/s) | `3.2540` | `3.253980941304049` |
| UGC 731 zero-bias $\sigma_{90}$ (km/s) | `0.6932` | `0.69317219` |
| UGC 731 zero-noise bias ceiling $\delta$ (km/s) | `1.6270` | `1.62699047` |
| UGC 731 wider-map $\sigma_{90}$ (km/s) | `0.022` | `0.02184396` |
| NGC 1003 halo rejection cutoff (`README.md:140`) | `0.2792` | `0.27922082` (`diagnostics.json:8`) |
| NGC 1003 law rejection cutoff (`README.md:140`) | `0.2398` | `0.23978023` (`diagnostics.json:9`) |

Because $m$, $\sigma_{90}$, and the bias ceiling for UGC 731 round up, an instrument budget satisfying the printed guidance fails the theorem: e.g., $\sigma = 0.69319 < 0.6932$ yields $(2.73436879 + 1.95996398)\,0.69319 = 3.2540645328363 > m$.

**Concrete false-rejection witness:** take the genuine $d=1$ empirical-law corner for UGC 731,

$$V_W = (32.77873220837122,\; 73.85891289722250),$$

at zero random noise with hard bias bound $\delta = 1.626995 < 1.6270$. The observed speeds $V = (34.40572720,\; 72.23191790)$ have component errors $1.62699499162878$ and $1.62699499722250$—both strictly within $\delta$—and exact distance $M(V) = 1.6269859474652094\ldots$ The printed cutoff $3.2540 - \delta = 1.627005$ falsely rejects the true $F(b)$ hypothesis, whereas the unrounded margin $3.253980941304049 - \delta = 1.626985941304049$ correctly retains it.

**Required fix:** replace every operational threshold in `README.md` with either exact rational expressions or strictly outward-rounded conservative bounds (e.g., $m \ge 3.2539$, $\sigma < 0.6931$, $\delta < 1.6269$, wider-map $\sigma < 0.0218$, and outward-rounded NGC 1003 cutoffs), or mark all rounded tables strictly descriptive and mandate recomputation from the full-precision source parameters before any rejection decision.

### Additional numerical and oracle checks to tighten

- **Two-sided distance enclosure:** `shell.py:94–134` returns only the lower bisection endpoint `low` for $M(V)$, while `decide.py:14–26` uses that single number for both $M > e$ and $M < m - e$. A lower endpoint can certify $M_{\mathrm{lo}} > e_{\mathrm{hi}}$, whereas rejecting both laws requires an upper enclosure $M_{\mathrm{hi}} < m_{\mathrm{lo}} - e_{\mathrm{hi}}$ (and returning unresolved if neither strict comparison holds). `README.md:43` should also note that the saved `design.json` coefficients are rounded to eight decimals (`shell.py:206–217`).
- **Witness admissibility and mutations:** `verify.py:86–105` reconstructs speeds and checks broad shell ordering on `overlap.json`, without independently verifying the four expected target/branch identities, array dimensions before iteration, membership of $b_W, b_H, s_W, s_H$ in the stress box (`overlap.py:93–123`), or positive finite NFW parameters (e.g., multiplying both `sW` and `sH` by 10 preserves equal speeds while breaking box admissibility). Adding box-membership assertions and targeted refusal mutations closes that oracle gap.
- **CI status:** no GitHub Actions check run is recorded on this PR, so verification currently relies entirely on local offline runs (`verify.py`).

### Algebraic link to weighted-variance relaxation

For three ordered volume coordinates $X_i = r_i^3$ ($X_1 < X_2 < X_3$) and $Y_i = r_i^2 H_i$, write spacings $a = X_2 - X_1$, $b = X_3 - X_2$, slopes $s_1 = (Y_2 - Y_1)/a$, $s_2 = (Y_3 - Y_2)/b$, and defect $L = bY_1 - (a+b)Y_2 + aY_3 = ab(s_2 - s_1)$. The weighted slope variance satisfies

$$\min_c \left[a(s_1 - c)^2 + b(s_2 - c)^2\right] = \frac{L^2}{ab(a+b)}, \qquad \min_{t_1 \ge t_2} \left[a(s_1 - t_1)^2 + b(s_2 - t_2)^2\right] = \frac{[L]_+^2}{ab(a+b)},$$

providing a quantitative measure of shell-concavity violation alongside the signed contrast. Under the embedding $Z_i = (X_i+Y_i, X_i-Y_i)$ with interval form $D_{ij} = 4(X_j-X_i)(Y_j-Y_i)$ and balanced weights $q = (b, -(a+b), a)$, the probe $\Delta_{13} = \sum_{i=1}^3 q_i (D_{i1} - D_{i3})$ satisfies the exact identity $\Delta_{13} = 4(a+b)L$, linking the discrete shell-concavity test directly to the weighted-variance energy loss $\sum_{i<j} h_{ij}|d_{ij} - \bar d|^2$ in `Foundation-0/incentre-lattices#117` (`results/bulk-shear/PROOF.md:97–105`).
