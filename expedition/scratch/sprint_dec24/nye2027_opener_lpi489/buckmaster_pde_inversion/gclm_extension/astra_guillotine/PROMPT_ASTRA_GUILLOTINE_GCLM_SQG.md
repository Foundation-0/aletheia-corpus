# Cross-Family Adversarial Guillotine (Codex ULTRA): gCLM Spectral Bifurcation & Universal 2D $\alpha$-SQG $\Pi_2$ Hopf Theorem

Independently audit and attempt to FALSIFY every claim in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/buckmaster_pde_inversion/gclm_extension/NEON_GCLM_SPECTRAL_EXTENSION.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/buckmaster_pde_inversion/gclm_extension/phase2_deep/NEON_GCLM_SQG_DEEP.md`

**STRICT ZERO-SHARED-CODE RULE:** Do NOT import or copy code from Neon's scripts! Write a fresh standalone exact verifier `verify_gclm_sqg_guillotine.py` (pure Python stdlib `fractions.Fraction`, `int`, `math` only where explicitly non-certified; use `Fraction` for all certified inequalities, `0` bare `assert`s, R4 3-mode parity `-I -B`, `-I -O -B`, `-I -B -W error`).

## Claims to Independently Verify or Falsify
1. **Exact Gamma Skew-Weight $w_s(a)$ & Digamma-Laplace Uniqueness of $a=+1$ (De Gregorio):** Independently derive the recurrence & skew-weight $w_s(a) = \frac{\Gamma(s)^2(s+1)}{\Gamma(s-\rho_+)\Gamma(s-\rho_-)}$ and test whether $K_a(u) = e^{\rho_+ u} + e^{\rho_- u} - e^{-u} + e^{-2u}$ truly proves $a=+1$ is the unique positive parameter with both global skew-symmetrization and Hausdorff positivity (try to break this with $a \in (0,1)$ vs $a > 1$!).
2. **Exact 19-Digit `Fraction` Certificate of the $H^2$ Vanishing Cliff $a^*_{H^2}$:** Independently verify the continued-fraction / Laurent barrier proof that `10689464687299591909/10^19 < a*_{H^2} < 10689464687299591910/10^19` and that for $a > a^*_{H^2}$ ZERO $H^2$ unstable modes exist for all $n \ge 2$! Check whether any hidden root or larger $n$ breaks the $H^2$ cliff!
3. **Exact Pythagorean Bifurcation Law for Class $r=0$ on $a \in (0,1)$:** Independently prove or falsify $a_m^{(0)} = \frac{2(2m+1)}{(2m+1)^2+1} \in \{1, 3/5, 5/13, 7/25, \dots\}$ (odd integers jump, even $4/5, 8/17$ do NOT jump) and $N_0^{\text{half}}(a) = \lfloor (\rho_+(a)+1)/2 \rfloor$.
4. **CCF ($a=-1$) Unstable Index 0 & Bifurcation at $a < -1$:** Independently verify $\sigma = i\mathbb{R}$ at $a=-1$ and index $n-1$ for $a<-1$.
5. **Universal Periodic 2D $\alpha$-SQG Kolmogorov Flow ($\alpha \in [0, 2)$) $\Pi_2$ Hopf Theorem:** Independently derive the 5-line proof at $x=1/2$ in $\Pi_2$ ($\beta < \sqrt{3}/2$) that $m_{1/2}(z)^2 + \mu^2 = 0$ has ZERO real roots and a unique complex Hopf pair for ALL $\alpha \in [0, 2)$ (check $\alpha=0$ Euler, $\alpha=1$ SQG `0.242642+0.307257i`, $\alpha \to 2^-$ log-Euler), and check if any boundary $\beta \to 0^+$ or $\beta \to (\sqrt{3}/2)^-$ or non-$x=1/2$ branch breaks the theorem!
6. **Prior-Art Check (`N0`/`N1`/`N2`):** Check rigorously against Jia–Stewart–Šverák, Guo–Jiu, Chen–Hou–Huang (gCLM/De Gregorio), Friedlander–Shvydkoy / Meshalkin–Sinai / Li–Lin (2D Euler/SQG Kolmogorov flow).

## Deliverable (`<=75L`)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/buckmaster_pde_inversion/gclm_extension/astra_guillotine/ASTRA_GUILLOTINE_GCLM_SQG.md` with per-claim verdicts (`SURVIVED_SHIP_MATH0` / `SURVIVED_REFINED` / `FALSIFIED_COUNTEREXAMPLE`), novelty (`N0`/`N1`/`N2`), R4 3-mode parity receipt, and `sha256sum` of `verify_gclm_sqg_guillotine.py`.
