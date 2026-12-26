# Receipt — Single Greenlit `claude-fable-5-2` Run: Strong BSD $c_r$ ($r \ge 2$)

- **PR:** https://github.com/Foundation-0/math0/pull/284 (`feat/strong-bsd-covolume-bridge-and-obstruction`, commit `d7fcc7c091b34983fc69cc844f96f1bab80b6920`, `16` files, `+2,986` lines)
- **Model / Budget:** Single greenlit `claude-fable-5-2` (`1/1` spent, `--scope pure-lean`, `--thinking high`, `3660s`)
- **Primary Analysis Reports:**
  - `scratch/lpi180_fable_bsd_cr/DISSECTION_FFBSD_VS_WEAKBSD.md` (`14,069 B`)
  - `scratch/lpi180_fable_bsd_cr/UNNORMALIZED_COVOLUME_BRIDGE.md` (`23,752 B`)
  - `scratch/lpi180_fable_bsd_cr/verify_strong_bsd_cr.py` (`66,981 B`, `162` checks)
- **Core Results (Theorems A–E):**
  - **Theorem A (Triangular-Sum Obstruction):** Triangular prime sum $S_{\mathrm{tri}}(T) = \frac{r}{2} T^2 + \alpha_1 T + \ell_1 + \sum_\rho e^{(\rho-1)T}/(\rho-1)^2 + \sum_m e^{-mT}/m^2$ with $\alpha_1 = \log(2\pi/\sqrt{N}) + \gamma$, $\ell_1 = \sum \gamma^{-2} - \pi^2/6$; the BSD leading coefficient $c_r$ occurs at **no order**.
  - **Theorem B (Isogeny-Class Non-Invariance of $\operatorname{Reg}\cdot|\text{Ш}|$):** $\operatorname{Reg}\cdot|\text{Ш}|$ is not constant on isogeny classes, hence cannot be determined by $L(E,s)$ alone. Every 2-isogeny in odd rank changes it; an explicit rank-2 pair of conductor `2454` achieves ratio **exactly 4**.
  - **Theorem C (Smoothed Partial-Product Envelope under RH):** Dividing the same prime weights by $\log n$ encloses $\log c_r$ within $Z_2/T^2 + 2e^{-T}/T^2$ under RH (`N0`: smoothed form of Goldfeld's observation).
  - **Theorem D (Equivalence & Single-Curve Reduction):** Under $\operatorname{rank}=\operatorname{ord}$, RH, and finite $\text{Ш}$, full Strong BSD reduces to rationality + $p$-adic valuations of $c_r/(\Omega\operatorname{Reg})$ on **one curve per isogeny class**.
  - **Theorem E (Full Isogeny Invariance in Pure-`Init` Lean):** Derived from Cassels' Selmer-ratio formula, Cassels–Tate duality, local formula, and index relations.
- **Verification:**
  - **Lean 4.36.0 (`Init` only):** `54` theorems across `3` modules (`ExplicitFormulaSeparation`, `GramCovolume`, `BsdQuotientIsogeny`); `lake build --wfail` `RC=0` (`8/8` jobs); `leanchecker -v` & `leanchecker --fresh` `RC=0` (`3/3`); axioms: `36` `[propext, Classical.choice, Quot.sound]`, `8` `[propext, Quot.sound]`, `10` none; `0` `sorry`/`admit`/`native_decide`/custom axioms.
  - **Exact Verifier (`verify_strong_bsd_cr.py`):** `162/162` PASS (256-bit & 320-bit fixed-point + exact integer MW indices/torsion/Tamagawa; zero floats, zero `assert`); `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical SHA-256 `22b3e304944e295b44eec4c8d86c2eb503a109a3e8993a904454484cefb00e25`.
  - **Hygiene:** Zero leaks (`RG_EXIT=1`), zero `.lake`/`.olean`, staging clone deleted.
