# Poincaré Spectral-Gap Program — Lean 4 Formalization (88 Theorems) & 0-Alarm 130+ Digit MPFR Verification

**Open-Source Formal Verification & Numerical Certification Archive** · Updated Dec 31, 2026

> **Start Here:**
> - **Manuscript (PDF & LaTeX Source):** [`paper/Method2_Spectral_Ball_Paper.pdf`](./paper/Method2_Spectral_Ball_Paper.pdf) · [`paper/Method2_Spectral_Ball_Paper.tex`](./paper/Method2_Spectral_Ball_Paper.tex)
> - **1-Page Executive Summary:** [`EXECUTIVE_SUMMARY.md`](./EXECUTIVE_SUMMARY.md)
> - **Full Technical Guide (All 10 Lean Modules & All 8 MPFR Bugfixes):** [`PROJECT_NARRATIVE_AND_MODULE_GUIDE.md`](./PROJECT_NARRATIVE_AND_MODULE_GUIDE.md)

---

## Archive Contents (Complete Buildable Sources, Formal Proofs & Receipts)

| Folder | Contents | Highlights |
|---|---|---|
| [`paper/`](./paper/) | Manuscript [`Method2_Spectral_Ball_Paper.tex`](./paper/Method2_Spectral_Ball_Paper.tex) & compiled 18-page [`Method2_Spectral_Ball_Paper.pdf`](./paper/Method2_Spectral_Ball_Paper.pdf), plus [`genesis_3d_final_render.pdf`](./paper/genesis_3d_final_render.pdf) & [`render_genesis_3d_bw.py`](./paper/render_genesis_3d_bw.py) | Exposition explicitly stating Weil's 1952 RH equivalence, parity-complete two-pole continuum positivity, certified finite-horizon positivity (Tier 2 matched Step 1 + Step 2 $\mu_0>0$ through $L=1.00$, Step 1 `CF_SPD=True` through $L=1.50$), open $L \to \infty$ Track B obstruction, and engineering blueprints |
| [`lean4_88theorems/`](./lean4_88theorems/) | All **10 Lean 4 modules** (`88 / 88` theorems, `3,657` LOC), `lakefile.toml`, `axiom_audit_88.txt`, `build_lean4_receipt.py`, JSON receipt, white-page PDF/HTML | Expanded `3 → 10` modules (`16 → 88` theorems): Stages 1–4, Steps 1.1–3.2, infinite-dim $L^2$ Tonelli proof of Stage 2 Thm. 2.1 (`F(0.085) > 5.3722 > c₀`), Rump SPD/inversion & Lehmann–Temple MPFR bridge (`0` warnings, `0` `sorry`, strictly `[propext, Classical.choice, Quot.sound]`) |
| [`mpfr_v2_0alarms/`](./mpfr_v2_0alarms/) | Complete buildable C99/MPFR solver (`Makefile`, `*.c`, `*.h`, `ARIP_130d_Ball_Verification_Equations.tex/.pdf`), patched `arip_130d_sweep.py`, `405`-case JSONL, `0`-alarm receipt, white-page PDF/HTML, Phase V Track B probe | All **9 real bugs fixed** (incl. Markov MVT Legendre cutting `xc_diff` by `210–232` orders of magnitude, Clean Beurling `+80d → 245–251d`, and Full-Space Optimal Lehmann `A_M c = η B_M c`), **`0 / 5,005` alarms**, `degeneration_free = true`, **12/12 matched Step 1+2 $\mu_0 > 0$ through `L = 1.00` (e/o)**, **20/20 Step 1 `CF_SPD=True` through `L = 1.50`**, and chord `W_sgn=+1` through `L = 1.50` |
| [`s2_guardrail_audit/`](./s2_guardrail_audit/) | Phase IV Consequence Gate `S2` receipt JSON + white-page PDF/HTML report | `5/5` BFS traces, K2 rigor lift (`7 → 0` flags), `4,210 / 4,210` K3 SAT checks (strictly hardware rulebook-audit scope) |
| [`reports/`](./reports/) | All **3 white-page PDF reports** | Lean 4 (88 theorems), MPFR v2 (0 alarms), and Phase IV S2 Guardrail |

---

## Scope & Reproducibility

- **Formally proved in Lean 4:** 88 unconditional theorems including infinite-dimensional $L^2((-L, L))$ zero-prime confining-wall positivity $Z_L > 1$ for $0 < L \le 0.085$ and the Rump/Lehmann–Temple verification bridge.
- **Certified via directed-rounding MPFR:** Finite-horizon Weil positivity through $L = 1.35\text{–}1.50$ (`0 / 5,005` alarms, synthetic off-line spectra cleanly rejected).
- **Open mathematical frontier:** Proving uniform-in-$L$ positivity as $L \to \infty$ (equivalent to the Riemann Hypothesis via Weil's 1952 criterion) remains **open** within this purely spectral real-space framework; the exact exterior-wake Dirichlet spillover obstruction is quantified in `mpfr_v2_0alarms/phase5_trackB_frontier_probe.json`.

```bash
# 1. Verify all 88 Lean 4 theorems (Lean 4.33.1 + Mathlib4)
cd lean4_88theorems && lake build

# 2. Build and run the 130+ digit MPFR directed-rounding ball solver
cd mpfr_v2_0alarms/patched_source && make
python arip_130d_sweep.py --profile exhaustive --extend-L --work-digits 220

# 3. Run the Phase V / Track B exterior-wake obstruction probe
python mpfr_v2_0alarms/phase5_trackB_frontier_probe.py

# 4. Recompile the manuscript PDF
cd paper && pdflatex Method2_Spectral_Ball_Paper.tex
```

---

## Lean 4 Verification Coverage (`88 / 88` Theorems · `10` Modules · `0` Warnings · `0` `sorry`)
![Lean 4 Coverage](./figures/genesis_riemann_lean4_88theorems_chart.png)

---

## License

- **Code & Lean 4 formal proofs** (`*.lean`, `*.c`, `*.h`, `*.py`, `Makefile`, `lakefile.toml`): [**MIT License**](./LICENSE)
- **Manuscript, PDFs, figures, & documentation** (`paper/*.tex`, `paper/*.pdf`, `reports/`, `figures/`, `*.md`, `*.html`): [**CC BY 4.0**](./LICENSE-DOCS)

