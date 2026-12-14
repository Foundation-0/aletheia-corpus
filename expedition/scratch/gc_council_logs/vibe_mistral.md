# Cross-Domain Exact-Operator Convergence Dossier

## 1. The Unifying Theorem: Universal Wilkinson-Tube Sign-Stability & Two-Tier Escalation Law

**Setup (coordinate-free).** Let $\Phi: X \to \mathbb{R}$ be an exactly defined scalar operator on a representation space $X$ (admittance determinant, grid Jacobian determinant, Hankel PSD functional, 2×2 determinant, logit margin, passivity Hermitian form), evaluated by a floating-point realization $\widehat{\Phi}$. Let $G$ be the group of representation-preserving transformations acting on $X$ (gauge changes, diagonal equilibrations $DMD$, mean-centering/FWHT conjugation, FMA-free Kahan–Dekker splitting, exact-rational lifting). Write $\Phi_g(x) := \Phi(g\cdot x)$.

**Theorem (Stage A → B).**

**(a) Certified safety radius.** Suppose $\widehat{\Phi}$ satisfies a *backward-stability with explicit defect map*: $\widehat{\Phi}(x) = \Phi(x + \delta(x))$ with $\|\delta(x)\| \le u\,\omega_\Phi(x)$, where $u$ is the unit roundoff and $\omega_\Phi$ the *exact* Wilkinson complexity (condition) functional of $\Phi$. Then the certified tube radius is

$$\rho_\varepsilon(x) \;:=\; u\,\omega_\Phi(x)\,\|\nabla\Phi(x)\| \;+\; \varepsilon_{\mathrm{comp}}(x),$$

and outside the tube the sign is exact:

$$|\Phi(x)| > \rho_\varepsilon(x) \;\Longrightarrow\; \operatorname{sgn}\widehat{\Phi}(x) = \operatorname{sgn}\Phi(x).$$

Under upstream representation drift $\delta h$ (V5's MoE router case), the error composes by the chain rule exactly:

$$\omega_\Phi(x(h+\delta h)) \;\le\; \omega_\Phi(x(h)) \;+\; \|\nabla_x \omega_\Phi\|\,\|\delta h\| \;+\; \tfrac12 L_{\omega}\|\delta h\|^2,$$

which is precisely why 78–81% of router flips originate in $\delta h$ and why margin $\Delta(z)=z_{(1)}-z_{(2)}$ (AUROC 0.92–0.946) is the observable proxy for $\rho_\varepsilon$: flips concentrate where $|\Delta| \lesssim \rho_\varepsilon$. The same radius explains V2(B): $\det H = -805306368/2^{30}$ with $|\det H| \ll u\,\omega_H$ sits *inside* the tube, so binary64's $+0.75$ is not a bug but an in-tube coin flip.

**(b) Structural dichotomy.** Define the *gauge-normalized tube ratio* $R_g(x) := \rho_\varepsilon(g\cdot x)/|\Phi(g\cdot x)|$. Then:

- **Conditioning-fixable / gauge-ejectable:** $\exists g\in G$ with $R_g(x) < 1$ (strictly, with margin). This is exactly the regime of diagonal Hankel equilibration ($K_{\mathrm{cliff}}$ 18→40, flips 51.5%→0/1000), MC-FWHT (92% of DC-spike loss removed), De Groote gauge descent (6 new $\mathbb{Z}$-schemes), and FMA-free splitting (0/12,000 flips).
- **Intrinsic boundary / escalation-required:** $\inf_{g\in G} R_g(x) \ge 1$. These are points where the exact operator itself is degenerate and no representation change helps: $\det Y_{II}=0$ resonances, AC-PF saddle-node noses ($\det J = 0$, phantom convergence past $P_{\max}$), exact ties $z_{(1)}=z_{(2)}$, and orbit-invariant mod-4 Farkas obstructions (gauge-invariant, since $y^\top A \equiv 0, y^\top b \equiv 1 \pmod 2$ is preserved by the whole $GL$-orbit).

**(c) Optimal two-tier law.** Run the cheap tier $\widehat{\Phi}$ always; escalate to exact arithmetic iff $|\widehat{\Phi}(x)| \le \tau$ with threshold $\tau^\star = \sup\{\rho_\varepsilon(x) : x \text{ in distribution}\}$. Expected cost is minimized at $\tau^\star$ (any $\tau > \tau^\star$ admits silent flips, any $\tau < \tau^\star$ pays false escalations), yielding the measured 0/10,600 flips at 2.50% escalation and +2.18% median latency.

---

## 2. Two Cross-Pillar Transfers (not yet built)

**Transfer 1 — Exact Hankel-PSD witness as a router-margin gate (V6 → V5).** Replace the heuristic bottom-10% margin escalation with the exact moment-matrix test: for router logits $z$, form the Hankel matrix $M^{(K)}$ of centered moments of the softmax-weighted expert distribution and escalate iff the *exact rational* Cholesky/PST test on $M^{(K)}$ fails at radius $\rho_\varepsilon$. Exact algorithm: compute moments in `Fraction`, run Wilkinson-rank PSD check, escalate on $\lambda_{\min} \le \rho_\varepsilon$. Breaks the V5 obstruction that 54.5–76.9% of flips survive exact-FP16 routing: those flips live inside the tube of the *distribution*, not the point logit. Implementable in <150 lines of zero-float Python; kill gate: flips above median margin must drop below 0.1% on the 8B quantized trace; matched null = random-moment Hankel control.

**Transfer 2 — Mod-4 Farkas dual as a quantization-lift certifier (V3 → V7 NVFP4).** Treat the NVFP4 crest-gate bypass condition as an $\mathbb{F}_2$/mod-4 liftability question: a block is "safely bypassable by the 1-bit crest gate" iff a sign certificate exists; where the orbit-invariant Farkas dual $y^\top A \equiv 0, y^\top b \equiv 1 \pmod 2$ fires, no crest gate can be exact, so escalate. Breaks the lone-spike obstruction (Hadamard spreading into E2M1's coarsest gap): the Farkas cert detects in exact integer arithmetic whether the spike's FWHT image is certifiably unrepresentable, routing those blocks to escalation instead of lossy bypass. Zero-float C11 with `__int128`, <150 lines; kill gate: bypass-eligible blocks with valid cert must show 0 sign flips vs. exact reference, with matched null = random $\mathbb{F}_2$ certificate search.

---

## 3. Top-3 Next-Day Experiments (+EV per dollar)

| # | Experiment | Budget | Hypothesis & kill gate | Null control |
|---|-----------|--------|------------------------|--------------|
| 1 | **Exact-rational Hankel router gate** on the 8B/35B quantized traces (local CPU) | ~$0 local | Margin-AUROC 0.92→≥0.98; kill if flips above median margin > 0.5% | Random-moment Hankel, same escalation rate |
| 2 | **Fused TubeGuard on Blackwell `sm_120a` at production batch sizes** (Brev) | ≤$3.00 (≈1–4 hr) | +2.72% latency holds at B=1024 with 0 sign flips vs strict no-FMA CPU on ≥50k cases; kill if overhead >5% | 2-pass argmax kernel, same data |
| 3 | **Mod-4 Farkas crest-gate certifier in C11 `__int128`** (local, then CI Lean) | ~$0 local + CI | 0 flips on cert-bypassed blocks; ≥90% of lone-spike blocks certifiably classified; kill if cert coverage < 80% | Random $\mathbb{F}_2$ dual search, matched triple count |

All three are strictly non-bio, zero-float verifiable, and each carries a sharp falsifiable gate with a matched null — no GPU spend is required for #1 or #3, preserving the ~$30 HF reserve for any escalation that survives local falsification.