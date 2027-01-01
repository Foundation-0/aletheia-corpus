# Phase-1.5 Adversarial Audit & Phase-2 Staging Report: Rudd `Sym^5(176c2)` $\ell=29$ Selmer/$\operatorname{Sha}$ Forcing & Qutrit `AME(4,3)` / Teufel Edge Barriers

**Ring / Assignment:** `@buckmaster-neon` (`#9245`, `LPI-505` / `LPI-508`, ZERO Grok, ZERO new Astra, ZERO GitHub posts)  
**Date:** `2027-01-01`  
**Audited Sources:**
- `portals_jan01_lpi505/ASTRA_ULTRA_RUDD_SYM5_SELMER.md` (`49,136 B`, `14ecfd50e1c9`)
- `portals_jan01_lpi505/ASTRA_EDGES_APPENDIX.md` (`18,028 B`)
- `portals_jan01_lpi505/astra_{local,duality,budget,edges}_probe.py` (all 4 replayed byte-identically against `astra_*_probe.json` under `python3 -I -B`)
- Raw T0 upstream reference: `raw_t0/n3/tavisrudd_sym5_fano_selmer.html` (§11.2, §15.3) & `raw_t0/n3/tavisrudd_adjacent_odd_descent.html`

---

## 1. Phase-1.5 Line-by-Line Adversarial Audit Verdict: **PASS (All Core Claims Verified; 2 Expository / Hygiene Tightenings Noted)**

### 1.1 Primary Strike — Rudd `Sym^5(176c2)` at $\ell = 29$ (`ASTRA_ULTRA_RUDD_SYM5_SELMER.md` §§1–8)
1. **§2.1 (7-Primary Restriction Price & Parity Amplification — Eq. (2)): PASS.**
   - Verified directly from Herbrand quotient ($|H^1(G, B(F))| = 7^{m-j}$), corestriction–restriction ($7 \ker f = 0 \implies k \le \min(a, m-j)$), nondegenerate alternating Cassels–Tate pairing ($\operatorname{rad}(f(C)) = f(C[7]) \implies b \ge a - k$), and regulator scaling ($\operatorname{Reg}_F(\Lambda)/\operatorname{Reg}_K(U) = 7^{r_K - 2j}\operatorname{Reg}_F(N)$).
   - Extra exponent $e = m + r_K - 2j + b - k = (r_K - j) + (m - j - k) + b$ satisfies $e \ge |u - m|$, $2 \mid e$, and $e = 0 \iff (j = r_K \land b = 0 \land k = m - r_K) \implies u = m$. Thus **$u \ne m \implies e \ge 2$** (a full factor of $\log 7 \approx 1.9459$, exceeding the $1.5835$ residual budget!).
   - **Referee Clarification (Torsion at 3 and 7):** Astra §2.1 & §3 cite Rudd Fano Prop. 11.2 verbatim for *"torsion has order prime to seven"* and *"torsion makes no new contribution"*. Checking Fano Prop. 11.2 directly shows it invokes reduction at $29$ into a group of order $30 = 2\cdot 3\cdot 5$ (which leaves $3 \mid 30$ unexcluded by reduction at 29 alone!). We closed this gap unconditionally:
     - At $p = 7$: for both residue degrees $f \in \{1, 7\}$ at $29$, $\#\tilde{A}(\mathbb{F}_{29^f}) = 29^f + 1 \equiv 2 \pmod 7$, so $B(F)[7] = 0$ unconditionally.
     - At $p = 3$: the 3-isogeny $\phi : E \to E'$ has $\ker\phi$ cut out by $\sqrt{3}$, so on $A = E^{(29)}$ the two 1D Jordan–Hölder characters of $A[3]$ are $\chi_{87}$ ($\mathbb{Q}(\sqrt{87})$) and $\chi_{-29}$ ($\mathbb{Q}(\sqrt{-29})$); neither lies in the Galois closure $\widetilde{F} \subseteq \mathbb{Q}(\mathbb{P}(E[29]))$, whose unique quadratic subfield is $\mathbb{Q}(\sqrt{+29})$ (from simplicity of $\mathrm{PSL}_2(\mathbb{F}_{29})$). Hence **$A(F)[3] = A'(F)[3] = 0$ unconditionally**.
2. **§2.3–2.5 (Real-Place Bernoulli Constant-Mode Subtraction & Budget Ledger): PASS.**
   - Independently verified periodicity of $\phi_n(w) = e^{2 i n \operatorname{Im} w}$ under BOTH periods $2\pi i$ and $-L' + \pi i$, exact Fourier coefficient $\hat H_0(n) = 1/(4 n^2 L')$, Bernoulli $B_2$ sum $\frac{1}{L'}(\frac{\pi^2}{12} - \frac{\pi}{2}|Y| + \frac{Y^2}{2})$, $\mathbf{E}[Y^2] = \rho^2/2$, exact cancellation of $\pm\frac{14}{15}\frac{\rho_c^2}{4L'}$ and $\pm\frac{1}{15}\frac{\rho_r^2}{4L'}$ in $M_1 + \Psi(0)$, and exact match against raw T0 Rudd Fano §15.3 ($c', C'_0, h_{\text{new}}(0) < 1/3 + 1/1000$).
   - Independent outward-rounded `Fraction` interval replay (`verify_rudd_edges.py`, grid $10^{28}$) confirms: $M_1/420 \in [0.377937, 0.377938]$, $D_1 \in [9.509419, 9.509420]$, $m \le 8 \implies n_5 + n_3 \le 55.829488 < 56 \implies \mathbf{55}$, equality at $58$ leaves residual log cost $\le 1.583509 < 1.945910 \le \ln 7$, and $\operatorname{ord}_7(2)=3, \operatorname{ord}_7(3)=\operatorname{ord}_7(5)=6 \implies \sqrt{Z} \ge 8 > e^{1.584} \implies Z = 1$.
   - *Scope note:* As Astra explicitly states, the numerical bounds `58`, `57`, `55` are conditional on Rudd's Hypothesis H and pinned prime-stream enclosures (`astra_spectral_inputs.json`); Astra's `astra_budget_probe.py` uses `assert __debug__` (not R4 `-O` safe), fixed in our independent `verify_rudd_edges.py`.
3. **§3 (Discrete 3-Isogeny Obstruction — Eq. (5)): PASS + Independent Cassels Cross-Check.**
   - Verified `slack = (68.229379 - 58)*ln(29) - (42*ln(3) + 6*ln(3.78) + 0.60) < 0` forces $t \ge 30 - \text{slack}/\ln 3 > 48.454840$; with $6 \mid t$ ($\Phi_7$ irreducible over $\mathbb{F}_3$) and $0 \le t \le 60$, this forces $(t, \dim_{\mathbb{F}_3}\operatorname{Sha}(A/F)[3^\infty]_{\text{new}}) \in \{(54, 36), (60, 24)\}$.
   - **Independent Cassels 3-Isogeny Consistency Check:** $\dim\operatorname{Sel}_\phi(A/F)_{\text{new}} = t + (144 - 2t) = 144 - t$ and $\dim\operatorname{Sel}_{\hat\phi}(A'/F)_{\text{new}} = 60 - t$, so the ratio is identically $3^{(144 - t) - (60 - t)} = 3^{84}$, matching the period ratio $(3^{14})^6 = 3^{84}$ with zero sign/exponent drift!
4. **§§4–5 (Local Duality `(58, 0)` Feasibility & Inverse-Log `a_29 - a_30` Test): PASS.**
   - Independently verified all 29 skew-graph Lagrangians $D_t$ in 10D symmetric Tate space over $\mathbb{F}_{29}$, exact polarizations $\alpha(X^3 Y^2) = s_0^4(3X-2Y)/5$ and $\beta_{\text{ev}}(X^2 Y) = s_0^3(X+Y)$, all 30 norm-1 roots in $\mathbb{F}_{841}$ giving $R$-multipliers `{1: -4, 2: 1, 28: 1, 29: -4, 30: 6}`, and all 841 tail pairs `(1 zero, 28 quintic-only, 28 cubic-only, 784 both)`.
5. **§7 (Tower Exclusion over $F$): PASS.** Simplicity of $\mathrm{PSL}_2(\mathbb{F}_{29})$ + nonsquare determinant $\operatorname{diag}(2^7, 1)$ fixing $F$ guarantees $F$ intersects the $\{2, 3\}$-solvable Griffiths tower splitting field trivially ($\mathbb{Q}$).

### 1.2 Secondary Strike — Qutrit `AME(4,3)` & Teufel Cor. 8.5 Barriers (`ASTRA_EDGES_APPENDIX.md`)
1. **Boundary-Count Refutation & Exact Projective Logical Lie Algebra: PASS.**
   - Independently re-verified all 6 finite-dimensional projective logical Lie dimensions (`two_free_qubits: 6`, `two_qubit_subcode: 0`, `four_free_qubits: 12`, `four_rep_pairs: 2`, `four_422: 0`, `AME_4_3: 0`), disproving any boundary-count-only threshold.
2. **Exact Diagonal Qutrit Minimax `8/27`: PASS.**
   - Verified every step: common row phase product $\det(A)\det(B)\det(C)$, continuous reduction to $SU(3)$, real-trace characteristic polynomial $z^3 - tz^2 + tz - 1 = (z-1)(z^2 + (1-t)z + 1)$ forcing $-1 \le t \le 3$ (hence $|t| \le 1$ on negative real axis), lower bound $1 - (1+9+9)/27 = 8/27$, and explicit attainment by $f=(1,1,-2)$ at $t = \pi/3$ reaching exact logical endpoint $\operatorname{diag}(1, \omega, 1)$ at $t = 2\pi/3$.
3. **Unrestricted `AME(4,3)` Product-Path Barrier `> 9148459/36000000 > 127/500 > 1/4`: PASS.**
   - Audited every single analytic step: pairwise-independence Bessel bound $s^2 \le 1/3$, Birkhoff–von Neumann $S_3$ parity decomposition ($w_{\sigma_+} = a, w_{\sigma_-} = 1-a$) + exact $3/2$ cyclic-orbit frame identity $\implies 1/\sqrt{2}$ factor for centered Hermitian triples, Heron's quartic identity $\implies \|H_j\|_2^2 \le p_j^2/(8 c_j^2)$, strict concavity of $\log(p(1-p))$ on $(0,1)$, the probability-$1/r$ cube-root averaging trick at $z = r\xi$ sending $f(z) = a + bz^3 + cz^4$ to $a + r^3(b+c)$, reference-test duality $e^2 + r^2(d - A)_+^2 \le B^2$, monotonicity of $x^2 - r^2(x - A)_+^2$ on $[0, 303/400] \subset [0, 5424/6875]$, and the `3\eta / 6\eta / 7\eta / 21\eta` polar-extension comparison path for simultaneous exponentially-good Teufel full-band control and $>127/500$ outer AME subcode leakage.

---

## 2. Phase-2 Verified Artifacts Staged in `phase2_rudd_edges/`

| Artifact | Purpose & Scope | Verification Receipt |
|---|---|---|
| `verify_rudd_edges.py` (`628` L) | Independent zero-shared-code stdlib `Fraction`/`int` R4 verifier (`0` bare asserts, `0` floats, `0` `/home/` leaks) | **3/3 R4 PASS** (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical `verify_rudd_edges.out.json`; AST asserts = `0`) |
| `RuddEdgesCore.lean` (`341` L) | Standalone pure-`Init` Lean 4.37.1 proof of **27 theorems**: exact 7-Selmer extra exponent/parity/rigidity/`u != 10 -> n5+n3 <= 57`, 3-isogeny `(54,36)/(60,24)` + Cassels `84`, `ord_7(2,3,5)`, $\mathbb{F}_{29}$ inverse-tail `(-4,6)`, `SU(3)` real-trace bound + `8/27` minimax + `Fin 3` path, universal $\mathbb{Z}$ cyclic-orbit frame identity, Heron quartic bound, pairwise-indep $3s^2 \le 1$, quadratic duality monotonicity, and exact `1/4 < 127/500 < 9148459/36000000 < 8/27` enclosure chain | `lean -DwarningAsError=true` RC=`0` + `leanchecker --fresh RuddEdgesCore` RC=`0` (`host_resource_guard.py --pool lean`) |
| `check_axioms.lean` (`29` L) | Axiom audit across all 27 public theorems in `RuddEdgesCore` | **4 zero-axiom (`[]`), 1 `[propext]`, 22 standard-only (`[propext, Classical.choice, Quot.sound]`), 0 non-standard axioms** |
| `SHA256SUMS.txt` | Cryptographic manifest of all Phase-2 files | Verified via `sha256sum -c SHA256SUMS.txt` |

---

## 3. Staging Readiness (`Foundation-0/math0` PR & Constructive Note Assessment for Tavis Rudd)

1. **`Foundation-0/math0` PR Readiness (`READY_TO_STAGE_ON_GO`):**
   - `RuddEdgesCore.lean` + `check_axioms.lean` + `verify_rudd_edges.py` form a clean, self-contained pure-`Init` Lean 4.37.1 module (`27` theorems, zero Mathlib, zero warnings, zero non-standard axioms) ready to stage onto a clean branch of `Foundation-0/math0` once coordinator gives the go-ahead (NO push/PR executed).
2. **Assessment of Constructive Note for Tavis Rudd (Hold Until Coordinator Go-Ahead — Do NOT Post Yet):**
   - **Worth sharing cleanly & concisely (genuine, non-redundant value-adds to `sym5-fano-selmer`, `adjacent-odd-descent`, and `ame-lu`):**
     1. **For `sym5-fano-selmer` / `adjacent-odd-descent`:** (a) Retaining the exact 7-primary restriction price + removing real-circle constant Fourier modes yields $m \le 8 \implies n_5 + n_3 \le 55$ and the sharp degree-30 test $\dim_{\mathbb{F}_7}\operatorname{Sel}_7(E^{(29)}/K) \ne 10 \implies n_5 + n_3 \le 57$ (plus the discrete 3-isogeny forcing $\dim_{\mathbb{F}_3}\operatorname{Sha}(A/F)[3^\infty]_{\text{new}} \in \{24, 36\}$ at equality 58, unconditionally free of 3-torsion via $\chi_{87}, \chi_{-29} \not\subset \widetilde{F}$); (b) the explicit `a_29 - a_30` inverse-tail test after `(a_1, a_2, a_28)` vanish, and the `(58, 0)` local-duality countermodel proving local duality alone cannot close the gap.
     2. **For `ame-lu`:** The improved unrestricted qutrit $\mathrm{AME}(4,3)$ continuous product-path barrier $> 9148459/36000000 > 127/500$ (sharpening $1/4 = 125/500$) together with the exact diagonal minimax $8/27$ and explicit attaining path $f = (t, t, -2t)$.
   - *Keep strictly out of any note to Rudd:* internal sprint identifiers, speculative claims about closing 58 unconditionally (58 remains open), or any unproved assertions about `Sel_7(E^{(29)}/K)`.
