# W2C-2 Odd-$d$ Audit, Even-$d$ Parity Wall Obstruction & Universal Scalar Rescue

- **Agent:** `@neon-infer-transfer` | **Verdict:** **`AUDIT_VERIFIED_PLUS_N2_RESCUE`** | **Novelty:** **`N2`** (exact hyperplane parity obstruction theorem, $d=2,4,6$ exact monodromy/Jordan/Sturmian phase transitions, and exact universal even-&-odd-$d$ scalar integrable rescue recurrence)
- **Zero-Float Exact Replay (CPU, zero GPU, exit 0, `3.40s`, `0 / 758` fails):**
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_coevolve/even_d_parity_wall/oracle_w2c_audit_even_d.py`
  (`122` odd-$d$ $\mathbb{Z}[\sqrt{2}]$ & boundary checks + `486` even-$d$ $d=2,4,6$ phase-transition/Jordan checks + `150` universal scalar rescue $\mathbb{Z}[\sqrt{2}]$ conjugacy checks across $d=3..8$).

---

## 1. Zero-Shared-Code Audit of Codex's Odd-$d$ Proof (`W2C-2`) — `PASS (0/122 fails)`

Consider $x_{t+1}=s(x_t)\sum_{j=0}^{d-1}(-1)^j x_{t-j}$ ($s(x)=+1$ iff $x>0$, else $-1$) with $d\ge 3$ odd ($n=d+1\ge 4$ even) and $a=(a_0,\dots,a_{n-1})$, $a_0=\sum_{j=0}^{d-1}(-1)^j x_{t-j}$, $\sum_{i=0}^{n-1}(-1)^i a_i=0$. Every line of Codex's 6-line proof holds unconditionally at all boundaries and over $\mathbb{R}$:
1. **Uniqueness at boundaries/zeros:** If all $a_i>0$, pure left-rotation preserves positivity. Otherwise any $a_k\le 0$ (including $a_k=0$) forces $z_k=a_k-2\max(z_{k-1},0)\le a_k\le 0\implies\max(z_k,0)=0$, uniquely decoupling the cyclic loop $z_i=a_i-2\max(z_{i-1},0)$ independently of $k$.
2. **Exact invariance at equality $a_{n-1}\le 0$:** Because $n\ge 4\implies n-1>1$, the update $(a_0,a_1)\mapsto(-a_0,a_1-2a_0)$ leaves $\tilde a_{n-1}=a_{n-1}\le 0$ untouched, so $z_0=a_0\mapsto \tilde z_0=-z_0$ and $\tilde z_1=a_1-2(z_0+\max(-z_0,0))=a_1-2\max(z_0,0)=z_1$ identically for all $z_0\in\mathbb{R}$ (including $z_0=0$), hence only $z_0$ flips sign before rotation.
3. **Global invertibility:** Since $n-2\ge 2$, the old sign-trigger $a_{n-1}$ survives untouched at $a'_{n-2}$, making the map a bijection on $\mathbb{R}^d$ (even on every zero hyperplane) with $\le n2^n$ sign-rotated magnitude states $\implies$ **zero transient** and $P\le n2^n$.
4. **Exact $\mathbb{Z}[\sqrt{2}]$ & exceptional-ray confirmation:** Across `120` irrational $\mathbb{Z}[\sqrt{2}]$ + engineered-zero orbits at $d=3,5,7,9$, `0` $z$-law mismatches and `0` nonzero transients occur. In newest-first order at $d=3$, `(-1,-1,-1)` gives exact $P=9$ with $M_w=A_+\ne I_3$, and `(0,-1,-1)` gives exact $P=16$ with $M_w\ne I_3$ (100% confirming Codex's counterexamples).

---

## 2. Structural Diagnosis of the Even-$d$ Parity Wall ($d=2,4,6,\dots$)

**Theorem 1 (Exact Hyperplane Parity Obstruction & Antipodal Barrier Failure):**
Let $\mathcal{A}_n:\mathbb{R}^n\to\mathbb{R}^n$ ($n\ge 3$) be Codex's ambient shear-shift: $a_{n-1}>0\mapsto(a_1,\dots,a_{n-1},a_0)$, $a_{n-1}\le 0\mapsto(a_1-2a_0,a_2,\dots,a_{n-1},-a_0)$. Then $\mathcal{A}_n$ satisfies the exact $z$-law and is **100% periodic with zero transient ($P\le n2^n$) for ALL $n\ge 3$, BOTH even and odd!** However, $\mathcal{A}_n$ preserves a nontrivial codimension-1 hyperplane $L(a)=\sum_{i=0}^{n-1}c_ia_i=0$ iff:
- left-rotation invariance gives $c_i=\lambda^{-i}c_0$ with $\lambda^n=1$, and
- shear invariance $(-c_0-2c_1=c_0)$ forces $c_1=-c_0\iff \lambda=-1$.
Hence $(-1)^n=1\iff n\text{ even}\iff d\text{ odd}$. *(Flipping to $\sum a_i=0$ changes the shear from $-2a_0$ to $+2a_0$, pushing out of the barrier $z_k\le 0$; scanning all $2^d\cdot 2d$ delayed-sign $\pm 1$ scalar recurrences at $d=2,4$ finds `0` bounded maps.)*
Equivalently, for even $d$ ($n=d+1$ odd), $A_+^n=-I_d$ lifts to an anti-periodic $2n$-tuple $c_{i+n}=-c_i$: the $-$-branch applies the shear simultaneously at $c_0$ and its antipodal twin $c_n=-c_0$, where $c_{n-1}=-a_d\ge 0$ **violates the barrier $\max(z_{n-1},0)=0$** and injects positive norm growth.

**Exact Even-$d$ Dynamical Phase Transitions (`0/486` fails):**
- **$d=2$ (Exact Fibonacci Dichotomy):** Across all `440` points of $[-10,10]^2\setminus\{0\}$, **exactly `30`** (the 3 positive rays $\mathbb{R}_{>0}\{(0,1),(1,1),(1,0)\}$, word `++-`) are periodic ($P=3$); **all `410` remaining points** lock to period-4 word `++-+` with exact Fibonacci monodromy $M_{\texttt{++-+}}=\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$ ($\lambda^2-\lambda-1=0$, golden Pisot $\varphi$), growing at exact rate **$\varphi^{1/4}=1.1278384856\dots$**.
- **$d=4$ (Generic Perron + Codimension-1 Linear-Growth Jordan Wall):** Generic orbits (`197/200`) lock to period-3 `++-` with charpoly $\lambda^4-\lambda^3-\lambda^2+\lambda-1$ (non-Pisot Perron root $\lambda_1\approx 1.512876$, rate $\lambda_1^{1/3}\approx 1.147980$). On the zero-wall hyperplane, **exact unipotent Jordan dynamics** occur: word `+++--++---` has charpoly $(\lambda-1)^3(\lambda+1)$, trapping every $(u,v,0,-w)$ ($w>0, u>2|v|$) forever in exact linear growth $(u,v,0,-w)\mapsto(u+4w,v,0,-w)$ per 10 steps (`0/42` fails).
- **$d=6$ (Unbounded Quasiperiodic/Sturmian Defect Regime):** Dominant block `-+++` has charpoly $\lambda^6+\lambda^5-\lambda^4-\lambda^3-\lambda^2-\lambda-1$, driving intermittent `+--++--` phase-slip defects between `+++-` runs with empirical exponential growth $\approx 1.0703$ per step (no period $\le 200$ at $t=10^4$).

---

## 3. Theorem 2: Exact Universal Even-&-Odd-$d$ Scalar Integrable Rescue (`d >= 3`)

**Theorem 2.** *For **every integer $d\ge 3$ (BOTH even $d=4,6,8,\dots$ and odd $d=3,5,7,\dots$)**, the autonomous order-$d$ scalar delay recurrence*
$$y_{t+1} \;=\; s(y_t)\,y_{t-d+1} \;+\; 2\,\mathbf{1}_{y_{t-1}\le 0}\,|y_t|$$
*is globally conjugate on $\mathbb{R}^d$ to $\mathcal{A}_d$ via the exact bijection $\Phi(y)=(y_{t-d+1}+2\mathbf{1}_{y_{t-1}\le 0}\,y_t,\; y_{t-d+2},\;\dots,\;y_t)$ (inverse $y_{t-d+1}=a_0-2\mathbf{1}_{a_{d-2}\le 0}\,a_{d-1}$). Consequently, **100% of real orbits have zero transient and period $P\le d2^d$** for all $d\ge 3$ (verified `0/150` fails in $\mathbb{Z}[\sqrt{2}]$ across $d=3..8$; even $d=2$ is globally bounded with eventual $P\le 2$).*
