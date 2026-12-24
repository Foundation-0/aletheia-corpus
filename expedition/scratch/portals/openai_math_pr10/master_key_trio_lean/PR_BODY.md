## Square-Completion Master Key, Sharp Spectral Defect, Binary Witt Pole-Cap Jump, & Sparse Rationality

Adds `master-key-spectral-defect-witt-threshold/`, a self-contained **Pure-`Init` Lean 4.36.0** library (**91 proved theorems**, zero Mathlib, zero `sorry`/`admit`/`native_decide`/custom axioms) paired with an exact integer/rational verification suite (`verify_master_key_trio.py`, zero floats, zero bare `assert`s).

### Main Theorems (`91` Pure-`Init` Lean 4.36.0 Results)

1. **`SpectralDefectKey.lean` (51 theorems):**
   - **Square-completion & $k^2$-scaling injectivity:** proves the algebraic identity
     $$\left(\frac{\|z\|^2}{u} + h\|z + t\|^2\right)(1 + hu) = h\|t\|^2 + \frac{\|(1+hu)z + hu\,t\|^2}{u},$$
     exact attained infimum $\frac{h\|t\|^2}{1+hu}$, and that any budget $\le \frac{h(k^2 D + Ck)}{1+hu}$ holding for unbounded $k$ forces $\|t\|^2 \le D$; strict separation $U^* U > D$ yields torsion-free injectivity (`noTorsionRelation`) and is sharp (`gap_is_necessary`).
   - **Sharp spectral defect cost:** proves $F \ge B_k = \frac{2 k c^2 (d+2)}{d - k + 2}$ for $\ge k$ zero modes in any position, with exact tightness witness at $\lambda = c + \frac{kc}{d-k+2}$ (for $d=4, k=1, c=\frac{1}{4}$ this gives $\frac{3}{20}$); proves $\sum(\lambda_i - c)^2 < c^2 \implies$ full rank (tight at $\mathrm{diag}(c,\dots,c,0)$), $F < B_1 \implies$ full rank, Markov defect count, and the flag double-count sandwich $2m \le W \le m + \mathcal{Q} \implies m \le \mathcal{Q}$.

2. **`WittPoleCapJump.lean` (16 theorems):**
   - Formalizes the exact exponent polyhedron $4g \le 3T, 2g \le D, 8g \le 4T + D \iff G^a H^b X^c$ and proves the exact minimum thresholds for all $g$:
     $$\lceil 4g/3 \rceil \quad\text{(finite charts only)} \qquad\longrightarrow\qquad \lceil 7g/5 \rceil \quad\text{(with pole cap } D = T + g\text{)},$$
     with exact jump $\ge \lfloor g/15 \rfloor$ (zero iff $g \in \{0,1,2,4,5,7,10\}$).
   - Kernel-verified `decide +kernel` checks on $\mathbb{F}_2[x,y]$ bitmask rows: generator weights $(3,3,4,8)/(2,2,3,4)/(1,1,2,2)$, explicit witnesses attaining both thresholds for all $g \le 50$, and exhaustive non-existence one below both thresholds for all $g \le 6$. (Explicitly scoped: the geometric graph-restriction stripping steps for all $g$ are formulated as explicit hypotheses, shown consistent via the polyhedron.)

3. **`SparseRationalityAndWeighted.lean` (24 theorems):**
   - **Sparse rationality boundary:** formalizes the Burnside/Chebotarev model $\alpha d \delta \le 1 \implies (\alpha\delta > \tfrac12 \implies d = 1)$ with sharp equality at $\frac{1}{2}$ attained by the $\mathbb{Z}/2$ ($\mathbb{Q}(i)$) model, plus kernel verification that $x^2 + 1$ splits mod odd primes $q < 400$ iff $q \equiv 1 \pmod 4$ ($37/77$ primes).
   - **Weighted dependence separation:** proves $\|Uv\|^2 > 4\beta\left(\sum |v_i| r_i\right)^2$ ($R_i = r_i^2$) plugs directly into the master key (`weighted_separation`), with Cauchy–Schwarz Loewner majorant, sharp $\theta \uparrow \frac{1}{3}$ coefficient $4$, retained tilt, and $\frac{9}{8}$ gap.

### Verification

- **Lean 4.36.0 (`-DwarningAsError=true`):** `lake build --wfail` from clean `.lake` passes with 0 warnings/errors.
- **Standalone Kernel Replay:** `leanchecker -v` passes on all 3 modules; `leanchecker --fresh` passes from scratch on all 3 modules (45s / 83s / 52s).
- **Axioms (`CheckAxioms.lean`, 91/91):** 82 `[propext, Classical.choice, Quot.sound]`, 4 `[propext, Quot.sound]`, 3 `[propext]`, 2 axiom-free. Zero `sorry`/`admit`/`native_decide`/custom axioms.
- **Exact-Arithmetic Verifier (`verify_master_key_trio.py`):** `Fraction`/`int` only, zero floats/bare asserts; confirms $g \le 50$ thresholds, 860 caps, exhaustive $g \le 6$, 1,680 tight + 5,040 perturbed spectra, and 480 tilt cases with byte-identical stdout (`096902c3828469982a7357c712c7f734822dba19df15310fea242957768da5c6`) across `-I -B`, `-I -O -B`, and `-I -B -W error`.
