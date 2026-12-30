# Door 65 — Exact Arithmetic Tensor-Complexity Lower Bounds: Koszul/Young Flattenings, Exact Matrix-Multiplication & NTT Rank/Border-Rank Certificates, `ShtukaOf` Gaussian Tensor Geometry Extraction, and Pure-`Init` Lean 4 Kernel

**Environment & Rules:**
- **CPU-ONLY!** ZERO GPU usage (`CUDA_VISIBLE_DEVICES=""`). Do NOT invoke `lake build` or `leanchecker` here (write `TensorLowerBounds.lean` cleanly as pure-`Init` Lean `v4.37.1` `uncompiled_source` for our dedicated `--pool lean` compiler worker).
- **Zero-Float-Trust Exact Algebra (Law 3):** Every flattening rank, matrix minor, substitution-method proof, apolarity/syzygy rank certificate, and Gaussian-tensor height bound MUST be verified over exact $\mathbb{Q}$, $\mathbb{Z}$, or exact $\mathbb{F}_p$ (with rank mod $p$ providing an unconditional lower bound on rank over $\mathbb{Q}$ and $\mathbb{C}$ by lower semicontinuity of determinant!).
- **Honest Novelty Accounting (Law 4):** Clearly distinguish `N0` (exact self-contained zero-float certificates of classic theorems like Winograd/Bläser/Landsberg–Ottaviani/Conner–Harper–Landsberg), `N1` (strict new exact lower bounds, newly certified explicit exact matrix witnesses for rectangular/structured/NTT/convolution/small-tensor cases, or new explicit quantitative height/rank certificates), and `OBSTRUCTION` (proved rank ceilings of a flattening family).
- **R4 Parity & Mutation Testing:** Every Python verifier must pass `-I -B`, `-I -O -B`, and `-I -B -W error` with `0` bare `assert`s and a negative mutation suite proving tampered witnesses/minors fail.

---

## Mission: Three Deep Pillars in Arithmetic Tensor Complexity

### Pillar A — Exact Matrix-Multiplication & Rectangular Tensor Rank / Border-Rank Lower Bounds (`<n, m, p>`)
1. **Exact-$\mathbb{Q}$ & Exact-$\mathbb{F}_p$ Koszul / Young Flattening Certificates:**
   - Implement exact-arithmetic Koszul flattenings ($T_{A}^{\wedge k}$), Landsberg–Ottaviani Young flattenings, Strassen's commutator/equations, and Conner–Gesmundo–Landsberg–Ventura (CGLV) / Efremenko–Landsberg–Schenck–Weyman border-rank flattenings.
   - Certify via **explicit exact invertible submatrices (exact non-zero determinants over $\mathbb{Q}$ or $\mathbb{F}_p$!)** the sharpest achievable border-rank lower bounds $\underline{R}(\langle n, m, p \rangle)$ across all small square and rectangular matrix-multiplication tensors:
     - $\langle 2, 2, 2 \rangle$: exact border rank $\underline{R} = 7$ and exact rank $R = 7$ (Winograd + Strassen).
     - $\langle 2, 2, 3 \rangle, \langle 2, 3, 3 \rangle, \langle 2, 2, 4 \rangle, \langle 2, 3, 4 \rangle, \langle 2, 4, 4 \rangle$.
     - $\langle 3, 3, 3 \rangle$: certify exact $\underline{R}(\langle 3, 3, 3 \rangle) \ge 15$ (Landsberg–Ottaviani), push toward **16 or 17** (Landsberg–Michałek / Conner–Harper–Landsberg exact Koszul/border-apolarity witnesses!), AND certify exact rank **$R(\langle 3, 3, 3 \rangle) \ge 19$** (Bläser's theorem — explicit exact substitution-method / invariant-subspace proof certificate!).
     - Higher rectangular tensors $\langle 3, 3, 4 \rangle, \langle 3, 4, 4 \rangle, \langle 4, 4, 4 \rangle, \langle 2, n, n \rangle, \langle 3, n, n \rangle$ where exact explicit matrix-minor certificates are rarely published in machine-checkable form!
   - **High-Value N1 Hunt:** Search over explicit $k$-th Koszul flattenings, asymmetric Young flattenings, and exact border-apolarity (210-/220-space syzygy matrices) for ANY strict improvement or first exact finite-field / rational machine-checkable matrix-minor witness on:
     - Rectangular matrix-multiplication tensors $\langle m, n, p \rangle$ (especially $m \in \{2, 3, 4\}$, $n, p \le 6$),
     - Explicit **cryptographic / signal-processing bilinear maps**: cyclic/negacyclic polynomial multiplication mod $x^n \pm 1$ over $\mathbb{F}_q$ (ML-KEM / ML-DSA / Saber / BabyBear / KoalaBear NTT rings!), short convolution $\mathbb{F}_q[x]/(x^n)$ (`Winograd` / `Toom-Cook` optimal lower bounds), and quaternion / octonion / Clifford algebra multiplication tensors $\mathcal{C}\ell_{p,q}$!
     - Explicit **high-rank / maximal-border-rank $n \times n \times n$ tensors** ($n = 4, 5, 6$): construct explicit small-integer tensors $T \in \mathbb{Z}^{n \times n \times n}$ certified via exact Koszul/Young/cactus flattenings to achieve record or near-record border rank (explicitly challenging the $\underline{R} \ge 2n$ barrier for explicit tensors!).

### Pillar B — Exact-Operator Extraction of the Arithmetic Tensor-Complexity Lower Bound Behind `ShtukaOf`
1. **Inspect local reference work (read-only!):** Check the prior local analyses in:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door34_rank2_shtukaof_overtake/`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door50_higher_rank_shtuka_functoriality/`
   - Also check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/` for any `constantterm/gln` or `Jugendtraum` or `shtuka` source excerpts if present (do NOT modify those directories).
2. **Distill the Bare Operator (Stage A -> B):**
   - Pin down the EXACT mathematical role of the arithmetic tensor-complexity / Gaussian-tensor-geometry lower bound in the construction/uniqueness of the absolute shtuka (`ShtukaOf`): what exact rank/height/volume inequality is invoked, how does height $\mathrm{ht}(Y_i) \le s_i \sqrt{U_i}/m_i$ interact with tensor rank/multiplicativity, and what is the **exact finite-dimensional quantitative model** of this lower bound over $\mathbb{Z}$ / $\mathbb{F}_p$?
   - Produce a completely self-contained, exact-rational finite-scale theorem & executable verifier demonstrating the sharp quantitative tension between low-height lattice filtrations and bilinear/tensor rank (with exact sharp boundary witnesses and any exact obstructions cleanly documented).

### Pillar C — Pure-`Init` Lean 4 Kernel (`TensorLowerBounds.lean`, `uncompiled_source`)
Write a clean, self-contained pure-`Init` Lean 4 (`v4.37.1`, `import Init` only, ZERO `Mathlib`, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide` on untrusted checks — use clean structural proofs & verified finite algebraic identities) file `TensorLowerBounds.lean` proving:
1. Subadditivity and rank-1 decomposition lower bound via flattening rank ($\mathrm{rank}(T) \ge \mathrm{rank}(\mathrm{flat}_k(T))$ over any field, proved directly from linear independence / exact invertible minor witness $M \cdot N = I$!).
2. Exact **Alder–Strassen / Winograd Substitution Lemma** in abstract linear-algebraic form over a commutative ring/field (removing one slice drops rank by at least $1$ when slices are linearly independent).
3. Exact explicit invertible-minor witness theorem certifying **$\mathrm{rank}(\langle 2,2,2 \rangle) \ge 7$** (and/or Koszul flattening witness for $\langle 2,2,2 \rangle$, plus exact octonion/quaternion/negacyclic-convolution bilinear rank lower bounds!).
4. Exact quantitative height-vs-tensor-rank lower-bound inequality extracted in Pillar B.
*(Leave `TensorLowerBounds.lean` syntactically pristine as `uncompiled_source` — do NOT run `lake` here!)*

---

## Deliverables (write ALL inside current working directory)
1. `DOOR65_TENSOR_LOWER_BOUNDS_REPORT.md` — concise, rigorous report with exact tables of every certified lower bound (`N0`/`N1`/`OBSTRUCTION`), exact minor sizes/primes/fields, Pillar B exact-operator derivation, and `file:line` pointers.
2. Exact zero-float verifiers + negative mutation suite:
   - `verify_tensor_lower_bounds_exact.py`
   - `verify_shtuka_tensor_height_exact.py`
   - `run_r4_all.py` -> `R4.txt` (all 3 R4 modes `-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s)
3. Exact certificate artifacts (`certificates/*.json`, `results/tensor_lower_bounds.csv`, explicit sparse integer/rational witness matrices + exact inverse certificates $M \cdot M^{-1} = I$!).
4. `TensorLowerBounds.lean` (`uncompiled_source`, pure-`Init` Lean `v4.37.1`, `0 sorry`, `0 axiom`).
5. `SHA256SUMS` (100% verified via `sha256sum -c SHA256SUMS`).
