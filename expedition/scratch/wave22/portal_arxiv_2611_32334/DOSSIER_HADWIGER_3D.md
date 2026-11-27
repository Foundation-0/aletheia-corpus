# Wave-22 Portal Excavation Dossier — `arXiv:2611.32334v2` (*Hadwiger's Covering Conjecture in Three Dimensions*) + $d=4$ Frontier & `SiliQuant` / `Foundation-0` Bridges

- **Scout ID:** `w22-hadwiger3d-scout` (0-context ephemeral Wave-22 portal scout, `#4249` + `#4250`)
- **Date (UTC):** `2026-11-26`
- **Primary Portal:** [`https://arxiv.org/abs/2611.32334v2`](https://arxiv.org/abs/2611.32334v2) (`math.MG; cs.CG`, DOI `10.48550/arXiv.2611.32334`) — Dror Aiger (Google Research), Sariel Har-Peled (UIUC), Goran Žužić (Google Research)
- **Crawl Graph Artifact:** [`nested_link_graph.json`](nested_link_graph.json)
- **Governance & Epistemic Discipline:** Strictly read-only on public portals (`0` anti-bot bypasses); **Law 4** explicit `N0`/`N1` separation + honest toolchain scope disclosure (`lean v4.33.1` / `comparator` are not installed locally, so live Lean compilation was not re-executed; all static/structural audits and pure-$\mathbb{Q}$ Python computations were directly observed); **Law 5** exact typed operators and explicit obstruction accounting (**zero vocabulary smuggling**); zero personal-path leaks (`audit-check` clean).

---

## 1. Task 1 — Audit of `hadwiger_3d_lean.tar.gz` (`v2`) vs `v1` & `check_clean.py` vs `aletheia audit-check`

### 1.1 Provenance, Digests & `v1` $\to$ `v2` Diff Forensic Audit

| Artifact | Version | SHA-256 Digest | Size / Line Count | Key Verified Observation |
|---|---|---|---|---|
| `abs_v1.html` | `v1` (`2026-11-24T10:20:12Z`) | `b481b4337c1e700e69b5c9cd029e37395d0fbe52847aa89f68574d1f4e22371c` | `49,249` B | e-print (`375 KB`) ships unpacked `anc/lean/` (`Lean v4.27.0` + Mathlib `v4.27.0`, `13,663` total / `12,426` non-comment lines across `34` `.lean` files); `anc/README.txt` & `anc/hadwiger_3d_lean.tar.gz` return HTTP `404` on `v1`. |
| `abs_v2.html` | `v2` (`2026-11-25T11:45:41Z`) | `0418076d9ad7d54d102d47ba43ea7eb091e022e265a359928213c860f8a9bdee` | `43,746` B | e-print (`378 KB`) bundles `anc/README.txt` + `anc/hadwiger_3d_lean.tar.gz` (`Lean v4.33.1` + Mathlib `v4.33.1`, `13,725` total / `12,488` non-comment lines across `34` `.lean` files). |
| `v2/README.txt` | `v2` | `37331b5af9677c812d0979392dca8804e0525c5f19e9231c08e58db29d3b1910` | `2,536` B | Documents build (`lake exe cache get`, `lake build Challenge ChallengeAudit Solution`), `check_clean.py`, and `comparator`. |
| `v2/hadwiger_3d_lean.tar.gz` | `v2` | `1fea9841e1a577253fab2623c526c62df799abd547c107fef958caa52fb3c55a` | `166,834` B | Unpacks to `hadwiger_3d_lean/` (`40` non-`.lake` files: `35` `.lean` including `lakefile.lean`, `1` `.py`, `2` `.json`, `README.md`, `lean-toolchain`). |
| `Challenge.lean` (`v1` == `v2`) | `v1` & `v2` | `4d9a8816611255ff9beb339de799e6035af65bfdcdd410ac0d1ad912a0da259b` | `18` lines (`695` B) | **Byte-identical** across `v1` and `v2`. Pure Mathlib spec of `hadwiger_covering_3d` (`IsCompact`, `Convex ℝ`, `(interior K).Nonempty`, uniform `r ∈ (0, 1)`, `Fin 8`). Zero custom defs; contains `sorry` on line 18 as comparator target. |
| `ChallengeAudit.lean` (`v2`) | `v2` | `9633b1b3d29d503c963902807bc39c6f0603e7432cfe17a3c418f92c5e763e0c` | `257` lines | Proves `hadwiger_covering_3d_implies_nonuniform`, `hadwiger_covering_3d_iff_pointwise`, `hadwiger_covering_3d_equiv_pi`, `unitCube_not_covered_by_seven`, `unitCube_covered_by_eight` (`r = 2/3`). **Missing from tarball:** `hadwiger_3d.tex` Appendix A (`L682`) cites "ChallengeAudit.lean and a 20-theorem mutation suite" (failure when dropping compactness/convexity), but no 20-theorem mutation suite file appears in either `v1` or `v2` ancillary files. |
| `scripts/check_clean.py` | `v1` == `v2` | `14a1c3d0a73e9372133506d7be22617353286449699b0cd2dda973e1169eb7a2` | `85` lines | **Byte-identical** across `v1` and `v2`. |
| `Solution/JohnMeanWidth.lean` | `v2` | `7af8bb9c2f82b8f945c4bd3343fe423548ef5cca87aef86885c299b83d02834a` | `376` lines | Proves `meanWidth_john_le_and_rigidity`, `meanWidth_john_strict_lt_of_integral_abs_inner`, `meanWidth_john_strict_lt`, `john_normalize_eq_affine`. |
| `Solution/Endgame.lean` | `v2` | `1a57dddcc8e12220f5d36369251fce22a2e53f948c483c6e062c50611a496b52` | `592` lines | Proves `radialShadowCurve_tendsto_of_outer_polytopes`, `exists_short_shadow_boundary`, `hadwiger_covering_3d_main`. |

**Exact `v1` vs `v2` Diff Analysis (Zero Semantic Drift):**
- File inventory (`diff -rq`): **identical set of files** (`only_v1 = []`, `only_v2 = []`).
- `hadwiger_3d.tex` diff (`v1` $\to$ `v2`): updates Lean version (`v4.27.0` $\to$ `v4.33.1`), line count (`13,663` $\to$ `13,725`), adds reference to ancillary `hadwiger_3d_lean.tar.gz` and `README.txt`, and appends trailing `%` on `\bibliographystyle{alpha}%` / `\bibliography{refs}%`. Zero theorem, lemma, or proof changes.
- Lean source diff (`34` `.lean` files + `lakefile.lean` + `lake-manifest.json` + `lean-toolchain`):
  - `lean-toolchain`: `leanprover/lean4:v4.27.0` $\to$ `leanprover/lean4:v4.33.1`.
  - `lakefile.lean` / `lake-manifest.json`: Mathlib `v4.27.0` (`a3a10db0e9d66acbebf76c5e6a135066525ac900`) $\to$ `v4.33.1` (`0df444a360eaa60ab8c11dca51a86af692955474`), manifest `1.1.0` $\to$ `1.2.0`.
  - Mechanical Lean `v4.33.1` / Mathlib `v4.33.1` compatibility edits across `26` `.lean` files (`push_neg` $\to$ `push Not`, `haveI` $\to$ `have`, `continuous_finset_sum`/`integral_finset_sum` $\to$ `continuous_finsetSum`/`integral_finsetSum`, `Set.mem_setOf_eq` $\to$ `Set.mem_ofPred_eq`, `diff_subset`/`mem_diff` $\to$ `sdiff_subset`/`mem_sdiff`, `Submodule.orthogonalProjection_mem_subspace...` $\to$ `Submodule.orthogonalProjectionOnto_...`, `nonpos_iff_eq_zero.mp`, plus minor explicit type annotations in `Endgame.lean`, `MeasureZero.lean`, `Coords.lean`, `GreatCircle.lean`).
- **Axiom Footprint Audit:** Static scan confirms `0` `axiom` declarations and `0` `sorry`s in `Solution.lean`, `Solution/*`, and `ChallengeAudit.lean` (`Challenge.lean:18` holds the lone spec `sorry`). `config.json` restricts `permitted_axioms` to `["propext", "Quot.sound", "Classical.choice"]` with `must_resolve_all_sorries: true`, `allow_disproofs: false`. *(Scope note: local `elan` holds `v4.18.0`, `v4.19.0`, `v4.35.0`, `v4.36.0`, not `v4.33.1` or `comparator`; live kernel `#print axioms` replay was not executed locally.)*

### 1.2 `scripts/check_clean.py` vs. Aletheia `audit-check --lean-audit` (`R1..R7`, `CS-12`)

Running both checkers directly on the unpacked `v2` tree (`hadwiger_3d_lean/`):
- `python3 scripts/check_clean.py .` $\to$ `CLEAN: 34 files, 13725 total lines, 12488 non-comment lines.` (`RC=0`)
- `python3 -B -m aletheia audit-check ... --lean-audit --allow-project-import Mathlib --allow-project-import Solution --allow-project-import Challenge --comparator-config .../config.json --json` $\to$ `FAIL` (`RC=1`) with **3 exact findings**, while scanning `Solution/` alone yields `PASS` (`31` files, `0` findings, `0` notices):
  1. `Challenge.lean:18`: `LEAN4_SORRY` (`check_clean.py` explicitly whitelists `allow_sorry = f.name == "Challenge.lean"`).
  2. `lakefile.lean:1`: `LEAN4_NON_INIT_IMPORT` (`Lake`) (`check_clean.py` excludes `p.name != "lakefile.lean"`).
  3. `config.json`: `NANODA_DISABLED_OR_OMITTED:False` (`"enable_nanoda": false` disables the independent Rust kernel check in `comparator`).

| Audit Dimension | `scripts/check_clean.py` (`hadwiger_3d_lean`) | `aletheia audit-check --lean-audit` + `R1..R7` / `CS-12` |
|---|---|---|
| **Comment & literal lexing** | Strips `--` and nested `/- -/`, **blind to string `"..."` & char `'"'` literals** (`check_clean.py:24-44`) — string literals containing `--` or `/-` break nesting depth. | `_strip_lean4_comments_and_literals` handles nested `/- -/`, `--`, escaped strings, and char literals (`'"'`, `'\n'`, `T-12`) while preserving line numbers. |
| **Kernel & compiler escapes** | Scans 13 token regexes (`sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `#eval`, `run_cmd`, `implemented_by`, `extern`, `unsafe`, `macro`, `elab`, `initialize`). Misses `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `partial def`, and multiline `@[implemented_by]`/`debug.skipKernelTC` if placed inside `lakefile.lean` (excluded!). | Explicitly catches `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, declaration-scoped `partial def|instance|abbrev`, multiline `debug.skipKernelTC`, multiline `@[extern|implemented_by]` escapes, and emits `@[csimp]` / `ExistsImplication` / vacuous-theorem notices. |
| **Comparator & spec isolation (`CS-12`)** | Does not parse `config.json` or check imports (`Spec ↛ Proof`). | `validate_comparator_config` enforces `Spec ↛ Proof` (`forbidden_import_prefixes`), validates `permitted_axioms` against `{propext, Classical.choice, Quot.sound}`, and **rejects `"enable_nanoda": false`** (`NANODA_DISABLED_OR_OMITTED:False`). |
| **`R1`–`R5` fail-closed hygiene** | **Fails `R1`/`R5`:** running `check_clean.py /tmp/nonexistent` prints `CLEAN: 0 files, 0 total lines, 0 non-comment lines.` with `RC=0`! Does not check CRLF, symlinks, strict JSON, AST `assert`s, or path leaks. | Fails closed (`require_ok` / `AletheiaError` `RC=2`), rejects CRLF, `__pycache__/`, bare Python `assert`s (`R4` AST + 3-mode `-I -B`, `-I -O -B`, `-I -B -W error` bit-identical SHA-256), duplicate JSON keys / `NaN` (`CS-12`), personal path/secret leaks, and `0o022` writable ancestor directories (`--strict-ancestors`). |
| **`R6`–`R7` pinned rules & measured bytes** | Absent (`check_clean.py` does not pin manifests or compute byte-verified cert hashes). | `validate_pinned_manifest` checks `CORE_MANIFEST.json` SHA-256 / `SafeVerify` 40-hex commits; `aletheia gate-v2` enforces owner-pinned rules (`R6`) and byte-recomputed metrics (`R7`). |
| **Metaprogramming tokens** | Stricter on tactic-authoring tokens (`set_option`, `#eval`, `run_cmd`, `macro`, `elab`, `initialize`). | Treats `set_option` selectively (blocking `debug.skipKernelTC`) and checks `Init`/`Std` import discipline (`--allow-project-import`). |

---

## 2. Task 2 — Exact Proof Structure (`d = 3`), PI Addendum (`#4250`), & $d = 3 \to d = 4$ Obstructions (`Law 5`)

### 2.1 Exact Proof Chain in `arXiv:2611.32334v2` (LaTeX $\leftrightarrow$ Lean 4)

1. **Affine Normalization & Parallelepipeds (`Solution/Prelims/Covering.lean`, `Solution/John/Parallelepiped.lean`):**
   - `covering_of_illuminatesBoundary` (`Covering.lean:191-197`, Prop 2.14): covering $K$ by $m$ smaller uniform positive homothets $r K + v_i$ ($r \in (0, 1)$) is equivalent to illuminating $\partial K$ by $m$ nonzero vectors $u_1, \dots, u_m$.
   - `parallelepiped_covered_by_eight` (`Covering.lean:299-303`, Lemma 2.15): if $K$ is a parallelepiped ($A([-1,1]^3) + b$), eight translates of $\frac{2}{3} K$ cover $K$ (`unitCube_covered_by_eight` via shifts $\frac{1}{3}\{-1,+1\}^3$).
   - `halvedDiff_isParallelepiped_iff` (`Parallelepiped.lean:257-410`, Lemma 5.1): $S := \frac{1}{2}(K - K)$ is a parallelepiped iff $K$ is a parallelepiped.

2. **John Contact-Point Decomposition (`Solution/John/Decomposition.lean:354-582`, Thm 5.2) — `#4250` Target:**
   - `john_decomposition_symm`: for centrally symmetric $S = -S$ with $0 \in \interior(S)$, maximize $|\det M|$ over the compact set $\mathcal{M} = \{M \in \mathbb{R}^{3\times 3} : M(B^3) \subseteq S\}$ (`Mat3.lean`, Frobenius inner product $\langle X, Y \rangle_F = \mathrm{tr}(XY)$).
   - Setting $\widetilde{S} := M_*^{-1}(S)$ gives $B^3 \subseteq \widetilde{S}$, and separating $\frac{1}{3} I_3$ from $\mathcal{Q} = \mathrm{conv}\{v v^\top : v \in S^2 \cap \partial\widetilde{S}\}$ (`one_third_matOne_mem_convexHull_contact:172-346` via perturbation $(I_3 + \varepsilon A_0)(B^3) \subseteq \widetilde{S}$ with $\mathrm{tr}(A_0) > 0$) produces $r \ge 3$ pairwise noncollinear contact vectors $v_1, \dots, v_r \in S^2 \cap \partial\widetilde{S}$ and weights $c_1, \dots, c_r > 0$ satisfying:
     $$\sum_{s=1}^r c_s = 3, \qquad \langle x, y \rangle = \sum_{s=1}^r c_s \langle v_s, x \rangle \langle v_s, y \rangle \ \ \forall x, y \in \mathbb{R}^3, \qquad |\langle v_s, x \rangle| \le 1 \ \ \forall x \in \widetilde{S}.$$

3. **Mean Width Bound & Cube Rigidity (`Solution/JohnMeanWidth.lean:31-360`, Thm 5.3):**
   - `meanWidth_john_le_and_rigidity`: from $\langle x, u \rangle = \sum_{s=1}^r c_s \langle v_s, x \rangle \langle v_s, u \rangle$ and $|\langle v_s, x \rangle| \le 1$, take $\sup_{x \in \widetilde{S}}$ to obtain the pointwise bounding zonotope inequality:
     $$h_{\widetilde{S}}(u) \le F(u) := \sum_{s=1}^r c_s |\langle v_s, u \rangle|.$$
   - Integrating against the normalized spherical probability measure $\tilde{\sigma}$ (`σSphere`), using `integral_abs_inner_σSphere` ($\int_{S^2} |\langle w, u \rangle| \, d\tilde{\sigma}(u) = \frac{1}{2}$, `Applications.lean:197-270`) and $\sum c_s = 3$:
     $$\int_{S^2} h_{\widetilde{S}}(u) \, d\tilde{\sigma}(u) \le \frac{1}{2} \sum_{s=1}^r c_s = \frac{3}{2} \quad \Longleftrightarrow \quad 8 \int_{S^2} h_{\widetilde{S}}(u) \, d\tilde{\sigma}(u) \le 12.$$
   - **Rigidity (`meanWidth_john_le_and_rigidity:94-285`):** if equality holds, continuity + nonnegativity of $g = F - h_{\widetilde{S}}$ forces $h_{\widetilde{S}}(u) = F(u)$ everywhere; evaluating at $u = v_t$ gives $1 = \sum_s c_s |\langle v_s, v_t \rangle|^2 = \sum_s c_s |\langle v_s, v_t \rangle|$, so $\sum_s c_s |\langle v_s, v_t \rangle|(1 - |\langle v_s, v_t \rangle|) = 0$. Noncollinearity forces $v_1,\dots,v_r$ orthonormal ($r=3$, $c_s = 1$), so $h_{\widetilde{S}} = h_{Q^\top([-1,1]^3)}$, forcing $\widetilde{S} = Q^\top([-1,1]^3)$ and $K$ to be a parallelepiped (`meanWidth_john_strict_lt:347-360` yields $< \frac{3}{2}$ whenever $\neg\mathrm{IsParallelepiped}\,K$).

4. **Cauchy Perimeter $\to$ $S$-Length $< 12$ $\to$ $6$ Arcs $< 2$ $\to$ Helly Illumination Chain (`PolytopeShadow.lean`, `Endgame.lean`, `CurveVar.lean`):**
   - **Full-measure segment-free directions (`MeasureOne.lean`):** $\tilde{\sigma}(\SegFree{K}) = 1$ (Thm 4.4); for $w \in \SegFree{K}$, $\pi_w|_{\Sigma(K,w)} : \Sigma(K,w) \to \partial_{w^\perp}(\pi_w(K))$ is a homeomorphism parameterized by radial curve $\gamma_w : [0, 2\pi] \to \Sigma(K,w)$.
   - **Outer polytope sandwich + Cauchy 2D perimeter (`Endgame.lean:233-450`, `PolytopeShadow.lean:231-399`, `Cauchy2D.lean`):** Pick irredundant outer polytopes $K \subseteq P_k \subseteq (1 + \frac{1}{k}) K$. For generic $w \in \GenDir{P_k}$, $\Sigma(P_k, w)$ consists of edges $e_{ij}$ with $\langle n_i, w \rangle \langle n_j, w \rangle < 0$, which occurs with probability $\frac{\theta(e)}{\pi}$ (`σSphere_dihedral_wedge`), giving:
     $$\int_{\GenDir{P_k}} L_{S_{P_k}}(\gamma_w^{P_k}) \, d\tilde{\sigma}(w) = \frac{1}{\pi}\sum_{e \in E(P_k)} \|q_e - p_e\|_{S_{P_k}}\theta(e) \le \frac{1}{\pi}\sum_{e \in E(P_k)} \|q_e - p_e\|_2 \theta(e) = 8 \int_{S^2} h_{S_{P_k}}(u)\, d\tilde{\sigma}(u),$$
     where the last equality combines `polytope_cauchy_2d` ($\sum_{e \in E_w} \|\pi_w(q_e - p_e)\|_2 = 2\pi M_{h_{P_k}}(w)$), `greatCircleAvg_integral` ($\int_{S^2} M_f \, d\tilde{\sigma} = \int_{S^2} f \, d\tilde{\sigma}$), and $\int_{S^2} \|\pi_w(d)\|_2 \mathbf{1}_{\{\langle n_i, w \rangle \langle n_j, w \rangle < 0\}} d\tilde{\sigma}(w) = \frac{1}{4}\|d\|_2 \theta(e)$ (`integral_proj_norm_dihedral_wedge`).
   - **Fatou + Variation Lower Semicontinuity (`Endgame.lean:341-450`):** $\int_{S^2} h_{\widetilde{S}} < \frac{3}{2} \implies 8 I_S = 12 - \eta < 12$. Passing through $\mathbb{E}[L_{\widetilde{S}}(\gamma_w^{P_k})] \le (1 + \varepsilon_k)^2 (12 - \eta)$ via `lintegral_liminf_le` picks $w_* \in \SegFree{\widetilde{K}} \cap \bigcap_k \GenDir{P_k}$ with $\liminf_k L_{\widetilde{S}}(\gamma_{w_*}^{P_k}) \le 12 - \eta$, and pointwise convergence $\gamma_{w_*}^{P_k}(\theta) \to \gamma_{w_*}(\theta)$ + `curveVar_le_liminf` (`CurveVar.lean:526-547`) yields $0 < L_{\widetilde{S}}(\gamma_{w_*}) < 12$.
   - **6-Arc IVT Split & Helly Telescoping (`Endgame.lean:497-588`, `CurveVar.lean:553-749`) — `#4250` Target:** `curveVar_continuousOn` splits $[0, 2\pi]$ via IVT into $6$ arcs $[s_{i-1}, s_i]$ of $S$-length $L/6 < 2$. On each arc, `exists_homothet_covering_short_curve` sets $\lambda_0 = \max(L_{\text{arc}}/2, 1/2) \in [1/2, 1)$ and checks Helly's condition (`Convex.helly_theorem_compact`) on any $d + 1 = 4$ ordered points $x_1, x_2, x_3, x_4$ along the arc: writing $x_{r+1} - x_r = a_r(w_r - u_r)$ ($u_r, w_r \in K$, $a_r = \frac{1}{2}\|x_{r+1} - x_r\|_S$, $\sum_{r=1}^3 a_r \le \lambda_0$) gives the explicit telescoping center:
     $$\tilde{v} = x_1 - \sum_{r=1}^3 a_r u_r \implies x_j - \tilde{v} = \sum_{r=1}^{j-1} a_r w_r + \sum_{r=j}^3 a_r u_r + (\lambda_0 - A)\cdot 0 \in \lambda_0 K \quad (j=1..4).$$
     Then `illuminate_short_curve` sets $u_i = -v_i$ ($i=1..6$) for $\Sigma(\widetilde{K}, w_*)$, while $u_7 = +w_*, u_8 = -w_*$ illuminate $\partial\widetilde{K} \setminus \Sigma(\widetilde{K}, w_*)$, totaling $2 + 6 = 8$.

---

### 2.2 Pure Python / $\mathbb{Q}$ Computation of $d = 3 \to d = 4$ (and $d = 8, 16$) Obstructions (`Law 5`)

Verified in pure Python (`fractions.Fraction`, `0` bare asserts, bit-identical SHA-256 `b747d2c8770847ba57bf3fc2a337403435763ac03d2f287e85535e8defb2aa5b` across `-I -B`, `-I -O -B`, and `-I -B -W error`):

#### (a) Exact Dimensional Scaling Table ($I_d^{\mathrm{abs}} = \int_{S^{d-1}} |u_d| \, d\tilde{\sigma}_{d-1}$)

| $d$ | $I_d^{\mathrm{abs}}$ (Exact $\mathbb{Q} \cdot \pi^p$) | $Q_d = [-1,1]^d$ Mean Width ($d \cdot I_d^{\mathrm{abs}}$) | $\mathrm{vol}_d(B^d)$ | $\mathrm{vol}_d(B_1^d)$ | Helly $d+1$ | Shadow Budget $2^d - 2$ |
|---:|---|---|---|---|---:|---:|
| `2` | $2\pi^{-1}$ (`0.6366197724`) | $4\pi^{-1}$ (`1.2732395447`) | $\pi$ | `2` | `3` | `2` |
| `3` | **`1/2`** (`0.5`, **rational!**) | **`3/2`** (`1.5`) | $\frac{4}{3}\pi$ | `4/3` | `4` | `6` |
| `4` | $\frac{4}{3}\pi^{-1}$ (`0.4244131816`) | $\frac{16}{3}\pi^{-1}$ (`1.6976527263`) | $\frac{1}{2}\pi^2$ | `2/3` | `5` | `14` |
| `8` | $\frac{32}{35}\pi^{-1}$ (`0.2910261817`) | $\frac{256}{35}\pi^{-1}$ (`2.3282094532`) | $\frac{1}{24}\pi^4$ | `2/315` | `9` | `254` |
| `16` | $\frac{4096}{6435}\pi^{-1}$ (`0.2026103021`) | $\frac{65536}{6435}\pi^{-1}$ (`3.2417648331`) | $\frac{1}{40320}\pi^8$ | `2/638512875` | `17` | `65,534` |

*(John mean-width inequality + cube rigidity extends verbatim to ALL $d \ge 2$: $\int_{S^{d-1}} h_{\widetilde{S}} \, d\tilde{\sigma}_{d-1} \le d \cdot I_d^{\mathrm{abs}}$, with equality iff $\widetilde{S} = Q^\top([-1,1]^d)$.)*

#### (b) Exact $d=4$ Concrete Bodies: John-Positioned $Q_4 = [-1,1]^4$ vs. $O_4 = \sqrt{4} B_1^4 = 2 B_1^4$

1. **4-Cube $Q_4 = [-1,1]^4$:**
   - All $\binom{16}{2} = 120$ pairs of vertices in $\{-1,+1\}^4$ satisfy $\|v_a - v_b\|_{Q_4} = \|v_a - v_b\|_\infty = 2$ (requiring `16` homothets; explicit $\lambda = 2/3$ grid cover verified).
   - $8$ facets ($\pm e_i$), $24$ square ridges of Euclidean 2-area $4$ and exterior dihedral angle $\theta = \pi/2$ ($\theta/\pi = 1/2$).
   - For ANY generic $w \in \mathrm{GoodDirs}(Q_4)$ (e.g., $w = (1, 2, 3, 5)$ or even $w = (1, 1, 1, 1)$): $\Sigma(Q_4, w)$ has **$F = 12$ square ridges**, **$E = 24$ edges**, **$V = 14 = 2^4 - 2$ vertices** ($V - E + F = 2 \cong S^2$), Euclidean 2D area **$48$** (matching $\frac{1}{\pi} \cdot 24 \cdot 4 \cdot \frac{\pi}{2} = 48$), and only `2` vertices ($\pm(1,1,1,1)$) lie outside $\Sigma(Q_4, w)$. Covering $\Sigma(Q_4, w)$ requires **all $14 = 2^4 - 2$ homothets** (zero slack!).
   - **Exact `Foundation-0/incentre-lattices` Geometry Link:** Projecting $Q_4$ along $w = \frac{1}{2}(1,1,1,1)$ maps $\Sigma(Q_4, w)$ bijectively onto the boundary of the **3D Maraldi rhombic dodecahedron** (`V=14, E=24, F=12`, studied in `publish/incentre-lattices-maraldi-study/studies/maraldi-rhombic-dodecahedron-exact/`).

2. **John-Positioned Cross-Polytope $O_4 = \sqrt{4} B_1^4 = 2 B_1^4 = \{x \in \mathbb{R}^4 : \sum_{i=1}^4 |x_i| \le 2\}$:**
   - **100% Rational John Position in $\mathbb{Q}^4$:** $8$ vertices $\pm 2 e_i$, $16$ tetrahedral facets with unit normals $n_\sigma = \frac{1}{2}\sigma \in S^3 \cap \mathbb{Q}^4$ ($\sigma \in \{\pm 1\}^4$). The $8$ contact pairs $\pm v_s$ ($v_s = \frac{1}{2}(1, s_2, s_3, s_4)$) with $c_s = \frac{1}{2}$ satisfy $\sum_{s=1}^8 c_s v_s v_s^\top = I_4$ and $\sum_{s=1}^8 c_s = 4$ **identically in $\mathbb{Q}$**, with $|\langle v_s, x \rangle| \le 1$ on $O_4$.
   - **Ridges & Exact Dihedral Angles:** $32$ equilateral triangular ridges (side $2\sqrt{2}$, Euclidean 2-area $2\sqrt{3}$), each with $\langle n_\sigma, n_{\sigma'} \rangle = 1/2 \implies \theta(R) = \pi/3$ ($\theta/\pi = 1/3 \in \mathbb{Q}$). Expected Euclidean 2D shadow area is $\frac{1}{\pi}\cdot 32 \cdot 2\sqrt{3} \cdot \frac{\pi}{3} = \frac{64\sqrt{3}}{3} \approx 36.9504 < 48$ (compare $d=3$: $O_3 = \sqrt{3} B_1^3$ has $12$ edges of $O_3$-length $2$, $\theta = \arccos(1/3)$, expected $O_3$-shadow length $\approx 9.4038 < 12$).
   - **Direction-Dependent Shadow Topology in $\mathrm{GoodDirs}(O_4)$:**
     - Note $w = (1, 2, 3, 4)$ is **NOT** in $\mathrm{GoodDirs}(O_4)$ ($1 - 2 - 3 + 4 = 0$, orthogonal to two facets, collapsing the naive `d1*d2 < 0` ridge count to $V-E+F = 8-16+8 = 0$).
     - For axial good direction $w = (1, 2, 4, 8)$: $\Sigma(O_4, w)$ is an octahedron ($V = 6, E = 12, F = 8, V - E + F = 2$, leaving $2$ vertices outside).
     - For balanced good direction $w = (1, 2, 3, 5)$: **all $8$ vertices** lie on $\Sigma(O_4, w)$ ($V = 8, E = 18, F = 12, V - E + F = 2$, $0$ non-shadow vertices!), and all $\binom{8}{2} = 28$ vertex pairs have $\|v_a - v_b\|_{O_4} = 2$, so $c(O_4) = 8$ (realized directly by $\{\pm e_1, \dots, \pm e_4\}$).

#### (c) Four Exact $d = 3 \to d = 4$ Obstructions (`Law 5` — Why the `arXiv:2611.32334v2` Proof Breaks at $d = 4$)

1. **Obstruction 1 — Degree-2 Bounding Zonotope Blow-up ($V_1$ vs $V_2$):**
   In $d=3$, $\dim \Sigma(K, w) = 1$, so Cauchy's 2D perimeter formula ties average shadow length directly to $V_1(\widetilde{S}) \propto \int_{S^2} h_{\widetilde{S}}\,d\tilde{\sigma}$, which is **linear** in $h_{\widetilde{S}}$ and therefore bounded sharply by the John zonotope $Z = \sum_{s=1}^r [-c_s, c_s] v_s$ ($V_1(Z) \equiv V_1([-1,1]^3)$).
   In $d=4$, $\dim \Sigma(K, w) = 2$, so Cauchy's 3D surface area formula in $w^\perp \cong \mathbb{R}^3$ controls **$V_2(\widetilde{S})$** (area of 2D projections), which scales **quadratically**. Evaluating $V_2$ on the exact John bounding zonotope of $O_4$, $Z(O_4) = \sum_{s=1}^8 [-\frac{1}{2}, \frac{1}{2}] v_s$, yields:
   $$V_2(Z(O_4)) = 4 \sum_{1 \le s < t \le 8} \frac{1}{4}\sqrt{1 - \langle v_s, v_t \rangle^2} = 12 + 8\sqrt{3} \approx 25.8564 > 24 = V_2(Q_4) \qquad \left(\text{ratio } \frac{1}{2} + \frac{\sqrt{3}}{3} \approx 1.07735 > 1\right)!$$
   Even though $\sum_{s<t} c_s c_t (1 - \langle v_s, v_t \rangle^2) = \frac{1}{2}(d^2 - d) = 6$ is invariant, $\sqrt{1 - t^2} > 1 - t^2$ for $t = \pm \frac{1}{2}$ makes **$Z(O_4)$ strictly larger in $V_2$ than the cube $Q_4$** (similarly in $d=3$, $V_2(Z(O_3))/V_2(Q_3) = \frac{3\sqrt{2}}{4} \approx 1.06066 > 1$, harmless in $d=3$ only because $d=3$ needs $V_1$, lethal in $d=4$ because $d=4$ needs $V_2$!).
2. **Obstruction 2 — 1D Curve-Variation vs 2D Surface Diameter Obstruction:**
   In $d=3$, $\Sigma(K, w) \cong S^1$ is a $1$-manifold, so IVT partitions it into $6$ contiguous arcs whose $S$-diameter is bounded by their $S$-length ($L/6 < 2$). In $d=4$, $\Sigma(K, w) \cong S^2$ is a $2$-manifold: a 2D patch of arbitrarily small 2D area can have $S$-diameter $2$ (spikes/tentacles), so bounding $\mathrm{Area}_2(\Sigma(K, w))$ **does not bound** the $S$-diameter or 1D path length needed by Helly covering.
3. **Obstruction 3 — $d+1 = 5$ Star-Helly Area Wall ($7/8 < 1$):**
   Without a 1D curve ordering, covering any $d+1 = 5$ points in a 2D patch $A \subseteq \Sigma(K, w)$ via the symmetric-difference star-telescoping proof (`exists_homothet_covering_short_curve` with $4$ edges radiating from $x_1$) requires $\sum_{j=2}^5 \frac{1}{2}\|x_j - x_1\|_S < 1$, forcing $S$-radius $R_S < \frac{2}{d} = \frac{1}{2}$. By the exact spherical cap area identity (`σSphere_cap_eq`, Eq. 2.2: $\tilde{\sigma}(S^2 \cap \overline{B}(u_0, \delta)) = \delta^2/4$), **`14 = 2^4 - 2` caps of radius $< 1/2$ on the unit 2-sphere $S^2$ cover total fractional area at most**:
   $$14 \cdot \frac{(1/2)^2}{4} = \frac{14}{16} = \frac{7}{8} < 1,$$
   so $14$-patch star-Helly covering fails **even on the unit Euclidean sphere $S^2 \subset B^4$**!
4. **Obstruction 4 — Non-Symmetric Asymmetry Penalty & `I_d^abs` Irrationality:**
   The factor-of-$2$ reduction from non-symmetric $K$ to $S = \frac{1}{2}(K - K)$ in `curve-covering` relies essentially on 1D total ordering to telescope $u_r \to w_r$ along a single path; dropping 1D ordering on general asymmetric bodies $K \subset \mathbb{R}^4$ risks paying the Minkowski asymmetry factor $s(K) \le d = 4$ instead of $2$, while $I_d^{\mathrm{abs}}$ drops out of $\mathbb{Q}$ into $\mathbb{Q} \cdot \pi^{-1}$ for every even dimension $d \in \{2, 4, 8, 16\}$.

### 2.3 Exact `Law 5` Cross-Domain Bridges (`Foundation-0` & `SiliQuant`)

1. **`Foundation-0/incentre-lattices` (`publish/incentre-lattices-maraldi-study/`):**
   - **Typed Map:** Cross-polytope John position $O_n = \sqrt{n} B_1^n$ and cube $Q_n = [-1,1]^n$ ($Q_4^\circ = B_1^4 = \frac{1}{2}O_4$), plus orthogonal projection of $Q_4$ along $(1,1,1,1)$ mapping $\Sigma(Q_4, \frac{1}{2}(1,1,1,1))$ onto the $14$-vertex, $24$-edge, $12$-face **Maraldi rhombic dodecahedron** (`studies/maraldi-rhombic-dodecahedron-exact/`), and `results/radius-ratio/radius_ratio.py:195-206` ($4$D regular polytopes: 5-cell, tesseract $\leftrightarrow$ 16-cell, self-dual 24-cell).
   - **Exact `Law 5` Boundary:** Periodic contact-framework mode counts ($n(n-1)/2 = 6$ zero modes, $n(n-3)/2 = 2$ self-stresses per cell at $n=4$) and unit-spring $\nu_{100} = 1/(n^2-n-1) = 1/11$ are invariant over Wythoff $t \in (0, 1)$, whereas single-body affine covering gives $c(O_4) = 8 < c(Q_4) = 16$.
2. **`Foundation-0/quotient-lp-bounds` (`publish/quotient-lp-bounds-fix-issue7/`):**
   - **Typed Map:** `verify.py` / `verify_independent.py` certify 1-Lipschitz potentials $h_u - h_v \le w_e$ with exact rational Farkas duals (`fractions.Fraction`, `primal == dual`). On a finite polytope boundary net $X \subset \partial K$, the telescoping Helly condition $\sum_{r=1}^d \frac{1}{2}\|x_{r+1}-x_r\|_S \le \lambda$ is a bounded-cost path inequality in the $S$-metric $(X, \frac{1}{2}\|\cdot\|_S)$, while fractional covering $\chi_f(X, \lambda) = \min \sum y_C$ has an exact rational Farkas dual $\max\{\sum_{x\in X}\mu_x : \sum_{x \in C}\mu_x \le 1 \ \forall C \text{ Helly-}\lambda\text{-coverable}\}$ providing machine-checked lower bounds $c(K) \ge \lceil \chi_f \rceil$.
   - **Exact `Law 5` Boundary:** Integrality gap $\chi_f < c(K)$ and Hausdorff approximation trap ($c(P_k) \le 4$ for smooth $P_k \to [0,1]^3$ with $c([0,1]^3) = 8$).
3. **`SiliQuant` (`BlockH4` / `QuadLPT` / `QuadSnake` at $d=8$ `E_8` and $d=16$ `A_16`, `#4250`):**
   - **Typed Map:** `john_decomposition_symm` (`Solution/John/Decomposition.lean:354-582`) + `exists_homothet_covering_short_curve` (`Solution/Prelims/CurveVar.lean:553-721`) map a weight block $W_g \subset \mathbb{R}^d$ ($d=8$ for `E_8`, $d=16$ for `A_16`, where $O_{16} = \sqrt{16} B_1^{16} = 4 B_1^{16}$ is 100% rational!) to its halved difference body $S_g = \frac{1}{2}(\mathrm{conv}(W_g) - \mathrm{conv}(W_g))$, diagonal John whitening $M_{\mathrm{diag}} = \mathrm{diag}(\frac{1}{2}(\max_j - \min_j))$ (`+0 B` folded into `A16_BlockH4` $\frac{1}{2}H_4 \in \mathbb{Z}[1/2]^{4\times 4}$ or `QuadSnake` shared-RMSNorm), and asymmetric Helly-Chebyshev center $p_0 = \frac{1}{2}(\min + \max)$ + minimax scale $\lambda_0$ (extending `siliquant/shape/certified.py`'s exact rational worst-case bound!).
   - **Exact `Law 5` Boundary:** Must hold matched per-group bit budgets (`CS-08`) against `Track S67`/`S73` (`SmolLM2-360M`, `Qwen2.5-{0.5B,1.5B,3B}`) because weight-MSE gains do not automatically translate to model KL (`Track S67` `P_S67_3` opposite sign between `SmolLM2` and `Qwen2.5-3B`).

---

## 3. Task 3 — `SOP-10` / `SOP-18` Public Author & Link Crawl

All public endpoints queried directly (`0` CAPTCHA/auth bypasses):
1. **Sariel Har-Peled (`sarielhp`):**
   - Website: [`https://sarielhp.org/`](https://sarielhp.org/), `/p/`, `/progs/` — no direct link to `2611.32334` or `hadwiger_3d_lean` posted on homepage/programs pages at crawl time.
   - GitHub ([`github.com/sarielhp`](https://github.com/sarielhp), `45` public repos): Most notable recent formal-verification repo is **`sarielhp/vc_vis_6`** (updated `2026-11-24`, accompanying `arXiv:2611.31760v1` *The VC-Dimension of Visibility in Simple Polygons Is Six* by Dror Aiger & Sariel Har-Peled, `2026-11-24T01:05:46Z`). Uses the **exact same `Challenge` / `RootTask` + `leanprover/comparator` pattern** (`Lean v4.31.0`, `config.json` with `propext`, `Classical.choice`, `Quot.sound`, zero `sorry`, zero `native_decide`, DRAT certificates replayed in Lean), plus `FrechetDist.jl`, `BasicCompGeometry.jl`, `leeni`, `relatex`.
2. **Goran Žužić (`Zuzic` / `Zuza`):**
   - Website: [`https://goranzuzic.github.io/`](https://goranzuzic.github.io/) (Research Scientist at Google Zürich; IMO 2024 AlphaProof / IMO 2025 Gemini Deep Think / ICPC gold teams).
   - GitHub [`github.com/Zuzic`](https://github.com/Zuzic) (`26` repos, Swift/iOS apps) vs actual active research handle **`github.com/Zuza`** (`12` repos): **`Zuza/trees-with-benefits`** (updated `2026-11-23T19:03:51Z`, Apache-2.0) formalizes Filtser–Žužić (*Trees with Benefits*) in **the exact same `Challenge.lean` (`250` lines) + `Solution.lean` (`12,108` lines) + `config.json` (`comparator`, `"enable_nanoda": false`, `[propext, Quot.sound, Classical.choice]`) architecture**!
   - arXiv (`au:Goran AND au:Zuzic`): `2611.32334v2`, `2511.06581v2` (*Acceleration for Distributed Transshipment...*), `2205.14967v2`, `2110.15944v1`, `2110.11723v2`, etc.
3. **Dror Aiger (`aigerd`):**
   - GitHub ([`github.com/aigerd`](https://github.com/aigerd)): profile config repo only (`1` repo, `2021-08-17`).
   - arXiv (`au:Dror AND au:Aiger`): `2611.32334v2` (`Hadwiger's Covering Conjecture in Three Dimensions`, `2026-11-24`), `2611.31760v1` (`The VC-Dimension of Visibility in Simple Polygons Is Six`, `2026-11-24`), `2509.04351v2`, `2306.09012v3`, `2107.11810v2`, `2006.12318v1`, `2005.08193v1`, `1903.07047v1`, `1709.02933v1` (*Homotheties and incidences*), etc.
4. **Hugging Face (`huggingface.co/api`):** `0` matching models or datasets for `har-peled`, `zuzic`, `hadwiger covering`, or Dror Aiger (`ValtLegend/AIGER` is unrelated AIGER circuit logic; `cjc0013/ouroboros-hadwiger-nelson-campaign-log` is unrelated Hadwiger–Nelson unit-distance graph).

---

## 4. Three Steelmanned Falsifiable Experiment Candidates (`EXP-Q47a` – `EXP-Q47c`)

1. **`EXP-Q47a` (`Foundation-0/incentre-lattices` $\times$ `d=4` John-Mean-Width / Cauchy-$V_2$ Zonotope Blow-up & Maraldi Shadow-Boundary Dual Audit):**
   - **Hypothesis:** Formalize in pure-$\mathbb{Q}$ + pure-`Init` `Lean 4.36.0` (`propext`, `Quot.sound`) the exact $d=4$ John decomposition of $O_4 = 2 B_1^4$ ($\sum_{s=1}^8 \frac{1}{2} v_s v_s^\top = I_4$), the degree-2 zonotope failure $V_2(Z(O_4)) = 12 + 8\sqrt{3} > 24 = V_2(Q_4)$ (rational square witness $(12+8\sqrt{3})^2 > 24^2 \iff 336 + 192\sqrt{3} > 576 \iff 192\sqrt{3} > 240 \iff 4\sqrt{3} > 5 \iff 48 > 25$), the $14$-cap star-Helly area wall $14 \cdot \frac{(1/2)^2}{4} = \frac{7}{8} < 1$, and the exact combinatorial isomorphism between $\Sigma(Q_4, \frac{1}{2}(1,1,1,1))$ and `incentre-lattices`'s Maraldi rhombic dodecahedron (`V=14, E=24, F=12`); extend exact covering-number lower/upper certificates to the $d=4$ regular 24-cell (`radius_ratio.py:205`).
   - **Controls & Kill Gate:** `3× -I` bit-identical SHA-256, `100%` dual `aletheia mutate`, `audit-check --lean-audit PASS`. Killed if any periodic Wythoff mode count is misattributed to single-body $c(K)$ without an affine-invariant map (`Law 5`).

2. **`EXP-Q47b` (`SiliQuant` `BlockH4` / `QuadLPT` / `QuadSnake` at $d=8$ `E_8` & $d=16$ `A_16` $\times$ John Affine Whitening & Helly Chebyshev Scales — `#4250` `PREREG_W22_HADWIGER_SILIQUANT_JOHN.json`):**
   - **Hypothesis:** Implement zero-float/exact-scale John diagonal whitening $S = \frac{1}{2}(K - K)$ (`+0 B` folded per-coordinate scale) and Helly-Chebyshev center/radius bounds (`exists_homothet_covering_short_curve` + `john_decomposition_symm`) on `E_8` ($d=8$) and `A_16` ($d=16$, where $O_{16} = 4 B_1^{16}$ is rational!), benchmarking worst-case error certificates (`siliquant/shape/certified.py`), small-weight $E_{05}$, and live WikiText-2/Python KL on `SmolLM2-360M` and `Qwen2.5-{0.5B,1.5B,3B}` against `Track S67`/`S73` pinned `A16_BlockH4`, `QuadLPT` ($p=0.375/0.500$), and `QuadSnake` arms at exact `4.500` and `3.000 bpw`.
   - **Controls & Kill Gate (`CS-08`, `R1-R7`):** Zero syndrome errors, zero out-of-ball groups, matched-MSE parity controls (`<= 1e-5 dB`), strict bit-budget accounting (`0` extra per-group bytes for folded diagonal mode). Killed if matched-bit-budget KL fails to improve on $\ge 3/4$ models or if full Löwner $M_*$ violates per-group byte parity.

3. **`EXP-Q47c` (`Foundation-0/quotient-lp-bounds` $\times$ Exact Rational Helly-Path & Fractional Covering Farkas Duals in $d=3, 4$):**
   - **Hypothesis:** Port `quotient-lp-bounds`'s exact `fractions.Fraction` 1-Lipschitz primal-dual verifier (`verify.py` / `verify_independent.py`) to finite polytope boundary nets $X \subset \partial K$ ($d=3$ truncated octahedron, rhombic dodecahedron, cuboctahedron; $d=4$ $Q_4$, $O_4$, 24-cell), certifying (a) bounded-length Helly path feasibility $\sum_{r=1}^d \frac{1}{2}\|x_{\pi(r+1)}-x_{\pi(r)}\|_S \le \lambda < 1$ as a shortest-path potential, and (b) exact Farkas dual covering lower bounds $\sum_{x \in X} \mu_x \le \chi_f(X, \lambda) \le c(K)$ with `primal == dual` zero duality gap.
   - **Controls & Kill Gate:** Strict float-rejecting JSON (`loads_exact_json`), `3× -I`, zero-shared-code `verify_independent.py`, `100%` dual `mutate`, `R5` adversarial rejections. Killed if any dual witness violates $\sum_{x \in C} \mu_x \le 1$ on an actual Helly-$\lambda$-coverable subset $C$ or exhibits nonzero primal-dual gap.
