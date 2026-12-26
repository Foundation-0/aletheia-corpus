# Brief: `kaizen-core` — Interpose Interpretability Operations on Neural Network Geometric Geodesics (`SOP-12`/`16`/`19`/`22b`)

## 1. Mission & Strict Constraints
PI Directive (2026-12-09): *"interpose interpretability operations on neural network geometric geodesica."*
- **Host Safety (`K-06`):** `MemAvailable` is ~2.6 GiB right now (`agy` RSS ~19.8 GiB). **ZERO heavy model loads, ZERO PyTorch/HF weights, ZERO GPU usage.** Pure lightweight CPU Python (`int`, `fractions.Fraction`, small NumPy/SciPy `<150 MiB` RAM) + SQLite RAG only!
- **Private Isolation:** ZERO touches to any White Circle / HALO private repos or files.
- **No Duplication / Honest Law-4 (`N0`/`N1`/`N2`):** Audit our existing `track-s261-transverse-interpretability` and `publish/transverse-interp-wave-c1` (`gl-gauge-theory`, `arm1_smooth_dag_theory`, `arm3c_innercv_curl_and_crossfamily`, `arm3d_whitened_platos_key`, `arm3e_simplex_polymer`, `theory-lean`) using bounded `rg -n` and `<=120L` slices FIRST so every claim explicitly separates `N0` (already proved in `transverse-interp` / literature) from genuine `N1`/`N2` new operators or cross-pillar seams!
- **Strict `SOP-20` Hygiene:** Keep context `<200K`, `PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`, zero bare `assert`s in verification scripts (`-I -B`, `-I -O -B`, `-I -B -W error` 3-mode parity).

## 2. Stage A -> Stage B Turn-0 Interposition (`SOP-19` & `SOP-16`)
1. Strip domain labels to raw geometric & operator primitives:
   - Manifold/metric: unit sphere $S^{d-1}$ (RMSNorm/LayerNorm), pullback metric $g(h)=J_f(h)^\top G J_f(h)$ & Wishart-regularized metric $g_a(h)=J_f(h)^\top J_f(h)+aI$, SPD cone $(\mathcal{S}^d_{++}, g_{\mathrm{AI}})$, Stiefel/Grassmannian frames.
   - Geodesic/connection operators: $\operatorname{Exp}_u(v)$, $\operatorname{Log}_u(w)$, Levi-Civita parallel transport $\Pi_{u\to v}(w) = w - \frac{\langle v,w\rangle}{1+\langle u,v\rangle}(u+v)$ on $S^{d-1}$, discrete geodesic velocity $v_\ell=\operatorname{Log}_{h_\ell}(h_{\ell+1})$, covariant turning curvature $a_\ell=v_\ell-\Pi_{h_{\ell-1}\to h_\ell}(v_{\ell-1})$, 3-body spherical excess / `Caelis` Gram determinant $\det G_{ijk}$, closed-loop holonomy $(P_\square - I)$, Jacobi deviation $\ddot J + R(J,\dot\gamma)\dot\gamma = 0$ / conjugate points.
   - Interpretability operators: concept probing/steering, causal path-patching commutators, sparse dictionary / SAE frames, logit/tuned lens layer transport, model-merging/LoRA weight-space edits.
2. Run BOTH:
   - `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "Interpretability Operations on Neural Network Geometric Geodesics" --text "<Stage-B stripped primitives>" --json` -> save output to `$HOME/Projects/expedition/scratch/INTERPOSE_GEODESIC_INTERP_RAG.json`
   - `python3 -I -B $HOME/Projects/expedition/tools/caelis_interpose.py` (with appropriate CLI args; check `--help` briefly) -> save summary to `$HOME/Projects/expedition/scratch/INTERPOSE_GEODESIC_INTERP_CAELIS.json`
3. Explicitly check `SOP-16` Historical-Corpus seams (`Foundation-0/bayt-al-hikma` spherical trigonometry / al-Tusi / al-Biruni geodesic arcs on $S^2$, `incentre-lattices`, `fractals`, `point-charges`) under strict **Own-Terms-First** + **4-Step Bare-Form Transfer Test** (record `LAW5_NO_FORCED_BRIDGE` wherever a bridge is only vocabulary!).

## 3. Steelman & Falsifiable Exact-$\mathbb{Q}$ / CPU Operator Suite (`GI-1`..`GI-4`)
Build standalone zero-shared-code verification script `$HOME/Projects/expedition/scratch/probe_geodesic_interp_dec09.py` (exact `fractions.Fraction` / rational Cayley $S^2, S^3$ + independent double-precision NumPy controls, `0` bare `assert`s, `3x` parity `-I -B`, `-I -O -B`, `-I -B -W error`, saving JSON cert `$HOME/Projects/expedition/scratch/GEODESIC_INTERP_CERT_DEC09.json`) testing all 4 operators with explicit kill gates & matched nulls:
- **`GI-1` (Parallel-Transported Exponential Steering vs Euclidean Steering on $S^{d-1}$):**
  - Exact-$\mathbb{Q}$ Cayley-sphere verification of exact tangent preservation $\langle \Pi_{u\to v}(w), v\rangle = 0$ and norm preservation $\|\Pi_{u\to v}(w)\|^2 = \|w\|^2$ vs Euclidean chord drift; compute exact crossover angle/magnitude $\alpha^*$ where flat steering $\mathrm{Norm}(v + \alpha w)$ diverges from $\operatorname{Exp}_v(\alpha \Pi_{u\to v}(w))$ in cosine error, off-target readout leakage, and multi-layer residual steering coherence (with matched Haar-random direction nulls!). Report exact scaling honestly (if small-$\alpha$ difference is $O(\alpha^2)$, state $\alpha^*$ explicitly!).
- **`GI-2` (Causal Path-Patching Non-Commutativity = Holonomy & Spherical Excess / `transverse-interp` × `Caelis` × `LPI-15` Braid):**
  - First map exact theorems already in `track-s261-transverse-interpretability` (`arm3c_innercv_curl_and_crossfamily`, `gl-gauge-theory`, `theory-lean`).
  - Prove/verify via exact-$\mathbb{Q}$ on rational $S^2$/$S^3$ + independent 2-head nonlinear residual-block toy circuit: exact relation between path-patching order defect $\Delta_\square(A,B) = (\Phi_B\circ\Phi_A - \Phi_A\circ\Phi_B)(h)$, Levi-Civita parallel-transport holonomy $\|(\Pi_\square - I)w\|$, Gauss-Bonnet spherical excess $\Omega_{ijk}$ via `Caelis` $\det G_{ijk}$, AND test whether `LPI-15` Regime-2 driven NESS time-reversal defect $\Delta_{\mathrm{TR}} > 0$ maps isomorphically to non-commuting circuit holonomy (vs commuting Regime-1 flat circuits where holonomy $= 0$!). Include matched commuting-circuit null (`holonomy == 0`).
- **`GI-3` (Tangent-Bundle Geodesic-Velocity & Covariant-Curvature Dictionary / SAE vs Flat Chord SAE):**
  - On curved multi-layer $S^{d-1}$ trajectories generated by sparse tangent-space feature impulses $v_\ell = \operatorname{Log}_{h_\ell}(h_{\ell+1})$ with ground-truth sparse code $z_\ell$ (plus matched flat-trajectory null & adversarial high-curvature stress test), compare sparse recovery / interference (coherence, F1, cosine error, `SEAM-01` rank envelope) of: (a) flat Euclidean residual differences $h_{\ell+1}-h_\ell$, (b) raw position $h_\ell$, vs (c) tangent-lifted covariant velocity $v_\ell = \operatorname{Log}_{h_\ell}(h_{\ell+1})$ and covariant acceleration $a_\ell = v_\ell - \Pi_{h_{\ell-1}\to h_\ell}(v_{\ell-1})$.
- **`GI-4` (Wishart-Regularized Pullback-Metric Geodesics & Jacobi Focusing — `PC-WSC`/`LPI-14` × Interpretability Probes):**
  - On ill-conditioned / rank-deficient neural pullbacks $g(h) = J_f(h)^\top J_f(h)$ (near conjugate points / feature absorption / `a=0` Wishart collapse), test exact-$\mathbb{Q}$ + multi-seed NumPy how Wishart-Möbius regularization $g_a(h) = J_f(h)^\top J_f(h) + aI$ (`LPI-14` $W_a$, `PC-WSC` $a=3/20$) regularizes geodesic pullback distance $d_{g_a}$, Christoffel/metric condition number $\kappa(g_a)$, and attribution/probe stability under input perturbation vs unregularized $a=0$ and scrambled-Jacobian / random-basis nulls. Identify exact breakdown regime (over-smoothing as $a\to\infty$) honestly!

## 4. `SOP-12` Disk-Backed Capture & Deliverables
1. Right before writing, inspect the current max `LPI-<k>` in BOTH `$HOME/Projects/expedition/cartography/PI_INBOX.jsonl` and `$HOME/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (to prevent any ID collision with concurrent `arxiv-2611-41809-scout`) and allocate the next unused `LPI-<N>` cleanly.
2. Update:
   - `$HOME/Projects/expedition/cartography/PI_INBOX.jsonl` (append 1 compact JSONL line for `LPI-<N>`)
   - `$HOME/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (add `LPI-<N>` row, status `ALIVE`, verbatim formulas, `N0`/`N1`/`N2` tags, next unlocks)
   - `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (add `EXP-GEODESIC-INTERP-INTERPOSE` row; verify active open WIP stays `<=25`!)
   - `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (append SHA-256 Preregistration + verification receipt for `probe_geodesic_interp_dec09.py` & `GEODESIC_INTERP_CERT_DEC09.json`)
   - `$HOME/Projects/expedition/cartography/crystals/kaizen-core.md` (fold verbatim formulas & seams cleanly; keep `crystal_formula_check.py` `RC=0`!)
3. Write compact `<=35L` receipt `$HOME/Projects/expedition/scratch/FINDINGS_GEODESIC_INTERP_INTERPOSE_DEC09.md` containing:
   - Allocated `LPI-<N>` ID, `EXP-GEODESIC-INTERP-INTERPOSE`, exact file paths & SHA-256s
   - `transverse-interp` overlap audit (`N0` vs `N1`/`N2`)
   - Exact-$\mathbb{Q}$ & CPU results + matched nulls + honest falsifications/walls for `GI-1`, `GI-2`, `GI-3`, `GI-4`
   - Top `SOP-19`/`16` RAG + `Caelis` bare-form seams (`PASS` vs `LAW5_NO_FORCED_BRIDGE`)
   - Concrete next unlocks (Lean 4 formalization target in `transverse-interp` / `math0` + GPU validation target once `MemAvailable >= 12 GiB` / Plan A closes).
4. Post a `<=8L / <=1,500 B` `[done]` message mentioning `@coordinator` with `FINDINGS_GEODESIC_INTERP_INTERPOSE_DEC09.md`, its SHA-256, `LPI-<N>`, and verdict summary, then immediately call `swarm_wait` in the same final turn (NEVER exit with `tool_calls=[]`).
