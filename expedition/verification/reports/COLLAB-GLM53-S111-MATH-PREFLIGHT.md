# COLLAB-GLM53-S111-MATH-PREFLIGHT — Nullspace Saturation, `C_row`/Factor-Cap Perturbation Bounds, Hypernetwork Conditioning, & `sm_86` VRAM/Latency Audit (`PREREG-S111` "Weft-Geosphere")

- **Report ID:** `COLLAB-GLM53-S111-MATH-PREFLIGHT`
- **Date:** 2026-11-25
- **External Collaborator Provenance:** Z.ai GLM 5.3 (`zai-glm-5-3`) via Mistral Vibe CLI (`vibe 3.1.4`, shared read-only session `246b7547-b27b-6853-4f1c-9a1dd1d4bb02`, `--enabled-tools read_file` + 2 zero-tool `--resume` harvest turns, zero-model-pollution clean-room prompt per `SOP-11`)
- **Target Audited:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/notes/sphere_pi_forces_2026_11_25/PREREG_S111_WEFT_FLUID_PLATES_AND_WEIGHT_REWRITER.md` (`SHA-256: 6174c5fbcf0e800a40822b1406931eaefaa335b976ea26bb0362d7af70f65747`)
- **Verdict:** **`AMEND_BEFORE_GPU`** (6 exact linear-algebra lemmas, exact narrow-plate spawn inequality `d ≤ 128`, dense-decoder `107M` impossibility, `sm_86` `~0.35–0.5 GiB` steady-state vs `32 GiB` naive-attention OOM & `1.5–30 ms` SHA-256 latency trap, and 9 concrete drop-in amendments `A1–A9`)

---

# Read-Only Clean-Room Pre-Flight Audit — `PREREG-S111-WEFT-FLUID-PLATES-AND-WEIGHT-REWRITER`

**Target file:** `notes/sphere_pi_forces_2026_11_25/PREREG_S111_WEFT_FLUID_PLATES_AND_WEIGHT_REWRITER.md` (69 lines, read in full via `read_file`; line numbers pinned by offset probes; strictly read-only, no files created or modified)

**Audit stance:** Only this file was admissible. Every external reference it invokes (`Track S96 Thm 11`, `Track S31` "DPI", `S50` Channel-2B, `S87` grafting semantics, `S104` gate proofs, the `-54.34%` / `16.16×` / `81.40%` figures) is treated as an opaque symbol whose definition I cannot inspect; where the prereg contradicts itself, only its own text is used. Because the file fixes no tensor dimensions, the audit adopts a stated baseline — plate site `512×512` (`d = n = m = 512`), rank-`r = 8` slots, 8 layers × 8 heads, bf16 storage — and every number below is either exact arithmetic on this baseline (labeled **exact**) or an engineering estimate with stated assumptions (labeled **est.**).

---

## §1 Exact Linear Algebra and Nullspace Saturation

### §1.1 What `C_row` can and cannot bound (`file:L31`)

The Static Gate (L31) imposes "Exact Frobenius cap" and "`C_row(ΔW_plate) ≤ C_max`" without defining `C_row` or naming the operand. Three readings must be separated; they are not interchangeable.

**Lemma 1 (absolute per-row cap ⇒ only `√m`-slack spectral control).** Suppose `C_row(ΔW) = max_i ‖ΔW_i:‖₂ ≤ C_max` for `ΔW ∈ ℝ^{m×n}`. Then for all `x ∈ ℝ^n`:

- `|(ΔW x)_i| ≤ C_max ‖x‖₂` (per-channel, **tight**);
- `‖ΔW x‖₂ ≤ √m · C_max ‖x‖₂`;
- `‖ΔW‖_F ≤ √m · C_max` and `‖ΔW‖₂ ≤ ‖ΔW‖_F`.

The `√m` factor is **attained**, not slack: take `ΔW = C_max · 𝟙_m uᵀ` with `‖u‖ = 1` (every row identical). Then `C_row = C_max`, yet `‖ΔW‖₂ = C_max √m` and `‖ΔW x‖₂ = C_max √m |⟨u, x⟩|`. So a per-row cap is a *per-channel ripple certificate*, and only a *√m-loose* bound on spectral norm and Frobenius norm. It bounds none of the three quantities tightly.

**Lemma 2 (ratio/concentration reading ⇒ magnitude-blind; tight counterexample).** Suppose instead `C_row(ΔW) = max_i ‖ΔW_i:‖₂ / ‖ΔW‖_F`, as the phrase "row-concentration bound" suggests. This functional is homogeneous of degree 0: `C_row(αΔW) = C_row(ΔW)` for all `α > 0`. Counterexample family: `ΔW_t = (t/√m)·𝟙_m uᵀ`, `‖u‖ = 1`. Then `C_row = 1/√m` (minimal concentration, passes any `C_max ≥ 1/√m`) for **every** `t`, while `‖ΔW_t‖_F = t`, `‖ΔW_t‖₂ = t`, and for `x` aligned with `u`, `‖ΔW_t x‖₂ = t‖x‖ → ∞`. **Proof that the gate as written is vacuous for magnitude under this reading:** all three quantities — spectral norm, Frobenius norm, activation shift — are unbounded along an admissible direction of the constraint set. Conclusion: under reading (b), *the entire magnitude guarantee of the Static Gate lives in the Frobenius cap*, and `C_row` only re-profiles mass across output channels. The useful composite statement is: with `‖ΔW‖_F ≤ F_max` and `C_row ≤ c`, every output channel moves by at most `c · F_max · ‖x‖₂`.

**Lemma 3 (vice versa: norm-clean patch vetoed).** Let `ΔW = s·e₁vᵀ`, `‖v‖ = 1`. Then `‖ΔW‖₂ = s`, `‖ΔW x‖₂ ≤ s‖x‖₂` — arbitrarily small as `s → 0` — while the ratio reading gives `C_row = 1` (maximal concentration): **rejected**. This collides structurally with the file's own `PrivSparse-Householder` slot (L27). A Householder delta `Δ = H − I = −2uuᵀ/‖u‖²` satisfies `‖Δ‖₂ = ‖Δ‖_F = 2` **exactly** and `‖Δx‖₂ ≤ 2‖x‖₂` with perfect energy control; its per-row norms are `2|u_i|/‖u‖`, minimized at `2/√n` for dense `u` and maximized at `2` for 1-sparse `u`. Hence any absolute row cap `C_max < 2/√512 ≈ 0.088` rejects the **entire** Householder family — every member of which is orthogonal and norm-preserving — while cap values in `(2/√512, 2)` accept dense `u` and reject sparse `u` with identical output safety. The gate as parameterized at L31 has no stated relation to the slot family at L27.

**Lemma 4 (factor-cap catastrophe; the sharpest trap).** L27 says `G_ψ` "emits **decoupled structured adapter factors**"; L31 says "Exact Frobenius cap" without specifying whether the cap is evaluated on the factors `A ∈ ℝ^{512×8}`, `B ∈ ℝ^{8×512}` or on the composed `ΔW = AB`. If on factors, with `‖A‖_F ≤ F` and `‖B‖_F ≤ F`, then

`‖ΔW‖_F = ‖AB‖_F ≤ ‖A‖_F ‖B‖_F ≤ F²`,

and equality is **attained**: `A` with single nonzero entry `A₁₁ = F`, `B` with single nonzero entry `B₁₁ = F` gives `ΔW = F²·e₁e₁ᵀ`, `‖ΔW‖_F = F²`. With a plausible factor-scale cap `F = 16`, the composed patch carries mass `256` — 16× any sane composed cap — and a 12-site plate can sum to `12·F²`. The Static Gate must name its operand: the composed per-site `ΔW_site` **and** the post-state `W_new = W + ΔW`, never the decoupled factors.

**Lemma 5 (sequential drift and the anchor blind spot).** A per-commit cap does not bound the accumulation. Under H11c (L59, 50 cycles, ≥ 1 commit per cycle, plausibly ≥ 2), the composed drift satisfies only `‖Σ_k ΔW_k‖_F ≤ K·F_max` — linear, and attained by any correlated (e.g., adversarially poisoned) sequence. The Anchor Gate (L33) evaluates `p ≤ 16` probes, hence measures at most 16 input directions of a `d = 512`-dimensional input space. **Anchor blind-spot lemma:** for any anchor set `X_a ∈ ℝ^{512×16}`, pick `v ∈ N(X_aᵀ)` (dim ≥ 496). Then `ΔW = F_max · a vᵀ` with any unit `a` satisfies `‖ΔW‖_F = F_max` (Static Gate passes under any reading), `ΔW X_a = 0` (Anchor Gate passes **perfectly**, zero shift on every probe), and `‖ΔW x‖₂ = F_max |⟨v, x⟩|` up to `F_max‖x‖₂` on all inputs with mass along `v`. So there provably exist patches, within every stated cap, that are invisible to all three gates and move unseen inputs at full cap magnitude. Consequence: the ≥ 9/10 poison-catch pass gate (L62) is a measurement of the adversary's construction effort, **not** a design invariant of the Triple Gate; it cannot be raised to 10/10 by any 16-probe gate at `d = 512`. Mitigations that change the math: cumulative drift cap `‖Σ_k ΔW_k‖_F ≤ F_cum` re-checked at commit, and randomized/per-commit anchor draws from a stored dictionary so coverage grows with `k`.

**Lemma 6 (orthogonality vs nullspace projection — an incompatibility).** L27 pairs Householder factors (orthogonal by construction) with "Aletheia-NullSpace-Projected (`⧅`)". The set of orthogonal matrices is **not closed under spectral projection**: `P_N(H)ᵀ P_N(H) ≠ I` in general, so projecting a composed reflector destroys `‖Hx‖₂ = ‖x‖₂`, bounded inverse, and every stated benefit of "orthogonal reflection preservation". The `⧅` projection must act on the *factor parameterization* (the vector `u`, or the low-rank atoms `A, B` — projecting atoms is fine), never on the composed orthogonal factor. Second-order issue: a bf16-realized `u` carries relative defect `2⁻⁸ ≈ 0.39%`, giving orthogonality defect `‖HᵀH − I‖_op = O(2·2⁻⁸) ≈ 1%` per reflector, compounding to `O(j·1%)` over `j`-deep reflector products. Static Gate (L31) must add `‖HᵀH − I‖_op ≤ 10⁻²`.

### §1.2 Nullspace saturation: rate, trigger, and the spawn-vs-budget contradiction

**Two inequivalent nullspaces.** `PREREG_S111:28` ("a plate's nullspace saturates (`rank = d`, Track S96 Thm 11)") does not specify *which* nullspace. The two candidates differ catastrophically:

- **(A) Input-side:** $\mathcal{N}_{in} = (\mathrm{span}\{x_j\})^\perp \subset \mathbb{R}^{d_{in}}$, i.e. the admissible set is $\{\Delta W : \Delta W \, X_{\text{prev}} = 0\}$.
- **(B) Adapter-side:** the uncommitted rank budget of the plate's write basis $B_k \in \mathbb{R}^{d \times \rho_k}$ (span of previously written atoms).

**Lemma 1.2.1 (Generic immediate saturation, reading A).** Let $X \in \mathbb{R}^{n\times d}$ be cached plate activations from any absolutely continuous law, $n \ge d$. Then $\mathrm{rank}(X) = d$ almost surely, so $\mathcal{N}_{in} = \{0\}$ and the **exact trigger `rank = d` fires on T1 alone** (a micro-harness streams $n \gg d \approx 512$ tokens). Every subsequent write is forced to $\Delta W \equiv 0$; the mechanism degenerates to "always spawn." Hence the scheme only functions in the ε-effective-rank regime:
$$\mathrm{rank}_\varepsilon(C) := \#\{i : \lambda_i(C) \ge \varepsilon \lambda_1(C)\} \ll d, \qquad C = \tfrac{1}{n}X^\top X,$$
which is an *empirical activation-anisotropy property* — the exact hypothesis the prereg must state and measure, not assume. **Amendment (A3): replace `rank = d` (L28) by `rank_ε(X^⊤X) ≥ ρ_max·d` with pinned $(\varepsilon, \rho_{\max})$, e.g. $(10^{-2}, 0.6)$.**

**Lemma 1.2.2 (Certifiable interference bound).** With the ε-projector $P_{\mathcal{N},\varepsilon}$ onto eigen-directions with $\lambda_i < \varepsilon\lambda_1$, and the Frobenius cap $F_{\max}$ of `PREREG_S111:31`:
$$\|\Delta W\, P_{\mathcal{N},\varepsilon}\, X_{\text{prev}}\|_F \;\le\; F_{\max}\sqrt{n\,\textstyle\sum_{i:\lambda_i<\varepsilon\lambda_1}\lambda_i} \;\le\; F_{\max}\sqrt{n\,\varepsilon\lambda_1(d-\rho)} .$$
Normalized by $\|X_{\text{prev}}\|_F$, interference scales as $F_{\max}\sqrt{\bar e_{\text{writable}}}$, the spectral-energy fraction living in the writable band. This yields the **calibration inequality the prereg lacks**: the ≥80% forgetting-reduction target (L46) is certified only if
$$F_{\max} \le 0.2 \cdot \frac{\|\Delta W_{\text{mono}} X_{\text{prev}}\|_F}{\|X_{\text{prev}}\|_F} \cdot \frac{1}{\sqrt{\bar e_{\text{writable}}}} .$$
Without this, $F_{\max}/C_{\max}$ are free parameters and the H11a pass gate is not testable by design, only by luck.

**Lemma 1.2.3 (Saturation rate, reading B).** If commits consume rank $\bar r$ each, the write basis saturates at commit $k^* = \lceil d_{\text{eff}}/\bar r \rceil$. With $d_{\text{eff}}=512$, $\bar r = 8$: $k^*=64$; with $\bar r=16$: $k^*=32$. H11c runs **50 sequential shifts** (L59) with a continuously-running $G_\psi$ issuing multiple commits per shift — **saturation is the expected mid-run event, not an edge case** (est. cycle 16–32).

**The spawn-vs-budget contradiction (exact arithmetic).** L28 mandates spawning a fresh micro-plate on saturation ("instead of overwriting"). A minimal viable square site is $d\times d$: at $d=512$ that is 262,144 params (524 KiB bf16). One spawn = **+1.75% of 15M**, breaching the ±0.5% law (L13) 3.5× over — and L44 already spends the full budget: $11\text{M} + 4\text{M} = 15\text{M}$ exactly, leaving $P_{G_\psi} + P_{\text{gate}} = 0$, contradicting L13's accounting mandate and L51's "Including $G_\psi$!". Three-way inconsistency (L13 vs L44 vs L51 vs L28+L59).

**Resolution inequality.** For a plate career within budget, with reserve pool $P_{\text{reserve}}$ and spawn unit $p_s = d^2$:
$$\bar r \cdot \lfloor P_{\text{reserve}}/p_s \rfloor \;\ge\; d_{\text{eff}} \;\;\Longrightarrow\;\; d \;\le\; \sqrt{P_{\text{reserve}} \cdot \bar r / d_{\text{eff}}} .$$
With $P_{\text{reserve}}=1\text{M}$, $\bar r=8$, $d_{\text{eff}}=512$: $d \le 125$. **Narrow-plate geometry ($d \approx 128$, $p_s \approx 16$K, ~60 fundable spawns) is the only configuration satisfying L13+L28+L59 simultaneously**; wide 512-dim plates make the spawn law unaffordable. State this carve-out explicitly (Amendment A4).

**Orthogonality and rollback algebra.** For `PrivSparse-Householder` slots (L27): $H = I - 2uu^\top/\|u\|^2$ is an involutory orthogonal map, so **rollback is exact and lossless by reapplication** — $O(d)$ storage of the factor $u$ (2 KiB), no shadow copy needed; additive (low-rank+diagonal) slots are the only ones requiring the memcpy shadow. bf16 corruption of $u$ ($\varepsilon_{b16}=2^{-8}$) gives defect $\|H^\top H - I\|_2 \le 2\varepsilon(2+\varepsilon) \approx 1.6\times10^{-2}$ per commit, compounding $\sim k\varepsilon$ over the 50-cycle run (L59) — ~0.8 accumulated defect by cycle 50. **A drift detector $\|B_k^\top B_k - I\|_F \le \tau_{\text{orth}}$ per commit (Amendment A8) is mandatory**, otherwise L61's "orthogonal reflection preservation / zero model collapse" is unbounded. Note the exact-rank trigger and this drift detector jointly require the ε-rank cap $\rho_{\max}$ so commit cost stays $O(d^2\rho)$, not $O(d^3)$ per commit (projector re-orthonormalization grows with the cached basis).

---

## §2 Hypernetwork $G_\psi$: sample complexity, conditioning, and the zero-backprop bottleneck

**(a) Output dimensionality and the dense-decoder impossibility.** Per the slot taxonomy of L27, one plate site emits $r(d_{in}+d_{out}) + d_{out}$ factor coordinates: at $d_{in}=d_{out}=512$, $r=8$: $8{,}704$. A stack of ~12 sites (4 plates × ~3 sites, consistent with the 4M plate budget) gives $p_S \approx 1.04\times10^5$. A **dense hypernetwork head** ($d_{emb}=1024 \to p_S$) costs $\approx 1024 \times 104{,}448 \approx 107\text{M}$ params — **7× the entire $P_{\max} = 15\text{M}$** (L51). Hard incompatibility: the prereg *must* pin a factorized decoder (chunked Ha-style heads — already N0-anchored at L10 — or dictionary decoding $z \to \sum_j z_j D_j$). One admissible configuration: shared 16-basis dictionary (139K) + per-site $1024\times64$ code heads ($65\text{K} \times 12$) + trunk ≈ **0.9–1.0M**, i.e. $P_{\text{plates}}$ must shrink to ≈3.45M to hold $P_{\text{total}}=15\text{M}$ (see A4).

**(b) Jacobian rank / dark-subspace bottleneck.** The composite map $\text{spec} \to z \in \mathbb{R}^K \to \Delta W \in \mathbb{R}^{p_S}$ has per-excitation Jacobian rank $\le K \le 64 \ll p_S \approx 1.04\times10^5$: **99.94% of the output space is a parameterized nullspace receiving zero gradient signal**. Zero-shot transfer to T5–T7 (L50) requires unseen-schema deltas to lie inside this K-dim manifold. Meta-supply: trajectories from 4 tasks + synthetics ⇒ $N \approx 10^2$–$10^3$ pairs into $p_S \approx 10^5$ dims — **underdetermined by 2–3 orders of magnitude**; survival is possible only if the teacher's delta distribution has intrinsic dimension $d_{\text{int}}(\Delta W^*) \le K$. **Measurable pre-condition for the H11b pass gate (L56): report $d_{\text{int}}$ (PCA/linear-probe over emitted $\Delta W^*$); if $d_{\text{int}} > K$, H11b is mathematically dead on arrival.** Conditioning: with chunked heads the fan-out ratio $\sigma_{\max}/\sigma_{\min}$ of the decoder scales $\sim \sqrt{p_{\text{chunk}}/h}$; normalize decoder rows (weight-norm/LayerNorm pre-head) — Amendment A9.

**(c) Information-theoretic deficit of zero-backprop generate-and-test.** Per commit the target task reaches $G_\psi$ only through bounded (trace, tool_err) encodings (L29–L30) plus the accept/reject bit of the anchor gate (L33): a few bits of target-specific information. One online-gradient step (Control A, L52) transmits a full signed gradient in $\mathbb{R}^{p_S}$ — $\sim 10^4$–$10^5$ bits. Ratio $\ge 500{:}1$ per step; even 50 commits of gated generate-and-test accumulate $\le 10^2$–$10^3$ bits. Absent gradient signal onto unseen schemas, search in the $(p_S - K)$-dim dark subspace under binary accept/reject is a random walk with per-commit progress $O(\text{bits}/\sqrt{p_S})$ — **accuracy parity with 1–3 SGD steps (L56) is not forcible as stated**; it holds only insofar as meta-training pre-solves the schema→delta map in the K-dim prior. The prereg's own kill gate (L57) correctly prices this as a bet — but the pass gate should be conditioned on measured schema distance to the meta-pool (A9).

**(d) Supervision provenance caps generalization.** Targets $\Delta W^*$ come from the Track S96/S97 pipelines (L27/L44), so $G_\psi$'s ceiling is its teacher's quality on unseen schemas — it can never exceed NullSpace/WSE-HC adaptation, and inherits their ε-rank geometry. Harmless to H11b's internal comparison but must be stated to avoid an implied "improves over gradient adaptation" reading.

---

## §3 Bare-metal RTX 3080 (sm_86, 10 GB, 760 GB/s) — exact budget

Steady weights (bf16): Shell-1 11M → 22 MiB; Shell-3 4M → 8 MiB; $G_\psi$ ≤1M → 2 MiB; anchor/trace caches ≤64 MiB. Shadow copies (L25/L32): additive slots only, 8 MiB (Householder slots: 2 KiB factors, involutory recovery). Total steady ≈ **104 MiB**.

Anchor gate (L33), $B_p=16$ probes, $L=2048$, $d=512$, 8 layers, FA2: activations $16\cdot8\cdot2048\cdot512\cdot2\text{B} = 268\text{ MiB}$. Meta-training of $G_\psi$ (unrolled inner forward + AdamW fp32 states ≈ 12 MB + activation checkpointing at 33% recompute): peak ≈ **1–2 GiB**.

**Peak deployment ≈ 0.35–0.5 GiB → 20×+ headroom; no overflow. The binding trap is attention materialization**: naive scores at $L=2048$, 8 heads: $16\cdot8\cdot8\cdot2048^2\cdot2\text{B} \approx 8.0$ GiB — borderline OOM; at $L=4096$ (plausible for T3 Python-AST repair): **32 GiB — hard OOM**. FlashAttention-2 (Ampere-supported) must be pinned in the prereg (Amendment A7). If probe token length is unspecified, VRAM is input-dependent and unbounded as written.

**Latency trap — the receipt gate as literally specified.** L32's "SHA-256 pre/post state receipt" over ~30 MiB costs 1.5–30 ms per commit (CPU ~0.5–2 GB/s; GPU kernels ~5–20 GB/s), i.e. **10–30× the entire $G_\psi$ forward pass** (<1 ms) — and L14 mandates counting gate time in adaptation cost, eroding the ≥5× claim (L56) to ~1.2× if hashed wholesale per commit. Amendment A6: hash Shell-1 once at load; per-commit Merkle receipt over Shell-3 slots only (~20 KiB).

| Commit-path stage | Cost |
|---|---|
| $G_\psi$ forward (0.75–1M params) | <1 ms (launch-bound) |
| Factor compose + Frobenius/DPI checks (fp32-accumulate on composed $\Delta W$) | ≈0.2 ms |
| Nullspace projector apply $O(d^2\rho)$, QR refresh $O(d\rho^2)$ | ≈0.1 ms |
| Anchor eval 16 probes ≈ 492 GFLOP @ 20–50 effective bf16-TFLOPS | 10–25 ms |
| SHA-256 receipt (as written, L32) | 1.5–30 ms |
| Rollback: memcpy 8 MiB @760 GB/s = 21 µs, or Householder exact involutory reapply ≈ O(d²) ≈ 100 µs | ≪1 ms |

Control A (`Online-SGD-LoRA`, L52), 10 steps, batch 8, $L=2048$: $10 \times 3 \times 245\text{ GFLOP} \approx 7.4$ TFLOP → 150–370 ms + optimizer + launch overhead. **≥5× speed (L56) is plausible (≈30–55 ms vs ≈200–400 ms) but kernel-launch-confounded at 15M scale — the control must be compile/CUDA-graph/fused-pinned** or the comparison measures engineering, not mathematics (A7). The ≥40% lower adaptation-VRAM claim is trivially satisfiable (0.3 GiB gated vs ≥1 GiB backward); it flips sign only if attention is materialized.

O(1) rollback (L25) is confirmed sound: shadow O(plate region)=8 MiB memcpy, constant in history length, provided ρ is ε-capped (else commit cost grows with cached basis).

---

## §4 Drop-in amendments and verdict

- **A1** — `PREREG_S111:31`: define $C_{\text{row}}$ explicitly and evaluate **all caps on the composed** $\Delta W = \sum_i A_iB_i + D$, never on decoupled factors; the cross-norm identity $\|AB\|_F \le \|A\|_F\|B\|_F$ means factor-level caps of $c$ certify only $c^2$ composed (e.g. $c=16 \Rightarrow 256\times$ leakage). State numeric $F_{\max}, C_{\max}$ via the §1.2.2 calibration inequality.
- **A2** — `:31`/`:61`: add cumulative drift cap $\|\sum_{k\le K}\Delta W_k\|_F \le F_{\text{cum}}$; per-commit caps certify only $K F_{\max}$, and 50-cycle stability (L59/L61) has no certificate without it.
- **A3** — `:28`: replace exact `rank = d` with `rank_ε ≥ ρ_max·d` at pinned $(\varepsilon,\rho_{\max})$; exact rank generically saturates on T1 (Lemma 1.2.1).
- **A4** — `:13`/`:44`/`:51`/`:28`: re-carve the budget ($11\text{M core} + \approx3.45\text{M plates} + \approx1\text{M } G_\psi + 0$ gate) **and** narrow-plate geometry ($d \le 128$, $p_s \approx 16$K, reserve-funded spawns) so L13+L28+L59 are jointly satisfiable; declare the reserve pool and per-career spawn cap in the prereg.
- **A5** — `:33`/`:62`: 16 probes span ≤16 of $d\approx512$ directions: the family $\{Q_\perp B : Q_\perp \perp \mathrm{span}(X_{\text{anchor}})\}$ is nonempty, passes the anchor gate with zero detectability, and arbitrary lateral action — so the ≥90% poison-catch target cannot be certified by anchors alone. Amend: randomized rolling anchor sets + the A2 cumulative cap, and reword `:62` from "zero lasting corruption" to "bounded drift ≤ $F_{\text{cum}}$".
- **A6** — `:32`: incremental Merkle hashing over Shell-3 only; Shell-1 hashed once at load (else the receipt gate dominates latency, consuming the ≥5× margin of L56).
- **A7** — `:52`/`:56`: pin FlashAttention-2, fused/compiled Control A, and probe token length; otherwise both the VRAM and ≥5× latency gates are implementation-dependent.
- **A8** — `:27`/`:61`: per-commit orthogonality drift check $\|B^\top B - I\|_F \le \tau_{\text{orth}}$ (bf16 Householder defect ≈1.6×10⁻² per commit, ~$k\varepsilon$ over 50 cycles).
- **A9** — `:50`/`:56`/`:57`: report intrinsic dimension $d_{\text{int}}(\Delta W^*)$ of the teacher distribution; condition the H11b pass gate on $d_{\text{int}} \le K$ (decoder code dim) and on measured schema distance of T5–T7 to the meta-pool.

**External-dependency caveat:** Track S96 Thm 11, S31 DPI, S50 Channel-2B, S87, S104 and the quoted priors (−54.34% VRAM, 16.16×, 81.40%) are outside this file and were conditioned on as stated, not audited.

**VERDICT: `AMEND_BEFORE_GPU`.** The preregistration form is sound (falsifiable pass/kill gates, matched arms, prior-art anchoring), the shell isolation algebra is coherent, and the RTX 3080 fits the steady-state footprint with ~20× VRAM headroom and a genuinely O(1) rollback — but five exact defects must be fixed first: (1) undefined norm semantics of $C_{\text{row}}$ plus factor-vs-composed cap multiplication, (2) an exact-rank saturation trigger that fires generically on the first task, (3) $11\text{M}+4\text{M}=15\text{M}$ zeroing out $G_\psi$+gate against the file's own accounting law, (4) spawn growth that breaches the ±0.5% budget threefold per event across 50 cycles, and (5) a 16-probe anchor gate that is structurally incapable of certifying the ≥90% poison-catch target without a cumulative drift cap. Every defect has a concrete drop-in fix (A1–A9); none is obstructive.
