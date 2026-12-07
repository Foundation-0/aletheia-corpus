## `[PRE-AUDIT / TEAM-OPEN]` Preregistered Research Protocol: `pc-wsc-v1`

**Repository:** `Moissanite-Labs/pc-wsc` (private team collaboration)  
**Status:** `PREREG_LOCKED` (pre-execution scientific registration; independent verification pending)  
**Canonical Protocol File:** [`docs/experiments/pc-wsc-v1/RESEARCH_PROTOCOL.md`](docs/experiments/pc-wsc-v1/RESEARCH_PROTOCOL.md)  
**Machine-Readable Lock (`prereg_pcwsc_v1.json` SHA-256):**
- Repo-sanitized lock (`docs/experiments/pc-wsc-v1/prereg_pcwsc_v1.json`, stripped of internal IDs): `1a9650278a508cd1bf796e25a3eec109be966735f2eeabf3be43fc1045d94312`
- Internal study lock (`studies/pc-wsc-v1/prereg_pcwsc_v1.json`, unmodified): `62445098269fa7625fc5493bf1abca6a0ee46817352afc027af4783d080c9d19`
- V1.1 Amendment lock (`studies/pc-wsc-v1/PREREG_AMENDMENT_V1_1.md` / `prereg_amendment_v1_1.json`): logs V1 `H1_V1_FALSIFIED_ON_TARGET_GAIN` + Dual-Gram `A8_dual` (`lambda_tgt = 1.0`) + `P1-1..P1-12` closures.

---

### Core Question

Can algebraic weight editing, spectral whitening, and zero-extra-bit low-bit quantization be compiled jointly without destructive interference:

$$W_{\mathrm{compiled}} = Q_{\mathrm{Feistel}+\mathrm{Had16.3}}^{\rho^*}\!\left(W_{\mathrm{base}} + P_{\mathrm{null}}(M_g \odot \Delta W)\, W_{\mathrm{white}}\right)$$

and backed by a standalone Pure-`Init` Lean `4.36.0` certificate (`leanchecker --fresh` exit `0`, literal `[]` axioms) whose rational drift bound $B_{\mathrm{cert}}$ is non-vacuous ($B_{\mathrm{cert}} / E_{\mathrm{emp}} \le 3.0\times$)?

---

### Preregistered Hypotheses (`H1`–`H4`, with Explicit Nulls `H0_1`–`H0_4`)

- **`H1` (Joint Bit-Budget Dominance):** At strictly equal `effective_bpw` (counting every weight, scale, init-state, mask, and metadata bit), the full braid `A8` strictly outperforms naive sequential edit + PTQ (`A4`) jointly on benign drift, target gain, and quantization SNR/perplexity across `>= 12` synthetic seeds (`p < 0.01`) and real `HuggingFaceTB/SmolLM2-360M` held-out splits.
- **`H2` (Whitening Interference Cancellation `DI-1`):** Spectral whitening $W_{\mathrm{white}}$ amplifies unweighted low-bit PTQ error, whereas `Had.16.3 + ActGram-EF` cancels this noise by `>= +2.0 dB` (synthetic) and `>= 5%` perplexity recovery (real `SmolLM2-360M`) vs. `White + RTN/Feistel`.
- **`H3` (Post-Quantization Nullspace Leakage Suppression `DI-2`):** Weighting `ActGram-EF` by $G_{\mathrm{benign}} = X_{\mathrm{cal}} X_{\mathrm{cal}}^\top$ cuts post-quantization benign output drift by `>= 2.0x` (synthetic) and `>= 1.5x` (`SmolLM2-360M`) vs. unweighted Feistel/RTN at matched `effective_bpw`.
- **`H4` (Non-Vacuous Machine-Checked Certificate Tightness):** Pure-`Init` Lean `4.36.0` theorems (`>= 120` library theorems + emitted `smollm2_360m_cert.lean`, literal `[]` axioms, `leanchecker --fresh` exit `0`) certify exact rational bound $B_{\mathrm{cert}}$ across `100%` of compiled layers with median slack $B_{\mathrm{cert}} / E_{\mathrm{emp}} \le 3.0\times$.

---

### Falsification Gates (`Gate 1`–`Gate 6`)

- [ ] **Gate 1:** `effective_bpw <= nominal_bpw` with `0` uncounted metadata bits across all quantized arms (`A4`–`A8`).
- [ ] **Gate 2:** `A8` cuts benign drift vs. `A4` by `>= 2.0x` (Tier 1) and `>= 1.5x` (Tier 2a `SmolLM2-360M`), else `H3` falsified.
- [ ] **Gate 3:** `A8` rescues whitening-induced PTQ degradation (`>= +2.0 dB` synthetic / `>= 5%` real PPL), else log `DI-1` obstruction and drop $W_{\mathrm{white}}$ from the quantized branch.
- [ ] **Gate 4:** `A8` beats random-rotation null (`A5`) and random-mask null (`A6`) across `12` seeds at `p < 0.01` (exact permutation / Wilcoxon).
- [ ] **Gate 5:** `leanchecker --fresh` exit `0`, literal `[]` axioms, `0` `sorry`/`admit`, `100%` layer adherence to $B_{\mathrm{cert}}$, median slack `<= 3.0x`.
- [ ] **Gate 6:** `3x` isolated Python determinism (`-I -B`, `-I -O -B`, `-I -B -W error`), `0 B` stderr, `100%` kill rate on `>= 12` planted-fault controls, and clean hygiene audit (`0` leaks/weights/ELF).

---

### Milestones

- [x] Preregistration protocol & canonical JSON locked (`prereg_pcwsc_v1.json` repo sanitized SHA-256: `1a9650278a508cd1bf796e25a3eec109be966735f2eeabf3be43fc1045d94312`; study internal SHA-256: `62445098269fa7625fc5493bf1abca6a0ee46817352afc027af4783d080c9d19`)
- [ ] Tier 0: Pure-`Init` Lean `4.36.0` library (`>= 120` theorems) + exact-$\mathbb{Q}$ oracle + certificate emitter
- [ ] Tier 1: `12`-seed `9`-arm factorial & interference lab (`A0`–`A8`) + planted-fault controls
- [ ] Tier 2a: Real offline `HuggingFaceTB/SmolLM2-360M` verification + emitted `smollm2_360m_cert.lean` checked via `leanchecker --fresh`
- [ ] Independent blinded audit & prior-art evaluation (`SmoothQuant`, `QuaRot`, `SpinQuant`, `GPTQ`, `Task Arithmetic`, `TIES`, `DARE`, `Chantless`, `uzu`, `latent-merger`, `deleting-weights`)
