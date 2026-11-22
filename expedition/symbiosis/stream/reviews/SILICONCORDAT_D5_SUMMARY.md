# Independent Pure-$\mathbb{Z}/\mathbb{Q}$ Verification Notes on `Moissanite-Labs/siliconcordat` Discussion `#5` (`#15`/`#16`/`#18`) & `Moissanite-Labs/heedle`

We completed two strictly read-only, pure-Python stdlib (`int`/`Fraction`, zero floats, zero bare `assert`s) clean-room audits covering Discussion `#5` (`32` entries: OP + `11` comments + `20` replies, `3,891` lines) cross-referenced against `#15`, `#16`, and `#18`, plus `Moissanite-Labs/heedle @ d5e42392` and `chuanqisun/spaceship#5 @ 7633dbee`. Both packages passed multi-family clean-room verification with `100.0%` `aletheia v2.0.0 mutate` and full-AST `BoolOp` kill (`0` survivors; honest novelty tier `N0`/`N1`, engineering/audit verification only). Sharing the concrete mathematical catches and upstream code findings here:

---

## 1. Discussion `#5` + `#15`/`#16`/`#18` Pure-$\mathbb{Q}$ Extraction (`AUDIT-104R4`, 3-Family Verified)

- **Live Pseudocode Defect Audit (`16` concrete defects in Discussion `#5`):**
  - **Reply 9.1 unstable decay blowup (exact pure-$\mathbb{Q}$ refutation):** At `base_decay = 1/20`, calm tension `T = 0`, and `eps = 1/100000`, Reply 9.1's `1 - 0.01 * base_decay * (1 + 1/(T + 1e-5))` evaluates to `pressure = 100001/20` and multiplier `1 - 100001/2000 = -98001/2000 = -49.0005 < 0` — flipping the sign of every weight and amplifying by `49.0005×` at calm equilibrium. Replacing it with bounded decay `1 - base_decay * (1 - T / T_max)` stays strictly in `[19/20, 1]`.
  - Also confirmed live: `4` `self.symp_matrix` scalar overwrites (Reply 9.1), `2` uninitialized `mov cr3, rax` inline-asm triple-fault bugs (Comment 11 / Reply 11.2), `2` hardcoded FPGA magic writes (`0xABCDE001`/`0xABCDE002`), and `7` `hash(input_latent.sum().item())` collision checks.
- **Three Executable Pure-$\mathbb{Q}$ Invariants Extracted:**
  1. **Invariant A (Feasibility-First Anti-Homogenization Gate):** Evaluates pairwise spread $D_{\text{cohort}}^2$, distinct vector count $U$, and Rényi-2 diversity $D_2$ strictly over feasible candidates (`passed_invariants=True`) so infeasible decoys cannot mask an echo-chamber monoculture, caps archive novelty, and tags Zone-A deliberation outputs `UNVERIFIED_HYPOTHESIS`.
  2. **Invariant B (Resource-Bounded Monotone Ratchet + Exact `#16` Calibration Gap Witness):** On linear-readout network $y(x) = r^\top(Hx)$ with $R^2 = 16$, exact unit permutation has squared weight drift `44/1` (`> 16`) with `R^2 = 1/1` (falsely rejected by a norm-only bound), whereas readout sign-flip has `11/2×` smaller drift `8/1` (`<= 16`) yet `R^2 = -19/5 = -3.8000` (falsely accepted by norm alone; caught and Edge-Snapped when norm bound + non-refundable spend + behavioral floor/monotone ratchet are paired).
  3. **Invariant C (`#18` Splicer Protocol v0.1.0 + Blinded Airlock Validator):** Fail-closed validator for `splice.json`, the 5-state lifecycle (`PROBE -> SEVER -> EXTRACT -> WEAVE -> LOCK`), all 4 `#18` §5 hard invariants (64-hex lockfile invariance, one-way visibility catching path/backslash/traversal/`from ... import core`/`*`/`importlib.import_module`/whitespace-dotted imports, immutable core SHA-256 parity, clean ejection), a bounded syntactic command denylist (explicitly scoped as syntactic, not an OS sandbox), and Zone-A-to-Zone-B Airlock blinding (`AIRLOCK_ZONE_A_LEAKAGE_BREACH`).

---

## 2. Clean-Room Audit of `Moissanite-Labs/heedle @ d5e42392` & Scaling Bridge (`AUDIT-108R`, Dual-Family Verified)

- **Three Concrete Findings in `Moissanite-Labs/heedle @ d5e42392`:**
  1. **`HEEDLE-AUDIT-01` [MED] (`heedle/draft.py:156-159`, `T1` boundary skip):** `near = any(abs(tension - t) < 1e-6 for t in (0.3, 0.7))` disables `T1` completely near `0.7`, allowing `gesture="release"` (index `0`) at `tension = 0.7` (`zone="knot"`, index `2`) instead of restricting boundary tolerance strictly to adjacent `gesture="hold"` (index `1`).
  2. **`HEEDLE-AUDIT-02` [LOW] (`heedle/core.py:315-317`, `shaft_move`):** `travel * self.V[:, i] / math.sqrt(self.lam[i])` divides by zero when `i >= rank()` (`lam[i] == 0.0`).
  3. **`HEEDLE-AUDIT-03` [LOW] (`heedle/draft.py:68, 116-125, 166`):** `H4` dict equality treats `{"cost": True} == {"cost": 1}` (caught only downstream by `canonical_json` as `malformed draft`), `unpick` does not reject stray non-hashed fields (`move_b64`/`claim`/`gate`), and `_close` accepts `bool` via `float(True) == 1.0`.
- **Exact Pure-$\mathbb{Z}/\mathbb{Q}$ Scaling Bridge (`heedle` $\times$ `spaceship#5` $\times$ `laya/vegaml` $\times$ `siliquant`):**
  - Verifies exact rational Gauss–Newton shafts $G = J^T J/(nm)$, treadle carry share $\rho$, pinned-heddle orthogonal projection (`pin_leak_sq = 0/1`), `hidden_move` nullspace stealth (`known_probe_ms = 0/1`) refuted by Zone-B blinded `snap` (`4/1 > 1/4`), and `heedle#6` (`tide/1`) exhaustive 4-pair contrast floor checks.
  - **Pruning & INT4 Quantization Survival:** Column-structured rank-1 moves preserve heddle orthogonality (`rank1_gram_defect = 0/1`, `heddle_leak_sq = 0/1`) while entry-wise pruning shatters both (`294/1`, `16/1`); under symmetric INT4 ($q_{\max}=7$, $\mathrm{ULP}=4$), cell-center moves at $\frac{3}{4}\mathrm{ULP}$ survive cleanly while interior half-ULP ties are erased by RNE rounding and outlier spikes cause `3` collateral flips on unedited weights.
  - **`spaceship#5` Realization Escalation:** Consistent with `chuanqisun/spaceship#5`'s explicit note that same-vector self-realization is circular, couples disjoint-split pure-$\mathbb{Q}$ conformal LAC (`n=9, alpha=1/5, qhat=2/5`) to fail-closed Zone-B `snap` escalation whenever the conformal set is non-singleton.

---

## Public References & Next Steps

- **Verification Harness (`aletheia v2.0.0`):** [`Foundation-0/aletheia#1`](https://github.com/Foundation-0/aletheia/pull/1) (`7227bcc`)
- **Quantization Scaling & Conservation Bridges:** [`Moissanite-Labs/siliquant#30`](https://github.com/Moissanite-Labs/siliquant/pull/30) and [`Moissanite-Labs/siliquant#31`](https://github.com/Moissanite-Labs/siliquant/pull/31)
- *(A minimal fix + regression-test PR for `HEEDLE-AUDIT-01..03` is being prepared separately; frozen `AUDIT-104R4` and `AUDIT-108R` study packages have completed multi-family verification (`197/197` and `96/96` `aletheia mutate`, `0` survivors) and are queued for upcoming public study PRs.)*
