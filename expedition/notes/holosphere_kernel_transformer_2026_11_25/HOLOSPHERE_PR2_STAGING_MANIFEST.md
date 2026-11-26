# `Moissanite-Labs/holosphere` PR #2 — Staging Manifest & Pre-Flight Checklist

- **Target Repository:** `https://github.com/Moissanite-Labs/holosphere` (`public`, `Apache-2.0`)
- **Base State Verified:** `PR #1` (`7dc3508836ac`) **MERGED** into `main` (`merge_commit_sha = 42acf10c42a74e7ccfb2d61af5e69ab68058675e`, `5/5` GitHub Actions CI checks green)
- **Companion Public Releases:**
  - `https://github.com/Moissanite-Labs/silikernels` (`PR #3` `aebd87bf8b62` **MERGED** at `d4a61afe17e5...`, `3/3` CI green)
  - `https://github.com/Moissanite-Labs/silisense` (`main @ b549354396a8`, `5/5` CI green, `Issue #1` open)
  - `https://huggingface.co/ahrazzle/holosphere-v2-cayleysu2-15m` (`994afb8ce47c`, `apache-2.0`, `WEIGHTS=0` in GitHub repos)
- **Proposed Staging Branch:** `feat/cellop-chunk32-razor-convergence` branched cleanly off `origin/main @ 42acf10c42a7` (`0` pushes until external CLI verification completes)

---

## 1. Four-Component Payload Matrix

### Component A — Pure-`Init` `Lean 4.36.0` Theorem Library (`36` -> `46/46` Public Theorems)
All public theorems must compile under scrubbed `env -i` `Lean 4.36.0` with `#print axioms` restricted strictly to `[]` or `[propext, Quot.sound]` (`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool` / `native_decide`, `0` external/Mathlib imports, `0 B` stderr):

1. **Existing Core (`lean/HoloSphereInvariants.lean`):** Theorems `#1–#36` (`36` public theorems).
2. **CellOp & Walsh–Bent Byte Injection (`lean/HoloSphereCellOpInvariants.lean`, `5` public theorems `#37–#40` + `#40b`):**
   - Source staged & verified: `track-s116-holosphere-persistent-megakernel/lean/HoloSphereCellOpInvariants.lean` (`881 L`, `37,414 B`, SHA-256 `78c8e3bae5bd16569c539ceadc4b0f8a82fc3ee762625579687f8cddc914dfc4`, `1.506 s`).
   - Theorems:
     - `p1_blockh4_involutory_and_int8_bounds` (`#37`): `blockH4 (blockH4 u) = vec4Scale 4 u`, Parseval `4 * vec4NormSq u`, tight `int8` `[-32, 30]` over `[-8, 7]^4`.
     - `p2_cayley_unit_ball_so3_involution_and_even` (`#38`): finite unit-ball `||w||^2 = d^2` -> `180`-degree $SO(3)$ involution + `±I`-invariant `so3Adj` covering $A_5 = 2I / \{\pm I\}$.
     - `p3_cayley_exact_inverse_reversibility` (`#39`): exact homogeneous inverse `qmul (cayleyHomNum d w) (cayleyHomNum d (-w)) = ((d^2 + ||w||^2)^2, 0, 0, 0)` and `O(1)`-VRAM backward holonomy step reconstruction.
     - `p4_hadamard256_byte_orthogonality` (`#40`): inductive `256 x 256` Walsh–Hadamard byte orthogonality over both `Fin 256` and `UInt8`.
     - `p4b_bent_phase_preserves_orthogonality` (`#40b`): Maiorana–McFarland `bent4` sign modulation preserves `100%` orthogonality while dropping constant warps to `0 / 2,048`.
3. **Chunk32 Woodbury, Relational Holonomy, `[16, 11, 4]` SECDED & 3-Line Adjoint (`lean/HoloSphereConvergenceTheorems.lean`, `5` public theorems `#41–#45`):**
   - Source in progress: `track-s117-holosphere-chunk32-bwd-and-h256/lean/HoloSphereConvergenceTheorems.lean`.
   - Theorems:
     - `#41`: Exact zero-$\gamma^{-1}$ closed-form Woodbury transpose $S_t^\top v = \gamma^t S_0^\top v + \sum_{k=0}^{t-1} \gamma^{t-1-k} \eta \langle e_k, v \rangle \tilde{x}_k$ over any commutative ring (including $\gamma = 0$).
     - `#42`: Relational macro holonomy $\Delta U = U_{\tau_1} \overline{U_{\tau_0}}$ right-shift gauge invariance ($U_t' = U_t G$, $N(G)=1$) and exact endpoint recovery $\Delta U \cdot U_{\tau_0} = U_{\tau_1}$.
     - `#43`: Exhaustive `[16, 11, 4]` extended Hamming inline LSB SECDED (`100%` 1-bit recovery `(s >>> 1) &&& 0xF == j` across all `16` lanes; `100%` 2-bit DED `s != 0 && p == 0` across all `120` pairs).
     - `#44`: Exact `23`-bit dyadic strictly-inside-$(0, 1)$ Gumbel safety ($1 \le 2m + 1 \le 2^{24}-1$) vs `32`-bit rounding witness `u = 2^{32} - 128` (`0xFFFFFF80`).
     - `#45`: Exact non-Abelian `SU(2)` 3-line backward directional adjoint identity.
4. **Build & Verifier Wiring (`lean/`):**
   - Register all `3` Lean modules in `lean/lakefile.toml`, update `lean/verify_holosphere_lean.py`, `lean/holosphere_lean_oracle.py`, `lean/holosphere_lean_certificate.json`, and `lean/test_holosphere_lean_r5.py` so CI verifies all `46/46` public theorems end-to-end.

---

### Component B — `Track S117` Zero-Spill `sm_86` Kernels & `TORCH_LIBRARY` Custom Op (`holosphere/kernels/`)
- **Source Directory:** `track-s117-holosphere-chunk32-bwd-and-h256/`
- **Target Files in `Projects/holosphere/`:**
  1. `holosphere/kernels/csrc/holosphere_h256_chunk32_sm86.cu` + `holosphere/kernels/csrc/ptxas_s117_zero_spill_receipt.json` (`0 B` stack, `0 B` spills, `LDL: 0, STL: 0` across every kernel under `nvcc 13.4 -arch=sm_86 --ptxas-options=-v`):
     - `s117_spec8_fused_4imma_sm86` (`56` regs `<= 64`, `1,056 B` SMEM, receiver-indexed 4-shuffle gather) & `s117_spec8_woodbury_commit_sm86` (`6 KB` causal Woodbury + `1 <= win_len <= 8` `SU(2)` commit).
     - `s117_h256_bent4_byte_inject_sm86` (`10` regs, `0 B` VRAM, `0 / 2,048` constant warps) & `s117_gumbel_fmnmx_23bit_cellop_sm86` (`14` regs, `40 B` SMEM).
     - `s117_su2_3line_gu_bwd_sm86` (`56` regs, `0 B` SMEM, exact 3-line non-Abelian `gU` recurrence + boundary tangent projection).
     - `s117_sfast_geo_chunk32_fwd_sm86` & `s117_sfast_geo_chunk32_bwd_sm86` (Choice A `4,224 B/warp` vs Choice B `6,336 B/warp` benchmarked winner, coalesced `__ldg(&S_ckpt_0[...])`, 5-mul binary-exponentiation $\gamma^t$, `stride_t = D`).
     - `s117_uniform_cell_16warp_d512_sm86` (`16` warps = `512` threads in `1` CTA, `0` cross-CTA L2 barriers, inline `[16, 11, 4]` LSB SECDED + `.sys` BER canary).
  2. `holosphere/kernels/chunk32_ops.py` (ported from `s117_track_a_custom_op.py`):
     - Calls `x.contiguous()` before `torch.ops.holosphere_s117.chunk32_fwd` so Inductor / `FakeTensorMode` always supplies `stride_t = D` contiguous buffers.
     - Includes `@torch.library.register_fake` and `torch.library.register_autograd` (`torch.compile(fullgraph=True)` clean) + pure-Python/PyTorch CPU fallback matching `7.11e-15` FP64 `gradcheck`.
  3. `tests/test_s117_chunk32_and_h256.py`:
     - Pure-stdlib 3-mode `-I` suite (`32,896/32,896` `H_256 x bent4` pairs, `0/2048` constant warps, `23`-bit Gumbel bounds, FP64 central-diff `< 1e-8`) + `@unittest.skipUnless(_HAS_TORCH, "requires torch")` PyTorch FP64 `gradcheck` & `torch.compile` tests.

---

### Component C — `Track S118` `razor_abi_4byte_sys.h` (`SiliSense <-> [16, 11, 4]` `30 kHz` BER Canary Bridge)
- **Source Directory:** `track-s118-holosphere-silisense-razor-loop/`
- **Target Files in `Projects/holosphere/`:**
  1. `holosphere/kernels/csrc/razor_abi_4byte_sys.h`:
     - Cacheline-aligned `64 B` C11/CUDA `.sys` telemetry struct (`sec_count_u32`, `ded_count_u32`, `epoch_u32`, `rollback_token_u32`, explicit padding, `static_assert(sizeof(...) == 64)`), `#include`d by `holosphere_h256_chunk32_sm86.cu` (`__ballot_sync` -> `atom.release.sys.global.add.u32` emitting `0` PCIe transactions when `syndrome == 0u`).
  2. Documentation & Scope Boundary (`README.md` + `holosphere/kernels/csrc/README.md`):
     - Document the 3-tier Razor loop (`Tier 0` nominal, `Tier 1` 1-bit LSB SEC -> `30 kHz` headroom step-up `3,000x` faster than `10 Hz` NVML ZOH, `Tier 2` 2-bit DED -> `16 B` $\Pi_{t_0}$ chunk rollback), link `https://github.com/Moissanite-Labs/silisense` (`Issue #1`) and `https://huggingface.co/ahrazzle/holosphere-v2-cayleysu2-15m`, and explicitly state the upper-nibble scope boundary (bits `1..3` of `A_16` nibbles lie outside the `[16, 11, 4]` LSB parity span unless paired with dual-channel parity or block CRC).

---

### Component D — `holosphere/telemetry.py` `10**400` `OverflowError` Fix (`128/128` `silisense` Parity Preserved)
- **File:** `holosphere/telemetry.py` (`_require_finite_float`, lines `41–50`)
- **Exact Patch:**
  ```python
  def _require_finite_float(val: Any, name: str, code: str) -> float:
      require_ok(
          isinstance(val, (int, float)) and not isinstance(val, bool),
          f"{name} must be numeric, got {type(val).__name__}",
          code=code,
      )
      try:
          fval = float(val)
      except OverflowError:
          require_ok(False, f"{name} overflowed float64", code=code)
          return 0.0
      require_ok(math.isfinite(fval), f"{name} must be finite, got {val!r}", code=code)
      return 0.0 if fval == 0.0 else fval
  ```
- **Regression Test (`tests/test_telemetry_cayley_vardepth.py`):**
  - Assert `HoloSphereTuningProfile(inter_step_cooldown_ms=10**400)` raises `HoloSphereValueError` with `code == "TUNE_COOLDOWN"` (not uncaught `OverflowError`), `HoloSphereStepTelemetry(..., step_ms=10**400)` raises `HoloSphereValueError` with `code == "TEL_STEP_MS"`, and re-verify `128/128` `profile_sha256()` cross-repo digests match `Moissanite-Labs/silisense` (`silisense/holosphere_bridge.py`).

---

## 2. Pre-Push Verification Gate Sequence (`0` Pushes Until All Pass + External Audit Clears)

1. `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""` across all commands; `find . -name '__pycache__' -o -name '*.pyc'` == `0`.
2. Pure-stdlib 3-mode `-I` (`-I -B`, `-I -O -B`, `-I -B -W error`): `tests/run_all.py` (`100%` OK; optional `torch` tests cleanly guarded via `@unittest.skipUnless`).
3. PyTorch CPU venv (`CUDA_VISIBLE_DEVICES=""`): full `tests/run_all.py` + `test_s117_chunk32_and_h256.py` (`0` skips, FP64 `gradcheck < 1e-8`).
4. Live `Lean 4.36.0` (`env -i`): `lean/verify_holosphere_lean.py` (`46/46` public theorems, `0` `Classical.choice`, `0` `sorryAx`, `0 B` stderr) + `lean/test_holosphere_lean_r5.py` (`×3 -I`).
5. Hygiene & Safety: `aletheia audit-check . --lean-audit --strict-ancestors --safety-scan --strict-unseeded` (`PASS`, `WEIGHTS=0, ELF=0, AV=0, bare_assert=0, leak=0`, all tracked files mode `100644`, `0` local paths or internal audit IDs).
6. External non-Gemini CLI delta verification (`SOP-11`) -> push `feat/cellop-chunk32-razor-convergence` -> open Ready PR `#2` on `Moissanite-Labs/holosphere` + update Breakthrough Tracker `Moissanite-Labs/holosphere#2` (`SOP-15`) + sync `VALUE_CAPTURE_LEDGER.json` (`CS-25 PASS ×3 -I`).
