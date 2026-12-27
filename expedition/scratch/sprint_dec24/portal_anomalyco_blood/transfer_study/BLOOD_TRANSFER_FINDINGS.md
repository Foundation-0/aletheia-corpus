# Portal 818 (`anomalyco/blood`, `dev@9c199f5`, MIT) — SOP-27 & `#8702` Transfer Findings

- **Policy (`SOP-23`):** Read-only external study (`README.md:240`: no outside PRs). All actionable PRs target our own repos (`Aletheia`, `Weft`, `SiliKernels`, `math0`). CPU-only (`0` GPU, `0` Lean).
- **Artifacts (`transfer_study/`):** `SOP27_WHY_PEEL_BLOOD.md`, `COMPILER_PROVE_ABSTRACT_INTERP_STUDY.md` (`#8702`), `verify_blood_transfers.py` (`3x R4` `54bac5e0275b`), `blood_abstract_interp_proto.py` (`3x R4` `f344409baf98`).

## 1. Core Subsystem Bare Operators (`#8694`, `verify_blood_transfers.py` `3x R4` PASS)

1. **`Presence::Absent` `CacheKey` + Sticky `Gap` (`pkg/core/`):** Closes open-world shadowing (`naive=1 -> blood=0`), rejects contradictory/non-canonical wire keys (`2/2`), verifies zero-alloc LEB128 `cmp_varint_u64_ne` (`2,920/2,920`).
2. **Exact `(epoch, device_gen, serial)` `LeaseTracker` + Backward-Shift Tables + `FrameRing` (`pkg/gpu/`):** Eliminates OOO HWM Use-After-Free (`hwm=1 -> blood=0`) over `10,000` churn steps (`550` OOO, `1,428` FIFO reclaims, **`0` tombstones**).
3. **5-State `Proof<A>` Lattice + `(op, kind)` Mutation Pinning + Monotone Ratchets (`pkg/verify/`, `tools/kaizen-check`):** `125/125` non-escalating lattice triples, `WrongFailure` rejects unrelated-crash false kills (`naive=1 -> blood=0`), Gregorian `<=30d` `expires:` (`7/7`).
4. **Single-Division Exact Binary64 + 63-Bit Lehmer `[u64; 65]` Stack GCD (`pkg/rational/gcd.blood`):** `2,012/2,012` exact `u64/u64 -> (f64, exact)` (`naive_double_round=244 -> blood=0`); `501/501` Lehmer GCDs up to `4,096` bits (`rand_q12=586/1000`, `F(5850)` `5705/5705`).

## 2. PI Steelman Addendum (`#8702`): `compiler/prove/` Abstract-Interp Verifier (`blood_abstract_interp_proto.py`)

- **Exact T0 Mechanism (`prove-zerorc-v2`):** Separates `Mode.Infer` (product domain `FlowFacts` = intervals + `Aff` + `DiffEdge`/`ScaledEdge` + `SubRel` + `BoolArena`, bounded `MAX_DIFF_PASSES=32` never returning `Conflict`, single-pass dominator loop havoc + `vb_loop_refine`, mandatory `Mode.Check` parity) from zero-search, zero-`assume`, zero-SMT `Mode.Check` (`VerifiedUnit`, dead-branch forgery walk, `replay_diff_witness_scoped` / `replay_neg_cycle_i64`).
- **Missing Middle Tier Verified (`0` Python floats in `Mode.Check`, `9` real certs, `7` real bugs caught, `10/10` adversarial forgeries caught):**
  - **(A) Neural Nets (`3` certs / `2` bugs):** `Dory L6` `Q15.16` ANE (`38,448.5` refuted -> 2-peel `5,765.7 <= 32,767` proved); `WD-CSD v6` Ball-Box meet (`0.0003` skew + simplex CE `15.0>10.0` refuted); `HouseholderDelta` (`|a_t|<=1, beta in [0,2]` inductive norm invariant for all $t$).
  - **(B) Tensor Math (`3` certs / `3` bugs, `64` binades):** Statically catches real **`PRQ-HKV-01`** (`8255/65536 = 0.1259613 < 0.126` RNE) + certifies `fp16_ceil`; statically catches real **`PRQ-HKV-02`** (`ceil(x*fp32_rne(1/bscale)) = 50 < 51` on `49/65536`); certifies 5D GQA strides + catches `t <= BC`.
  - **(C) Continuum Theory (`3` certs / `2` bugs):** Perturbed dissipative Lyapunov contraction ($\lambda_L = -1/4 < 0$, absorbing ball $R^*=1/25$, unstable $\eta > 2/L$ refuted); Steklov `C(1,100)` scale-crossing tube via Maclaurin sin + Machin $\pi$; Bruhat-Tits Schur $\rho < p$ invariant vs $\rho = p$ pinch refutation.

## 3. Top Actionable Internal PR Candidates (Own Repos Only) & Honest Non-Transfers

- **PR-1 (`Aletheia` + `Weft`):** Add `WrongFailure` pinning (`aletheia/mutator.py`), 5-state `Proof` lattice + `<=30d` `expires:` + monotone `.tsv` ratchets (`aletheia/audit_check.py`), `Presence::Absent` + sticky `RunOnly(Unsealed)` (`weft/binding.py`), plus Stage-2 zero-search `Mode.Check` exact-$\mathbb{Q}$ abstract-interp verifier module (`aletheia/abstract_cert.py`).
- **PR-2 (`SiliKernels` / `orda-aska`):** `<250`-LOC header-only C11 `silikernels_lease_ring.h` (`0` post-init `malloc`s, `0` tombstones, exact OOO `(epoch, device_gen, serial)` fence + idle-empty `FrameRing`) for CUDA-Graph (`WD-CSD v5.1/v6`) & Metal `bytesNoCopy` workspaces.
- **Honest Non-Transfers (`Law 4`):** Zero GPU PTX/Metal codegen (`pkg/gpu` is host-side); `compiler/prove` complements (never replaces) Lean 4; `requires`/`ensures` are runtime checks; crypto/TLS unaudited; Lehmer GCD targets C11/Rust certifiers (not CPython `math.gcd`).
