# Pre-Registration: Track S262 / `EXP-Q130` — Ampere `sm_86` Exact Static SASS Auditor & Pure-`Init` Lean `4.36.0` Persistent Work-Queue Verifier

- **Track ID:** `Track S262` (`EXP-Q130`)
- **Date Locked:** `2026-12-02`
- **Epistemic / Novelty Classification (`Law 4`):** `N0` (clean-room engineering synthesis, blind-spot remediation, and formal kernel verification grounded in `Portal 359`: `tobi/dgx-station-autoresearch` `main @ c0de06e6` and `mattzcarey/everystate` `MIT`, adapted to Ampere `sm_86` `SiliKernels` / `Silqing` / `Weft` persistent kernels and `Foundation-0/ground0` pure-`Init` Lean `4.36.0`).
- **Execution Mode (Stage 1):** **Strictly CPU-only** (`CUDA_VISIBLE_DEVICES=""`, `0` GPU launches, `0` model weights, `0` git push/PR, `0` writes outside `track-s262-sass-everystate-verifier/`). Offline `ptxas -arch=sm_86` / `cuobjdump --dump-sass` reference syntax verification was performed in an isolated temporary directory with zero ELF/cubin artifacts retained in `expedition/`. Live RTX 3080 `sm_86` throughput/EDP Pareto execution is explicitly deferred to a future guarded Stage 2 (`host_resource_guard.py --require-gpu-idle`).

---

## 1. Research Problem & Target Surfaces

Persistent GPU inference and fused-kernel engines (`SiliKernels`, `Silqing`, `Weft`) rely on two fragile guarantees on NVIDIA Ampere `sm_86`:

1. **Static Machine-Code & Register-Spill Fidelity (`SASS` / `PTX`):**
   `Portal 359` (`tobi/dgx-station-autoresearch`, `sm103_static_audit.ts` / `sm103-kernels-and-audit.md`) demonstrated both the necessity of static SASS auditing (catching `ffn_router_hc_megakernel_16` spilling `Stack 8 B, Spill S/L 8/8` despite a zero-spill banner) and three concrete static-audit regex blind spots that MUST be closed before porting to Ampere `sm_86`:
   - **Blind Spot 1 — GPU-Scope Strong Atomics/Stores & Tensor MMA:** Naive patterns miss `STG.E.STRONG.GPU` / `STG.E.STRONG.SYS` / `LDG.E.STRONG.GPU`, `ATOMG.E.ADD.STRONG.GPU` / `ATOMG.E.CAS.STRONG.GPU` / `RED.E.ADD.STRONG.GPU`, and Ampere Tensor Core `HMMA`/`IMMA`/`DMMA`/`BMMA` + PTX `mma.sync.aligned.m16n8k16`.
   - **Blind Spot 2 — Register-Bank Conflicts, Local Spills (`LDL`/`STL`), & Matrix/Async Load Separation:** Naive patterns fail to guard local-memory spills (`LDL*`/`STL*`), `ptxas` stack/spill metadata vs source zero-spill banner contradictions, Ampere 4-bank GPR source conflicts (`R0..R255` mod 4, including `.64`/`.128` wide register-pair expansion with exact telemetry by default and fail-closed `REGISTER_BANK_CONFLICT` gating when an explicit `--max-bank-conflicts` budget is supplied), and conflate or miss `LDSM` / `ldmatrix` vs `LDGSTS` / `cp.async` vs `TMA` (`UTMALDG`/`UTMASTG`).
   - **Blind Spot 3 — Predicated / Dual-Issue Barriers & Orthogonal Cache Hints:** Naive patterns conflate CTA execution barriers (`BAR.SYNC`, `BAR.SYNC.DEFER_BLOCKING`, `BAR.ARV`, `WARPSYNC`) with memory fences (`MEMBAR.*`, `FENCE.*`), error/dependency barriers (`ERRBAR`, `LDGDEPBAR`, `DEPBAR.*`), and `SYNCS.*`; fail to unpack dual-issue bundles `{ INST1 ; INST2 ; }` (including malformed missing-`;` bundles flagged as `MALFORMED_BUNDLE`); fail to distinguish live predicated hazards (`@P0 BAR.SYNC`) from `ptxas`-emitted dead-predicated padding (`@!PT LDS RZ, [RZ] ;`); and fail to classify Ampere streaming cache hints (`LDG.E.NA.LTC256B.CONSTANT` / `LDG.E.EF.LTC256B` / `LDG.E.EL` / `STG.E.CG` / `STG.E.WT` and PTX `ld.global.nc.L1::no_allocate.L2::256B`, `st.global.cg`) orthogonally from memory-ordering scopes (`STRONG.GPU` / `.release.gpu`).
   - **Governance Lesson (`#54/#55`):** Single-scalar gating (`decode_tps_c1`) wrongly discarded best TTFT (`1,837 ms`) and concurrency (`C=16 599.6 agg`) runs. Stage 1 therefore locks an exact-rational (`Fraction`/`int`) multi-metric Pareto frontier gate + measured-negatives ledger inside `sm_86_sass_audit.py`.

2. **Formal Concurrency Verification (`everystate`-Inspired Pure-`Init` Lean `4.36.0`):**
   Inspired by `mattzcarey/everystate` (`16` TLA+ modules, `23` safety+liveness specs, `27` broken/deadlock mutations), we formalize our lock-free persistent GPU work-queue and last-arriver epoch-drain protocol (`atom.global.acq_rel.gpu.add.u32` + `MEMBAR.ALL.GPU` + `STG.E.STRONG.GPU`) directly in **Pure-`Init` Lean `4.36.0`** (`packages = []`, `0` Mathlib, `<= [propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`, ready for `Foundation-0/ground0`). Unlike bounded-only model checking, we prove BOTH:
   - **Parametric universal safety, conservation, no-double-claim, epoch monotonicity, drain safety, last-arriver uniqueness, deadlock freedom, 1-step CTA claim/finish enabledness, and bounded existential (`EF`) epoch drain within $3T+1$ steps** (tight `workMeasure s <= 3 * s.capacity`) for ALL capacities $T \ge 1$ and worker counts $W \ge 1$ by structural induction (without claiming fair-scheduled per-CTA starvation freedom under an adversarial scheduler);
   - **Exhaustive finite-state BFS safety, deadlock freedom, and bounded existential (`EF`) epoch-drain reachability within $3T+1$ steps from every reachable state** over concrete $(T, W)$ state graphs verified by pure kernel `decide` (zero `native_decide`); and
   - **6 explicit broken/deadlock protocol mutations** each with BOTH a kernel-checked reachability proof from `initState` and a counterexample proof demonstrating non-vacuous detection of missing GPU atomics, missing release fences, premature epoch drain, unbounded ticket claims, ABA epoch resets, and predicated-barrier deadlocks.

---

## 2. Locked Kill Gates & Verification Thresholds (`Stage 1`)

Every gate below is enforced deterministically by `sm_86_sass_audit.py --check --test` (with `gate_verification_scope` distinguishing `in_script` checks from `external_cli_gates_required`):

| Gate ID | Name | Verification Scope | Exact Pass Criterion |
| :--- | :--- | :--- | :--- |
| `KG-1` | `SASS_BLINDSPOT_CLOSURE` | `in_script` | Exact classification (`100%` precision & recall) across all 3 blind-spot families: (a) `STG.E.STRONG.GPU`/`ATOMG.E.ADD.STRONG.GPU`/`HMMA`/`mma.sync.aligned.m16n8k16` with orthogonal `.cg`/`.wt` cache hints vs ordering scopes across PTX and SASS, (b) `LDL`/`STL` spills + `ptxas` banner-contradiction + 4-bank GPR conflicts (including `.64`/`.128` register-pair expansion; advisory telemetry by default, fail-closed `REGISTER_BANK_CONFLICT` when explicit `--max-bank-conflicts` budget is set) + `LDSM`/`ldmatrix` vs `LDGSTS`/`TMA`, (c) split `BAR` vs `MEMBAR`/`FENCE`/`ERRBAR`/`DEPBAR`/`SYNCS`, dual-issue `{ ... }` (including missing-`;` `MALFORMED_BUNDLE` splitting), live `@P0` hazard vs dead `@!PT` padding, and `LDG.E.NA.LTC256B.CONSTANT` / `L1::no_allocate.L2::256B` cache hints. |
| `KG-2` | `R5_ADVERSARIAL_AND_MUTATION_SUITE` | `in_script` | `>= 18` domain-valid synthetic + adversarial R5 controls (`100%` PASS, `0` escapes): all 3 blind spots, `ffn_router`-style zero-spill banner contradiction (`8 B` stack / `8/8` spill), dual-issue hidden `STL`, predicated `BAR.SYNC` deadlock hazard, dead-pred `@!PT LDS` non-false-positive, real `ptxas`-13.4 `sm_86` reference SASS fixture, `O_NOFOLLOW` symlink & FIFO rejection + ancestor walk, strict JSON (duplicate key, `NaN`/`Inf`, overflow `1e999`, underflow `1e-999`, `-0.0`, `bool`-as-`int`, CRLF), and `#54/#55` Pareto dominance + measured-negatives ledger control. |
| `KG-3` | `PURE_INIT_LEAN436_WORKQUEUE` | `in_script` (`--live-lean` default) | Pure-`Init` Lean `4.36.0` package `S262WorkQueue` (`packages = []`, `0` Mathlib, `lean-toolchain = leanprover/lean4:v4.36.0`): `lake build` `RC=0` in isolated `/tmp` workspace; parametric induction invariants + exhaustive `decide` finite-state BFS safety/bounded existential (`EF`) drain reachability + `6/6` broken/deadlock mutation counterexamples (all `6/6` with explicit Lean `mutN_reachable_from_init` proofs) all kernel-verified. |
| `KG-4` | `AXIOM_HYGIENE_AND_GROUND0_READY` | `in_script` (`--live-lean` default) | `VerifyAxioms.lean` covers `100%` of public declarations in `S262WorkQueue` (`Model`, `Invariants`, `FiniteExhaustive`, `Mutations`) via live `#print axioms`: allowed axioms subset of `{propext, Quot.sound}` ONLY; `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.ofReduceNat`, `0` `Lean.trustCompiler`, `0` `native_decide`, `0` `bv_decide`, `0` `axiom`, `0` `unsafe`, `0` `partial`, `0` `opaque`. |
| `KG-5` | `TRIPLE_ISOLATED_PARITY` | `external_cli_gates_required` + `in_script` hygiene | Bit-identical canonical JSON verdict & report across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (`0` warnings); recursive `os.walk(..., followlinks=False)` hygiene: `0` `.lake`, `0` `__pycache__`, `0` `.pyc`, `0` `\x7fELF`, `0` `b"\r"`, `0` symlinks, `0` hardcoded user home-path literals. In-script verdict holds `KG-5.pass=false` (`PENDING_3X_CLI`) until externally confirmed. |
| `KG-6` | `ALETHEIA_AUDIT_CHECK_PASS` | `external_cli_gates_required` | `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <track_dir> --lean-audit --allow-project-import S262WorkQueue --safety-scan --include-host-hygiene --strict-ancestors` exits `0` (`PASS`, `0` errors). |

---

## 3. Immutable Pre-Registered Parameters

```json
{
  "schema": "prereg_q130.v1",
  "track_id": "track-s262-sass-everystate-verifier",
  "experiment_id": "EXP-Q130",
  "target_arch": "sm_86",
  "novelty_class": "N0",
  "cpu_only_stage1": true,
  "max_regs_zero_spill_budget": 48,
  "max_spill_bytes": 0,
  "max_stack_frame_bytes": 0,
  "min_r5_controls": 18,
  "min_lean_broken_mutations": 6,
  "allowed_lean_axioms": ["propext", "Quot.sound"],
  "lean_toolchain": "leanprover/lean4:v4.36.0",
  "lean_library_name": "S262WorkQueue"
}
```

---

## 4. Non-Claims & Honest Scope Boundary (`Law 4`)

- Stage 1 does **not** claim live RTX 3080 silicon speedup or NVML energy measurements; all Stage 1 claims are strictly static (`sm_86` SASS/PTX audit + offline `ptxas`/`cuobjdump` syntax reference) and mathematical (Pure-`Init` Lean `4.36.0` kernel-checked proofs).
- Stage 1 does **not** claim a `N2` novel concurrency primitive; it is a `Law 4: N0` formalization and static-verifier hardening of `Portal 359` (`tobi/dgx-station-autoresearch` + `mattzcarey/everystate`) targeted at `SiliKernels` / `Silqing` / `Weft` on Ampere `sm_86`.
- No forced cross-domain bridge (`SOP-16: NO_FORCED_BRIDGE`).
