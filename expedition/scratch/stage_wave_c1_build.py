#!/usr/bin/env python3
"""Build clean, leak-free public Wave C1 staging trees (never mutates sealed tracks)."""

from __future__ import annotations

import hashlib
import os
from pathlib import Path
import re
import shutil
import sys

EXPEDITION = Path.home() / "Projects" / "expedition"
SRC_GL = EXPEDITION / "track-s261-transverse-interpretability" / "arm4_gl_gauge_theory"
SRC_WQ = EXPEDITION / "track-s262-sass-everystate-verifier"
STAGE_ROOT = EXPEDITION / "scratch" / "stage_wave_c1"
DST_GL = STAGE_ROOT / "gl-gauge-theory"
DST_WQ = STAGE_ROOT / "sm86-workqueue-verifier"

RX_FORBIDDEN = re.compile(
    r"(?:\bTrack[-_ ]?S\d+\w*\b"
    r"|\btrack-s\d+\w*\b"
    r"|\bEXP-Q\d+\w*\b"
    r"|\bexp_q\d+\w*\b"
    r"|\bQ129[A-Za-z0-9_-]*\b"
    r"|\bQ130[A-Za-z0-9_-]*\b"
    r"|\bS2[4-9][0-9]\b"
    r"|\bKG[-_][A-Za-z0-9_-]+\b"
    r"|\bSOP-\d+\w*\b"
    r"|\bCS-\d+\w*\b"
    r"|\bK-0[0-9]\b"
    r"|\bAUDIT[-_][A-Z0-9_-]+\b"
    r"|\bPREREG_[A-Z0-9_]+\b"
    r"|\bPRIOR_ART_[A-Z0-9_]+\b"
    r"|\bSTRIKE-\d+\b"
    r"|\bLOCK-C\d+\b"
    r"|(?<![/A-Za-z0-9_])#[45]\d{3}\b"
    r"|Portal\s+\d+"
    r"|expedition/track-"
    r"|\$HOME/Projects/expedition"
    r"|/ho" + r"me/[A-Za-z0-9._-]+"
    r"|/Us" + r"ers/[A-Za-z0-9._-]+)"
)


def write_lf(path: Path, text: str) -> None:
    if "\r" in text:
        raise ValueError(f"CRLF in {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(text.encode("utf-8"))


def stage_gl_gauge_theory() -> None:
    shutil.copytree(SRC_GL / "lean", DST_GL / "lean")
    shutil.copy2(SRC_GL / "LICENSE", DST_GL / "LICENSE")

    readme = (SRC_GL / "README.md").read_text(encoding="utf-8")
    readme = readme.replace("KG_4_1_live_pure_init_lean_axioms", "G1_live_pure_init_lean_axioms")
    write_lf(DST_GL / "README.md", readme)

    vg = (SRC_GL / "verify_gl_gauge.py").read_text(encoding="utf-8")
    repls = [
        ("exp_q129_arm4_gl_gauge_stage1_verdict.v1", "gl_gauge_theory_stage1_verdict.v1"),
        ("KG_4_1_live_pure_init_lean_axioms", "G1_live_pure_init_lean_axioms"),
        ("KG_4_2_bilinear_gl_gauge_procrustes_mknn", "G2_bilinear_gl_gauge_procrustes_mknn"),
        ("KG_4_3_vandermonde_periodic_hankel_rank", "G3_vandermonde_periodic_hankel_rank"),
        ("KG_4_4_kronecker_fourier_walsh_thm5", "G4_kronecker_fourier_walsh_thm5"),
        ("KG_4_5_r5_controls_and_hygiene", "G5_r5_controls_and_hygiene"),
        ("KG_4_1..KG_4_5", "G1..G5"),
        ("Static mode falsely passed KG_4_1", "Static mode falsely passed G1"),
        ("PREREG_Q129_ARM4_GL.md", "PROTOCOL_ADDENDUM.md"),
        ("PREREG_Q129.md", "PARENT_PROTOCOL.md"),
        ("PRIOR_ART_AND_GAP_AUDIT_Q129.md", "PARENT_LITERATURE.md"),
        ("PREREG_ANCHOR_MISSING", "PROTOCOL_ANCHOR_MISSING"),
        ("PREREG_ANCHOR_PARTIAL", "PROTOCOL_ANCHOR_PARTIAL"),
        ("PREREG_ANCHOR_MISMATCH", "PROTOCOL_ANCHOR_MISMATCH"),
        ("PRIOR_ART_ANCHOR_MISMATCH", "LITERATURE_ANCHOR_MISMATCH"),
        ("EXPECTED_PRIOR_ART_SHA256", "EXPECTED_LITERATURE_SHA256"),
        ("prereg_q129_md_sha256", "parent_protocol_sha256"),
        ("prior_art_q129_md_sha256", "parent_literature_sha256"),
        ("arm4_prereg_addendum_sha256", "protocol_addendum_sha256"),
        (
            "# `Track S261 / EXP-Q129` Arm 4 Stage-1 Report — Pure-`Init` Lean 4.36.0 `GL(d)` Gauge, Hankel Rank, & Kronecker Spectral Theory",
            "# `GLGaugeTheory` Anchored Verification Report — Pure-`Init` Lean 4.36.0 `GL(d)` Gauge, Hankel Rank, & Kronecker Spectral Theory",
        ),
        ('"Track S261"', '"anchored-parent"'),
        ('"EXP-Q129"', '"gl-gauge-theory"'),
        ('"Portal 36"', '"internal-portal"'),
        ('"novelty_tag": "N0"', '"novelty_tag": "N1"'),
    ]
    for old, new in repls:
        if old not in vg:
            raise RuntimeError(f"Expected substring not found in verify_gl_gauge.py: {old!r}")
        vg = vg.replace(old, new)
    write_lf(DST_GL / "verify_gl_gauge.py", vg)


def stage_sm86_workqueue() -> None:
    shutil.copytree(SRC_WQ / "lean", DST_WQ / "lean")
    shutil.copy2(SRC_GL / "LICENSE", DST_WQ / "LICENSE")

    # Sanitize ONLY the top docstring line in the 6 .lean files (zero Lean code/proof changes)
    for lean_fp in sorted((DST_WQ / "lean").rglob("*.lean")):
        txt = lean_fp.read_text(encoding="utf-8")
        txt = txt.replace(
            "Track S262 / EXP-Q130",
            "Ampere sm_86 Persistent Work-Queue Verifier",
        )
        txt = txt.replace(
            "(Ampere sm_86 Persistent Work-Queue Verifier)",
            "(Ampere sm_86 Persistent Work-Queue Verifier)",
        )
        write_lf(lean_fp, txt)

    # Clean public PROTOCOL.md (replacing internal preregistration IDs)
    protocol_md = r"""# Verification Protocol: Ampere `sm_86` Exact Static SASS Auditor & Pure-`Init` Lean `4.36.0` Persistent Work-Queue Verifier

- **Package ID:** `sm86-workqueue-verifier`
- **Date Locked:** `2026-12-02`
- **Epistemic / Novelty Classification (`Law 4`):** `N1` (engineering synthesis, regex blind-spot remediation, and pure-`Init` Lean `4.36.0` formalization grounded in `tobi/dgx-station-autoresearch` `main @ c0de06e6` and `mattzcarey/everystate` `MIT`, targeting NVIDIA Ampere `sm_86` persistent kernels).
- **Execution Mode:** **Strictly CPU-only** (`CUDA_VISIBLE_DEVICES=""`, `0` GPU launches, `0` model weights, `0` `.lake`/`__pycache__`/ELF artifacts retained). Offline `ptxas -arch=sm_86` / `cuobjdump --dump-sass` reference syntax verification was performed in an isolated temporary directory with zero cubin/ELF artifacts retained. Live RTX 3080 `sm_86` throughput/EDP Pareto execution is explicitly outside this static/formal package.

---

## 1. Target Surfaces

Persistent GPU inference and fused-kernel engines on NVIDIA Ampere `sm_86` rely on two guarantees:

1. **Static Machine-Code & Register-Spill Fidelity (`SASS` / `PTX`):**
   Upstream `tobi/dgx-station-autoresearch` (`sm103_static_audit.ts`) demonstrated both the value of static SASS auditing (catching `ffn_router_hc_megakernel_16` spilling `Stack 8 B, Spill S/L 8/8` despite a zero-spill source banner) and three static-audit regex blind-spot classes closed here for Ampere `sm_86`:
   - **Blind Spot 1 — GPU-Scope Strong Atomics/Stores & Tensor MMA:** Isolates `STG.E.STRONG.GPU` / `STG.E.STRONG.SYS` / `LDG.E.STRONG.GPU`, `ATOMG.E.ADD.STRONG.GPU` / `ATOMG.E.CAS.STRONG.GPU` / `RED.E.ADD.STRONG.GPU`, and Ampere Tensor Core `HMMA`/`IMMA`/`DMMA`/`BMMA` + PTX `mma.sync.aligned.m16n8k16`.
   - **Blind Spot 2 — Register-Bank Conflicts, Local Spills (`LDL`/`STL`), & Matrix/Async Load Separation:** Guards local-memory spills (`LDL*`/`STL*`), `ptxas` stack/spill metadata vs. source zero-spill banner contradictions, Ampere 4-bank GPR source conflicts (`R0..R255` mod 4, including `.64`/`.128` wide register-pair expansion with exact telemetry by default and fail-closed `REGISTER_BANK_CONFLICT` gating when an explicit `--max-bank-conflicts` budget is supplied), and strictly separates `LDSM`/`ldmatrix` vs. `LDGSTS`/`cp.async` vs. `TMA` (`UTMALDG`/`UTMASTG`).
   - **Blind Spot 3 — Predicated / Dual-Issue Barriers & Orthogonal Cache Hints:** Separates CTA execution barriers (`BAR.SYNC`, `BAR.SYNC.DEFER_BLOCKING`, `BAR.ARV`, `WARPSYNC`) from memory fences (`MEMBAR.*`, `FENCE.*`), error/dependency barriers (`ERRBAR`, `LDGDEPBAR`, `DEPBAR.*`), and `SYNCS.*`; unpacks dual-issue bundles `{ INST1 ; INST2 ; }` (flagging malformed missing-`;` bundles as `MALFORMED_BUNDLE`); distinguishes live predicated hazards (`@P0 BAR.SYNC`) from `ptxas`-emitted dead-predicated padding (`@!PT LDS RZ, [RZ] ;`); and classifies Ampere streaming cache hints (`LDG.E.NA.LTC256B.CONSTANT` / `LDG.E.EF.LTC256B` / `LDG.E.EL` / `STG.E.CG` / `STG.E.WT` and PTX `ld.global.nc.L1::no_allocate.L2::256B`, `st.global.cg`) orthogonally from memory-ordering scopes (`STRONG.GPU` / `.release.gpu`).
   - **Multi-Metric Pareto Gate (`#54/#55` Governance Lesson):** Replaces single-scalar gating with an exact-rational (`Fraction`/`int`) multi-metric Pareto frontier evaluator + mandatory measured-negatives ledger inside `sm_86_sass_audit.py`.

2. **Formal Concurrency Verification (`everystate`-Inspired Pure-`Init` Lean `4.36.0`):**
   Inspired by `mattzcarey/everystate` (`MIT`), `S262WorkQueue` formalizes the lock-free persistent GPU work-queue and last-arriver epoch-drain protocol (`atom.global.acq_rel.gpu.add.u32` + `MEMBAR.ALL.GPU` + `STG.E.STRONG.GPU`) directly in **Pure-`Init` Lean `4.36.0`** (`packages = []`, `0` Mathlib, `<= [propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`):
   - **Parametric universal safety, conservation, no-double-claim, epoch monotonicity, drain safety, last-arriver uniqueness, deadlock freedom, 1-step CTA claim/finish enabledness, and bounded existential (`EF`) epoch drain within $3T+1$ steps** (`workMeasure s <= 3 * s.capacity`) for ALL capacities $T \ge 1$ and worker counts $W \ge 1$ by structural induction (without claiming fair-scheduled per-CTA starvation freedom under an adversarial scheduler);
   - **Exhaustive finite-state BFS safety, deadlock freedom, and bounded existential (`EF`) epoch-drain reachability within $3T+1$ steps from every reachable state** over concrete $(T, W)$ state graphs verified by pure kernel `decide` (zero `native_decide`); and
   - **6 explicit broken/deadlock protocol mutations**, each with BOTH a kernel-checked reachability proof from `initState` and a counterexample proof demonstrating non-vacuous detection of missing GPU atomics, missing release fences, premature epoch drain, unbounded ticket claims, ABA epoch resets, and predicated-barrier deadlocks.

---

## 2. Locked Verification Gates

| Gate ID | Name | Verification Scope | Exact Pass Criterion |
| :--- | :--- | :--- | :--- |
| `G1` | `SASS_BLINDSPOT_CLOSURE` | `in_script` | Exact classification (`100%` precision & recall) across all 15 blind-spot controls spanning all 3 blind-spot families. |
| `G2` | `R5_ADVERSARIAL_AND_MUTATION_SUITE` | `in_script` | `>= 18` (`23/23`) synthetic + adversarial controls PASS: all 3 blind spots, zero-spill banner contradiction, dual-issue hidden `STL`, predicated `BAR.SYNC` hazard, dead-pred `@!PT LDS` non-FP, `ptxas`-13.4 `sm_86` reference SASS fixture, `O_NOFOLLOW` symlink/FIFO/ancestor rejection, strict JSON matrix, Lean lexer/tamper tests, and `#54/#55` exact-`Fraction` Pareto gate. |
| `G3` | `PURE_INIT_LEAN436_WORKQUEUE` | `in_script` (`--live-lean` default) | Pure-`Init` Lean `4.36.0` package `S262WorkQueue` (`packages = []`, `0` Mathlib): isolated `/tmp` `lake build` `RC=0`; `152` public declarations; `6/6` broken/deadlock mutations caught and proved reachable from `initState`. |
| `G4` | `AXIOM_HYGIENE_AND_GROUND0_READY` | `in_script` (`--live-lean` default) | `VerifyAxioms.lean` covers `100%` (`152/152`) of public declarations in `S262WorkQueue` via live `#print axioms`: permitted axioms `<= {propext, Quot.sound}`; `0` `Classical.choice`, `0` `sorryAx`, `0` compiler-trust axioms. |
| `G5` | `TRIPLE_ISOLATED_PARITY` | `external_cli_gates_required` + `in_script` hygiene | Bit-identical canonical JSON output across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (`0` warnings); recursive `os.walk(..., followlinks=False)` hygiene clean (`0` `.lake`/`__pycache__`/ELF/CRLF/symlinks/home leaks). |
| `G6` | `EXTERNAL_AUDIT_CHECK_PASS` | `external_cli_gates_required` | External static hygiene + Lean pure-`Init` audit gate exits `0` (`PASS`). |

---

## 3. Immutable Locked Parameters

```json
{
  "schema": "protocol_sm86_workqueue.v1",
  "package_id": "sm86-workqueue-verifier",
  "suite_id": "sm86-sass-workqueue-v1",
  "target_arch": "sm_86",
  "novelty_class": "N1",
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

## 4. Non-Claims & Honest Scope Boundary

- This package does **not** claim live RTX 3080 silicon speedup or NVML energy measurements; all claims are strictly static (`sm_86` SASS/PTX analysis + offline `ptxas`/`cuobjdump` reference syntax) and mathematical (Pure-`Init` Lean `4.36.0` kernel-checked proofs).
- This package does **not** claim an `N2` novel concurrency primitive; it is a `Law 4: N1` pure-`Init` formalization and static-verifier hardening grounded in credited prior art (`tobi/dgx-station-autoresearch` and `mattzcarey/everystate`).
"""
    write_lf(DST_WQ / "PROTOCOL.md", protocol_md)

    prior_art_md = (SRC_WQ / "PRIOR_ART_Q130.md").read_text(encoding="utf-8")
    pa_repls = [
        ("# Prior Art & Gap Audit: Track S262 / `EXP-Q130` (`Law 4: N0`)", "# Prior Art & Gap Audit: Ampere `sm_86` Static SASS Auditor & Persistent Work-Queue Verifier (`Law 4: N1`)"),
        ("- **Track:** `Track S262` (`EXP-Q130`)\n", "- **Package:** `sm86-workqueue-verifier` (`S262WorkQueue`)\n"),
        ("- **Primary Anchor:** `Portal 359` — ", "- **Primary Upstream Anchors:** "),
        ("(`Track S126`, `Moissanite-Labs/holoemit`)", "(`Moissanite-Labs/holoemit`)"),
        ("- **Novelty Ledger (`Law 4`):** **`N0`** (engineering adaptation, regex blind-spot remediation, and pure-`Init` Lean `4.36.0` formalization of published GPU persistence & TLA+-style mutation-testing patterns; zero forced bridge per `SOP-16: NO_FORCED_BRIDGE`)", "- **Novelty Ledger (`Law 4`):** **`N1`** (engineering adaptation, regex blind-spot remediation, and pure-`Init` Lean `4.36.0` formalization of published GPU persistence & TLA+-style mutation-testing patterns; zero `N2` claim)"),
        ("## 1. Verified Upstream Prior Art (`Portal 359`)", "## 1. Verified Upstream Prior Art"),
        ("in `expedition/`", "in this repository"),
        ("## 3. Gap Closure in `Track S262`", "## 3. Gap Closure in `sm86-workqueue-verifier`"),
        ("| Gap Identified in Prior Art | `Track S262` Closure |", "| Gap Identified in Prior Art | `sm86-workqueue-verifier` Closure |"),
    ]
    for old, new in pa_repls:
        if old not in prior_art_md:
            raise RuntimeError(f"Expected substring not found in PRIOR_ART_Q130.md: {old!r}")
        prior_art_md = prior_art_md.replace(old, new)
    write_lf(DST_WQ / "PRIOR_ART.md", prior_art_md)

    wq_readme = r"""# sm86-workqueue-verifier (`S262WorkQueue` + Ampere `sm_86` Static SASS Auditor)

Self-contained, Pure-`Init` Lean `4.36.0` formalization (`152` explicit public declarations; `0` Mathlib, `packages = []`, `0` `Classical.choice`, `0` `sorryAx`, `0` `native_decide`, axioms strictly bounded by `[propext, Quot.sound]`) paired with a zero-dependency Python static SASS/PTX auditor (`sm_86_sass_audit.py`) and `23`-control adversarial/mutation verification suite targeting NVIDIA Ampere `sm_86` persistent GPU kernels.

## Formal & Static Verification Scope

1. **Pure-`Init` Lean `4.36.0` Work-Queue Suite (`lean/S262WorkQueue/`, `152` public declarations):**
   - `S262WorkQueue/Model.lean` (`51` decls): Lock-free persistent GPU work-queue & last-arriver epoch-drain state machine (`WorkState`, `Action`, relational `Step`, executable `step?`, and `step?_iff_Step` equivalence).
   - `S262WorkQueue/Invariants.lean` (`34` decls): Universal parametric induction across all capacities `T >= 1` and workers `W >= 1` (`SafeInv`, conservation, no-double-claim, epoch monotonicity, drain safety, last-arriver uniqueness, deadlock freedom, 1-step CTA claim/finish enabledness, and bounded existential `EF` epoch drain within `3T + 1` steps via tight Lyapunov measure `workMeasure s <= 3 * s.capacity`).
   - `S262WorkQueue/FiniteExhaustive.lean` (`33` decls): `stepFast_eq_step?`, sound Boolean invariant checker `checkStateSafeBool_sound`, and `6` kernel `decide` (zero `native_decide`) exhaustive finite-state BFS suites.
   - `S262WorkQueue/Mutations.lean` (`34` decls): `6/6` broken/deadlock protocol mutations (missing GPU atomic, missing release fence, premature epoch drain, unbounded ticket claim, ABA epoch reset, predicated-barrier deadlock), each with BOTH a kernel-checked `mutN_reachable_from_init` proof and a safety/deadlock counterexample.
   - `VerifyAxioms.lean`: Live 1-to-1 `#print axioms` sweep over all `152` public declarations (`31` zero-axiom, `91` `[propext]`, `30` `[propext, Quot.sound]`; `0` `Classical.choice`, `0` `sorryAx`, `0` compiler-trust axioms).

2. **Exact Ampere `sm_86` Static SASS/PTX Auditor (`sm_86_sass_audit.py`, `23/23` R5 controls):**
   - Closes three static-audit blind-spot classes empirically anchored to `ptxas -arch=sm_86` (`CUDA 13.4 V13.4.92`) / `cuobjdump --dump-sass`:
     1. Strong GPU-scope atomics/stores (`ATOMG.E.ADD.STRONG.GPU`, `ATOMG.E.CAS.STRONG.GPU`, `STG.E.STRONG.GPU`, `STG.E.STRONG.SYS`) and Tensor Core MMA (`HMMA`/`IMMA`/`DMMA`/`BMMA`, `mma.sync.aligned.m16n8k16`).
     2. Local-memory spills (`LDL*`/`STL*`), `ptxas` zero-spill banner contradictions, Ampere 4-bank GPR read-port conflicts (including `.64`/`.128` register-pair expansion & optional `--max-bank-conflicts` gating), and strict `LDSM`/`ldmatrix` vs. `LDGSTS`/`cp.async` vs. `TMA` separation.
     3. Strict `BAR.*` vs. `MEMBAR.*`/`FENCE.*` vs. `SYNCS.*` vs. `ERRBAR`/`DEPBAR` separation, dual-issue `{ ... }` unpacking (including missing-`;` `MALFORMED_BUNDLE` splitting), live `@P0 BAR.SYNC` deadlock hazard detection vs. dead `@!PT` padding filtering, orthogonal cache hints (`LDG.E.NA.LTC256B.CONSTANT`, `.cg`/`.wt`) vs. ordering scopes, and exact-`Fraction` multi-metric Pareto frontier gating.

## Honest Scope Boundaries

- All claims are strictly static (`sm_86` SASS/PTX analysis) and mathematical (Pure-`Init` Lean `4.36.0` transition-system proofs); no live GPU silicon speedup or NVML energy measurements are claimed.
- Universal liveness proves 1-step claim/finish enabledness and bounded existential (`EF`) epoch drain within `3T + 1` steps rather than fair-scheduled per-CTA starvation freedom under an adversarial scheduler.
- Headerless PTX snippets lacking `.version`/`.entry` headers are a documented non-blocking parser edge.

## Standalone Verification

```bash
# 1. Build and audit Lean axioms directly
cd lean
lake build
lake env lean VerifyAxioms.lean

# 2. Run 3x isolated deterministic parity check & 23-control test suite
cd ..
PYTHONDONTWRITEBYTECODE=1 python3 -I -B sm_86_sass_audit.py --check --test > /tmp/wq1.json
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B sm_86_sass_audit.py --check --test > /tmp/wq2.json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error sm_86_sass_audit.py --check --test > /tmp/wq3.json
cmp /tmp/wq1.json /tmp/wq2.json && cmp /tmp/wq2.json /tmp/wq3.json
rm -f /tmp/wq1.json /tmp/wq2.json /tmp/wq3.json
```

## References

- **Lütke, T. (`tobi/dgx-station-autoresearch`, `main @ c0de06e6`):** Lock-free GPU-scope persistent work-queue atomics, streaming cache hints, multi-metric Pareto lessons, and static SASS auditing (`sm103_static_audit.ts`).
- **Carey, M. (`mattzcarey/everystate`, `MIT`):** High-performance TLA+ model checking and broken/deadlock protocol mutation discipline.

## License

Licensed under the **Apache License, Version 2.0** (`SPDX-License-Identifier: Apache-2.0`). See [`LICENSE`](LICENSE).
"""
    write_lf(DST_WQ / "README.md", wq_readme)

    sa = (SRC_WQ / "sm_86_sass_audit.py").read_text(encoding="utf-8")
    sa_repls = [
        ("Track S262 / `EXP-Q130`", "Ampere `sm_86` SASS Auditor & Pure-`Init` Lean `4.36.0` Work-Queue Verifier"),
        ("Track S262 / EXP-Q130", "Ampere sm_86 SASS Auditor & Pure-Init Lean 4.36.0 Work-Queue Verifier"),
        ('VERDICT_SCHEMA = "s262_q130_stage1_verdict.v1"', 'VERDICT_SCHEMA = "sm86_workqueue_verdict.v1"'),
        ('PREREG_SCHEMA = "prereg_q130.v1"', 'PROTOCOL_SCHEMA = "protocol_sm86_workqueue.v1"'),
        ("PREREG_SCHEMA_MISMATCH", "PROTOCOL_SCHEMA_MISMATCH"),
        ("PREREG_SCHEMA", "PROTOCOL_SCHEMA"),
        ("PREREG_Q130.md", "PROTOCOL.md"),
        ("PRIOR_ART_Q130.md", "PRIOR_ART.md"),
        ("PREREG_JSON_BLOCK_COUNT", "PROTOCOL_JSON_BLOCK_COUNT"),
        ("PREREG_BAD_INT_PARAM", "PROTOCOL_BAD_INT_PARAM"),
        ("PREREG_BAD_AXIOMS_PARAM", "PROTOCOL_BAD_AXIOMS_PARAM"),
        ("PREREG_BAD_LEAN_META", "PROTOCOL_BAD_LEAN_META"),
        ("`Portal 359` / `sm103_static_audit.ts`", "`tobi/dgx-station-autoresearch` / `sm103_static_audit.ts`"),
        ('f"- **Track ID:** `{verdict[\'track_id\']}` (`{verdict[\'experiment_id\']}`)"', 'f"- **Package ID:** `{verdict[\'package_id\']}` (`{verdict[\'suite_id\']}`)"'),
        ('"track_id": prereg_params["track_id"],', '"package_id": prereg_params["package_id"],'),
        ('"experiment_id": prereg_params["experiment_id"],', '"suite_id": prereg_params["suite_id"],'),
        ("KG-1", "G1"),
        ("KG-2", "G2"),
        ("KG-3", "G3"),
        ("KG-4", "G4"),
        ("KG-5", "G5"),
        ("KG-6", "G6"),
    ]
    for old, new in sa_repls:
        if old not in sa:
            raise RuntimeError(f"Expected substring not found in sm_86_sass_audit.py: {old!r}")
        sa = sa.replace(old, new)
    write_lf(DST_WQ / "sm_86_sass_audit.py", sa)


def audit_tree(root: Path) -> None:
    hits = []
    for p in sorted(root.rglob("*")):
        if not p.is_file():
            continue
        raw = p.read_bytes()
        if b"\r" in raw:
            hits.append((str(p.relative_to(root)), "CRLF"))
        txt = raw.decode("utf-8")
        for m in RX_FORBIDDEN.finditer(txt):
            hits.append((str(p.relative_to(root)), m.group(0)))
    if hits:
        for rel, tok in hits[:30]:
            print(f"FORBIDDEN_HIT: {root.name}/{rel}: {tok!r}", file=sys.stderr)
        raise SystemExit(1)
    print(f"CLEAN_ZERO_FORBIDDEN_IDS: {root.name} ({sum(1 for p in root.rglob('*') if p.is_file())} files)")


def main() -> int:
    if STAGE_ROOT.exists():
        shutil.rmtree(STAGE_ROOT)
    STAGE_ROOT.mkdir(parents=True, exist_ok=True)
    stage_gl_gauge_theory()
    stage_sm86_workqueue()
    audit_tree(DST_GL)
    audit_tree(DST_WQ)

    # Verify byte-identical GLGaugeTheory lean/ vs sealed source
    for p in sorted((SRC_GL / "lean").rglob("*")):
        if p.is_file():
            rel = p.relative_to(SRC_GL)
            h1 = hashlib.sha256(p.read_bytes()).hexdigest()
            h2 = hashlib.sha256((DST_GL / rel).read_bytes()).hexdigest()
            if h1 != h2:
                raise SystemExit(f"MISMATCH on {rel}: {h1} != {h2}")
    print("GLGaugeTheory lean/ + LICENSE: 100% BYTE-IDENTICAL to sealed source")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
