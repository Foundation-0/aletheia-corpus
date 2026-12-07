# COLLAB-CLAUDE-OPTIFAB-V04-ARCH — Unified `aska-physical/optifab` v0.4 5-Org Architectural Specification (`claude 2.1.332`)

- **Date:** 2026-11-25T08:56Z
- **Collaborator:** Anthropic **Claude Code** (`claude 2.1.332`, strictly read-only `--tools "Read"`, `PYTHONDONTWRITEBYTECODE=1`)
- **Sources Read:** `COLLAB-ML4-5ORG-OPTIFAB-SYNTHESIS.md`, `COLLAB-GROK47-ASKA-PHYSICAL-HARDCORE-AUDIT.md`, `COLLAB-GROK47-FLY-OPTIFAB-SYNTHESIS.md`
- **Summary Verdict:** **`COMPLETE / IMPLEMENTABLE v0.4 SPEC`** — Delivers:
  - **(A) Minimal Typed Pure-ℚ IR & Contract:** `Q`/`QI`/`Dim`/`Qty`/`Ev`/`Param`/`Design`/`Env`/`Margins`/`Power`/`Coupling`/`Digital`/`Inertia` (named record unifying S99/S102/S86 with Lean lemma `ofS99 = ofS102 ↔ b = c`), 3-valued `ADMIT`/`UNRESOLVED`/`REFUSE` with componentwise box `u_i ≤ 1` (`box_monotone`, deleting L2-ball `PlantGate.lean:59`), witness-replayed `CertAdmit`/`CertRefuse` (`zone-canon-v1:ascii:optifab-cert-v1`), type-level closure of all 8 physical bugs, unified all-in-watts objective `J = sup_{T_a} [P_fan + P_pump + P_cool,elec(COP(T_a)) + P̄_outage]` (`161 kW` fan vs `1.37 kW` outage), and typed separation of `SignedLaplacian` vs `ConductanceLaplacian` (Farkas-only path on CX6).
  - **(B) Exact 4-Layer Module Layout:** `L0 optifab/q/` (pure ℚ), `L1a units/` + `L1b physics/`, `L2 contract/`, `L3 formal/` (pure-`Init` Lean 4.36.0: `ldlt_admit_sound`, `witness_refuse_sound`, `farkas_eq_sound`, `farkas_ineq_sound`, `box_monotone`, `legacy_tuple_agree`) + independent `tests/oracle_q.py` + `import-linter`/AST no-float guards.
  - **(C) 7-Phase 5-Org PR Sequence (`P0 → P1a..d → P2 [8 parallel bug PRs] → P3 → P4a..b → P5 → P6`)** with concrete PASS/FAIL gates per phase.

---

# optifab v0.4 architecture spec

**Sources.** This is built from the three reports only; I read no source code. Every `file:line` reference to optifab or its sibling repos comes from the audit, taken at the pins it states (optifab `401e081`, sibling repos at public `main`). Re-check each one against those pins before opening a PR.

**Assumptions you need to confirm.**
- **Which org owns what.** The reports only tie two things to an org: `aska-physical/optifab` and siliconcordat PR #8. I've assigned the other roles in §C by inference.
- **Where the 4×4 physical block A comes from.** The reports don't say how optifab builds the matrix A (S99 "plant × silicon" coupling). v0.4 requires it to be computed from the margin vector, but I can't specify the formula.
- **v0.4 will probably reject the current design.** Fixing the bugs makes several checks worse: roof tie stretch is about 109 mm against a 66.7 mm limit, punching gets a moment-transfer term, and self-cooling tightens at 40 °C. That's the expected result. A phase gate passes when a check is computed correctly, not when the design clears it.

---

## (A) Minimal typed IR / contract

### A.1 Core types (`optifab/contract/ir.py`, frozen and canonical-encodable)

```python
Q   = Fraction                                   # the only number type in L0–L2
QI  = (lo: Q, hi: Q)                             # lo ≤ hi; every transcendental returns QI
Dim = (m, kg, s, A, K, mol, cd): tuple[int]*7    # SI exponent vector; temperature in K only (°C forbidden)
Qty = (v: QI, dim: Dim)                          # +,− need equal Dim; ×,÷ add/subtract exponents

Ev    = KERNEL | QREPLAY | MEASURED | STANDARD | ASSUMED     # evidence tag, required on every Param/Cert
Param = (name, q: Qty, ev: Ev, src: str)          # src = file:line | code clause | run-id; no bare literals in physics/

Design = (alpha: Q, dp_duct: Qty[Pa], tie_EA: Qty[N], pcm_V: Qty[m³],
          shell_d: Qty[m], strut_geom, venturi_beta: Q, ...)     # decision variables
Env    = (T_a: QI[K], P_it: Qty[W], q_dead, q_live, q_plant: Qty[Pa],
          patterns: frozenset[Pattern] ⊇ {FULL, HALF_L, HALF_R},
          outage: (N: int, t: Qty[s], shed: Q))
CheckId = ROOF_DEFL | FLOOR_PUNCH | FLOOR_MIDTHIRD | FLOOR_CFRP_V | DOWEL_ILSS |
          PCM_RIDE | SKID_ENERGY | SELF_COOL | VENT_HARVEST | VENT_MACH | VENT_STALL |
          STRUT_BUCKLE | IMP_IDENT | VRAM
Margins = Mapping[CheckId, QI]                    # each value must have Dim == 0; the gate uses .hi
Power   = (fan, pump, cool_elec, outage_avg: Qty[W])

Coupling = (A: Sym4[Q], B0: Mat4x2[Q], D: Sym2[Q], eta: Q, src: sha256(Margins‖Design‖Env))
Digital  = (gguf_sha256: bytes32, bpw: Q, params: int, budget_bytes: int, ev: Ev)

Inertia  = (pos: int, neg: int, zero: int)        # named fields; positional tuples are banned in the IR
```

### A.2 One inertia record replaces the S99, S102 and S86 conventions

| Source | Legacy layout | Adapter |
|---|---|---|
| S99 (`S99OptiFabFiveOrgConvergence`) | `[n₊, n₀, n₋]` | `ofS99(a,b,c) = Inertia(pos=a, zero=b, neg=c)` |
| S102 (`DrosophilaConnectomeOperators`) | `[n₊, n₋, n₀]` | `ofS102(a,b,c) = Inertia(pos=a, neg=b, zero=c)` |
| S86 / S101 (scalar pivot: residency cliff, double buffer) | sign of `d` | `ofPivot(d)`: d>0 → (1,0,0), d<0 → (0,1,0), d=0 → (0,0,1) |

- **Lean lemma:** `ofS99 (a,b,c) = ofS102 (a,b,c) ↔ b = c`. This proves the reports' observation that the old tuples agree only when the two non-positive slots coincide.
- **Haynsworth reporting:** the certificate stores one LDLᵀ of the full M in block order [A; D], plus `split = 4`. Inertia of A comes from `d[0:4]` and inertia of S_A from `d[4:6]`. This is diagnostic only (QREPLAY).
- **The admit/refuse decision never relies on inertia counting.** It relies on the witnesses in A.4, so Sylvester's law isn't in the trusted base.

### A.3 Admission is three-valued

```
admit(x, env) =
  REFUSE(Box(i))       if ∃i: margins[i].lo > 1
  UNRESOLVED(Box(i))   if ∃i: margins[i].lo ≤ 1 < margins[i].hi      # tighten the enclosures; never admitted
  REFUSE(Bpw)          if bpw·params > 8·budget                       # i.e. bpw > b_crit = 325/171 on the pinned stack
  REFUSE(Schur(v))     if the producer supplies v ≠ 0 with vᵀM(η)v ≤ 0  # S99 η=3: vᵀMv = −464071/1247200
  ADMIT(ldlt)          if M(η) = L·diag(d)·Lᵀ, L unit lower triangular, all d > 0, and every margins[i].hi ≤ 1
```

- The L2-ball gate at `formal/PlantGate.lean:59` is deleted and replaced by the componentwise box `u_i ≤ 1`.
- Lean lemma `box_monotone`: if u′ ≤ u componentwise and u is admitted, then u′ is admitted. Under the old gate, a move that only lowered punching utilization could be rejected; under this lemma it can't.

### A.4 Certificates (the siliconcordat and proven-commons gates)

```
CertAdmit  = (profile_id, h_design, h_env, margins, power, h_coupling, L, d, split, digital)
CertRefuse = (profile_id, h_design, h_env, h_system, reason ∈
               Box(i, u) | Schur(v, vᵀMv) | Bpw(bpw, b_crit) | FarkasEq(A,b,p) | FarkasIneq(A,b,p))
receipt    = SHA-256(profile_id ‖ canon(cert))
profile_id = b"zone-canon-v1:ascii:" ‖ "optifab-cert-v1"   # a new content-addressed entry; existing profiles are never edited
```

Replay rules for both replayers (Lean kernel and `tests/oracle_q.py`):
1. **Recompute every claim from the witness.** Never trust a boolean or a stored verdict. This is the hollow-witness defect behind weft PR #182's hardcoded `(0,1)`.
2. **Bind the witness to its system.** The cert carries `h_system = sha256(canon(A,b))` or `h_coupling`, and replay recomputes it. A valid witness paired with a different system fails.
3. **Farkas checks, done exactly in ℚ:**
   - Equality form: `pᵀA = 0 ∧ pᵀb ≠ 0`.
   - Inequality form: `p ≥ 0 ∧ pᵀA = 0 ∧ pᵀb < 0`.
4. **What gets Ev=KERNEL:** the gate algebra (LDLᵀ, witness, Farkas, box) once Lean replays it. Physics enclosures (exp, ln, π, √, Cole) are QREPLAY. A cert can't claim more than the weakest Ev of anything that feeds a binding check (the S98/CS-03 "verified conflation" rule).

### A.5 Closing the 8 audited bugs

Each bug is closed by a type or schema rule that makes the faulty expression unrepresentable, plus a test.

| # | Defect (audit lines) | IR rule that closes it | Check | Test (must fail on the old code) |
|---|---|---|---|---|
| 1 | Unexplained 0.18 factor; no dead load; no tie stretch (`funi-frame/verify.py:114-116`) | Physics code may use only `Param` constants (lint). `LoadCombo` constructor requires DEAD. δ by virtual work `∫Nn/EA + ∫Mm/EI` using `Design.tie_EA` and the compatible H from `:104` | ROOF_DEFL: `δ/(L/360)` | Tie Δ enclosure contains ≈109 mm. The old 11.74 mm path is deleted |
| 2 | Concentric punching, uniform load only, wrong d (`funi-floors:223-233`) | Check = max over `Env.patterns`. γ_v·M_u·c/J_c term is mandatory. `d(x)` comes from section geometry. Middle-third rule `\|M/H\| ≤ h/6` | FLOOR_PUNCH, FLOOR_MIDTHIRD | HALF_L gives nonzero M(L/4) = wL²/64 |
| 3a | N/mm used as N; ε = 0.0065 (`funi-floors:146`) | `A_d[m²]·σ[Pa]` → N is forced by Dim. `ε_fe = min(0.004, κ_v·ε_fu)` as a STANDARD Param (ACI 440.2R) | FLOOR_CFRP_V | The old expression raises `DimError` |
| 3b | V = 0 for θ < 89° (`cfrp-truss:674-690`) | `V_bar = F_crack·sin ψ` for every θ; no θ branch | DOWEL_ILSS | At 45°, V_bar > 0 and is checked against n·0.65·A_d·75 MPa |
| 4 | PCM treated as an energy bucket; ε = 1 (`funi-frame:142-152`, `PlantGate.lean:176`) | PCM_RIDE integrates `q = hA(T − T_pc)` until `T = 6163/20 K` (35 °C). Skid energy = `ε_NTU·ρVL` with ε as a QI. The outage term uses the ε-energy | PCM_RIDE, SKID_ENERGY | 144 W/m² at h = 8 reproduces ΔT ≈ 18 K |
| 5 | COP is a constant; T_a is not part of the state (`funi-frame:198-205`, `PlantGate.lean:159-160`) | `Env.T_a: QI[K]`. `COP = η_II(T_a, PL)·COP_rev(T_h, T_a, T_c)` in K, with η_II anchored at 0.30 at 303.15 K | SELF_COOL: `(1/(1+COP.lo))/α` | COP_rev at 313.15 K ≈ 0.72, COP ≈ 0.22, threshold ≈ 0.82 |
| 6 | `U_crit² + 6` (`venturi-collars:154-155`) | `Qty.__add__` requires equal Dim, so the expression fails. A named `U_sat²` Param replaces it. Diffuser stall K(2θ, AR) added | VENT_HARVEST, VENT_MACH (`Ma/0.3`), VENT_STALL | The old expression raises `DimError` |
| 7 | Tensile stress cap used in compression; K = 2 (`fibral-rigidity:827-865`, `cfrp-masts:147-179`) | `P_allow = min(π²EI/(KL)², σ_kink·A, γ·σ_shell·A)` with K = 1 for a pinned truss. Tube gain applies only below that minimum | STRUT_BUCKLE | The σ = 22.8 GPa case is refused |
| 8 | Identifiability "checks" on constant matrices; C_stray fixed at 0; no thickness (`impedence-analyzers:253-397`) | θ ⊇ {R∞, R0, f_c, α, Z_contact, C_stray}. Rank certificate = a nonsingular k×k minor of the real Jacobian, with a determinant QI that excludes 0. Kernel switches when a/t > 1 | IMP_IDENT (predicate) | Single-ω rank ≤ 2 is derived from the actual J, not `ones(2,4)` |

### A.6 Fan affinity vs outage: one objective, all in watts

```
J(x; env) = sup_{T_a ∈ env.T_a} [ P_fan + P_pump + P_cool,elec(COP(T_a)) + P̄_outage ]   : Qty[W]
  P_fan     = V̇·Δp/η_f,   V̇ = (1−α)·P_it/(ρ·c_p·ΔT_aisle),   Δp = Δp₀·(V̇/V̇₀)²   ⇒  P_fan ∝ (1−α)³
  P̄_outage  = N·t_out·shed·P_it / T_year
subject to admit(x, env) = ADMIT
```

**Why no weights.** Every term is in watts, so the sizes speak for themselves without tuning:
- Fan, from audit inputs: 1.5 MW / (ρ·c_p·11 K) ≈ 113 m³/s; 113 m³/s × 1 kPa / 0.7 ≈ 161 kW.
- Outage: 12 × 20 min × 0.3 × 10 MW / 8760 h ≈ 1.37 kW.

**The lever.** ∂P_fan/∂α = −3·P_fan/(1−α) ≈ −3.2 MW per unit α at α = 0.85. Raising α from 0.85 to 0.86 cuts the fan by about 30 kW, which is about 21× the entire outage term.

**What limits it.** The same α also sets:
- VENT_HARVEST, because U_t ∝ V̇ ∝ (1−α), and harvest is already the second-tightest margin;
- the liquid-loop pump and heat rejection;
- the SELF_COOL lower bound.

The structural checks (punching, H) are recomputed from the same rack load pattern instead of frozen as at `optifab/verify.py:811-812`. Code to remove: `PlantGate.utility` (`:196-214`) and its copy at `formal/tests/oracle.py:98-100`.

### A.7 Graph-to-fab seam (typed separation, no φ in v0.4)

- `SignedLaplacian` (Dale, S102) and `ConductanceLaplacian` (L·1 = 0, Foster K₈) are distinct types. The embedding solver accepts only the second.
- These stay as distinct newtypes and can't be compared with each other:
  - `bits_per_edge` (12360/1279) vs `bpw` (325/171);
  - the connectome trace ratio vs `VRAM` occupancy;
  - top-0.5% synapse mass vs S86 Hessian capture.
- The distortion residual is squared: `D²(φ) = max |‖φu − φv‖² − w²|`. The sufficient condition `D² ≤ ε·w_min ⇒ |‖·‖ − w| ≤ ε` is exact over ℚ. The Euclidean D(φ) from the ML4 synthesis isn't computable over ℚ.
- Overhang is a squared-slope inequality using `cot²θ_max ∈ ℚ`.
- The word "printable" is banned in outputs; only δ, θ_max, and certificates count.
- v0.4 implements only the Farkas branch, because CX6 is infeasible.

---

## (B) Four-layer module layout

```
optifab/
  q/                    L0  pure ℚ — imports only fractions, hashlib, dataclasses
    interval.py           QI ops; certified enclosures: sqrt (lo²≤x≤hi²), exp/ln (Taylor + rational remainder),
                          π ∈ [103993/33102, 355/113], x^α = exp(α·ln x)
    linalg.py             exact symmetric LDLᵀ, solve, quad form vᵀMv, block split
    inertia.py            Inertia + ofS99 / ofS102 / ofPivot
    farkas.py             check_eq, check_ineq
    canon.py              zone-canon-v1 encoder (profile-id prefix), sha256
  units/                L1a
    dim.py                Dim, Qty (Fraction-only constructor; DimError on mismatch)
    params.py             every physical constant as Param(name, Qty, Ev, src)
  physics/              L1b — one module per audited subsystem; imports L0 and L1a only
    roof.py (1)  floor.py (2, 3a)  dowel.py (3b)  thermal.py (4, 5, fan/pump affinity)
    venturi.py (6)  strut.py (7)  impedance.py (8)
    plant.py              (Design, Env) → (Margins, Power, Coupling)
  contract/             L2 — imports L0 and L1
    ir.py  gate.py  receipt.py  search.py (minimize J s.t. ADMIT)  graph.py (Laplacian types, Farkas path)
  formal/               L3 — Lean 4.36.0, pure Init, no Python dependency
    Q.lean                Int/Nat rationals, decidable ≤ and =
    Inertia.lean          record, adapters, legacy_tuple_agree
    LDLT.lean             ldlt_admit_sound, witness_refuse_sound
    Farkas.lean           farkas_eq_sound, farkas_ineq_sound
    Gate.lean             box_monotone, admit_sound (replaces PlantGate.lean)
    Certs/                generated per-cert instances, closed `by decide`
  tests/
    oracle_q.py           independent Python replayer; must match Lean byte-for-byte
    golden/               pinned certificates (§C P0)
```

**Trust boundary.** `contract/gate.py` produces certificates and is untrusted. Lean `Certs/` and `oracle_q.py` both replay every certificate, and a release requires the two to agree.

**Lean obligations** (pure Init; `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`; no `native_decide`, no `sorry`):

```lean
theorem ldlt_admit_sound  (hL : UnitLower L) (hd : ∀ i, 0 < d i) (hM : M = L * diag d * Lᵀ) :
    ∀ x, x ≠ 0 → 0 < quad M x
theorem witness_refuse_sound (hv : v ≠ 0) (h : quad M v ≤ 0) : ¬ PosDef M
theorem farkas_eq_sound   (h1 : pᵀ * A = 0) (h2 : dot p b ≠ 0) : ¬ ∃ y, A * y = b
theorem farkas_ineq_sound (hp : 0 ≤ p) (h1 : pᵀ * A = 0) (h2 : dot p b < 0) : ¬ ∃ x, A * x ≤ b
theorem box_monotone      (h : ∀ i, u' i ≤ u i) : admitBox u → admitBox u'
theorem legacy_tuple_agree : Inertia.ofS99 (a,b,c) = Inertia.ofS102 (a,b,c) ↔ b = c
```

`ldlt_admit_sound` is the only non-trivial proof (a finite-sum reindexing argument plus invertibility of a unit triangular L). I recommend Init only, since that matches the existing S99/S102 discipline. Switch to a pinned Mathlib only if Init proves impractical; the axiom set would be unchanged.

**Enforcement.**
- `import-linter` enforces the layer DAG: L0 ← L1 ← L2, and L3 is isolated.
- AST lint in L0–L2 rejects float literals, `float(`, and imports of `math`, `cmath`, `numpy`.
- Physics code may not contain bare numeric literals other than 0, 1, 2 (structural); everything else must be a Param.
- `QI` and `Qty` constructors reject any non-`Fraction` value.

---

## (C) Phased PR sequence

**Role → org mapping (inferred; confirm before opening PRs):**

| Role | Org |
|---|---|
| Canonicalization profiles (S98 `zone-canon-v1`) | Foundation-0 |
| Lean certificate library (gate algebra) | proven-commons |
| Digital block, GGUF digest, VRAM gate, cert replay | siliconcordat |
| Move S102 connectome operators onto the `Inertia` record | Moissanite-Labs |
| Physics repos and optifab | aska-physical |

**Merge order:** P0 → P1 → P2 (bug PRs in parallel) → P3 → P4 → P5 → P6. Each phase pins the commit of the phase before it.

| Phase | Repo · PR | PASS gate (all required) | On FAIL |
|---|---|---|---|
| **P0 freeze** | aska-physical/optifab · `golden/` + pins (optifab `401e081`, sibling SHAs, Lean 4.36.0, zone-canon-v1 hash) | Lightweight-Linux replay reproduces byte-identical: S99 η=3 `vᵀMv = −464071/1247200`; `1635789·137820 = 225444439980 < 230007242752 = 27419·8388608`; CX6 `1ᵀL1 = 514732`, `Lq = 1`, `1ᵀq = 3290626468374561095072/13565664147358331824076959`, anchor `f72c14e9…a553ad`; b_crit = 325/171 | Stop. Goldens are the ℚ-core oracle |
| **P1a** | proven-commons · `Q`, `Inertia`, `LDLT`, `Farkas`, `Gate` | `lake build` rc=0; axioms ⊆ whitelist; grep finds 0 `native_decide` / `sorry`; S99 η=1 and η=3 plus CX6 instances close `by decide` | Block P3–P5 |
| **P1b** | Foundation-0 · add `optifab-cert-v1` as a new content-addressed profile entry | Hashes of existing profile entries unchanged; `0x7F` DEL vector passes; Python and Rust encoders match byte-for-byte | Block P4 receipts |
| **P1c** | Moissanite-Labs · S102 operators emit `Inertia` via `ofS102` | `legacy_tuple_agree` used; S102 8-module certificate re-emits as `(pos=8, neg=0, zero=0)` / `(5,0,0)` / `(3,0,0)`; no positional tuples remain (grep) | Non-blocking for P2–P3 |
| **P1d** | aska-physical/optifab · `q/`, `units/`, `tests/oracle_q.py`, lints | Lint finds 0 floats in L0–L2; oracle matches Lean on all goldens; adapter round-trip property test passes | Block P2–P3 |
| **P2 (8 PRs)** | funi-frame (1, 4, 5) · funi-floors (2, 3a) · cfrp-truss (3b) · venturi-collars (6) · fibral-rigidity + cfrp-masts (7) · impedence-analyzers (8) | Per PR: the §A.5 test fails on the pre-PR commit and passes after; every new quantity is a `Qty`; DimError tests pass for 3a and 6; the new margin is published even when it gets worse (roof is expected to exceed L/360) | That bug's CheckId stays UNRESOLVED and blocks ADMIT |
| **P3** | aska-physical/optifab · `physics/plant.py` + `contract/gate.py`; delete `PlantGate.lean:59, :159-160, :176, :196-214` and `oracle.py:98-100`; unfreeze `verify.py:811-812` | (a) A move that only lowers FLOOR_PUNCH is ADMITTED (the old L2-ball defect); (b) the P_fan enclosure at α = 0.85 contains 0.15–0.17 MW; (c) outage term ≈ 1.37 kW; (d) the reported J breakdown shows fan ≥ 100× outage; (e) Python and Lean utilities agree | Block P4 |
| **P4a** | siliconcordat · Digital block + bpw gate; close PR #8 Part C (commit scripts + base GGUF SHA-256) | `Digital.gguf_sha256` is committed and recomputed; `ev = QREPLAY` until three devices produce identical digests (3/3, ML4 benchmark B2), then MEASURED | Digital stays ASSUMED, so no cert can claim KERNEL |
| **P4b** | aska-physical/optifab + proven-commons · S99 Schur certificate regenerated from P3 margins (110401/137820 is stale); `Certs/` generator | η=1 → CertAdmit replayed by Lean and the oracle; η=3 → CertRefuse with v replayed; **mutation gate:** perturbing any single entry of L, d, v, p, or h_system makes replay fail; a hardcoded `(0,1)` Farkas vector on a system where `pᵀA ≠ 0` is rejected | No release |
| **P5** | aska-physical/optifab · `contract/graph.py`, benchmark B3-CX6-FARKAS | Exact checks: `Lq = 1`; `p = (q, −1)` cancels [L; 1ᵀ] and pairs to −1; the two EPG\|PFL Schur pivots are positive; passing a `SignedLaplacian` to the embedder is a type error; outputs contain neither "printable" nor any φ | Seam stays open (non-blocking) |
| **P6 release** | aska-physical/optifab · run `search.py`, tag v0.4 | Every reported candidate carries a receipt and a cert replayed by both replayers; ASSUMED params feeding any check with `u.hi > 0.9` are listed; if no design is admitted, the release ships the certified refusal set | No tag |

**What you'll likely see after P2/P3.** ROOF_DEFL and possibly FLOOR_PUNCH, SELF_COOL (at T_a ≈ 313 K) and STRUT_BUCKLE will move toward or past 1. That isn't a regression. It means the gates are now measuring the real loads. In P6, the optimizer either finds a feasible combination of tie_EA, shell_d, strut geometry and α, or v0.4 ships the replayed refusal certificates as its result.
