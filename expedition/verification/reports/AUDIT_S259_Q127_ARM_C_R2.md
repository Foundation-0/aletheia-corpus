# Track S259 / EXP-Q127 — Arm C Round-2 Blinded External Confirmation Audit (`AUDIT_S259_Q127_ARM_C_R2`)

## Provenance & Deterministic Pre-Audit Verification
- **Timestamp (UTC):** `2026-12-02T05:54:03Z`
- **External Auditor Provenance (`SOP-11`):** CLI `qwen` via `ext_worker_run.py`, model `qwen4-max`, timeout `1200s`, elapsed `720715 ms` (`814.0s`), turns `7`, `rc=0`, strictly read-only isolated snapshot (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`, 100% blinded neutral prompt with zero model/vendor/tier/CLI names).
- **Target Artifacts Audited (SHA-256):**
  - `PREREG_Q127.md`: `0af035b6082dbaf85346bf4115c123ebd2ee50a746371e5259cfd4d08b6372f6`
  - `arm_c_pisot_period/arm_c_verify.py`: `deb7ce2941a1496fe5724ac15ab588b0c7b200fdadd4eac2001cb5d8831bc494`
  - `arm_c_pisot_period/STAGE1_VERDICT.json`: `4c7939359e8fe19f110bec447644d23fc7a8454b33d40d3c774a29387d981a6b`
  - `arm_c_pisot_period/STAGE1_REPORT.md`: `20dfd2e9d0b0261dbefba4120b3fa73235a4e28cb3aeb82985ce2f521128638b`
- **Local Deterministic Verification (Pre-Snapshot):**
  - Live isolated Lean `4.36.0` `lake build && lake env lean VerifyAxioms.lean` in fresh temp copy: `PASS` (`416/416` explicit public `theorem`/`def`/`abbrev` decls, `28` zero-axiom, axioms `['Quot.sound', 'propext']` only, `0` `Classical.choice`/`sorryAx`/`ofReduceBool`/`trustCompiler`, `packages=[]`, `0` `.lake` on disk).
  - `3x -I` exact rederivation parity (`-I -B`, `-I -O -B`, `-I -B -W error` on `arm_c_verify.py --check`): `3/3 PASS` byte-for-byte.
  - `aletheia audit-check arm_c_pisot_period --safety-scan --include-host-hygiene --lean-audit --allow-project-import TrigCReal`: `PASS` (`12` files, `6` Lean files, `0` findings/leaks/asserts/CRLF/pycache).

---

# Round-2 Independent Blinded Confirmation Audit — Arm C (`arm_c_pisot_period`)

**Audit Verdict:** `PASS — DEFECTS: NONE`
**P0: 0 | P1: 0 | P2: 0**

**Method (strictly read-only):** Full read of `PREREG_Q127.md` (99 L), `STAGE1_REPORT.md` (134 L), `STAGE1_VERDICT.json` (1194 L, 3 slices), `arm_c_verify.py` (2637 L, 6 slices), `VerifyAxioms.lean` (436 L) + Lake configs; targeted grep sweeps; **2 batched `PYTHONDONTWRITEBYTECODE=1 python3 -I -B` commands** — 42 integrity checks + 60 independent math checks, **102/102 PASS, 0 failures**. Zero files created/modified/deleted; zero Lean invocations (`run_kg_c1`/`build_verdict`/`main` never executed; only pure helpers imported for parity checks).

## 1. Round-1 Remediation Matrix

| Item | Status | Verification evidence (file:line) |
| :--- | :--- | :--- |
| `[P1-1]` Euler tautology / hardcoded literals | **CLOSED** | ODE-derived `euler_c[n]=rhs−(n−1)c[n−1]` (`arm_c_verify.py:1686-1690`) → Borel/Padé/Kronecker/Richardson all computed from it (`:1697-1745`); shared solver (`:1355-1438`) at λ=0 gives residual/forcing `0/1`, d₂..₇=`0/1`, at λ=1 residual `0/1`, forcing `267295680/1`, d₂..₇=`1/1` — independently re-solved & substituted (A1–A8, B1–B2); Airy K=7,M=12 residual `0/1`, φ¹=ψ₊/ψ₋, φ²..⁷=`0/1`×13 orders, Hankel-2 `0/1` vs PI nonzero (C1–C10, D4); zero `"exact linear truncation"`/factorial literals (grep: comment only `:1685`); all metrics dynamically rendered — report re-render byte-parity PASS (`STAGE1_VERDICT.json:945-1016`, `STAGE1_REPORT.md:110-111`). |
| `[P2-1]` Bruhat–Tits sign prose | **CLOSED** | `d_r ln R=+ln p/(p²−1)>0` ⇔ `d_r ln G<0` computed + FD-checked (`arm_c_verify.py:1081-1140`); parity from all 14 ladders + 10 primes (`:1258-1263`; `STAGE1_VERDICT.json:507`); `STAGE1_REPORT.md:96-97` "same sign" + three-way contrast (periodic Δ=0 / Pisot flips / BT prime sum); **zero** "opposite" hits; independent F1–F6 confirm signs, ranges, and prime-sum limit. |
| `[P2-2]` Sturmian float downcast | **CLOSED** | `Decimal.to_integral_value(rounding=ROUND_FLOOR)` at `arm_c_verify.py:852-870` (`:859,:864`), zero `float(` in function (E5); all 5 Fibonacci words, i=4 flip word, Tribonacci/Plastic windows match my **exact `isqrt`-based floor in Z[√5]** and substitution recomputation (E1–E3). |
| `[P2-3]` Garsia prose | **CLOSED** | `STAGE1_REPORT.md:57` states `h ≥ M^{−(d−1)} ∏_{j=2}^d (1−|θ_j|)`, differences `{−M..M}`, M=1 specialization for φ,τ₃,ρ∈(1,2) — matches the norm-product derivation (|N(P(θ))|≥1, |P(θ_j)|≤M/(1−|θ_j|)); computed bounds 0.381966/0.068984/0.017204 (`arm_c_verify.py:633,641,649`; I2, I5: h≥bound at every tested N). |
| `[P2-4]` Axiom-coverage scope honesty | **CLOSED** | `STAGE1_VERDICT.json:37` + `STAGE1_REPORT.md:27`: all **416** explicit public theorem/def/abbrev; structure-generated projections/constructors + typeclass instances explicitly excluded as definitionally trivial, transitively exercised; extractor ≡ `VerifyAxioms.lean` list **order-exact**, 416 unique, sections 169/103/100/44 (`VerifyAxioms.lean:14,185,290,392`); umbrella `TrigCReal.lean` declaration-free → 4-module scope complete. |
| `[P2-5]` External anchor dependencies | **CLOSED** | `STAGE1_VERDICT.json:4-17,39-53`: 6 required read-only paths (PREREG, synthesis, 4 S250), `fail_closed_on_missing_or_mismatch=true`, isolated-snapshot note; `run_kg_c1` raises on missing/mismatch and gates `passed` (`arm_c_verify.py:288-313,449-452`); `STAGE1_REPORT.md:7,29-34`; recorded S250 SHAs ≡ locked ≡ `PREREG_Q127.md:11` prefixes; live PREREG SHA `0af035b6082dbaf8…` matched. |
| `[P2-6]` KG_C6 scope & R4 structure | **CLOSED** | `STAGE1_VERDICT.json:1117-1141`: `gate_verification_scope="in_script_plus_external_cli"`, `in_script_passed=true`, structured `r4_parity_evidence` (AST 0/0, hygiene all-zero, 4 required external CLI commands, statuses `…never_self_claimed_in_verdict`); top-level mirror `:16-35`; `STAGE1_REPORT.md:130-134`; independent AST + `os.walk` parity confirms every count (`arm_c_verify.py:2012-2093,2094-2216`). |

## 2. Independent Mathematical Cross-Check Summary (all recomputed from scratch, exact `Fraction`/`Decimal`)

| Check | Result |
| :--- | :--- |
| Euler ODE/Padé/Kronecker (A1–A8) | c₁..₆ = 1,−1,2,−6,24,−120 from `[xⁿ](x²y′+y−x)=0`, residual 0/1; cross-checked vs closed form (−1)ⁿ⁻¹(n−1)!; Borel b_m=(−1)^m → [0/1] pole **−1/1**, residue **1/1**, Padé residual 0; H₁≠0, H₂=0; Domb–Sykes ≡ −1 → own Richardson pole/residue err **exactly 0** (matches verdict). |
| Euler transseries (B1–B2) | Independent solve + full substitution into N_λ over k=0..7, m=0..10: λ=0 max\|forcing\|=**0/1**, d₂..₇=**0/1**; λ=1 max\|forcing\|=**267295680/1**, d₂..₇=**1/1**; both full-ODE residuals **0/1** — non-vacuity on the *same* operator confirmed, no tautology. |
| Airy–Riccati / Cole–Hopf (C1–C10) | c_n verified against independent double-factorial closed form (−1)ⁿ(6n−1)!!/(144ⁿn!(2n−1)!!); Riccati ODE residual 0; ψ′/ψ match **46 orders**; K=7,M=12 residual **0/1 incl. (k=1,m=12)**; φ¹≡ψ₊/ψ₋ (13 orders); φ²..⁷≡0; **independent Φ′/Φ round-trip** reproduces every y-sector; d_k=2(−1)^{k−1}, Hankel-2 **0/1**. |
| Painlevé I (D1–D10) | u₀..u₄ canonical, u₆₅ **268/110** digits, ODE residual 0; d₁..₇ = 1, 1/6, 1/48, 1/432, 5/20736, 1/41472, 7/2985984; Hankel-2 = **−1/144, −1/20736, −1/2985984, −1/429981696, −1/61917364224** (all ≠0, contrast vs Airy 0); own Machin-π + own Richardson reproduce S1_borel²π = −0.5999999999999999999481214252974 (err 5.19e-20 vs −3/5), GIKM −√3/4 (3.74e-20), b₁=−1/8 (8.60e-17), Airy 1/(2π) (7.05e-28) — all agree with verdict to <1e-26. |
| Sturmian exact floor (E1–E4) | Exact `isqrt` floor in Z[√5] reproduces all 5 Fibonacci words + flip (`0101011011011`, i=4) + Tribonacci/Plastic windows; 0.37/0.62 mirror pair exact reversals, slope_diff 0. |
| Bruhat–Tits like-for-like (F1–F6) | Per-prime +ln p/(p²−1) (FD err 5.86e-26); 10-prime sum **0.53918898539085**; sieve to 10⁶ → 0.569959993 ≈ −ζ′(2)/ζ(2)=0.569960993 (partial sum correctly "approaching"); ladder ln R ∈ [2.471317, 2.581024] > 0 ⇔ ln G < 0 — **same sign** as trees, all 14 probes negative-envelope. |
| Kirchhoff / Fricke–Vogt (G1–G3, H1) | Own exact-Fraction Gauss–Jordan + 80-digit envelope reproduces periodic **−2.471317002101661** and Fib(0.01) **−2.5657240863014144**, G₂≡1/1; flip \|Δ\|=1.410466e-3, periodic Δ=0 (envelope & FD); I=(vA−vB)² conserved n=0..20 (**4/1, 121/36, 0/1**), det≡1, trace recursion exact, first-6 traces match. |
| KG_C2 separation (I1–I9) | Exact companion dedup counts 986/3736/568/5432/6561/16384 (φ N=4→20) reproduced; Garsia M=1 bounds + final gaps **0.618034/0.543689/0.079596** reproduced, h≥bound; Salem unit-circle factorization (x²−bx+1)(x²+ax+1), a=(√13−1)/2<2 verified; π/Salem/Perron/M5/M6 power-int profiles reproduced; gap ratio 11.73>10. |
| Chebyshev R5 (J1) | T₃(1)=−2, T₆(1)=2; den T_n(2/3)=3ⁿ, den T_n(6/5)=5ⁿ for n=1..20 — exact. |

## 3. Regression & Integrity Sweep (42/42 PASS)

| Check | Result |
| :--- | :--- |
| PREREG + 6 Lean SHA-256 vs verdict | All match (Round-1 files unchanged); PREREG `0af035b6…` ≡ locked ≡ verdict. |
| Lake config | `packages=[]`, `[[lean_lib]]` only, no `[[lean_exe]]`, toolchain `leanprover/lean4:v4.36.0`. |
| Decl coverage | 416/416 order-exact extractor≡`#print axioms` list, unique, sections 169/103/100/44. |
| Forbidden Lean constructs | 0 `sorry`/`admit`/`axiom`/`Classical`/`Mathlib`/`ofReduceBool`/`trustCompiler`/`native_decide`/`extern`/`unsafe`/`opaque`/`partial` outside doc-comments; all 8 imports internal `TrigCReal.*`. |
| Strict JSON | dup-key/NaN/±Inf/1e999 rejected; `copysign(0.0,−0.0)`, int-vs-float, bool-vs-int all rejected (`arm_c_verify.py:102-152`). |
| Artifact parity | Canonical-JSON byte-parity **and** `render_stage1_report(on-disk verdict)` ≡ `STAGE1_REPORT.md` **byte-for-byte** (no gates executed) → 100% programmatic derivation confirmed. |
| AST / subprocess | 0 bare asserts, 0 `shell` kwargs; exactly 2 `subprocess.run` calls, both constant-list `lake` args in fresh temp copy (`:380-405`). |
| Workspace hygiene | 12 files; 0 `.pyc`/`__pycache__`/`.lake`/CRLF/ELF/weights/`/home/` literals (grep + independent walk + helper parity). |
| Scope / status | KG_C6 scope + top-level mirror + never-self-claimed external gates; 6/6 gates PASS, R5 4/4, `N0`, axioms `['Quot.sound','propext']`, 28 zero-axiom, forbidden=[]. |

## 4. Newly Discovered Defects

**None — zero P0 / P1 / P2 defects.** All seven Round-1 items are fully remediated with no remaining tautology, hardcoded literal, math/sign error, or regression. Non-defect observations (verified, no action required):

1. `arm_c_verify.py:1484` conservatively skips the (k=1, m=12) Airy residual equation; my independent substitution confirms it is **also exactly 0/1**, so the "full ODE residual 0/1" claim holds over the entire k=0..7, m=0..12 rectangle.
2. `STAGE1_REPORT.md:97`: the 10-prime partial sum 0.53918899 is correctly labeled *"approaching"* −ζ′(2)/ζ(2) (full constant ≈0.56996099, confirmed by sieve to 10⁶) — no overclaim.
3. Scope limits per audit rules: live `lake build`/`#print axioms` and the external `3x -I`/`audit-check` CLI gates were **not** executed here (checked separately); external S250/synthesis anchors lie outside the read-only cwd and were not re-hashed — their fail-closed verification logic, documentation, and recorded SHA parity (≡ locked ≡ PREREG) were confirmed. In this isolated snapshot those external directories are absent, so a full `--run`/`--check` would fail closed by design, exactly as documented (`STAGE1_VERDICT.json:4-17`).

**Conclusion:** Arm C satisfies all six prereg kill gates (`PREREG_Q127.md:67-74`) in-script with honest `in_script_plus_external_cli` scoping, and every Round-1 defect is closed. **PASS — DEFECTS: NONE (P0: 0 | P1: 0 | P2: 0).**
