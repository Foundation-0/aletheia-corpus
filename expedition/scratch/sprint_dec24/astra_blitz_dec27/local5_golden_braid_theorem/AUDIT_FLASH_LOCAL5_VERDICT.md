# Adversarial Verification Audit — Golden Return Grids

**Audit ID:** `audit_local5_golden_grids`
**Source deliverable:** `scratch/sprint_dec24/astra_blitz_dec27/local5_golden_braid_theorem/deliverable/`
**Target PR:** `Foundation-0/math0` @ `studies/golden-return-grids/`
**Auditor:** Independent blinded verifier (zero code reused from deliverable)
**Date:** 2025-12-27

---

## Check 1: Integrity & Hygiene — PASS

| Sub-check | Result |
|:---|:---|
| `sha256sum -c SHA256SUMS` on source | 9/9 OK |
| `sha256sum -c SHA256SUMS` on audit copy | 9/9 OK |
| File count in SHA256SUMS | 9 entries |
| Actual files (excl. SHA256SUMS) | 9 — exact match |
| `.lake/` directories | 0 |
| `__pycache__/` directories | 0 |
| `.pyc` files | 0 |
| `.o` files | 0 |
| `.html` files | 0 |
| `/home/` host paths in content | 0 |
| Secrets (password/token/key/credential patterns) | 0 |
| Internal tracking tags (`LPI-`, `SOP-`, `LOCAL5`, `sprint_dec24`, `aletheia`) | 0 |
| Model/vendor/CLI names (word-boundary scan) | 0 |

## Check 2: Lean 4.37.1 Fresh Build + Kernel Check — PASS

| Sub-check | Result |
|:---|:---|
| Toolchain | `leanprover/lean4:v4.37.1` |
| Imports | `import Init` only (line 1) |
| `sorry` / `admit` / custom `axiom` | 0 found |
| `native_decide` / `unsafe` / `Mathlib` | 0 found |
| `lake build --wfail` | Exit 0 (5.6s) |
| `leanchecker --fresh -v Golden` | Exit 0 |
| `#print axioms` theorem count | 93 |
| Axioms: none | 6 (matches REPORT.md) |
| Axioms: `propext` only | 15 (matches REPORT.md) |
| Axioms: `propext` + `Classical.choice` + `Quot.sound` | 72 (matches REPORT.md) |
| Non-standard axioms | 0 — only standard Lean axioms |

## Check 3: 3-Mode Python Determinism & AST Audit — PASS

| Sub-check | Result |
|:---|:---|
| `matrix.py` under `-I -B` | rc=0, digest `8da16d9c…a91`, 337,870 bytes, 3,844 lines, empty stderr |
| `matrix.py` under `-I -O -B` | rc=0, identical digest |
| `matrix.py` under `-I -B -W error` | rc=0, identical digest |
| `quadratic.py` under `-I -B` | rc=0, identical digest |
| `quadratic.py` under `-I -O -B` | rc=0, identical digest |
| `quadratic.py` under `-I -B -W error` | rc=0, identical digest |
| Cross-oracle agreement | Both oracles produce byte-identical output |
| Digest matches README.md | Yes (`8da16d9c5bbd994e262ed70d5bab9e17650192b24ae53476fc0a4462ab490a91`) |
| Digest matches REPORT.md | Yes |
| Byte count matches REPORT.md | Yes (337,870) |
| Row count matches README.md | Yes (3,844) |
| `matrix.py` imports | `itertools`, `math` — stdlib only |
| `quadratic.py` imports | `fractions`, `math` — stdlib only |
| Bare `assert` statements | 0 in both files |
| Float literals | 0 in both files |

## Check 4: Independent Mathematical & Numerical Spot-Check — PASS

All checks written from scratch with zero code reused from deliverable oracles.

| Sub-check | Result |
|:---|:---|
| Closed-form $(d_1,d_2)$ table vs direct Smith computation | 780/780 cases agree ($m\in[-6,6]$, $e\in\{\pm1\}$, $n\in[1,30]$) |
| Bezout: $23\cdot(-4)+31\cdot 3=1$ | PASS |
| $R = 31^2+1\cdot 23\cdot 31+(-1)\cdot 23^2 = 1145$ | PASS |
| $R = 5\cdot 229$ | PASS |
| $t = 3(1\cdot 31+(-1)\cdot 23)-(-4)\cdot 31 = 148$ | PASS |
| $\text{ord}_5(148) = 4$ | PASS |
| $\text{ord}_{229}(148) = 114$ | PASS |
| $h_n = 5^{[4\mid n]}229^{[114\mid n]}$ for $n=1..456$ | 456/456 agree |
| Golden $(d_1,d_2)$ table (8 rows: $n=1,2,3,4,8,12,20,24$) | All match direct computation |
| Fixed points / points-per-pair / distinct pairs (8 rows) | All match |
| Witness $(2,-1)$: $23(2)+31(-1)=15\equiv 0\pmod 5$, $S=5$ | PASS |
| Witness $(14,-3)$: $23(14)+31(-3)=229\equiv 0\pmod{229}$, $S=205$ | PASS |
| Witness $(8,31)$: $23(8)+31(31)=1145\equiv 0\pmod{1145}$, $S=1025$ | PASS |
| Min squared distance $5/5^2$ (exhaustive search) | Confirmed minimal |
| Min squared distance $205/229^2$ (exhaustive search) | Confirmed minimal |
| Min squared distance $1025/1145^2$ (exhaustive search) | Confirmed minimal |
| Tamper: $R=1146$ | Detected |
| Tamper: $t=149$ | Detected |
| Tamper: $h_4=1$ (true: 5) | Detected |
| Tamper: $\min S(h=5)=4$ (true: 5) | Detected |
| Tamper: $\text{ord}_{229}=57$ (true: 114) | Detected ($148^{57}\equiv 228\not\equiv 1\pmod{229}$) |

## Check 5: Claim-to-Theorem & Scope Honesty Audit — PASS

| Sub-check | Result |
|:---|:---|
| All theorem/def names cited in README/FINDINGS/REPORT exist in `Golden.lean` | 35/35 resolve (4 non-theorem citations are axiom names `propext`/`Classical.choice`/`Quot.sound` and filename `Golden.lean`) |
| All 35 REPORT.md proof entry points exist in Lean | Yes |
| Row counts M=3000, G=456, W=16, A=372 | Match oracle output exactly (total 3,844) |
| Kernel classification: 2,805 finite / 120 one-circle / 75 two-circle | Matches independent recomputation exactly |
| Axiom breakdown 6/15/72 | Matches build output exactly |
| Digest `8da16d9c…` | Matches oracle output exactly |
| Byte count 337,870 | Matches oracle output exactly |
| Scope: "project does not construct the real numbers" | Stated honestly in REPORT.md |
| Scope: mixing argument "lies outside the formal proof" | Stated honestly |
| Scope: real limits and $\pi$ comparison are "prose deductions" | Stated honestly |
| Scope: greedy interpretation proved "in prose" | Stated honestly |
| Scope: circle interpretation "by hand" | Stated honestly |

## Check 6: External Prose Gate (apros) — PASS

| File | Exit | Failures | Warnings |
|:---|:---|:---|:---|
| `README.md` | 0 | 0 | 0 |
| `FINDINGS.md` | 0 | 0 | 0 |
| `REPORT.md` | 0 | 0 | 0 |

Command: `python3 -I -B scripts/verify_apros_gate.py <file> --dupes --strict`

## Check 7: Target PR Repo Readiness — PASS

| Sub-check | Result |
|:---|:---|
| `Foundation-0/math0` exists locally | No — path is clear, zero collision risk |
| `studies/golden-return-grids/` exists anywhere | No — zero collision |
| Source file permissions | All `-rw-r--r--` (clean) |
| Source directory permissions | All `drwxr-xr-x` (clean) |
| Stray files outside SHA256SUMS + SHA256SUMS itself | 0 |
| All SHA256SUMS entries present on disk | 9/9 |

---

## Post-Audit Verification

| Item | Result |
|:---|:---|
| Source `SHA256SUMS` re-verified after all checks | 9/9 OK — source untouched |
| Source file count | 10 (9 deliverable + SHA256SUMS) — unchanged |
| Audit copy directory removed | Confirmed deleted |

---

**VERDICT: PASS (7/7)**
