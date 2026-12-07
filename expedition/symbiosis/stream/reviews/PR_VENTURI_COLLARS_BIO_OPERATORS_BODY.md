# `aska-physical/venturi-collars` — Receiving-Repo Issue Proposal & Add-Only Draft PR Body (`VENTURI-BIO-OP23`)

> Strictly compliant with `aska-physical/dock#8`: one focused receiving-repo issue before code, receiving-side `-O`-safe pass/fail checker failing bad cases and passing real cases, strict `model` / `checker` labeling (never bench measurements), strictly add-only under `studies/` with zero edits to `verify.py` or `results/certificate.json`.

---

## Part 1 — Ready-to-Post Receiving-Repo Issue Proposal (`aska-physical/venturi-collars`)

**Proposed Title:** `Study: exact-Q receiving-side checker for multi-stage diffuser/choke contraction and cycle-space passive ventilation`

### Problem Statement

On `main @ d53f85a3`, `verify.py` models an isolated 1D duct (`diam=0.20 m`) with two modeling simplifications:
1. **`verify.py:31-41, 68-69, 124` (Stage Load & Amplitude Clamping):** Compares a single gradual `7 deg` diffuser against an abrupt `45 deg` baffle and clamps reed tip displacement with a hard `min(0.0040, ...)` ceiling rather than a contractive rational feedback law or multi-stage load-splitting bound.
2. **`verify.py:17-41, 109-125` (1D Duct Topology):** Evaluates flow on an isolated single duct segment without checking multi-branch zero-fan passive circulation ($\beta_1(G) \ge 1$ and $[\eta] \ne 0 \in H^1(G; \mathbb{Q})$) or 1-/2-edge duct-blockage survivability.

### Proposed Add-Only Scope (`dock#8`-Compliant)

Add a self-contained, zero-dependency, pure-$\mathbb{Z}/\mathbb{Q}$ receiving-side study under `studies/cascaded-choke-and-cycle-ventilation-audit/` (zero edits to `verify.py` or `results/certificate.json`, zero floats on trust paths, zero bare `assert`s):
- **Pillar 1 (Cascaded Load Splitting & Contractive Choke):** Exact $K$-stage hydrostatic moment/force reduction ($K^3$ / $K$) + pairwise Jensen excess, exact discrete multi-stage impulse convolution verified against negative-binomial closed form (plus an honest fixed-storage non-monotone control), and exact rational negative-feedback choke $g_{t+1} = g_t/(1+\alpha q_t^2)$ with telescoping Lyapunov contraction proof vs. positive-feedback runaway.
- **Pillar 2 (Cycle-Space Passive Ventilation & Blockage Survival):** Dual exact-$\mathbb{Q}$ Kirchhoff solver (nodal weighted Laplacian cross-checked against independent fundamental cycle-basis solve) proving $\beta_1 = 0 \implies q \equiv 0$, coboundary forcing $\eta = B^\top z \implies q \equiv 0$ even when $\beta_1 \ge 1$, nonzero circulation + exact diurnal reversal under $[\eta] \ne 0$, and exhaustive 1-/2-edge blockage survival fractions across tree, ring, 3-loop collar, and $Q_3$ 5-loop topologies.
- **Pillar 3 (Receiving-Side Pass/Fail Gate):** Explicit PASS on a balanced 4-stage contractive 3-loop collar vs. explicit FAIL on 5 distinct negative controls (`CHOKE_NOT_CONTRACTIVE`, `NONZERO_JENSEN_EXCESS`, `BETTI1_ZERO_NO_CYCLE`, `ZERO_PASSIVE_CIRCULATION`, `SINGLE_EDGE_BLOCKAGE_VULNERABLE`), plus fail-closed `--check` verification under `-I -O -B`.

All outputs are explicitly labeled `model` / `checker` only (no bench measurements claimed).

---

## Part 2 — Ready-to-Post Draft PR Body (`studies/cascaded-choke-and-cycle-ventilation-audit`)

**Proposed PR Title:** `feat(studies): add exact-Q cascaded choke & cycle-space passive ventilation checker (Operators 2 & 3)`

### Summary

Adds a self-contained, strictly add-only, zero-dependency pure-$\mathbb{Z}/\mathbb{Q}$ receiving-side study under `studies/cascaded-choke-and-cycle-ventilation-audit/` (`4` add-only files, `+1,502/-0`, commit `3ae1bb15`, zero edits to `verify.py`, `results/certificate.json`, or `.github/`, zero conflict with `fix/replace-bare-asserts-in-verify`).

- **Claim Scope (`aska-physical/dock#8`):** Strictly `model` / `checker` mathematical verification in exact rational arithmetic (`int`, `fractions.Fraction`, `math.comb`); zero bench claims, zero floats on trust paths, zero bare `assert`s, zero RNG calls.
- **Exact Code Anchors (`main @ d53f85a3`):** Bridges `verify.py:17-41` (1D duct & `K_venturi` diffuser loss), `verify.py:68-69` (hard `min(0.0040, ...)` reed clamp), and `verify.py:109-125` (isolated duct sweep & abrupt `45 deg` baffle).

### Certified Exact-$\mathbb{Q}$ Results (`VENTURI-BIO-OP23`)

| Pillar | Certified Exact-$\mathbb{Q}$ Invariants |
|---|---|
| **Pillar 1 — Cascaded Load Splitting & Choke Contraction** | Equal $K \in \{1,2,4,8\}$ stages ($H=8$): exact $M_{\mathrm{mono}}/M_{\mathrm{stage}} = K^3 \in \{1,8,64,512\}$, $F_{\mathrm{mono}}/F_{\mathrm{tot}} = K \in \{1,2,4,8\}$, `jensen_excess = 0/1` (pairwise identity verified); unequal `(4, 4/3, 4/3, 4/3)` has `jensen_excess = 16/3`, dropping peak-moment reduction `64 -> 8` and force `4 -> 3`. Added-storage convolution ($\alpha=1/2$) matches negative-binomial closed form across all 16 steps (`1/2 > 1/4 > 5/32 > 429/4096`); fixed-storage control ($\tau=7$) honestly discloses non-monotonicity (`1/8 > 5488/59049 < 1129026575925248/9730975341796875`). Rational negative-feedback choke contracts to `529177918180/1014556267661` ($\approx 0.5216$) satisfying exact telescoping Lyapunov bound $g_t^{-2} > g_0^{-2} + 2t\alpha h^2$ at every step, vs. $>521\times$ positive-feedback runaway at $T=5$. |
| **Pillar 2 — Cycle-Space Ventilation & Blockage Survival** | Dual exact-$\mathbb{Q}$ Kirchhoff solver (nodal Laplacian == fundamental cycle-basis projection, $B q = 0$, $\eta^\top q = q^\top G^{-1} q$): `tree_duct` ($\beta_1=0$) -> `0/1`; `ring_duct` coboundary $\eta=B^\top z$ ($\beta_1=1$) -> `0/1`; `ring_duct` non-coboundary ($\beta_1=1$) -> `1/2` with exact diurnal sign reversal $q(-\eta) = -q(\eta)$; `redundant_collar_3loop` ($\beta_1=3$) -> `15/14`. Exhaustive 1-/2-edge blockage survival: `tree_duct` `(0/1, 0/1)`, `ring_duct` `(1/1, 0/1)`, `redundant_collar_3loop` `(1/1, 38/45)`, `cube_collar_5loop` `(1/1, 1/1)`. |
| **Pillar 3 — `dock#8` Receiving Gate & Fail-Closed Checker** | **PASS** on balanced 4-stage contractive 3-loop collar; **FAIL** on all 5 distinct negative controls (`CHOKE_NOT_CONTRACTIVE`, `NONZERO_JENSEN_EXCESS`, `BETTI1_ZERO_NO_CYCLE`+`ZERO_PASSIVE_CIRCULATION`+`SINGLE_EDGE_BLOCKAGE_VULNERABLE`, `ZERO_PASSIVE_CIRCULATION` coboundary loop, `SINGLE_EDGE_BLOCKAGE_VULNERABLE` bridge loop). `--check` enforces symlink rejection (target & ancestors), byte-size cap, LF/UTF-8, iterative depth (`<=64`) & integer digit (`<=1000`, `bit_length()` guard) checks, strict zero-float JSON, strict 64-lowercase-ASCII-hex digest checks before `hmac.compare_digest`, exact recomputation, and canonical byte parity (`rc=2` on any rejection). |

### Verification Receipts

- **4-Mode Isolated `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`):**
  - `--standalone --json` matches committed `cascaded_cycle_ventilation_certificate.json` byte-for-byte (`cmp -s` EXACT, file SHA-256 `5f419dfc40d0549f8f14e10373a50a70a3aff3a855e139e7bf57c21e176ca9a4`, `payload_sha256=4d84ea71121f6db6af4bbbd7078954955322acc8aa112ab0ecd788cdbc254492`, `certificate_sha256=b357c1e326459d82ab8805d1853d5af885c8b53d73409d2a6b6d4677ac751f02`).
  - `--check cascaded_cycle_ventilation_certificate.json`: `OK` across all 4 modes.
  - `test_cascaded_cycle_ventilation_r5.py`: **`8/8 OK`** (`0` skipped) across all 4 modes.
- **Live `aletheia v2.0.0 mutate --work-root . --max-mutants 0 --add-cwd`:** **`67/67` (`100.0%`) KILLED**, `0` survived, `non-1 kills: []`, `truncated=False`.
- **Exhaustive AST `BoolOp` (`and` <-> `or`) Sweep:** **`11/11` (`100.0%`) KILLED**, `0` survived.
- **`aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan --scripts cascaded_cycle_ventilation_audit.py test_cascaded_cycle_ventilation_r5.py`:** **`PASS`** (`4` files, `2` `.py`, `1` `.json`, `2/2` R4 passed, `0` bare `assert`s, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` safety findings).
- **Add-Only File Manifest (`commit 3ae1bb15d3f5674e6ce5f02003ffb11f4814678b` on `origin/main @ d53f85a3`):**
  - `studies/cascaded-choke-and-cycle-ventilation-audit/cascaded_cycle_ventilation_audit.py` (`1,033` L, `42,602` B): `e103eb4632d1a2e66dee4569032bae91715fe2d42c074d30f17d9e0470a43acd`
  - `studies/cascaded-choke-and-cycle-ventilation-audit/test_cascaded_cycle_ventilation_r5.py` (`419` L, `20,959` B): `0054571bfa3a2dd80c495c53e41c0af7d8db6fc46061948d97f8d2121dc3a08d`
  - `studies/cascaded-choke-and-cycle-ventilation-audit/cascaded_cycle_ventilation_certificate.json` (`1` L, `15,544` B): `5f419dfc40d0549f8f14e10373a50a70a3aff3a855e139e7bf57c21e176ca9a4`
  - `studies/cascaded-choke-and-cycle-ventilation-audit/README.md` (`49` L, `5,065` B): `feea02d1521ef05a27e9c437b09ac73d93942bdeef2e99866df89eeb35e9d6eb`
