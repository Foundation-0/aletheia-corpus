# Track S148 — Stage 1 (`EXP-Q36c` / `PREREG-W19`): `Foundation-0/aletheion` Hyperspheric Exoskeleton Foundations

- **Preregistration Anchor (`PREREG-W19`):** `45b69817f62c9f40c81b4360a7dea7a34478005933e226b9c2982a76b867a010`
- **Scope (`W19-P2` Stage 1):** Pure-Python-stdlib, zero-float (`0` AST IEEE-754 float literals, `0` bare `assert`s, `0` external dependencies) foundation modules upgrading `Foundation-0/aletheion` into an $S^3$ Hyperspheric Epistemic Exoskeleton with Al-Jazarī + Petra + *Dougong* hysteresis thermal governance and modular plug-in interfaces ready for Stage-2 live wiring of Tracks `S142`, `S143`, `S145`, and `S146`.
- **Standing Energy/Power Policy (`2026-11-26`):** **`UNCONTROLLED_LAPTOP_NOT_CLAIMED`**. Zero uncontrolled laptop energy or wattage claims are emitted anywhere; `hyperspheric_hud.py` enforces NFKC-normalized fail-closed key and value-unit rejection against forbidden energy metrics, and `hysteresis_thermal_governor.py` strictly targets temperature stability (`deg C`), state-switch chatter elimination, and throttle-stall avoidance ONLY.

---

## 1. OWN_TERMS_FIRST & Law-2b Steelman Architecture

Rather than bolting narrative prose onto `bin/toroid-hud.py` or tuning ad-hoc floating-point thermal polling loops, Stage 1 distills three coordinate- and radix-free pure-$\mathbb{Z}/\mathbb{Q}$ operators into strictly typed, file-disjoint modules:

1. **`hyperspheric_hud.py` (`W19-P2-A1` — $S^3$ Hyperspheric Epistemic HUD):**
   - Upgrades `bin/toroid-hud.py` to ingest live `EPISTEMIC_WEB_INDEX.json` (`Track S141`), `board.jsonl`, `members.json`, and optional `HostContentionSentinel` (`Track S128`, `silisense.contention.environment.v1`) and read-only `epistemic_rag.sqlite` (`Track S146`) hooks.
   - Computes exact pure-$\mathbb{Q}$ integration invariants (historical interposition share, cross-org bridge-pair density, mean cross-org degree, exact integer tenth-percent strings without floats) and emits both canonical JSON (`--once --json`) and a compact `3840x1100` ScreenPad Plus panel (`--screenpad`), cryptographically bound by `snapshot_sha256`.
   - Enforces iterative depth-capped zero-float validation plus NFKC-normalized fail-closed rejection of forbidden uncontrolled-laptop energy keys and energy-unit strings.

2. **`hysteresis_thermal_governor.py` (`W19-P2-A4` — Al-Jazarī + Petra + *Dougong* Thermal Governor):**
   - **Operator 1 (Petra Stepped-Impedance 2-Chamber Pure-$\mathbb{Q}$ Spike Filter):** $y_{t+1} = y_t + (T_t - y_t)/k_1,\; z_{t+1} = z_t + (y_{t+1} - z_t)/k_2$ ($k_1, k_2 \in \mathbb{Z}_{\ge 2}$). Attenuates a 1-tick $+6\,^\circ\mathrm{C}$ sensor glitch ($66 \to 72 \to 66\,^\circ\mathrm{C}$) to exact peak $135/2 = 67.5\,^\circ\mathrm{C} < 70\,^\circ\mathrm{C}$, preventing false gear escalation.
   - **Operator 2 (Al-Jazarī Float-Valve Asymmetric Deadband Ladder):** Sustained UX582HS thermal knees $(70, 78, 85)\,^\circ\mathrm{C}$ upward and $(65, 73, 80)\,^\circ\mathrm{C}$ downward (uniform $5\,^\circ\mathrm{C}$ pure-$\mathbb{Q}$ deadband).
   - **Operator 3 (*Dougong* `Track S144` `E4` Coulomb Friction-Hysteresis Loop Identity):** Verifies exact pure-$\mathbb{Q}$ Shoelace polygon area against the analytical bilinear dissipation identity $E_{\mathrm{diss}} = 4 f_y (u_m - u_y)(1 - \alpha)$ with zero residual (`0/1`), anchoring the thermal deadband width $2 u_y = 5\,^\circ\mathrm{C}$ directly to the proven `S144` structural damping operator.

3. **`exoskeleton_plugins.py` (`W19-P2-A2` & `W19-P2-A3` — Modular Stage-1 Plugin Contracts):**
   - **`khipu_tree_checksum` (`Track S142` hook):** Exact hierarchical additive conservation ($v_{\mathrm{parent}} = \sum v_{\mathrm{child}}$) + canonical Merkle SHA-256 checksum catching single-node omission, duplication, or sum tamper fail-closed (`KHIPU_SUM_MISMATCH`).
   - **`sona_eulerian_scheduler` (`Track S145` hook):** Chokwe *Sona* diagonal torus sweep $(i \bmod m, i \bmod n)$ proving single closed Eulerian cycle iff $\gcd(m, n) = 1$, and failing closed with exact loop-fragmentation count (`SONA_NON_COPRIME_FRAGMENTATION`) when $\gcd(m, n) > 1$.
   - **`panini_c1p_registry` (`Track S143` hook):** Pāṇini *Pratyāhāra* Consecutive-Ones Property (C1P) interval encoding `(lo, hi)` over an ordered spine, computing exact bit-compression ratio $\in \mathbb{Q}$ when C1P holds and returning explicit minimal gap witnesses (`obstructed_tags`) when C1P fails.

**Steelman & Honest Limitations (Law 4 `N0`/`N1`):**
- Classical precedents: hysteresis comparators (Schmitt trigger / float-valve feedback, Al-Jazarī c. 1206 CE), bilinear Coulomb friction-hysteresis (structural engineering / *Dougong* `S144`), CRT diagonal grid tours (*Sona* / Eulerian torus cycles), and Consecutive-Ones interval matrices (Fulkerson–Gross 1965 / Tucker 1972 / Pāṇini *Śivasūtras*). Stage 1 claims **`N0`/`N1` certified systems-engineering transfer and exact pure-$\mathbb{Z}/\mathbb{Q}$ integration**, NOT novel classical math.
- **Stage-1 vs. Stage-2 boundary:** `hyperspheric_hud.py` is already certified against the live `777`-node `EPISTEMIC_WEB_INDEX.json` (`s148_live_hud_snapshot.json`), while the `S142`/`S143`/`S145`/`S146` hooks are verified via deterministic fixtures and read-only SQLite probes, ready to bind live upstream databases cleanly in Stage 2 without breaking interfaces.

---

## 2. `SOP-9` Open-PR Disjointness Audit (`Foundation-0/aletheion`)

Before designing file targets, the live `Foundation-0/aletheion` repository tree and all three open PRs were inspected to guarantee 100% file-level disjointness when staged in Stage 2:

| Open PR | Files Touched Upstream | Stage-1 Track S148 Files | Conflict Risk |
| :--- | :--- | :--- | :---: |
| **`PR #2`** | `bin/prep-boot-drive.sh` | None touched | **0% (Disjoint)** |
| **`PR #10`** | `bin/aletheion_display.py`, `bin/aletheion_therm_display_guard.py`, `tests/test_aletheion_display_thermal_guard_r5.py`, `apps/aletheia-deck/...` | Purely additive modules (`hyperspheric_hud.py`, `hysteresis_thermal_governor.py`, `exoskeleton_plugins.py`, `test_s148_stage1_r5.py`) | **0% (Disjoint)** |
| **`PR #11`** | `docs/index.html`, `docs/.nojekyll` | None touched | **0% (Disjoint)** |

---

## 3. Live Certified Results

### 3.1 Live $S^3$ Hyperspheric HUD Snapshot (`s148_live_hud_snapshot.json`)
Built directly from live `EPISTEMIC_WEB_INDEX.json` (`index_sha256 = d54db9b15efd517f8f990c97731bcbe179a62af42c5e2dd8b51552af414ef001`), deterministic `captured_unix_s = 0`:
- **`snapshot_sha256`:** `812140015ff28f0107f75444d08caf90503a55214db1b6fe737461f780d30db5`
- **Epistemic Web Size:** `777` nodes, `64,951` cross-org edges, `29,227` historical edges
- **Historical Interposition Share:** exact `29227/64951` (`44.9%`)
- **Cross-Org Bridge-Pair Density:** exact `28/28 = 1/1` (`100.0%` across all `8` org buckets)
- **Mean Cross-Org Degree:** exact `64951/777` (`24` operator families, `10` obstruction families)
- **ScreenPad Plus Output (`--once --screenpad`):**
  ```text
  ALETHEION S^3 HYPERSPHERIC HUD | sha=812140015ff2
  WEB: nodes=777 cross_edges=64951 hist_edges=29227 (44.9%) bridges=28/28 (100.0%)
  SWARM: msgs=0 poloidal=0 (0.0%) done=0 working=0/0
  HOOKS: contention=not_provided(contended=False,band=unknown) | rag=not_wired_yet(nodes=0,edges=0)
  ```

### 3.2 Pure-$\mathbb{Q}$ Thermal Hysteresis Governor Certificate (`s148_hysteresis_governor_certificate.json`)
- **`payload_sha256`:** `0b085dea83529b8fc5213b348a5a36dfe8577789869bb9340e0d5dec966aaefe`
- **`certificate_sha256`:** `55159c305e4d6a29d6ab5fd81ab4287238ce39419b782842ad738dfa6776b042` (`--check PASS`)

| Gate | Benchmark Trace | Zero-Hysteresis Bang-Bang | Al-Jazarī + Petra + *Dougong* | Exact Pure-$\mathbb{Q}$ Witness | Verdict |
| :--- | :--- | :---: | :---: | :--- | :---: |
| **`G1` Limit-Cycle Chatter** | 40-tick oscillation around $78\,^\circ\mathrm{C}$ GPU knee ($78 \pm 2\,^\circ\mathrm{C}$) | **`39` switches** | **`0` switches** | Stays locked in Gear `2`, peak `78/1` | **PASS** |
| **`G2a` Sensor Glitch Immunity** | 1-tick $+6\,^\circ\mathrm{C}$ spike ($66 \to 72 \to 66\,^\circ\mathrm{C}$) | **`2` switches** | **`0` switches** | Filtered peak `135/2` ($67.5 < 70\,^\circ\mathrm{C}$) | **PASS** |
| **`G2b` Full Thermal Ramp** | 20-tick ramp $55 \to 90 \to 58\,^\circ\mathrm{C}$ | `6` switches, final Gear `0` | `6` switches, max Gear `3`, final Gear `0` | Filtered peak `11093/128` ($\approx 86.66\,^\circ\mathrm{C}$) | **PASS** |
| **`G3` *Dougong* `E4` Identity** | $k=4,\, u_y = 5/2,\, u_m = 5$ ($\alpha \in \{0, 1\}$) | — | Exact Shoelace == Analytical | Coulomb `100/1` (`res=0/1`), Elastic `0/1` (`res=0/1`) | **PASS** |

### 3.3 Modular Stage-1 Plugin Contracts (`exoskeleton_plugins.py`)
- **`plugin_selftest_sha256`:** `95207c71d12f83af831f2fab472802b8a565f81f8c46b05887b89f18f0ec208f`
- **`khipu_tree_checksum`:** Verified `aletheion_root` (`value = 15 = 9 + 6`, `merkle_sha256 = f3b678bf7f9a92afd010d25e2090bbd069e33166b2263f2506eaa5fce64afbd7`), tamper sum rejected (`KHIPU_SUM_MISMATCH`).
- **`sona_eulerian_scheduler`:** `(3, 5)` grid (`gcd = 1`) visits `15/15` unique cells in `1` closed cycle; `(4, 6)` grid rejected fail-closed (`SONA_NON_COPRIME_FRAGMENTATION`, `gcd = 2`).
- **`panini_c1p_registry`:** `32`-item spine with `3` C1P groups compresses `96` naive bitset bits to `30` interval bits (`compression_ratio_q = 16/5 = 3.2x`); non-C1P subset `[item_0, item_2]` returns `c1p_admissible = false` with explicit gap witness `{"non_c1p": ["item_1"]}`.

---

## 4. Hardening & Verification Gates (100.0% Across All 3 Modules)

| Verification Gate | `hyperspheric_hud.py` | `hysteresis_thermal_governor.py` | `exoskeleton_plugins.py` | Combined Total |
| :--- | :---: | :---: | :---: | :---: |
| **AST Float Literals / Bare `assert`s** | `0` / `0` | `0` / `0` | `0` / `0` | **`0` / `0`** |
| **3-Mode `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`)** | PASS (`bit-identical`) | PASS (`bit-identical`) | PASS (`bit-identical`) | **`4/4` scripts PASS** |
| **`aletheia mutate --max-mutants 0` (Default)** | **`35 / 35` (`100.0%`)** | **`40 / 40` (`100.0%`)** | **`18 / 18` (`100.0%`)** | **`93 / 93` (`100.0%`)** |
| **`aletheia mutate --max-mutants 0 --guards require_ok`** | **`35 / 35` (`100.0%`)** | **`40 / 40` (`100.0%`)** | **`18 / 18` (`100.0%`)** | **`93 / 93` (`100.0%`)** |
| **Exhaustive AST `BoolOp` (`And <-> Or`) Sweep** | **`9 / 9` (`100.0%`)** | **`14 / 14` (`100.0%`)** | **`8 / 8` (`100.0%`)** | **`31 / 31` (`100.0%`)** |
| **`aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded`** | PASS | PASS | PASS | **Dual PASS (`0` leaks/safety/pycache)** |
