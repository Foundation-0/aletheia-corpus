# Findings: Verge Metaheuristic Convergence (`LPI-284` × `LPI-285` × `Foundation-0/verge`)
**Verdict: UNIFIED REGIME-GATED CONVERGENCE (`SOP-27 v2: 8/8 GATES PASS`).** Stripping ACO, Bees, Physarum, Verge, Hone, Caelis, Schur/Rayleigh, and SGQ4 to bare operators proves `~100%` of genuine speedups come from **exact algebraic structure** (`Rayleigh/M13`, `M2` symmetry quotient, exact `blame`, exact `closed` partial restart, `M14` firewall) + **SGQ4 Verified-Only Credit (`A_safe`)**—not biological trails. Three Stream 2–3 surprises were T1–T3 prototype/interference artifacts, not bedrock.

## Bare-Operator Core Matrix (Zero Vocabulary Smuggling)
| Operator (Stage B) | State & Update | Invariant / Monotone | Exact Activation Regime |
|---|---|---|---|
| `M13` / Rayleigh Fast-Path | `LDL^T` + `rref_basis(V+W)` | $\alpha\uparrow$, $\operatorname{rank}(V)\uparrow$, SOS `0/1` | **Gate 0:** monotone pencil $A\succeq 0$ (`1` step on `Q_Schur`/`WCS`/`MM` & `80/80` S2) |
| Two-Stage Orbit Quotient (`M2`/`H10`) | Stage 1: 1 rep/orbit; Stage 2: unvisited raw | Lossless if $\Gamma$-sound; $\le n$ evals if unsound | **Gate 1:** finite layer ($K\le B$); `46/79.5/35.5/461(80/80)/19` beats ACO on 5/5 suites |
| `BlamedPartialRestartBees` (`H12/16/20`) | `e/m` sites, `blame` moves, `stlim` + keep `closed` | Thm 2c $O(Ks^3)$ with **zero** graded `tau` | **Gate 3:** $|\mathcal{C}|\gg B$; disentangled probe: `14/20` A, `9/20` B, `20/20` C (`753`), `20/20` `G(16,8)` |
| `SGQ4 A_safe` Verified-Only Credit | Positive credit iff `closed`; else $\Delta\tau\le 0$ | `0` decoy amplification (`0/6,561` inversions) | **Universal:** cures `LPI-285` Suite B (`3→7–9/20`), A (`10→16/20`), `G(16,8)` (`10→20/20`) |
| Port Leverage (`C2` DtN) | $c_e = g_e^2 / \sum_{e'\in p} g_{e'}$ | Cancels pure parallel bundles ($\ell_e=1/k_p$) | **Gate 2 (OPT-IN):** ONLY unquotiented $\wedge$ `max_keys_per_port==1` $\wedge$ `max_port_mult<=hi/lo` $\wedge$ hub-fail |
| Terminal Firewall (`M14`/`M9`/`DI-1`) | `Gate(I,c)` isolated from search/RNG | $D=0$ soundness + per-goal `DI-1` + `leanchecker` | **Gate 4 (UNCONDITIONAL):** single exit for all certificates |

## SOP-27 `T1..T4` False-Bedrock Sieve Verdict
- **Wall 1 (`leverage` S2 `p=1.7e-4` / S4b `p=0.003`):** **`FALSE_BEDROCK_REFUTED`** as universal anti-aliasing. Mixed-orbit S2 ports (`k_p=16, 9` keys, `w=11`) trigger **Repulsion-Inversion** ($c_{\text{unref}}=6{,}291{,}457 < 9{,}151{,}208=c_{\text{ref}}$). **`TRUE_BEDROCK_CERTIFIED`:** safe iff Gate-2 4-conjunct holds; direct quotienting dominates.
- **Wall 2 (`ref_orbit_tabu` `2/80` S4a collapse):** **`FALSE_BEDROCK_REFUTED`** (T1 bug at `verge_aco_proto.py:401-402`: period-$K$ infinite loop). Two-Stage Orbit-First + Raw-Fallback hits **`80/80` (`461.0` vs ACO `670.5 [46/80]`)**. **`TRUE_BEDROCK_CERTIFIED`:** 2×2 `(Key Soundness) × (K vs B)` boundary.
- **Wall 3 (`HCF`/graded `tau` S2 `p=0.044` & B `3/20`):** **`FALSE_BEDROCK_REFUTED`** (S2: `5x` vs `2.4x` fighting leverage; LPI-285: `verge_bees_aco_proto.py:670` deposited `0.25*rho` on uncertified `d>0` decoys, isomorphic to SGQ4 `0/8` bug). **`TRUE_BEDROCK_CERTIFIED`:** SGQ4 verified-only credit + exact `closed` pinning strictly supersede graded `tau`.
- **Wall 4 (`ngh` shrink C `p=0.019` vs `G(16,8)` `13→20/20`):** **`FALSE_BEDROCK_REFUTED`** as unconditional cycle-wise shrink (`verge_bees_aco_proto.py:667`). **`TRUE_BEDROCK_CERTIFIED`:** non-improvement-gated shrink + partial-restart reset + VND `r=1` fast-path dissolves interference.
- **Wall 5 (Exact-Structure Precedence):** **`TRUE_BEDROCK_CERTIFIED`:** dispatch analytical/quotient solvers first; Bees handles residual multi-step traps (`A`, `B`, `G(K,s)`).

## Binding Keep / Kill List (`SPEC_VERGE_METAHEURISTIC_UNIFIED.md`)
- **`KEEP_CORE`:** Terminal `Gate(I,c)` + per-goal `DI-1`/live `M9`, Gate-0 Rayleigh/`M13`, Gate-1 Two-Stage Orbit Quotient, `blame` + untried 1-swap, exact `closed` partial restart + `stlim`, Bees `e/m` multi-site, SGQ4 `A_safe` credit rule.
- **`KEEP_GATED`:** Non-improvement `ngh` shrink + VND `r=1`, global vs site-local `closed` pinning (`separable_cert`), soft orbit anti-pheromone (only `¬certified ∧ K>>B`), electrical port leverage (strict 4-conjunct Gate-2 opt-in), Caelis 3-body lift (Stage-2 geometric plugin).
- **`KILL`:** Graded positive HCF/MMAS `tau` on unverified states (**`KILL_DESTRUCTIVE`**), Physarum conductance (**`KILL_DESTRUCTIVE`**), ACS local evaporation (**`KILL_DECORATIVE`**), non-quotient centre anti-pheromone (**`KILL_DECORATIVE`**).

## Deliverable Receipts (`SHA-256`)
- `SOP27_WHY_PEEL_VERGE_METAHEURISTIC.md`: `e0d8fd217c032268c0cc6ee123469f3525a2f7b181689b9be46bb8f023b82aee` (`sop27_generative_gate.py`: `8/8 PASS`)
- `SPEC_VERGE_METAHEURISTIC_UNIFIED.md`: `bf4f3a00fc71152ba68dc3bdc61fb7816f9c3e293fc5fd75879e9d7511a3bd0b` (7 Pure-`Init` `[]`-axiom Lean theorems + 5 PR release gates for `claude-opus-5-6`)
