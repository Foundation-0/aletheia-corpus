# Findings Receipt: `SOP-28` / `K-12` Tangential Aperture (`LPI-49`) & `verge#15` Follow-On PR

**Scope & Environment:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `< 450 MiB` RAM), zero secrets, zero `/home/<user>` host-path literals, zero internal tracking IDs in public PRs (`apros` prose applied).

## 1. Living PI Ledger Capture (`SOP-12`)
- **`PI_INBOX.jsonl` & `PI_IDEAS_LEDGER.md`:** Captured `LPI-49` (`ALIVE`, `2026-12-12T22:10:00Z`) linking `SOP-28`/`K-12` + live tangential proof-of-concept strikes `B31` (Quantum Spin-Chain Gaps × Riesz Duality) & `B32` (Optical Modulo-ADC Phase Unwrapping × Hinged $SO(3)$).
- **`EXPERIMENTATION_QUEUE.md` & `AUDIT_LOG.md`:** Retired completed `EXP-LPI48` losslessly into `Recently Completed & Shipped`, queued `EXP-Q-SOP28` (`22/25` active open WIP / `25/25` rows, strictly `<= 25`), sealed `PREREG_LPI49_SOP28_TANGENTIAL_APERTURE_DEC12.json` (`sha256:cac9886d5ca0881840b88b61c038b597396cefbee3d9417ddad7a89333b5a041`) in `AUDIT_LOG.md`, and logged rollout in `KAIZEN_CHANGELOG.md`.

## 2. Formally Verified `TangentialApertureGate.lean` (`24/24` Literal `[]` Axioms)
- **Local Expedition (`studies/aletheia_sop28_formal/TangentialApertureGate.lean`, `sha256:08bb104e04688d5642f8fa472dde608ef887365f827f142d883ea52878548248`) & Public Repo (`d835f60c8dbdbac0`):** Pure-`Init` Lean `4.36.0` (`0` Mathlib/`sorry`/`admit`/`axiom`/`unsafe`/`native_decide`/`grind`/`simp`/`dsimp`/`omega`), `lake build` (`4/4`, `0` warnings), `leanchecker --fresh RC=0`, **`24/24` literal `[]` axioms** (`0` `propext`/`Classical.choice`/`Quot.sound`).
- **Exact Formalized Operators & Bounds:** (a) `K-12` trigger $4 M_2 > 3 T \lor 2 D S > (D+1) T^2 \lor 2 S > T^2$ (fires on all monopolies/duopolies, $H^* > 1/2 \implies H > 1/2$, provably `false` on all balanced $D \ge 3$ portfolios); (b) 3-step `Law 5` anti-smuggling gate (`labelStripped ∧ hasExactInvariant ∧ target ∉ {top1, top2} ∧ falsifiable ∧ hasExactQOrMatchedNull`); (c) bounded monopoly streak `<= 4`, `>= 1` accepted orthogonal strike per `5` consecutive slots, immediate `K-12` escape, and strictly positive Rényi-2 orthogonal entropy $c^2 + o^2 < N^2$ (`sumSq < T^2` for `>= 2` active pillars).
- **Independent Clean-Room Oracle (`verify_tangential_aperture_formal.py`, `sha256:e55ed8afbacf`):** `3x` R4 bit-exact (`-I -B`, `-I -O -B`, `-I -B -W error`), checking `30` balanced, `24` monopolies, `96` duopolies, `625` 4-pillar grid vectors, `80` strike states (`3` accepted / `77` rejected), and `1,094` exhaustive 5-slot schedules.

## 3. `K-12` Monitor & Aletheia Plugin Integration
- **Backup:** `$HOME/.gemini/config/plugins/aletheia-research/backups/sop28-tangential-aperture-dec12/`.
- **`scripts/epistemic_health_check.py` (`sha256:2ea1ee93e8e7`):** Added exact-$\mathbb{Q}$ `check_k12_tangential_aperture` across 5 pillars (`0.396s < 2s`, `3x -I/-O/-W` + `--self-test` PASS, `test_sop26_oversight_guard.py` `7/7` OK). Live verdict: **`HEALTHY (alerts=0, warns=0)`**, `K-07..11: PASS`, **`K-12: PASS (top2=16/27, H=179/729, H*=83/1458, ortho=11/27)`**.
- **Reference & Rules:** Added `skills/aletheia-research/references/TANGENTIAL_APERTURE_PROTOCOL.md` (`sha256:1ebe3bbf1400`), Rule `28` to `rules/AGENTS.md` (**`23,709 B < 24,000 B`**), and item `25` to `skills/aletheia-research/SKILL.md` (**`23,834 B < 24,000 B`**).
- **Gates:** `aletheia diagnose` **`HEALTHY` (`100.0`, `0` alerts)**; `aletheia audit-check --safety-scan --include-host-hygiene --lean-audit` **`PASS` on `10/10` changed files**; **`agy plugin validate --strict` `RC=0` (`✔ Validation passed`)**.

## 4. `Foundation-0/aletheia` PR (`SOP-28` / `K-12`)
- **PR:** `https://github.com/Foundation-0/aletheia/pull/155` | **Branch:** `feat/sop28-tangential-aperture-k12` | **SHA:** `878184e6b23a699fed36d6ce31d33e4eff377063` (`9` files, `+2,324` lines).
- **Verification:** `lake build` (`4/4`) + `24/24 []` + `leanchecker --fresh RC=0`; `tests/run_all.py` **`405/405` OK** bit-exact across `3x` isolated R4 modes; `aletheia audit-check .` **`PASS`** (`5/5` new files `PASS` under `--safety-scan --include-host-hygiene --lean-audit`); `aletheia mutate aletheia/tangential_aperture.py` **`27/27` (`100.0%` kill rate)**.

## 5. `Foundation-0/verge` Follow-On PR (`8062d14`)
- **PR:** `https://github.com/Foundation-0/verge/pull/15` | **Branch:** `feat/3d-truss-masked-gram-prestress-markets` | **SHA:** `ab0b636` (exact zero-diff cherry-pick of `8062d14` [CI `49028825635` green] onto `main@38ba6d3` post-`verge#14`; `22` files, `0` leaks).
- **Verification:** Re-verified on top of `main`: `tests/test_stability.py` **`PASS`** and `bash tests/check_torus.sh` **`RC=0`** (3-mode isolated Python + ASan/UBSan C11 + 120-cell 3D Brillouin 3-torus [`55/120` strict Gram proofs, `65/120` exact negative witnesses, `0` false stable, `10.25×` C replay] + 2D masked Gram `656 B` [`5.91×` smaller, `10.8×` faster] + exact-$\mathbb{Q}$ prestress LP/LCP `100/100` vs HiGHS `30/30` false feasible & `15/30` false infeasible above $2^{53}$).
