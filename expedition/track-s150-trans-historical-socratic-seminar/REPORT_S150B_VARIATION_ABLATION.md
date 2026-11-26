# Track S150b (`EXP-Q37b`): Pure-$\mathbb{Q}/\mathbb{Z}$ 5-Arm Variation Ablation Scorecard (`S150-G4`)

**Benchmark Topic:** `TOPIC-1-CONTINUUM` (`Foundation-0/continuum`: Finite-Net Rational Approximation vs. Non-Abelian Holonomy)  
**Matched Budget:** `21` refereed turns per arm × `5` arms = **`105` live isolated pure-$\mathbb{Z}/\mathbb{Q}$ refereed turns**  
**Preregistration Binding:** Wave-19 Amendment 1 (`f84d4514a40d44fdaf8e5253e285b82ab7e1f2c1be6e5848daf9013e101c7128`) & Amendment 2 (`0afbe97519b87aef1f0688debb1b381195c2df7aad770a57d5f066a120761007`)  
**Certificate SHA-256:** `03d3f0bd279fb2a7a819695e7cb82b20be99b3be0e1cf147cda58622b4e33448` (`payload_sha256 = 223331f483d9ce7f26b4490b7954b3d1036a9cead14c3d8df2d6ca4b2274c00d`)  
**Energy / Power Policy:** `UNCONTROLLED_LAPTOP_NOT_CLAIMED` (strictly CPU-only pure-$\mathbb{Z}/\mathbb{Q}$ verification; zero energy/power claims)

---

## 1. Executive Verdict (`S150-G4` & Permanent Hyperspheric Seminar Mode)

- **Overall `S150-G4` Structural Winner:** **`Arm_A_plus`** (Variation A `scholars`, `chair=aletheia`, `7` seats) — the **sole arm (`1 / 5`)** passing all structural gates simultaneously (`S150-G2 = PASS`, `S150-G5 = PASS`, `cross_seat_compositions = 9`, `epistemic_web_interpositions = 15`, `h2m = 2`, `m2h = 3`, `max_dag_depth = 3`).
- **Raw Pass-Rate Leader (Single-Seat Control):** **`Arm_D_single`** achieved the highest raw pass rate (`19/21`, `0` cross-route fallbacks, `7` self-repairs), yet produced **`0` cross-seat compositions**, **`0` live epistemic-web interpositions**, and **`S150-G5 = FAIL`** (`0/0` bidirectional edges). This directly demonstrates that raw referee pass rate alone cannot distinguish homogeneous single-seat monologue from cross-tradition synthesis.
- **Label-Stripped Operator Parity (`Arm_C_plus`):** Variation C (`operators`, `chair=aletheia`) passed strict `assert_variation_c_label_stripped` across **all `21 / 21` turns** while matching multi-seat cross-composition (`9/14` edges), outscoring `Arm_A_plus` on raw pass rate (`6/7 = 18/21` vs `16/21`), and achieving `12` live epistemic-web interpositions plus `2` historical-to-modern (`h2m`) edges. This refutes the "persona theater" hypothesis: structural operators transfer without historical persona names.
- **Root Cause of `S150-G5 = FAIL` in `Arm_B_plus` and `Arm_C_plus`:** Both chaired arms had live `SEAT-0` synthesis pulling from peer seats (`h2m = 1` in `B+`, `h2m = 2` in `C+`), but neither had any Round-2 or Round-3 peer seat target `R1-SEAT-0` or `R2-SEAT-0` (`m2h = 0` in both vs `m2h = 3` in `Arm_A_plus`).
- **Permanent Hyperspheric Seminar Mode Selection (`HYBRID_A_PLUS_C_PLUS_WITH_MANDATORY_R2_SEAT0_TARGET`):**
  1. Adopt **`Arm_A_plus`** (Variation A `scholars` + `SEAT-0` Chair + live epistemic-web interpositions) as the default Hyperspheric Seminar architecture.
  2. Pair periodically with **`Arm_C_plus`** (Variation C label-stripped operator cards) as a mandatory anti-theater control audit.
  3. Add a one-line Round-2 scheduling rule across all chaired variations (`A+`, `B+`, `C+`) requiring at least one peer seat to target `R1-SEAT-0`, making `m2h >= 1` (`S150-G5`) a structural invariant rather than a stochastic outcome of target selection.

---

## 2. Exact Pure-$\mathbb{Q}$ 5-Arm Matched-Budget Scorecard (`105` Live Refereed Turns)

Every arm was re-evaluated live through `tools/socratic_operator_seminar.py`'s `evaluate_seminar_session` (isolated `python3 -I -B` pure-$\mathbb{Z}/\mathbb{Q}$ referee) with **`5 / 5` exact dictionary equality (`0` transcript drift)** and **`5 / 5` public text hygiene checks (`0` private/path or vendor/model leaks)**.

| Arm | Variation / Chair (Seats) | `PASS` (`pass_rate_q`) | `CEX` (`cex_rate_q`) | Depth / Edges | Repairs (`rep/cex`) | Cross-Seat (`xs/edge`) | Comp. Links (`link/turn`) | Live Interps (`int/turn`) | `h2m` / `m2h` | R1 / R2 / R3 PASS (`r3_rate_q`) | `G2` / `G5` | Label Strip |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`Arm_A_plus`** | `scholars` / `aletheia` (`7`) | `16` (`16/21`) | `5` (`5/21`) | `3` / `14` | `5` (`1/1`) | `9` (`9/14`) | `14` (`2/3`) | **`15`** (`5/7`) | **`2` / `3`** | `3/7`, `7/7`, `6/7` (`6/7`) | **PASS / PASS** | `n/a` |
| **`Arm_A_minus`** | `scholars` / `none` (`6`) | `18` (`6/7`) | `3` (`1/7`) | `3` / `15` | `7` (`7/3`) | `9` (`3/5`) | `16` (`16/21`) | `0` (`0/1`) | `0` / `0` | `6/6`, `4/6`, `8/9` (`8/9`) | PASS / FAIL | `n/a` |
| **`Arm_B_plus`** | `civilizations` / `aletheia` (`7`) | `18` (`6/7`) | `3` (`1/7`) | `3` / `14` | `4` (`4/3`) | `9` (`9/14`) | `13` (`13/21`) | `12` (`4/7`) | `1` / `0` | `7/7`, `6/7`, `5/7` (`5/7`) | PASS / FAIL | `n/a` |
| **`Arm_C_plus`** | `operators` / `aletheia` (`7`) | `18` (`6/7`) | `3` (`1/7`) | `3` / `14` | `3` (`1/1`) | `9` (`9/14`) | `12` (`4/7`) | `12` (`4/7`) | `2` / `0` | `7/7`, `6/7`, `5/7` (`5/7`) | PASS / FAIL | **PASS** |
| **`Arm_D_single`** | `single` / `none` (`1`) | **`19`** (`19/21`) | `2` (`2/21`) | `3` / `14` | `7` (`7/2`) | **`0`** (`0/1`) | `7` (`1/3`) | **`0`** (`0/1`) | `0` / `0` | `5/7`, `7/7`, `7/7` (`1/1`) | PASS / FAIL | `n/a` |

### Exact Pairwise Contrasts ($\mathbb{Q}$)

1. **Chair Stewardship (`Arm_A_plus` − `Arm_A_minus`):**
   - `pass_rate_delta_q = -2/21`, `cross_seat_delta = 0` (`9` vs `9`), `interpositions_delta = +15` (`15` vs `0`), `h2m_delta = +2`, `m2h_delta = +3`, `g5_bidirectional_gained = true`.
   - Unchaired multi-seat friction (`Arm_A_minus`) still compounds (`9` cross-seat compositions, `7` repairs, `8/9` R3 PASS), but forfeits all live epistemic-web grounding (`0` interpositions) and bidirectional cross-pollination (`0/0`).
2. **Individual Scholars vs. Civilizations (`Arm_A_plus` − `Arm_B_plus`):**
   - `pass_rate_delta_q = -2/21`, `cross_seat_delta = 0`, `interpositions_delta = +3` (`15` vs `12`), `h2m_delta = +1`, `m2h_delta = +3`, `g5_bidirectional_gained = true`.
3. **Individual Scholars vs. Label-Stripped Operators (`Arm_A_plus` − `Arm_C_plus`):**
   - `pass_rate_delta_q = -2/21`, `cross_seat_delta = 0`, `interpositions_delta = +3` (`15` vs `12`), `h2m_delta = 0` (`2` vs `2`), `m2h_delta = +3`, `label_strip_parity_confirmed = true`.
4. **Multi-Seat Mean (`A+`, `A-`, `B+`, `C+`) vs. Single-Seat Control (`Arm_D_single`):**
   - `multi_seat_mean_pass_rate_q = 5/6` (`70/84`) vs `19/21` (`pass_rate_delta_q = -1/14`).
   - `multi_seat_mean_cross_seat_q = 9/1` vs `0/1` (`cross_seat_delta_q = +9/1`).
   - `chaired_mean_interpositions_q = 13/1` (`39/3`) vs `0`.

---

## 3. Law-4 Routing-Fallback Covariate Sensitivity Disclosure

Strictly numeric execution covariates extracted from `live_ablation_s150b/provenance_map.json` (zero route/vendor strings exposed in public outputs):

| Arm | Provenance Available | Fallback / Retry Turns (`fallback_rate_q`) | Cross-Route Fallbacks | Same-Route Retries | First-Try Success (`q`) | Attempts (`Failed`) | Distinct Routes | `elapsed_ok_ms` (`mean_ok_ms_q`) | `elapsed_total_ms` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`Arm_A_plus`** | `false` (Pilot 1 pre-S150b logger) | `n/a` | `n/a` | `n/a` | `n/a` | `n/a` | `n/a` | `n/a` | `n/a` |
| **`Arm_A_minus`** | `true` | `7/21` (`1/3`) | `7` | `0` | `2/3` | `29` (`8`) | `9` | `2,421,270` (`807090/7`) | `4,194,880` |
| **`Arm_B_plus`** | `true` | `6/21` (`2/7`) | `6` | `0` | `5/7` | `28` (`7`) | `7` | `1,856,210` (`1856210/21`) | `2,864,620` |
| **`Arm_C_plus`** | `true` | `9/21` (`3/7`) | `9` | `0` | `4/7` | `32` (`11`) | `7` | `1,381,320` (`460440/7`) | `2,992,600` |
| **`Arm_D_single`** | `true` | `2/21` (`2/21`) | `0` | `2` | `19/21` | `23` (`2`) | `1` | `2,095,120` (`2095120/21`) | `2,459,920` |

**Honest Interpretation (Law 4):**
- Across the three `S150b` multi-seat arms (`Arm_A_minus`, `Arm_B_plus`, `Arm_C_plus`), **`22 / 63` turns (`34.92%`, all `22` cross-route fallbacks)** experienced routing failover across `7`–`9` distinct routes, compared with **`2 / 21` (`9.52%`, `0` cross-route fallbacks, `2` same-route retries)** on `1` fixed route in `Arm_D_single` (`fallback_rate_gap_q = 16/63`).
- Accordingly, small raw pass-rate differences (`16/21` vs `18/21` vs `19/21`) on a single benchmark topic (`n = 1`) are **confounded by routing reliability and single-topic variance** and MUST NOT be overclaimed as intrinsic model or persona superiority.
- By contrast, the **architectural separations** (`cross_seat = 9` across all 4 multi-seat arms vs `0` in `Arm_D_single`; live epistemic-web interpositions `12–15` across chaired arms vs `0` unchaired; bidirectional `S150-G5` requiring peer-to-chair targeting) are structural invariants of the seminar topology.

---

## 4. Verification Gates & Reproducibility

- **Pure-$\mathbb{Z}/\mathbb{Q}$ AST Gate (`verify_s150b_ablation_scorecard.py`):** `0` floats, `0` `ast.Div`, `0` `ast.Pow`, `0` `math.log`, `0` bare `assert`s; strict byte-level JSON parser rejecting UTF-8 BOM, CR/CRLF, duplicate keys (`object_pairs_hook`), floats, `NaN`/`Infinity`, and excess depth.
- **3-Mode Isolated `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `verify_s150b_ablation_scorecard.py --check s150b_ablation_scorecard_certificate.json`: **`PASS ×3`** (`certificate_sha256 = 03d3f0bd279fb2a7a819695e7cb82b20be99b3be0e1cf147cda58622b4e33448`).
  - `test_s150b_ablation_r5.py`: **`6 / 6 OK ×3`** (`3.5s–3.8s`, full live `105`-turn referee re-evaluation + adversarial tamper, dup-key, float, boundary, and CLI checks).
- **External Mutation Testing (`aletheia mutate --max-mutants 0 --timeout 25`):**
  - Default mode: **`86 / 86 = 100.0%` KILLED** (`0` survived, `truncated: false`, `verdict: PASS`).
  - `--guards require_ok`: **`86 / 86 = 100.0%` KILLED** (`0` survived, `truncated: false`, `verdict: PASS`).
  - Whole-file AST `BoolOp` (`and` <-> `or`): **`17 / 17 = 100.0%` KILLED** (`0` survived).

---

## 5. Complete Cryptographic Artifact Manifest (Raw-Byte SHA-256)

### Bound Read-Only Input Artifacts (`7` JSON Files)

| Relative Path | Bytes | Raw-Byte SHA-256 | Transcript SHA-256 |
| :--- | :---: | :--- | :--- |
| `live_pilot1/topic1_continuum_session.json` | `20,982` | `de1963774eabc3d6c74f96c3eca679063c54684b52efe2935d60b68da9c4906d` | `33895402c91b5328404f46788d37e5fab2db4a251df7069f48cd071a5effcfd9` |
| `live_pilot1/topic1_continuum_turns.json` | `194,010` | `53cd982ffc120f5a451ebdb94d3ed8cc99ce8853fd7da96b99302ad2736fc104` | *(21 turns for `Arm_A_plus`)* |
| `live_ablation_s150b/arm_a_minus.json` | `197,621` | `86e81095bad4fdd72e4e6602594c9f0443e97257c6633c10e803f8d194668b84` | `b94676629806e2375c8cc753b08ce9771b5be2040c93e05bc24e43587c35f3e6` |
| `live_ablation_s150b/arm_b_plus.json` | `197,565` | `dc54947344797c9a3729e78ff4c285331fc6e88336a4185f5cb9dfa8f91eac76` | `8c2c1dc4cc22fdfafc6e548c4dc56737eec36cae751f9011bcac31b408ba55a4` |
| `live_ablation_s150b/arm_c_plus.json` | `183,999` | `8861e6101a7d74f48914f2e8f9e21a7705a8bb893c9b494747a12a22908520d7` | `c8c4cb82e042924c476c9e165a7c9ed92f1ce9ae45c80f155a26d124b783bbab` |
| `live_ablation_s150b/arm_d.json` | `125,100` | `6110e21e8b0934ef796e904bd51c6560f08dad54c797c0a46167b0c14eb0a4a7` | `068f6c654b503f656849011fdef184d8be32c699157dfa8f9cc2ddc5d3b337d1` |
| `live_ablation_s150b/provenance_map.json` | `46,823` | `8777fdde360dda47d903da825e7df9a4f6fdd0719657abffd497f9e9779365ea` | *(4-arm numeric covariates)* |

### Track S150b Scorecard Deliverables

| Relative Path | Lines | Bytes | Raw-Byte SHA-256 |
| :--- | :---: | :---: | :--- |
| `verify_s150b_ablation_scorecard.py` | `758` | `36,618` | `29b08f8dc002969d5f4f7cb8d74eb602cafe8a20e646bb2f53850dc25d7c8eca` |
| `test_s150b_ablation_r5.py` | `502` | `30,799` | `14582f311db8acb1bf3b3b8c2c3dd4c5e2df9ae46aa845521e2aa6b42d5d5f3d` |
| `s150b_ablation_scorecard_certificate.json` | `371` | `14,024` | `24c195ab8efd970a865108e7936c7724c4ee9c90e4fa746ead59834cb00af98e` |
| `REPORT_S150B_VARIATION_ABLATION.md` | *(this report)* | *(on-disk)* | *(see `sha256sum`)* |
