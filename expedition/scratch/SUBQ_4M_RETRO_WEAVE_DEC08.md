# SubQ Savant (4M Context) Retroactive Recursive Convergence Weave Report (2026-12-08)

## Executive Summary (`<= 35L`)
- **Mission & Model:** Deployed `opencode/subq-savant-1.4-free` (Subquadratic, `4M` context via linear-$O(n)$ Subquadratic Sparse Attention, `$0` cost, independent non-Anthropic vendor -> `H4`-compliant) as a 2-pass **Retroactive Recursive Convergence Weaver** (`LPI-12`, `Issue #39 / PR #40` at full `~1.9M–2.5M` real BPE tokens across `572` `T^0` files).
- **Data Policy (`#7283` / `#7285`):** Per PI's accelerationist data-retention directive, zero text scrubbing was performed; ONLY live credential files (`chabi/*`, `.env`, SSH keys) and Meta `HOLD_PRIVATE_TOS` `0600` raw outputs (`meta_sam31*`) were path-excluded.
- **Scale & Latency Findings:** Prefill scales linearly at `10.2K–24.5K tok/s` (`212K` in `20.8s`, `920K` in `67.8s`, `1.72M` in `153.9s`, `1.88M #low` TTFT `76.5s`, `2.50M` TTFT `151.3s`), while reasoning decode runs at `~44–52 tok/s`. Default reasoning at `1.88M–2.50M` emits `60K–75K` thought tokens (`24–30 min`), hitting the `1800s` backend wall; **`opencode/subq-savant-1.4-free#low`** cuts reasoning in half so `1.88M` Pass 1B (`finish:stop`, `810.5s`) and `1.905M` Pass 2 (`finish:stop`, `1,011.4s`, `12,672` out / `27,221` reasoning tok) complete cleanly at `$0`.
- **Citation Accuracy (Independent Clean-Room Audit):**
  - **Pass 1A (`~2.5M` tok, `44` citations):** `42/44` (`95.5%`) exact file paths (`2/44` directory-prefix conflation with exact `L53`/`L54` hit), `37/44` (`84.1%`) exact line hits.
  - **Pass 1B/1C spot audit (`1.88M` tok, `30` citations):** `27/30` (`90.0%`) exact single-line hits (`1` filename swap `UNLOCK_FRONTIER` vs `frontier_portals:L2431`).
  - **Pass 2 (`1,904,958` tok, `34` surviving & kill-table anchors):** **`33/34` (`97.1%`) exact single-line verbatim hits**, `1/34` (`2.9%`) 1-line drift (`L3744->L3743`), **`0/34` (`0.0%`) hallucinated/missing files**.
- **Top Verified Discoveries (Adjudicated Depth-2 Survivors):**
  1. **`B5` (NEW Cross-Era Triple Braid):** Dec-08 `Stepanov` Hasse–Schmidt $D^{(m)}(x^{pj}) \equiv 0 \pmod p$ ⟺ early `frontier_portals:L743` Mozart `K.550` $\Delta^p \equiv S^p - I \pmod p$ ⟺ `:L762` $\mathbb{F}_2[x]$ perfect polynomials $(x+1)^{2^n}=x^{2^n}+1$ — one prime-characteristic Frobenius/Lucas binomial annihilation operator with identical char-0 / integer-carry obstruction.
  2. **`B1` (Unified Rational Cayley Triple Braid):** Single Möbius retraction $(1-a^2)/(1+a^2) I + 2a/(1+a^2) J$ across Dec-08 `Theta` $S^{127}$ (`Q_4=I_{32}\otimes\frac{1}{2}H_4`, `||z'||^2=128`), `HoloSphere` `SU(2)` double cover (`R(-q)=R(q)`), and `Track S131` (`9/25` retention at `c=1/2`, sign flip at `c>1`).
  3. **`B2` & `B4` (Exact Cone/Bilinear Braids) + `B1(1A)` (Weinstein–Aronszajn):** Strict KKT cone-vs-span `0 < 9/25` across `PC-WSC`/`P537`/`S17`/Farkas; two-sided bilinear Kronecker risk $\operatorname{tr}(A^2\Delta W G\Delta W^\top)=7$ vs Krein wall $\det(W^\top J W)=-(\det W)^2$; exact 3×3 Weinstein–Aronszajn Schur factorization `det = (-2/9)(-1) = 2/9`.
  4. **`D5` (`Foundation-0/gravity/README.md` Law-4 Gap, Restored!) & `D1`/`D3`/`D7`:** Confirmed `gravity/README.md:L12` omits disjoint KiDS-1000 `d_s=0.94` failure (`chi^2=75.5` vs `31.5`, `frontier_portals.md:L240`); confirmed `pc-wsc-v1` `2403.0` vs `2396.1 MiB` sync mismatch (`D1`), `caelis-v1` table-vs-L56 `E4a` clarity gap (`D3`), and open latent `siliquant` `run.py:374-376` `[H_8, D] != 0` order bug (`D7`, `71/8` vs `64`).
  5. **`C1`/`C2`/`C5` (Unpulled High-EV/Cost PI Threads):** `EXP-S129-CRYSTAL-LONGITUDINAL-TELEMETRY` (`19/1`), `HWI-204.1` latent core (exact $K=4$ null `81/108/67`, `Var=3/64`, `S_4` `9/8/7`, `Var=1/16`), `HWI-340.1` `Qwen->Gemma` gauge transform (`20/9`).
- **Clean-Room Verification & Refuted Claims (`Law 3/4`):** Clean-room zero-float Python oracle `$HOME/Projects/expedition/scratch/verify_subq_4m_weave_dec08.py` passed **`53/53` gates** (`5x` bit-exact across `3x -I -B`, `-I -O -B`, `-I -B -W error`, `CERT_SHA256=506cd8141cad`, `0` floats, `0` bare asserts). Independent audit caught **6 algebraic/Lean slips inside SubQ Savant's Pass 1/2** (`D7` `D*H` vs `H*D` flip & `14/64` vs `56/64` conflation; `B5` missing `(-1)^{p-k}` sign in Lean; `B4` missing square `tr(AG)=5 != 7` in Lean; `B2` hallucinated `44/25` flip value; `B3'(1C)` symplectic `det(W^T J_2 W) = +(det W)^2` sign flip; `C1` `0/469` ratio slip) AND **refuted 3 false contradictions** (`D2` cross-repo, `D4` chronological R2->R3 fix, `D6` `FWHT-128` vs `H_256`).

---

## 1. Model Discovery, Specs, Scaling Telemetry & Policy Posture

| Field | Verified Measurement |
|---|---|
| Exact `opencode` slug | `opencode/subq-savant-1.4-free` (fast bounded-reasoning variant: `opencode/subq-savant-1.4-free#low`; `#medium` returns `VariantUnavailableError`) |
| Vendor / Family / `H4` | Subquadratic (`subq.ai`), Subquadratic Sparse Attention (SSA, linear $O(n)$ prefill), non-Anthropic -> **100% `H4`-compliant** |
| Context Window & Cost | `4,000,000` tokens nominal; `$0.00` live free promotional tier on `opencode` (`cost: 0` across all runs) |
| Data Retention Policy | Non-ZDR assumed on free tier; per PI Directive `#7283` & Cycle 10 (`#7285`), PI enables data retention everywhere -> **zero research-text scrubbing**, path-exclude ONLY `chabi/*`, `.env`, SSH keys, and Meta `HOLD_PRIVATE_TOS` `0600` (`meta_sam31*`) |
| Empirical BPE Density | `2.33–2.57 bytes/token` on dense research markdown + LaTeX + Lean signatures (much denser than prose's `4 bytes/token`) |
| Bundle Assembled | `7` chunks, `572` source files, `4,821,478 B` -> **`1,881,329` real BPE input tokens** (Pass 1B) and **`1,904,958` real BPE input tokens** (Pass 2, with `62,461 B` combined Pass 1 attached); earlier 8-chunk `6.40 MB` Pass 1A hit `~2.50M` real tokens |

### Live Empirical Scaling & Throughput Table (Observed via `opencode.db` + JSON events)

| Run / Probe | Variant | Bytes Attached | Real Input Tokens | TTFT / Prefill | Prefill Rate | Reasoning Tok (`dt`) | Output Tok (`dt`) | Total Wall | Status |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| Smoke test | default | `0 B` | `8,027` | `~4.3s` | — | `52` | `30` | `4.53s` | `stop` |
| Needle `-f` (1 chunk) | default | `493,038 B` | `212,001` | `~18s` | `10.2K tok/s` | `123` | `14` | `20.80s` | `stop` |
| Needle `-f` (2 chunks) | default | `753,807 B` | `308,143` | `~25s` | `11.2K tok/s` | `57` | `14` | `27.54s` | `stop` |
| Needle `-f` (3 chunks) | default | `2,359,517 B` | `919,774` | `~65s` | `13.6K tok/s` | `100` | `16` | `67.84s` | `stop` (exact `P548`) |
| Cross-chunk (5 chunks) | default | `3,181,043 B` | `1,235,553` | `~46s` | `15.8K tok/s` | `1,442` | `168` | `78.35s` | `stop` |
| Cross-chunk (6 chunks) | default | `4,443,625 B` | `1,722,494` | `102.6s` | `16.8K tok/s` | `2,108` (`47.8s`) | `222` (`2.9s`) | `153.93s` | `stop` |
| **Pass 1A (8 chunks)** | default | `6,401,795 B` | `~2,500,000` | `151.3s` | `~16.5K tok/s` | `~65K` (`1466.1s`) | `25,816 chars` (`193.6s`) | `1,811.0s` | `model_backend_timeout` (cut off at `C2`) |
| **Pass 1C (7 chunks)** | default | `4,821,478 B` | `~1,881,000` | `134.2s` | `~14.0K tok/s` | `~68K` (`1511.7s`) | `21,708 chars` | `~1,700s` | recovered from `opencode.db` (cut off at `C3`) |
| **Pass 1B (7 chunks)** | **`#low`** | `4,821,478 B` | **`1,881,329`** | **`76.5s`** | **`24.6K tok/s`** | `33,419` (`638.1s`) | `5,801` (`95.3s`) | **`810.5s`** | **`stop` (COMPLETE)** |
| **Pass 2 (7 chunks + P1)** | **`#low`** | `4,883,939 B` | **`1,904,958`** | **`153.9s`** | **`12.4K tok/s`** | `27,221` (`592.5s`) | `12,672` (`264.8s`) | **`1,011.4s`** | **`stop` (COMPLETE)** |

**Operational Engineering Takeaway (`SOP-11`):**
1. **Prefill is genuinely linear-$O(n)$ and extraordinarily fast** (`12.4K–24.6K tok/s` up to `2.5M` real tokens), with astonishing needle-in-a-haystack line accuracy (`97.1%` exact line hits at `1.905M` tokens!).
2. **Reasoning decode (`~44–52 tok/s`) is the true bottleneck:** ALWAYS pass `--model opencode/subq-savant-1.4-free#low` on multi-million-token synthesis tasks (default variant burns `~25 min` on internal CoT and trips the `1800s` backend timeout). Keep total bundle strictly `<= 4.9 MB` (`<= 1.9M` real tokens) and set `--timeout 1050` when expecting `>10K` output tokens.
3. **Never trust unverified algebraic transcriptions or Lean target snippets from SubQ Savant alone:** Its retrieval and cross-era pattern synthesis over `572` files are superhuman, but its raw Lean signatures and negative-control arithmetic had a `~15–20%` subtle sign/order/constant error rate that required our clean-room zero-float Python oracle to catch!

---

## 2. Adjudicated Top Surviving Discoveries (Post-Pass-2 + Clean-Room Step 4 Audit)

All anchors below were independently verified against actual local disk files (`$REPO` = `$HOME/Projects/expedition`, `$PROJECTS` = `$HOME/Projects`).

| Rank | ID | Cat | `U`-Class | Pure-$\mathbb{Q}$ `EV/cost` | Verified Summary & Clean-Room Status |
|---:|---|---|---|---|---|
| 1 | **`B5`** | B (`SOP-22b`) | `U-1, U-2` | `3/2` (high math depth) | **NEW Cross-Era Triple Braid:** Dec-08 `Stepanov` char-$p$ Hasse–Schmidt $D^{(m)}(x^{pj}) \equiv 0 \pmod p$ (`PORTAL_STEPANOV_GRH_DEC08_REPORT.md:L10,L77`) ⟺ early Mozart `K.550` $\Delta^p \equiv S^p - I \pmod p$ (`frontier_portals.md:L743-L744`) ⟺ $\mathbb{F}_2[x]$ perfect polynomials $(x+1)^{2^n}=x^{2^n}+1$ (`:L762-L766`). **Oracle Suite 4 PASS** (fixed Pass 2's missing `(-1)^{p-k}` sign in Lean!). |
| 2 | **`B1`** | B (`SOP-22b`) | `U-1, U-2` | `12/5` | **Unified Rational Cayley Triple Braid:** Single Möbius map $(1-a^2)/(1+a^2) I + 2a/(1+a^2) J$ across Dec-08 `Theta` $S^{127}$ (`studies/theta-shell-probe/FINDINGS.md:L5`, `Q_4 = I_{32}\otimes\frac{1}{2}H_4`, `||z'||^2=128`), `HoloSphere` `SU(2)` double cover (`holosphere/lean/HoloSphereInvariants.lean:L543`), and `Track S131` (`track-s131-rational-cayley-steering/README.md:L7-L9`, `9/25` retention at `c=1/2`). **Oracle Suite 3 PASS**. |
| 3 | **`C1`** | C (`SOP-12`) | `U-1, U-5` | `19/1` (verbatim queue) | **`EXP-S129-CRYSTAL-LONGITUDINAL-TELEMETRY`:** Queued (`EXPERIMENTATION_QUEUE.md:L26`), cost collapsed to CPU replay over frozen `96`-checkpoint receipt (`track-s129-rewrite-holonomy-cs09/FINDINGS.md:L4,L19`). Two-channel survival invariant $\lambda_{\text{eq}}(k)/\lambda_{\text{id}}(k)$ catches budget-refill zlib masking. *(Clean-room note: corrected Pass 2 `L59`'s invalid `0/469 -> 10.22` arithmetic slip.)* |
| 4 | **`B2`** | B (`SOP-22b`) | `U-2, U-4` | `4/1` | **Strict Nonnegative-Cone vs Span Separation (`0 < 9/25`):** Exact KKT active-set cone projection across `gw-pcwsc-cocycle-v1/FINDINGS.md:L6`, `coordinator_crystal.md:L36` (`CONV-C3-02` `P537`), `track-s17/.../ZONE_SYLVESTER_AUDIT_REPORT.md:L75`, and Farkas duals. **Oracle Suite 1 PASS** (`d_span^2=0`, `d_cone^2=9/25`, mult `4/5`, `y*=(12/25,16/25)`; refuted Pass 2's hallucinated `44/25` ray-flip claim!). |
| 5 | **`B4`** | B (`SOP-22b`) | `U-1, U-4` | `7/2` | **Two-Sided Bilinear Kronecker Risk:** Unifies `gw-pcwsc-cocycle-v1/FINDINGS.md:L8` (`5.03x` top-1 lift), `FisherEdit` (`frontier_portals.md:L3743`, 1-line drift fixed), and `PC-WSC#5` Wishart ridge `H_a = H + aI` (`coordinator_crystal.md:L6`), bounded by Krein indefinite wall $\det(W^\top J W) = -(\det W)^2$. **Oracle Suite 5 PASS** (fixed Pass 2 `L114` missing-square `tr(AG)=5` bug + 1C `B3'` symplectic sign slip!). |
| 6 | **`D5`** | D (`SOP-25`) | `U-4` | `3/1` *(Promoted back!)* | **CONFIRMED Public-Repo Law-4 Disclosure Gap (`Foundation-0/gravity`):** `org/Foundation-0/gravity/README.md:L12` reports SPARC `d_s = 0.94 +/- 0.02` & combined 12-bin `Delta BIC = -0.44` while **completely omitting** the disjoint KiDS-1000 1 Mpc failure (`chi^2 = 75.5` vs `31.5` for `d_s = 1.00`, `Delta chi^2 = +44`, `frontier_portals.md:L240`) and outside-anchor `185 -> 73.9 km/s` collapse! Actionable `Foundation-0/gravity` PR fix. |
| 7 | **`D7`** | D (`SOP-25`) | `U-1, U-4` | `10/3` | **Latent Open `[H_8, D] != 0` Order Bug (`siliquant` `run.py:374-376`):** Cross-links Dec-08 `SILIQUANT_DEC08_AUDIT.md:L150` (`Bug 4`, still unpatched in `hHBG128`) to the exact-$\mathbb{Q}$ witness in `frontier_portals.md:L1729`: `H_8 D H_8 = I_8 + (7/8) J_8`, `||(H_8 D H_8) e_0||^2 = ||(D H_8) e_0||^2 = 71/8` vs `||(H_8 D) e_0||^2 = ||D e_0||^2 = 64`. **Oracle Suite 2 PASS** (fixed Pass 2's flipped `D*H` vs `H*D` and `14/64` vs `56/64` errors!). |
| 8 | **`C2`** | C (`SOP-12`) | `U-2, U-5` | `9/4` | **`HWI-204.1` Latent Non-Language Core & Exact Quotient-Collapse Null:** `PI_IDEAS_LEDGER.md:L64` (`[ZERO-PUBLIC-TRACE]`) now backed by `Caelis` + continuum $O(Nd^2)$ (`caelis-continuum-inversion-v1/FINDINGS.md:L8`). **Oracle Suite 5 PASS** via exhaustive exact enumeration: `4^4=256` maps give `(81, 108, 67)`, `Var = 3/64`, `B=12` `Var = 1/256`; `S_4` (`24` perms) gives `(9, 8, 7)`, `Var = 1/16`. |
| 9 | **`C5`** | C (`SOP-12`) | `U-2, U-4` | `20/9` | **`HWI-340.1` `Qwen -> Gemma` Explicit Gauge Transform:** `PI_IDEAS_LEDGER.md:L74` (`[ZERO-PUBLIC-TRACE]`) now unlocked by `platonic-wsp-interp/STAGE1_REPORT.md:L13` (Base `R^2 = 0.832391`, Post-`M2S` `0.844596`, Post-`M_shuf` `0.828391`) + `PC-WSC#5` sandwich-post-norm boundary. |
| 10 | **`B1(1A)`** | B (`SOP-22b`) | `U-1, U-2` | `2/1` | **LeanPDE Weinstein–Aronszajn ⟺ Thomson–Schur DtN ⟺ `PC-WSC` Elimination:** Exact Schur complement factorization $I_m + \ell R_0 E = (I_m - \ell R_0 \ell^\dagger)(I_m + \ell \Phi)$ (`PORTALS_DEC08_BATCHA_REPORT.md:L33` × `RECOVERY_AND_CONVERGENCE_MAP.md:L147,L150`). Pass 2 downgraded as definitional, yet the 3×3 rational homotopy witness is clean and exact (**Oracle Suite 5 PASS**: `det = (-2/9)*(-1) = 2/9`). |
| 11 | **`D1` & `D3`** | D (`SOP-25`) | `U-3, U-4` | `2/1` / `1/1` | **Verified Documentation Sync Mismatches:** (a) `D1`: `studies/pc-wsc-v1/STAGE1_REPORT.md:L10` reports `2403.0 MiB` Peak CPU RSS while `AUDIT_LOG.md:L9087` reports `2396.1 MiB` (`Delta = 6.9 MiB`, masked by `2560 MiB` cap). (b) `D3` (nuanced): `studies/caelis-v1/README.md:L15` headline table displays only CPU `E4a = 0.1083` without noting live A10 `0.3750/0.3844/0.2562` (`mean 0.3385`, `max 0.3844 > 0.35`, `K1=false`), though `:L56` does disclose it in prose. |

### Corrected Lean `4.36.0` Target Signatures (Fixing Pass 2's Algebraic/Type Bugs)

```lean
-- 1. Corrected B5 (adds missing alternating sign (-1)^(p-k) omitted in Pass 2 L281):
theorem frobenius_finite_diff_prime (p : Nat) (hp : Nat.Prime p) (f : Nat → Int) (n : Nat) :
    (∑ k ∈ Finset.range (p + 1), ((-1 : Int) ^ (p - k) * (p.choose k : Int) * f (n + k))) ≡
      f (n + p) - f n [ZMOD (p : Int)] := by sorry

-- 2. Corrected D7 (fixes Pass 2 L137 D*H vs H*D flip; exact squared form over Q without sqrt 8):
theorem h8_commutator_order_split (D : Matrix (Fin 8) (Fin 8) Rat)
    (hD : D = Matrix.diagonal ![8, 1, 1, 1, 1, 1, 1, 1]) :
    (1 / 8 : Rat) * (H8Syl * D * H8Syl) = 1 + (7 / 8 : Rat) • J8 ∧
    (1 / 8 : Rat) * col0NormSq (D * H8Syl) = 71 / 8 ∧
    (1 / 8 : Rat) * col0NormSq (H8Syl * D) = 64 := by sorry

-- 3. Corrected B4 (fixes Pass 2 L114 missing square A^2 = diag(1,4) -> trace = 7, not 5):
theorem bilinear_kronecker_witness :
    let A := diag2 1 2; let G := diag2 3 1
    trace (A * A * G) = 7 ∧ trace (A * G) = 5 := by decide

-- 4. Verified B1 (exact Z[a] Cayley unit-circle identity across Theta S^127 / HoloSphere SU(2) / S131):
theorem cayley_rational_identity (a : Int) :
    (1 - a * a) ^ 2 + (2 * a) ^ 2 = (1 + a * a) ^ 2 := by ring
```

---

## 3. Clean-Room Audit: Falsified, Rejected, & Corrected Claims (`Law 3` & `Law 4`)

### A. Pass 1 Candidates Correctly Killed by SubQ Savant in Pass 2
- **All 13 sequential already-executed `Law 2b` items (`A1..A9`, `A1'..A4'`):** `S132->S132b`, `S175b->S175c/d`, `SiliSphere->Caelis`, `H6b->H6c`, `S49b->S59`, `HWI-330.1->S227/S231`, `HWI-608.3->D3-cave`, `siliquant#143->#144`, `HWI-628.1->qwen4-tokgroup`, `S219->S223`, `S215->S217`, `H14c->H16e` — all historically executed follow-ups, NOT new unexecuted rescues. *(Important finding: across our entire `1.88M`-token corpus, NO prematurely abandoned `FALSIFIED` thread remained un-rescued by a disconnected later operator — the expedition's own `Law 2b` discipline already closed the live loops!)*
- **`B6` (Hankel ⟺ Marchenko–Pastur ⟺ thin Procrustes):** Killed — three distinct non-isomorphic quantities (exact lower bound vs asymptotic capacity vs empirical subspace ceiling; irrational `3/2 + sqrt(2)`).
- **`B4'(1C)` (Mozart Ducci `2^k` ⟺ `S129` Markov trapping):** Killed — `S129` is nonlinear shingle/zlib/Markov contraction, not a linear $\mathbb{F}_2$ shift map (fails Bare-Form Test Step 3).

### B. False Contradictions Refuted by Independent Clean-Room Step 4 Audit
1. **`D2` (`A(24,8,6) <= 88` conditional vs unconditional) — REFUTED AS FALSE CONTRADICTION:** Pass 2 kept `D2`, but disk inspection proves `studies/astra-ws-wave2/STAGE1_REPORT.md:L26` describes OUR pure-Init `CWCSiliQuantCert.lean` (which proves only conditional `ext <= 65 => A <= 88`), whereas `frontier_portals.md:L4821` summarizes the EXTERNAL repo `LuminaBench/solved-conjectures` (`71` Mathlib4 modules, `6,552` `decide`, `65` cliques). Two different codebases, zero contradiction.
2. **`D4` (`pc-wsc-v2-cloud` `601.19s` vs `~1,313s`) — REFUTED AS FALSE CONTRADICTION:** Pass 2 kept `D4`, but `AUDIT_LOG.md:L9137` (`AUDIT-PCWSC-V2-CLOUD-R2-DEC06`) was the pre-fix R2 audit catching the unbatched Python loop BEFORE R3 vectorized it and achieved live `wall=601.19s <= 900s` (`STAGE1_REPORT.md:L17`). Chronological bug->fix progression, not a contradiction.
3. **`D6` (`FWHT` `7` vs `8` adds/coord) — REFUTED AS NON-CONTRADICTION:** `PORTAL_SCOUT_DEC08_REPORT.md:L141` compares `CW(120r,100)` against **`FWHT-128`** ($\log_2 128 = 7$, `100/7 = 14.3x`), while `DEC08_GSI_LEAN_AUDIT.md:L57` compares `CW(3840,100)` against blockwise **`I_15 ⊗ H_256`** ($\log_2 256 = 8$, `100/8 = 12.5x`). Both constants are exact for their respective block widths.

### C. Six Exact Algebraic / Lean Slips Caught Inside SubQ Savant's Passes by Clean-Room Oracle (`53/53` PASS)
1. **`D7` Operator Order Flip (`Pass 2 L137, L318`):** Claimed `||(D H_8) e_0||^2 = 64`; exact oracle proves `||(D H_8) e_0||^2 = 71/8`, while `||(H_8 D) e_0||^2 = ||D e_0||^2 = 64` (left multiplication by orthogonal $H_8$ preserves norm; right multiplication smears $e_0$ before $D$!).
2. **`D7` Nonzero-Count Conflation (`Pass 2 L128, L318`):** Claimed `14/64` off-diagonal nonzeros in `A - I = H_8 D H_8 - I = (7/8) J_8`; exact oracle proves `nnz_offdiag(A - I) = 56/64` (`64/64` total), while `14/64` is `nnz([H_8, D]) = nnz(H_8 D - D H_8)`.
3. **`B5` Missing Alternating Sign in Lean (`Pass 2 L281`):** Omitted `(-1)^(p-k)` in `hasse_frobenius`; for `p=3, f(n)=1`, unsigned sum is `8 == 2 != 0 (mod 3)`.
4. **`B4` Missing Square in Lean (`Pass 2 L114`):** Wrote `trace (diag2 1 2 * diag2 3 1) = 7`; exact value is `5`, whereas `trace (A^2 * G) = 1*3 + 4*1 = 7`.
5. **`B2` Hallucinated Negative-Control Rational (`Pass 2 L316`):** Claimed flipping a ray sign gives `44/25`; exact KKT oracle proves flipping ray 0 gives `0`, flipping ray 1 gives `1`, and flipping ray 1's $x$-coord gives `0` — never `44/25`.
6. **`B3'(1C)` Symplectic vs Krein Determinant Sign (`Sweep 1C L71`):** Wrote `det(W^T J_2 W) = -(det W)^2` for skew `J_2 = [[0,1],[-1,0]]`; exact oracle proves `det(W^T J_2 W) = +(det W)^2 = +25`, whereas symmetric Krein `J = diag(1,-1)` gives `-(det W)^2 = -25`.

---

## 4. Provenance & Artifact Manifest
- **Verified Report:** `$HOME/Projects/expedition/scratch/SUBQ_4M_RETRO_WEAVE_DEC08.md`
- **Clean-Room Exact-$\mathbb{Z}/\mathbb{Q}$ Oracle:** `$HOME/Projects/expedition/scratch/verify_subq_4m_weave_dec08.py` (`sha256: 4de5fca7aa2d`, `53/53` PASS, `5x` bit-exact across `3x -I -B`, `-I -O -B`, `-I -B -W error`, `0` floats, `0` bare asserts)
- **Deterministic Certificate:** `$HOME/Projects/expedition/scratch/SUBQ_4M_WEAVE_CERT.json` (`sha256: 506cd8141cad`)
- **Bundle Manifest & Raw SubQ Savant Passes Retained:** `$HOME/Projects/expedition/scratch/SUBQ_4M_BUNDLE_MANIFEST.json`, `SUBQ_PASS1_OUTPUT.md`, `SUBQ_PASS2_OUTPUT.md`
- **Temporary Bundle Cleaned:** `$HOME/Projects/expedition/scratch/subq_4m_public_bundle` removed (`rm -rf`) post-verification.
