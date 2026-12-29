# SOP-27 Why-Peel certificate: `ProjectDXAI/math` Papers XXV, XL and V (`LPI-419`, pure-math + verification only)

Date 2026-12-28. Scope H4: matroids, exact arithmetic, Lean audit and context orchestration. No ML content was touched. Sources: `repo_math/` at HEAD `606354d`, `PROJECTDXAI_MATH_REPORT.md`, and the Aletheia tree `publish/aletheia-s168-velocity-engine` plus `aletheia-corpus` hooks. New artifacts are all in this directory:
- `sop27_op64_probe.py` and `.out` (2,028 instances)
- `sop27_op64_search.py` and `search_r*_p*_j*.out` (local search)
- `sop27_op64_crosscheck.py` (an independent second method)

All arithmetic is exact `int` over F_p, run with `CUDA_VISIBLE_DEVICES=""` and `python3 -I`. Nothing was posted outward.

**Numbering defect (T1, applies to everything below).** The compiled Paper XXV PDF numbers the open problem as **6.5**, the balanced closure as **Thm 6.4**, and 6.3 is a *Remark*. Paper XL cites them as "Open Problem 6.4" and "Theorem 6.3", which is off by one, because theorem-like environments share one counter. Paper XL also cites XXV as `hexagon:2612.10305`, while XXV's README, the root README and the proof guide all say `hexagon:2612.09969`. Below, "6.4(1)/(2)" follows the brief's naming, which matches XL's citations.

## Track 1: quotient-matroid filtration, OP 6.4(1) vs 6.4(2)

**Why-Peel ladder**
- **L0 (claim).** XL Thm 2.6 closes 6.4(2) for every r ≥ 1. 6.4(1), deriving the envelope hypotheses from representable matroids, "remains open".
- **L1 (why 6.4(2) fell).** Strip the labels and 6.4(2) is a matroid-free inequality on a box of 9 integer variables (Def 2.1). The envelope Φ^env is a min–max of explicit rational pieces.
  - Every piece is affine in (m, e), with slope ≤ r_U/2 (Lem 2.3).
  - Every piece has u₀-slope ≤ r_U at a fixed offset (Lem 2.4, the three-case clamp on q₂).
  - So monotone reduction pushes everything to one corner (u₀, m) = (2r, 4r − r_U). There, substituting x = base + dᵢ leaves polynomials with nonnegative coefficients (Lem 2.5).
  - Nothing matroidal enters. The Lean statement (`GnzGeneralMaster.lean:21-53`) is pure ℕ, with truncated subtraction playing (·)₊. The only glue outside Lean is the prose step "minimum over R₀ is at R₀ = 0", which is trivially monotone.
  - **6.4(2) is real and certified (T4), but it is a statement about integer polynomials. Calling it "quotient-matroid closure" is vocabulary (a T2 representation swap).**
- **L2 (why 6.4(1) did not fall).** 6.4(1) needs a *dictionary* D: S ↦ (r_U, s₁, u₀, m, h, t, R₀, e₀, φ), plus proofs of the Branch A/B hypotheses with φ := Φ_U(S;u₀).
  - XXV fixes only φ = Φ_U and the hypothesis r_U·e₀ ≤ φ (Thm 6.2).
  - It proves only Φ_U ≥ (R−2L)₊·e₀ (Rem 6.3), and itself gives U₂,₆ as an example where the hypothesis fails.
  - No D is ever written down, so **6.4(1) is not yet a well-posed proposition (T1: prototype, not theorem).**
- **L3 (structural cause).** The abstract system treats φ as a free natural number bounded *below* only. Real matroids also impose a **ceiling**: b₁* = m (simple) and b_k* ≥ R (S factors through K^m/W_{≤k}). The levels k < 2L, where b_k* is uncontrolled, are exactly the missing 2L·e₀.
- **L4 (bedrock, an exact equation).** Take the balanced point R = r_U = r, m = 3r, u₀ = 2r:

  `Φ_U(S;2r) = Σ_{k=2}^{r-1} (2r − b_k*(S))₊  ≤  r(r−2)`   vs   envelope consequence (XXV Thm 6.4)  `φ ≥ r(r − s₁)`.

  The missing hypothesis is therefore the value of s₁ in matroid terms. **If s₁ := d_cl(M), the consequence is false, so the hypotheses cannot be derived:**
  - U₂,₆/F₇: Φ = 0 < 2.
  - AG(2,3)/F₃: Φ = 3 < 6.
  - The r=4/F₃ witness in `search_r4_p3_j0.out` (d_cl = 2, b* = [12,6,4,4]): Φ = 6 < 8.

  If s₁ := d_cl + 1 (consistent with s_eff = s + Δ_s, Δ_s ≥ 1), no failure was found and the minimum margin is **0**, which is tight.

**Probe ledger (two independent methods agree on every witness).** "Margin" means Φ − r(r − s₁).

| family (m=3r, R=r) | n | s₁ = d_cl: violations / min margin | s₁ = d_cl+1: violations / min margin |
|---|---|---|---|
| r=2, all simple configurations over F₇ (all are U₂,₆) | 28 | 28 / −2 | 0 / 0 |
| r=3, every 9-subset of PG(2,3) | 715 | 13 / −3 (AG(2,3)-type) | 0 / 0 |
| r=3, random PG(2,5) | 400 | 1 / −1 (d_cl = 2, b₂* = 4) | 0 / 2 |
| r=4, every 12-subset of PG(3,2) | 455 | 0 / 0 | 0 / 4 |
| r=4, PG(3,3) random + local search | 250+ | found / **−2** | 0 / **0** |
| r=4 PG(3,5), PG(3,7); r=5 PG(4,2), PG(4,3) (random + search) | 360+ | 0 / ≥0 | 0 / ≥4 |

Sanity checks: 0/2,028 failures of XXV Thm 4.1(2) (2b_k* ≤ m+s, b_k* ≤ s+⌊m/3⌋, b² + sb ≤ 2ms for k > s) and 0 failures of the ceiling. The r ≥ 5 search was short (one restart per run), so it is weak evidence.

**Assessment of OP 6.4(1) — `BLOCKED_AS_POSED`, not an N1/N2 target.**
1. As written it has no dictionary, so it cannot be attacked.
2. Under the natural dictionary D₀ (s₁ = d_cl) it is **false**, with exact witnesses at r = 2, 3, 4.
3. The only consistent target found is the sharpened conjecture **(C): Φ_U(S;2r) ≥ r(r−1−d_cl(M)) for simple rank-r configurations on 3r points.**
   - (C) would follow from b*_{s+1} = R, but XXV Prop 3.3 (PG(3,2) ∪ {x}, b₃* = R+1) shows that step can fail in general.
   - With the 3r constraint, the coloop padding of that witness (r = 6, s = 4) gives Φ = 22 ≥ 6, so it still satisfies (C).
4. **Lean strategy.** Init-only Lean 4.37.1 has no field linear algebra (kernels, quotient ranks, circuit spans). Only *fixed finite witnesses* could be checked with `decide` over F_p elimination. A general proof of (C) needs Mathlib `Matroid`/`Module` and real new mathematics.
5. **Recommendation.** Do not invest in OP 6.4(1). At most, send a counterexample note (U₂,₆, AG(2,3), r=4 witness) plus (C) to the author, and only after SOP-23 PI sign-off.

**Bridge to the Foundation-0/math0 portfolio (Law 5): `NONE`.** QldpcKunneth (CSS dimension, `2L − rk H_X − rk H_Z = 2 deg gcd`), KrawtchoukZero (coefficient parity), Eim1Cert (period law, Lear code) and TcoreRank (tensor rank of `Tcore`) define no matroid, flat, closure, claw or low-weight span. So there is no typed functor from d_cl ≤ d_zfb ≤ d_cl+1, cubic-56 or Φ_U into them.
- The only latent seam is trivial. For a code C = ker H, W_{≤k}(columns of H) is the span of codewords of weight ≤ k+1. The Lear code is E⊗E⊗E, E = [4,3,2] (`LearDistance.lean`), so its weight-8 boxes span it and b₇* = R = 37. It is typed but has zero novelty, so `NONE` stands.
- Cubic-56 is 7X_Z ≤ h_Z multiplied into an AM-GM cubic. It is a scalar, so also `NONE`.

## Track 2: Paper V (Amnesic Orchestration) and the 4-kernel audit vs Aletheia

**Stage A → B (labels stripped)**
- **"98.11 % edit recall > 500k tokens".** This is the success rate of the `edit_file` tool (whether `old_string` matched) in the 500k+ prompt band: **312/318** edits, Wilson interval [95.95, 99.13], which I recomputed. The figure caption's "n = 12,693" is the all-band total. The < 50k band is *lower* (94.95 %, n = 99). The target text is typically re-read just before the edit, so this measures *local copy fidelity, not long-range recall* (T2 metric swap).
- **"54.8k → 1.8k Carry".** The *mean* of 52 manual snapshots (219,083 B / 4) is compared with the *median* Carry. Carry is a deterministic whitelist projection: problem anchor, verifier paths, receipt lines and a ledger of tested parameters, with all prose dropped. The 30.4× ratio holds by construction, not by compression quality.
- **"−32.4 % tools after a reduction stop".** This is observational: n = 18 stops, confounded by selection (stops happen when a run is stuck).
- **Aletheia analog.** The `coordinator_crystal.md` is maintained by an LLM (five slots, 32,748 B against a spec of about 4–6K tokens). After compaction, `post_compaction_reanchor.py` re-injects a slice capped at 2,900 B. **Measured defect:**
  - It reads only bytes [0, 8192). Slot 4 starts at byte 29,605 and Slot 5 at byte 32,264.
  - Run on the live crystal, the slice is **2,597 B of Slot 1 only**: `'Slot 4' in out = False`, `'Slot 5' in out = False`, and no LPI rows.
  - Any LPI rows it did read would come from the *oldest* 8 KB of the ledger.
  - So the "Living PI Threads + Next-Wake Queue restored post-compaction" behaviour is false today.
- **4-kernel planted-fault audit, the actual mechanism** (`verify_offdiagonal_matroid_4kernel.py:166-276`):
  - Checks: `lake build` + `#print axioms` string match; `leanchecker-paranoid` on the Core module; `leanexport` NDJSON with an axiom-cone scan; `con-leche --verified`; `nanoda` with `permitted_axioms = []`.
  - Faults 1, 2, 3 and 5 are **toy files**: `1 = 2 := rfl`, `axiom fakeAx`, `False := sorry`, and a false numeric claim proved by `decide`. Faults 1 and 5 are rejected by the *elaborator*, not by a kernel. They are positive controls on the tools, not mutations of the artifact.
  - **Only fault 4 mutates the real artifact** (one `natVal`+1 in the exported NDJSON, caught by con-leche). That is the one genuinely strong idea.
  - No fault covers vacuous hypotheses or statement drift.
- **Aletheia's `claims-lock planted-faults`** (`claims_lock.py:871-927`) has four faults on copies of the real files: sorry, custom axiom, tampered conclusion (STATEMENT_DRIFT) and zero-unit stub (VACUOUS). It is stronger on statement fidelity but has no real-export mutation and no native_decide/`ofReduceBool` fault. Its hashes are over source text, not elaborated terms. `--leanchecker` and `--secondary-kernel` are optional flags. `audit-check` itself only scans source statically.

## T1–T4 sieve verdict table

| # | Bedrock candidate | T1 bug vs structure | T2 representation swap | T3 dual/quotient flip | T4 certificate / tag |
|---|---|---|---|---|---|
| B1 | XL Thm 2.6 closes 6.4(2) for every r | numbering off by one (6.5/6.4), wrong Hexagon ID | "matroid" is a label; the object is ℕ⁹ polynomials | consistent: XL drops XXV constraints, so the domain is larger and the result stronger | **CERTIFIED**: Lean `GnzGeneralMaster` with `[]` axioms (4-kernel PASS reported in LPI-419, not re-run here); only gap is trivial R₀-monotone prose |
| B2 | Mode-0 γ ≤ 5X_Z closure, γ = 6X_Z sharp, cubic-56 | none found | blocking-system scalars, no matroid in Lean | inequality only, no flip | **CERTIFIED** as arithmetic (Thms 3.3–3.6, 4.2); the matroid meaning rests on 360 random small-field samples |
| B3 | 3 single-block shell refutations | none | exact integer witnesses | they refute the *relaxation*, not matroids (XL Rem 4.6 says so) | **CERTIFIED** (decide on literals) |
| B4 | "OP 6.4(1) is an open problem" | **ill-posed: no dictionary D** | φ = Φ_U is fixed, s₁ is unbound | inversion: realizable (d_cl, Φ_U) lies outside the consequence for s₁ = d_cl | **FALSE_BEDROCK_SUSPECT**: false under D₀ (witnesses r = 2, 3, 4); (C) is open, minimum margin 0 |
| B5 | d_cl ≤ d_zfb ≤ d_cl+1 / cubic-56 → math0 | — | no shared typed object | — | **NONE** (Law 5) |
| B6 | "98.11 % long-range recall" | caption n is the all-band total, not the band's 318 | metric is edit-tool success, not recall | the lowest band scores lower than the top band | **FALSE_BEDROCK_SUSPECT** |
| B7 | 54.8k → 1.8k "shedding" | mean vs median | a whitelist projection, not compression | — | **CERTIFIED as mechanism** (deterministic drop-prose projection); the 30.4× figure is not a quality metric |
| B8 | "4-kernel + 5/5 planted faults" | faults 1 and 5 hit the elaborator only | 4 of 5 faults are toy files | only fault 4 mutates the real export | **PARTIAL**: multi-kernel replay is real; fault coverage is mostly a tool positive-control |
| B9 | Aletheia post-compaction reanchor restores Slots 1/4/5 | **bug: 8 KB head-read vs Slot 4 at byte 29,605** | — | — | **FALSE_BEDROCK_SUSPECT**: measured output has Slot 1 only |

## Kill-gated upgrade spec for Aletheia (`aletheia-s168-velocity-engine`): three invariants, no bloat

1. **I1 — reanchor slot coverage.**
   - *Change:* `_build_crystal_reanchor_slice` parses the whole crystal and gives each slot its own budget: Slot 5 tail ≥ 600 B, Slot 4 ≥ 900 B, Slot 1 gets the remainder, total ≤ 2,900 B. LPI rows come from the ledger *tail*. Add a crystal size gate (≤ 24 KB) to `crystal_formula_check.py`.
   - *Test:* run it on the live crystal and assert `'## Slot 4' in out and '## Slot 5' in out and 'LPI-' in out and len(out.encode()) <= 2900`. Today the first two are False.
   - **Kill gate:** if any assertion fails after the patch, or the hook's p95 latency goes above 50 ms, revert and fall back to injecting Slot 5 only.
2. **I2 — real-artifact export mutation plus native-eval fault.**
   - *Change:* extend `claims-lock planted-faults` with two faults.
     - (a) `export_mutation`: leanexport the *locked* declaration, add 1 to its first nonzero `natVal`, and require `--secondary-kernel` (nanoda) to return nonzero.
     - (b) `native_decide`: `theorem f : 2^64 % 7 = 2 := by native_decide`, which must be flagged NONSTANDARD_AXIOM (`Lean.ofReduceBool`).
   - **Kill gate:** if either fault is *accepted*, any "multi-kernel"/`[]` claim from that run is blocked. If nanoda or leanexport is missing, the fault reports SKIP and never counts as PASS.
3. **I3 — satisfiable-hypothesis witness.**
   - *Change:* every locked theorem with hypotheses carries a checked `example` that instantiates them all with literals. This is ChatSnap's "inhabited witness" rule, and XL's bundle lacks it.
   - Add planted fault `contradictory_hyps` (`(h : n + 1 = 0)`), expected to report VACUOUS_HYPOTHESES.
   - **Kill gate:** a locked theorem with no witness gives verify RC ≠ 0. If the planted fault is not caught, roll I3 back to warn-only and log the failure in `verification/AUDIT_LOG.md`.

*Rejected for adoption:* the 50/50 full/amnesia split and the 200k "character cliff". Both are observational, confounded and n-limited (18 stops), so they have no falsifiable kill gate within the scope of this study.
