# Blinded Pre-Publication Peer Review Verbatim Critiques — `hbri-platos-key` (R1)

- **Audit ID:** `AUDIT-HBRI-PAPER-R1`
- **Date (UTC):** `2026-12-05T21:06Z`
- **Target Commit:** `$HOME/Projects/expedition/publish/hbri-platos-key/` (`8d4fd93dc0e8c1b6cdb2c87ae6e0d3a21f8874fc`)
- **Blinded Prompt SHA-256:** `6461e2ce117aeab5c70f74149c1d5c0a090f7ecafe66c9b838e7a4ce2f9829da` (`6814 B`)
- **Panel A (`hermes` / `deepseek/deepseek-v4.1-flash-1017`, `rc=0`, `440.8s`) Log SHA-256:** `5f363181f8d137560dd7c2012dc774424fe7968945127ecaa42e3e51282b4d83` (`22189 B`)
- **Panel B (`vibe` / `mistral-large-4-0`, `rc=0`, `76.6s`, `35` RO effects) Raw JSON Log SHA-256:** `22b5a73ec6a0fb5741cdaa342192abb0da8cf6d5c498ea9a55f75d1170b7721c` (`323319 B`), Extracted Critique SHA-256: `5f1d9dd19768bc2fc677c1a6b57d61c8024b40b621d53cf26c868a35372e5b54` (`4415 B`)

---

## Panel A Verbatim Critique (`hermes`, `deepseek/deepseek-v4.1-flash-1017`)

````markdown
SCOPE. Read-only inspection of all 18 files: full text of the 16 small/medium files; 450-line slices of `lean/HBRIIntertwiner.lean` and `python/verify_hbri_exact_q.py` at every listed anchor; all 353 `#print axioms` lines; HBRICore sampled (header + Nat/Int/RatQ/list/matrix lemmas). No execution, no shell, no web. One >4 KB abstract line (`paper/main.tex:50`) was truncated by the read tool at the same byte in two reads; I did not treat that as a file defect.

1) SEVERITY COUNTS & VERDICT

P0: 0 | P1: 3 | P2: 13

VERDICT: FIX_REQUIRED

Bottom line: I found no false Lean theorem, no fabricated exact-Q number, and no leaked host path or secret. The exact-Q JSON is internally consistent with the code that generates it and with the Lean witnesses: T1 `0/4`, `2`, `98/625`, `50/313`; T2 `1/60`, `0/120`, `0/120`, `120/120`, `1/20`, `1/40`, `2/15`; T3 `0/21`, `0/5`, `16/21`, `11050.25`; T4 `8/145`, `3984/145`, `2`, `0`, `1`, `54`, `8/325`, `1081517/3570125`; T5 `1,1,1/2,1/4,0`, mean `11/20`. The release blockers are a wrong headline Top-1 range, two malformed BibTeX author fields, and a silent estimator substitution in the mKNN baseline.

2) DETAILED FINDINGS

P1-1  README.md:22 — false headline Top-1 range
  Quote: "best Top-1 `90.6%–100.0%`"
  The paper's own Table (`PAPER.md:70-75`; `paper/main.tex:158-163`) lists Best Top-1
  `32.3%` for `Gemma4 -> Qwen` and `28.1%` for `Inkling -> Qwen`. The claimed
  `90.6%–100.0%` is the range over only the four directions whose recipient is
  Gemma-4-E2B or Inkling-2-Mini (`90.6`, `91.7`, `95.8`, `100.0`). Over all six
  directions the range is `28.1%–100.0%`.
  Impact: the front-page summary overstates Top-1 performance for 2/6 pairs. `PAPER.md:77`
  and `main.tex:170` scope the range correctly; the README does not.
  Fix: "best Top-1 `90.6%–100.0%` into Gemma-4-E2B and Inkling-2-Mini
  (`28.1%–32.3%` into Qwen2.5-1.5B)".

P1-2  paper/references.bib:29 and :200 — malformed/incomplete author fields
  Quote: `author       = {Garcia, et al.},` and `author       = {Gekhman, et al.},`
  BibTeX does not treat the literal string "et al." as a special author marker; it
  parses it as a first name, producing a malformed list and dropping all coauthors.
  `README.md:40` advertises "references.bib # Complete BibTeX bibliography", which is
  contradicted by these two entries. `PAPER.md:180` also renders "Garcia, et al." and
  `PAPER.md:181` "Gekhman, et al.".
  Related, same file: `sharma2026ladybug` (:39) attributes a corporate blog to
  "Arun Sharma and {Ladybug Team}"; `buehler2026bytheirownmaking` (:61-64) uses a
  non-standard `alphaXiv` identifier `2611.shared-representations-scientific-discovery`
  in a `journal` field. These are unverifiable from the repo and should be confirmed
  against the source before publication.
  Fix: use BibTeX's `and others` (or full author lists); fix the Garcia title to match
  `PAPER.md:180`; verify the Ladybug authorship and the alphaXiv ID.

P1-3  python/verify_hbri_exact_q.py:2159-2163 — silent PCA-3 substitution in the mKNN arm
  Quote: `if mknn_l1 > mknn_l2:` ... `else:` ... `q_mknn = [s_pca3 * x for x in mat_vec_q(r_pca3, za_l2_vec)]`
  If the layer-1 mKNN overlap is not strictly greater than layer-2, the "mKNN" baseline
  silently becomes variance-PCA-3. No exception, no counter, no results field records
  the substitution. The module docstring (:6) claims "zero silent fallbacks", and the
  headline contrast is "mKNN `2/120`".
  Impact: latent, not triggered in the frozen 15-seed run (`mknn_selected_shallow_rate_q
  = 1`), but any seed/anchor change swaps the baseline with no failure. The baseline is
  not fail-closed and the "zero silent fallbacks" claim is false in general.
  Fix: `require_true(mknn_l1 > mknn_l2, "ERR_MKNN_LAYER_SELECTION", ...)`, or implement a
  genuine layer-2 mKNN path and report the per-seed branch in `benchmark_results.json`.

P2-1  paper/main.tex:217-219 vs lean/HBRIIntertwiner.lean:2827-2839 — CCA-equivalence boundary over-specified
  Quote (paper): "$T_{\HBRI} = T_{\CCA,r}$ identically whenever (i) ... (ii)
  $\ImSp(C_{\mathrm{obs}}^\top)$ is orthogonal to $\Ker(C_{\mathrm{obs}})\cap\ImSp(\tilde{Z}_A)$,
  and (iii) ..."
  The Lean signature has only `hReadProj`, `hReadData` (`PiReadB ZB = ZB`), and
  `hReadBasis` (`PiReadB PB = PB`); there is no hypothesis corresponding to (ii).
  Further, both `hbriOperator` and `ccaOperator` are called with the same `V_r` and
  `rhoInv` (:2838-2839), so the theorem proves assembly-level equality given a common
  truncation, not independent canonical-direction selection.
  Impact: the prose describes a boundary condition that is neither mechanised nor used,
  and the Lean theorem is narrower than "T_HBRI = T_CCA identically". The Python H16
  witness does check end-to-end `0`, but that is one 4×16 computation, not a proof.
  Fix: either drop (ii) from the prose or add it as a Lean hypothesis; state explicitly
  that the Lean result is conditional on a shared `CertifiedCanonicalSVD` of the common
  `C_white`, and that end-to-end selection is checked only in Suite T1.

P2-2  README.md:23 / paper/main.tex:50 vs lean/HBRIIntertwiner.lean:2160 — "MLP-Jacobian" formalisation over-credited
  Quote (README): Tier 1 Read-Observability `HBRI` ... "Certified in Lean `4.36.0` (`[]`)"
  The Lean has no derivative, no MLP, and no Jacobian. `OmegaB` is an abstract `QMat`;
  `structure IsReadProjectorOf (dB : Nat) (PiReadB OmegaB : QMat)` takes both the
  Gramian and its projector as inputs. No theorem constructs `PiReadB` from `OmegaB`,
  and none links `OmegaB` to `J_B^T J_B`.
  Impact: the abstract/README imply the Jacobian-Gramian construction is mechanised; it
  is mechanised only as an abstract read-observability operator. The Jacobian estimator
  exists only in Python (`estimate_read_gramian_from_mlp_q`).
  Fix: "Lean formalises the operator algebra for an abstract read-observability Gramian
  satisfying `IsReadProjectorOf`; the Jacobian estimation and the misspecified-Ω ablation
  are exact-Q/empirical."

P2-3  PAPER.md:123 vs lean/HBRIIntertwiner.lean:5831-5884 — conditional cycle lemmas presented as rank consequences
  Quote (paper): "When $r_{\mathrm{hub}} \ge r_{\mathrm{true}}$, hub-factored transport
  ... eliminates pairwise holonomy ..."
  `T3_cycle_ABA_faithful_zero_holonomy` assumes `hB_hub` (the B round trip fixes the hub
  coordinate) and `hA_rec`; `T3_arbitrary_cycle_zero_holonomy` assumes `hlegs` for every
  leg. Neither assumes `r_hub ≥ r_true` nor constructs the maps. They are conditional
  transitivity inductions. The genuine rank construction is
  `T3_isometric_subspace_roundtrip_zero_holonomy` (:5803-5825), plus the computed
  `6→4→6` witness.
  Impact: `paper/main.tex:278` says "conditional cocycle induction", which is honest;
  `PAPER.md:123` compresses three theorems into one rank-based claim.
  Fix: qualify `PAPER.md:123`: "for left-isometric legs, and conditionally for arbitrary
  cycles whose legs preserve the hub coordinate".

P2-4  python/verify_hbri_exact_q.py:3889 and python/benchmark_results.json:181 — stray "hankel" identifier
  Quote: `"T3_csr_ladybug_hankel_bridge": t3,`
  There is no Hankel matrix anywhere in the suite: the T3 construction uses Hadamard
  bases, CSR SpMM, and a gated MLP. The function is `run_suite_t3_csr_ladybug_bridge`
  (:2509), and `BENCHMARK_SUMMARY.md` never says "hankel".
  Impact: internal naming residue; suggests copy-paste from another project and makes the
  results key inconsistent with the paper's "CSR graph bridge" terminology.
  Fix: rename the key to `T3_csr_ladybug_bridge`, regenerate `benchmark_results.json` and
  `BENCHMARK_SUMMARY.md`, and update `SHA256SUMS`.

P2-5  README.md:22 and PAPER.md:27 — displayed-precision arithmetic does not close
  Quote: "mean `90.2%`"; the six table closures (`99.4, 97.6, 99.0, 95.9, 79.9, 69.8`)
  sum to `541.6`, mean `90.27`, which rounds to `90.3`, not `90.2`.
  Quote: "`41%` median ... or `73%` of the `55%` self-swap ceiling"; `41/55 = 74.5%`,
  while `0.73 × 55 = 40.15%`, which rounds to `40%`, not `41%`. At least one of the
  two displayed figures is inconsistent with the other.
  Impact: a reader cannot reproduce the summary statistics from the displayed table;
  the Plato's Key quotation is also internally inconsistent (main.tex:56 repeats it).
  Fix: report two decimals for the mean, and use the source's exact median/percentage
  pair rather than mixing rounded values.

P2-6  paper/main.tex:229 — false "all generative basis matrices deleted" claim
  Quote: "All generative basis matrices are explicitly deleted before any estimator executes"
  Only `p_true_b_internal` (`verify_hbri_exact_q.py:2104`) and `q_b_l2` (:2111) are
  deleted (plus `p_template_b`, :2110). `q_a_l2`, `q_a_l1`, `q_b_l1`, `r_mix_a`,
  `u_fact_a`, `u_fact_a_rot` remain bound. The estimators are pure functions that do not
  receive them, so there is no oracle leakage in practice, but the sentence is literally
  false.
  Impact: a reviewer checking `del` statements will find the claim overstated.
  Fix: "the recipient generative basis and template head are deleted; estimators receive
  only activation arrays and `Omega_hat`", or add explicit `del` for the remaining bases.

P2-7  PAPER.md:147 / paper/main.tex:323 — CSR `0/21` and dense `16/21` are different populations
  Quote: "with **`0/21`** unedited entity flips ... versus **`16/21`** flips for a dense
  `k=3` patch."
  The CSR `0/21` counts 5 unedited orgs + 8 cities + 8 dark entities
  (`verify_hbri_exact_q.py:2942-2946`). The dense `16/21` is measured on V24 entities
  3..23 after editing entities 0,1,2 (`:2894-2909`). The two 21-element sets are disjoint
  in kind.
  Impact: the juxtaposition implies a matched comparison that was not run. The Lean V24
  witness (`T2_csr_0_of_21_vs_dense_spillover_witness`) *is* matched (`0/21` vs `19/21`
  vs `21/21`) and should be the headline comparison.
  Fix: separate the two statements: "Lean V24, matched: 0/21 vs 19/21 vs 21/21. Python
  T3 graph, separate 21-entity population: 0/21 CSR vs 16/21 for a V24 dense patch."

P2-8  README.md:22 / paper/main.tex:171 — "4/6" LPW failures are not explained by the stated mechanism
  Quote: "on $4/6$ pairs involving \texttt{Qwen2.5-1.5B} ... even mismatched source layers
  recover $R^2 = 0.9014\text{--}0.9037$ once target covariance ... re-colours the projection."
  The LPW null values `0.9014` and `0.9037` occur only for `Gemma4 -> Qwen` and
  `Inkling -> Qwen` (`PAPER.md:70,72`). The two Qwen-donor pairs have LPW nulls
  `0.1255` and `0.1665` (`:71,73`), far below their `W_white` values. The stated cause
  therefore covers at most 2/6 pairs, not 4/6.
  Impact: either the count is wrong (likely 2/6) or the mechanism is misattributed; the
  abstract's "four of six" honesty claim is not reconciled with its own table.
  Fix: report the per-pair test statistic and the per-pair cause, or correct the count.

P2-9  README.md:37 — checksum manifest is 17 entries for 18 tracked files
  Quote: "SHA256SUMS # Sorted SHA-256 checksums for all tracked files"
  `SHA256SUMS` contains 17 lines; the 18th tracked file is `SHA256SUMS` itself, which
  cannot self-hash. `sha256sum -c SHA256SUMS` correctly covers the other 17.
  Impact: minor overclaim; a reader may expect an 18th line.
  Fix: "checksums for all other tracked files".

P2-10  paper/main.tex:154-165 — 11-column table with no width control (compile risk)
  Quote: `\begin{tabular}{@{}lrrrrrrrrrr@{}}`
  Table 3 (`tab:live_graft`) has a direction column plus ten numeric columns, many
  containing strings such as `8.98 / 6.66`, at 1-inch margins. There is no
  `\resizebox`, `tabularx`, or reduced `\tabcolsep`. This is a likely overfull hbox;
  it cannot be confirmed without running TeX, which this review did not do.
  Impact: margin overflow or clipped columns in the "publication-ready" manuscript.
  Fix: compile; if overfull, use `\resizebox{\textwidth}{!}{...}` or `\small` with
  `\setlength{\tabcolsep}{3pt}` and abbreviate the headers.

P2-11  paper/main.tex:88 / PAPER.md:159 — uncited "Tier 0 prior art" and missing CCA relatives
  Quote: "linear-probe XOR capacity bounds ($\le 1/2$ homogeneous on $\Q^2$, $\le 3/4$
  affine on $\Q^3$)" — listed under "Tier 0 (Classical and prior-art algebra)" with no
  citation. This is an elementary fact, but calling it prior art without a reference is
  a bibliographic gap; Minsky & Papert (1969) is the natural anchor.
  More substantively, HBRI is CCA after projecting onto a read subspace, yet the
  bibliography contains no generalized/metric-constrained CCA, reduced-rank regression,
  or sufficient-dimension-reduction reference. Only Hotelling (1936) is cited.
  Impact: the novelty boundary over CCA is under-argued; a reviewer may read HBRI as a
  standard constrained CCA variant.
  Fix: cite the XOR bound (or reclassify it as a Tier 1 witness), and add one paragraph
  positioning HBRI against generalized CCA / reduced-rank regression.

P2-12  README.md:13,45 — "353/353 theorems" headline includes 221 foundational lemmas
  Quote: "**`353/353` zero-axiom `[]` theorems**"
  `lean/HBRIIntertwiner.lean:59-1985` is `HBRICore`: constructive Nat, Grothendieck-pair
  Int, `RatQ`, and list/matrix algebra. `VerifyAxioms.lean:3` labels it "HBRICore
  (221/221 theorems)". The domain results are `59 + 43 + 30 = 132`.
  Impact: the headline count invites over-reading; the appendix discloses the split, but
  the front page does not.
  Fix: "132 domain theorems + 221 foundational lemmas (353/353 `[]`)".

P2-13  paper/main.tex:377 — "24/24 domain-valid" controls include three explicit tamper switches
  Quote: "rejecting all $24/24$ domain-valid negative controls"
  Three controls are triggered by `tamper_*` flags inside the code under test:
  `run_suite_t4_cocycle_holonomy(tamper_hub=True)` (`verify_hbri_exact_q.py:3470`),
  `compose_relations_spmm(..., tamper_spmm=True)` (:3487), and
  `sym_sqrt_exact_q(..., tamper_sqrt=True)` (:3492). They verify the detector's own
  seam, not a malformed domain input.
  Impact: "domain-valid" overstates; the paper's appendix does list them as "tamper",
  so this is a wording issue, not a hidden failure.
  Fix: label them "tamper-detection controls" or replace them with malformed inputs that
  exercise the same error path without a `tamper` flag.

Also noted, not counted separately:
  - `PAPER.md:126` / `main.tex:286`: "three non-coplanar 2D subspaces" is an oxymoron
    (a 2D subspace is a plane); say "three distinct, pairwise non-identical planes in Q^3".
  - SPDX headers appear in the Python files but not in `lean/HBRIIntertwiner.lean`,
    `lean/VerifyAxioms.lean`, or `lean/check_axioms_strict.py`; add
    `-- SPDX-License-Identifier: Apache-2.0` for release hygiene.
  - The CSR zero-spillover theorems are structural (copy-on-write leaves untouched rows
    untouched); the substantive content is the dense rank-1/ridge obstruction. The paper
    mostly says this, but the Tier 1 row could state it more plainly.

3) CLAIM-TO-ARTIFACT CROSS-CHECK

AREA                  CLAIM (SOURCE)                         IN-REPO EVIDENCE                         STATUS
Tier 0 algebra        Procrustes, s_LS=rho*s_PK, vN ceiling,  PAPER §2.1; bib entries for               PASS, except
                      whitened/ZCA/CCA/VecMap, Kalman-Moore,  Schoenemann/Hotelling/vonNeumann/         XOR bounds are
                      XOR bounds                              Kalman/Moore                             uncited (P2-11)
Live 3-arch           kappa64 9.51e5/83.0/137.9; 92.02%;       PAPER §2.2 and main.tex tables only;      PARTIAL: table
                      closure 69.8-99.4 (mean 90.2); KL       no scripts, seeds, raw data, or          internally
                      +17.8..+78.8; LPW 4/6; criterion 3       availability statement                   consistent, but
                                                                                                       README Top-1
                                                                                                       range wrong
                                                                                                       (P1-1) and 4/6
                                                                                                       mechanism gap
                                                                                                       (P2-8)
Lean HBRI (59)        T_HBRI=T_CCA under full read; 0 vs 4;   HBRIIntertwiner.lean:2827-4711;          PASS with scope
                      nuisance separation 2r=4; gauge;        VerifyAxioms.lean:227-285                caveats: shared
                      PK reduction                                                                     V_r/rhoInv,
                                                                                                       abstract Omega
                                                                                                       (P2-1, P2-2)
Lean CSR (43)         0/21 vs 19/21 vs 21/21; rank-1/ridge    HBRIIntertwiner.lean:5316-5731;          PASS
                      formula; 2-hop zero spillover           VerifyAxioms.lean:288-330
Lean Bottleneck (30)  universal kernel obstruction; 6-4-6     HBRIIntertwiner.lean:6349-6812;          PASS, with
                      defect 1/error 54; 8/325; projector      VerifyAxioms.lean:333-362                caveat that the
                      1081517/3570125                                                                  ABA/arbitrary
                                                                                                       cycles are
                                                                                                       conditional
                                                                                                       (P2-3); kernel
                                                                                                       result is
                                                                                                       rank-nullity
Exact-Q T1            residual 0; CCA diff 0; varPCA 4;        benchmark_results.json:142-157;           PASS
                      s_PK 2, s_LS 98/625, outlier 50/313;     test_hbri_exact_q.py:63-78
                      recall 1/0/0/1/1
T2                    2/120 (1/60); 0/120; 0/120; 120/120;     benchmark_results.json:158-180;           PASS, with
                      1/20, 1/40, 2/15; min phi ~2.147         test:80-95                               latent mKNN
                                                                                                       fallback (P1-3)
T3                    0/21, 0/5, 16/21; 3/3+3/3+3/3;           benchmark_results.json:181-217;           PASS, with
                      11050.25; 18x Zipf                       verify:2746-3003                         population
                                                                                                       caveat (P2-7)
T4                    8/145, 3984/145, 2, 0, 1, 54, 8/325,    benchmark_results.json:218-230;           PASS
                      1081517/3570125                          verify:3011-3225
T5                    1,1,1/2,1/4,0; mean 11/20; 1/2; 3/4      benchmark_results.json:231-252;           PASS
                                                               verify:3233-3325
Prior art             5 adjacent works; Tier 0/1/2 boundary   references.bib (23 entries)               PARTIAL:
                                                                                                       2 malformed
                                                                                                       author fields
                                                                                                       (P1-2);
                                                                                                       alphaXiv/
                                                                                                       Ladybug
                                                                                                       unverified;
                                                                                                       no generalized
                                                                                                       CCA/RRR
                                                                                                       (P2-11)
Public hygiene        no host paths/secrets; checksums;       host-path guard (verify:142-147,          PARTIAL:
                      Apache-2.0; no bare asserts; 24/24       3337-3340); SHA256SUMS; LICENSE;         SHA 17/18
                      controls                                test file (0 bare asserts)               (P2-9), no
                                                                                                       SPDX in Lean,
                                                                                                       no live-data
                                                                                                       statement,
                                                                                                       table-width
                                                                                                       risk (P2-10)

FINAL. The mathematical core is unusually well packaged: the exact-Q numbers I could check match the code and the JSON, the H16/6-4-6/V24/3-plane witnesses are genuine kernel computations, and the negative results are reported candidly. The three P1 items are localized and fixable: correct the README Top-1 range, fix the two BibTeX author fields, and make the mKNN baseline fail closed. After those, re-run `--check`, regenerate the summary/results, and update `SHA256SUMS`; then the release is defensible.

session_id: local-77eede38cb548c340a1c0706a39d47cbb82d91df0c962123919b55cffa1e1af3
````

---

## Panel B Verbatim Critique (`vibe`, `mistral-large-4-0`)

````markdown
All 18 files inspected read-only. Cross-checks complete: theorem names, counts (353 = 221+59+43+30), exact rationals (8/325, 1081517/3570125, 8/145, 3984/145, 98/625, 50/313, 313/25, 2/3 vs 71/180, 1/60, 120/120, 0/21 vs 19/21 & 21/21, 16/21, 11/20, 1/2 & 3/4, defect 1, error 54), 8 gates / 24 controls / 9 tests, SHA-256 chain (spec, verifier, payload), and 17-entry SHA256SUMS (= 18 files minus itself) are all internally consistent across README, PAPER.md, main.tex, BENCHMARK_SUMMARY.md, benchmark_results.json, the Lean slices, and the Python anchors.

---

## Peer Review: `hbri-platos-key`

### 1. Severity Counts & Verdict

`P0: 0 | P1: 1 | P2: 3` → **Verdict: `FIX_REQUIRED`** (one prior-art citation defect; no claim-fidelity or hygiene blockers found).

### 2. Detailed Findings

**P1 — Inaccurate classical citation venue (both artifacts repeat it).**
- `paper/references.bib` (`vonneumann1937trace`): `journal = {Tomsk University Review}, volume = {1}, pages = {286--300}`; `PAPER.md` References: "von Neumann, J. (1937). *Some Matrix-Inequalities and Metrization of Matric-Space*. Tomsk Univ. Review, 1, 286–300."
- Impact: the 1937 von Neumann matrix-inequality paper is canonically published in *Compositio Mathematica* 4, 286–300 (the page range matches that venue, not a "Tomsk University Review" vol. 1). This is a factual prior-art citation error in the Tier 0 anchor the paper leans on for the trace ceiling.
- Fix: change `journal` to `Compositio Mathematica`, `volume = {4}`, keep pages `286--300`, and update the matching `PAPER.md` reference line.

**P2 — BibTeX author fields use literal "et al."**
- `paper/references.bib`: `garcia2026hebbian` has `author = {Garcia, et al.}`; `insideout2025` has `author = {Gekhman, et al.}`. BibTeX will typeset "et al." literally as an author name. Fix: supply full author lists (or use `and others`, which plainnat renders as "et al.").

**P2 — Prose claim "0 forbidden numeric imports" vs. actual imports.**
- `paper/main.tex` Appendix: "0 forbidden numeric imports"; `python/verify_hbri_exact_q.py:53-54` imports `math` and `random`. The AST audit correctly counts forbidden *calls* (`math.pow`, `math.sqrt`, …) as 0, but the prose says "imports". Fix: reword to "0 forbidden numeric calls" or drop `math` if unused.

**P2 — Stale suite key name.**
- `python/benchmark_results.json` names the T3 suite `T3_csr_ladybug_hankel_bridge` ("hankel") while all prose (README/PAPER/main.tex/BENCHMARK_SUMMARY) calls it the CSR/Ladybug bridge. Cosmetic internal-key inconsistency; rename the key (and its consumer in `render_summary_md`) for consistency.

### 3. Claim-to-Artifact Cross-Check Table

| Claim family | Doc claim | Artifact evidence | Status |
| :--- | :--- | :--- | --- |
| Tier 0 prior art | Procrustes/CS shrinkage, vN ceiling, XOR ≤ 1/2, ≤ 3/4 | Cited classical works; T5 walls `1/2`, `3/4` in `benchmark_results.json` | Consistent (venue error P1 above) |
| Live 3-Arch diagnostics | 69.8–99.4% closure, +17.8..+78.8% KL, κ₆₄ = 9.51e5, honest 4/6 & criterion-3 failures | Prose-only, explicitly labeled "Live 3-Arch Diagnostic", clearly separated from in-repo exact-Q artifacts | Consistent, honestly bounded |
| Lean HBRI/CSR/Bottleneck | 353 = 221+59+43+30, `[]` axioms, names T1/T2/T3_* | `HBRIIntertwiner.lean` (6,814 lines) + `VerifyAxioms.lean` (353 `#print axioms`) + `check_axioms_strict.py` fail-closed gates; all spot-checked theorem names present | Consistent |
| Exact-Q Suites T1–T5 | 0 vs 4, 98/625 vs 2, 50/313, 120/120 vs ≤2/120, 0/21 vs 19/21 & 21/21, 16/21, 8/145, 3984/145, 8/325, 1081517/3570125, defect 1, error 54, ramp 11/20 | All match verbatim in `benchmark_results.json`, `BENCHMARK_SUMMARY.md`, `test_hbri_exact_q.py` expectations | Consistent |
| Prior-art citations | 23 bib entries, all `\citep` keys resolve; tier boundaries explicit | `references.bib` ↔ `main.tex` ↔ `PAPER.md` complete; only von Neumann venue wrong (P1) | 1 defect |
| Public hygiene | Apache-2.0 LICENSE + SPDX headers, no host paths/secrets, no bare asserts, SHA256SUMS 17 entries = 18 files − itself, hash chain spec/verifier/payload matches | Verified across all 18 files | Clean |

No P0 issues: no claim-to-proof mismatches, no hidden tautologies or silent fallbacks detected in the slices reviewed, and live GPU results are explicitly fenced off from the reproducible in-repo exact-Q artifacts.
````
