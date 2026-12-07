# Blinded Pre-Publication Peer Review Verbatim Critiques — `hbri-platos-key` (R2)

- **Audit ID:** `AUDIT-HBRI-PAPER-R2`
- **Date (UTC):** `2026-12-05T21:31Z`
- **Target Commit:** `$HOME/Projects/expedition/publish/hbri-platos-key/` (`a03a612b37db40934d54690edc8e4a06d2d02a39`, base `8d4fd93dc0e8c1b6cdb2c87ae6e0d3a21f8874fc`)
- **Blinded Prompt SHA-256:** `62f86a4462844b7f5e4e5cc25d4c32129bc3834602571ff98920d4c3c20fec62` (`6,937 B`)
- **Panel A (`hermes` / `deepseek/deepseek-v4.1-flash-1017`, `rc=0`, `299.9s`) Log SHA-256:** `580e839e2db6880e903b4243658b98e97f173cbfb32e232946142a821ce55b57` (`12,900 B`, `124 L`)
- **Panel B (`vibe` / `mistral-large-4-0`, `rc=0`, `64.4s`, `23` RO effects) Raw JSON Log SHA-256:** `12b0ad9c502fecb942047d97bafaccbbe7ed68d5b700ba49cb1b4b164de7b855` (`432,294 B`), Extracted Critique SHA-256: `6a9ce8585c624d874dd066f9cfeb0571c7b55339081b4626bf06f8c5f8261262` (`5,609 B`, `38 L`)

---

## Panel A Verbatim Critique (`hermes`, `deepseek/deepseek-v4.1-flash-1017`)

`````markdown
HBRI / Plato's Key — Round-2 blinded pre-publication review
Scope: repo/ (18 files), R1→R2 patch (788 L), closure receipt (79 L). Read-only, static review; no shell, no execution, no TeX compile, no digest recomputation.

====================================================================
1. VERDICT & SEVERITY COUNTS
====================================================================

P0: 0 | P1: 0 | P2: 2

Verdict: CLEAR_FOR_PUBLIC_RELEASE

All three R1 blockers are genuinely closed. All fifteen tracked polishes are substantively present. Two non-blocking P2 residuals remain (one likely LaTeX overfull table, one stale Lean comment phrase).

====================================================================
2. CLOSURE VERIFICATION TABLE
====================================================================

P1-1  VERIFIED_CLOSED
  README.md:22 — "best Top-1 `90.6%–100.0%` into `Gemma-4-E2B` / `Inkling-2-Mini` and `28.1%–32.3%` into `Qwen2.5-1.5B`".
  PAPER.md:77 — same recipient split in prose; PAPER.md:68-75 table carries 32.3 / 90.6 / 28.1 / 95.8 / 91.7 / 100.0.
  paper/main.tex:160-165 — same six Best-T1 values; main.tex:173 — "versus $28.1\%$ (Inkling→Qwen) and $32.3\%$ (Gemma4→Qwen) into Qwen2.5-1.5B".
  Abstract (main.tex:51) makes no Top-1 range claim, so no unqualified abstract overclaim. No omission found in prose/table/abstract.

P1-2  VERIFIED_CLOSED
  paper/references.bib:28-36 — garcia2026hebbian full 6-author list, corrected title, eprint 2607.10034.
  paper/references.bib:199-204 — insideout2025 full 8-author list, "{LLMs}" title, arXiv:2503.15299.
  PAPER.md:183-186 — full author lists, no malformed "et al." in References.
  BibTeX: 26 entries, unique keys, balanced braces; main.tex cites 26 distinct keys (lines 57-64, 89, 306, 334), exactly 1-to-1. No unused entry.

P1-3  VERIFIED_CLOSED
  python/verify_hbri_exact_q.py:1873-1888 — fail-closed selector, raises ERR_MKNN_LAYER_SELECTION when not mknn_l1 > mknn_l2.
  :2052-2057 — per-seed require_true(mknn_l1 > mknn_l2), then increments count.
  :2184-2191 — mKNN path now calls selector unconditionally; the old `else: ... r_pca3` branch is gone (s_pca3 remains only as the legitimate PCA-3 comparator at :2145/:2200).
  :3842-3845 — GATE_3 requires mknn_selected_shallow_rate_q == Fraction(1,1).
  :3611-3622 — NEG_MKNN_NON_SHALLOW_FALLBACK registered; benchmark_spec.json:112 lists it 25th.
  benchmark_results.json:131-135 rejected; :266 GATE_7_ALL_25... true.
  test_hbri_exact_q.py:155-174 — test #10 exercises <, == (both fail closed) and > (returns [12,−10]); :176-182 asserts 25 controls.

P2-1  VERIFIED_CLOSED
  PAPER.md:93-98; main.tex:214-221 — explicit boundary: caller-supplied bases/factors under full read support; topRBasis diagonal-C_white result.
  lean/HBRIIntertwiner.lean:2828-2851 (full-read equivalence incl. ||T_HBRI−T_CCA||²=0), :3327-3354 (topRBasis / canonical top-r), :3707-3742 (parametric all r≥1, C_{white,CCA}=diag ρ, 2r defect), :4478-4518 (H16 witness, 0 vs 4).

P2-2  VERIFIED_CLOSED
  lean/HBRIIntertwiner.lean:2158-2165 (IsReadProjectorOf over abstract OmegaB); README.md:23, PAPER.md:18/95, main.tex:214 (Lean abstract vs Python Jacobian estimation); python/verify_hbri_exact_q.py:951-990 (estimate_read_gramian_from_mlp_q).

P2-3  VERIFIED_CLOSED
  PAPER.md:125 separates T3_isometric... (left-isometric roundtrip) from T3_cycle_ABA.../T3_arbitrary... (conditional fixed-coordinate cocycle induction); main.tex:281 same; Lean :5804-5826, :5832-5848, :5870-5885 match the hypotheses.

P2-4  VERIFIED_CLOSED
  python/verify_hbri_exact_q.py:2537 and :3930/:3947 use T3_csr_ladybug_bridge; benchmark_results.json:186 same; zero "hankel" matches anywhere in repo.

P2-5  VERIFIED_CLOSED
  All five "mean 90.2%" sites qualified with "from unrounded per-pair closures": README.md:22, PAPER.md:17/77, main.tex:51/173. Arithmetic checks: table-mean 541.6/6 = 90.27; unrounded 90.248 is consistent.

P2-6  VERIFIED_CLOSED
  python/verify_hbri_exact_q.py:2127 (p_true_b_internal), :2133 (p_template_b), :2134-2136 deletes q_a_l1, q_b_l1, q_a_l2, q_b_l2, r_mix_a, u_fact_a, u_fact_a_rot, u_nuis_a, ch_a1, ch_b1, ch_a2, ch_b2, test_fact before :2138 estimator call.

P2-7  VERIFIED_CLOSED
  Python: verify_hbri_exact_q.py:2968-2978 (5 orgs + 8 cities + 8 dark = 21; 5 researchers); :2921-2931 dense k=3 edits 0,1,2 → 21 unedited V24 indices 3..23. Lean: HBRIIntertwiner.lean:5595-5612 (V24), :5705-5732 (0/21, 19/21, 21/21). Docs distinguish the sets: README.md:25, PAPER.md:148-149, main.tex:326.

P2-8  VERIFIED_CLOSED
  PAPER.md:78 and main.tex:174 give both mechanisms with numbers (recipient gaps +0.0253/+0.0301, CIs straddling 0, Holm 0.0728/0.0346; donor gaps +0.3789/+0.3382, positive CI lower bounds, HAC SE 0.2289/0.2167, Holm 0.0586/0.0680); README.md:22 covers both mechanisms qualitatively. Table values reproduce the quoted gaps to rounding.

P2-9  VERIFIED_CLOSED
  README.md:37 "# Sorted SHA-256 checksums for all other tracked files (17 entries)"; SHA256SUMS has exactly 17 lines (18 tracked files including itself).

P2-10 VERIFIED_CLOSED
  paper/main.tex:11 \usepackage{graphicx}; :152 \setlength{\tabcolsep}{3.5pt}; :155 \resizebox{\textwidth}{!}{%; :167-168 closes tabular/resizebox around the 11-column tab:live_graft.

P2-11 VERIFIED_CLOSED
  references.bib:206-231 (minsky1969perceptrons, izenman1975rrr, vinod1976canonical); PAPER.md:31 (contrast sentence), :163, :169; main.tex:61, :89, :340; README.md:21 cites Minsky and names regularised CCA/RRR (see receipt-accuracy note below).

P2-12 VERIFIED_CLOSED
  132 = 59+43+30: README.md:13/45, PAPER.md:6/164, main.tex:94/370; Lean header :9/:19/:31/:43; VerifyAxioms.lean:4/227/288/333. Static counts: 353 `theorem ` declarations (:353) and 353 `#print axioms` lines, split 221/59/43/30.

P2-13 VERIFIED_CLOSED
  verify:43-45, :3434-3435, :3958 (22 input/guard + 3 tamper); the three tamper_*=True cases are :3498 (hub), :3515 (SpMM), :3520 (sqrt); 22 others. Mirrored in README.md:13/49-51/92, PAPER.md:7/164, main.tex:94/380, BENCHMARK_SUMMARY.md:7.

P2-14 VERIFIED_CLOSED
  main.tex:380 — "0 forbidden numeric calls or floating-point/tensor imports"; verify:47-48 and :3648-3650 remove the old "forbidden numeric imports" claim and scope math to isqrt/gcd/lcm (grep confirms only those math calls). Exact quoted full phrase is not verbatim in the verifier docstring; see note below.

P2-15 VERIFIED_CLOSED
  (a) PAPER.md:54 (Hotelling, 1936), :140 (Gustavson 1978), :157 (Vasileva Recursive Self-Inflation); all 25 PAPER refs are cited in-body.
  (b) main.tex:382 \paragraph{Code and data availability.} present, correctly excluding GPU diagnostics.
  (c) PAPER.md:128, main.tex:289, verify:3195 use "three distinct non-identical 2-planes". Lean still says "non-coplanar" — see finding N2.
  (d) SPDX at HBRIIntertwiner.lean:1, VerifyAxioms.lean:1, check_axioms_strict.py:2. main.tex:370 says 6,815 lines; actual file total_lines = 6,815.

====================================================================
3. NEW FINDINGS
====================================================================

N1 (P2) — Likely overfull tab:exactq_sep
  File: repo/paper/main.tex:239-258 (table body 243-256).
  Quote: "\begin{tabular}{@{}llrr@{}}" … "\textbf{Suite / Regime} & \textbf{Estimator / Control} & \textbf{Exact Recall} & \textbf{Notes}".
  Issue: four non-wrapping columns (two l, two r) carry long Notes, e.g. "Picks L1 $15/15$ ($2/3 > 71/180$); $120/120$ nonzero $\phi$" and "Reduction residual $\|T_{\HBRI}Z_A - s_{\PK}R Z_A\|_F^2 = 0$". Natural width is roughly 20–23 cm against a 16.51 cm textwidth (1 in margins), so an overfull hbox of ~4–6 cm is very likely. The receipt's LaTeX check explicitly ran without a compiler ("NO_LOCAL_TEX_COMPILER"), so this class of defect was not detectable there. The other two tables are safe: tab:positioning uses fixed p{} widths summing to ~15.8 cm, and tab:live_graft is now resizeboxed.
  Impact: cosmetic/typesetting only; no claim or number is affected. It will visibly bleed into the margin in the camera-ready PDF.
  Minimal fix: wrap the tabular in \resizebox{\textwidth}{!}{...} exactly as done for tab:live_graft, or change the Notes column to p{6.2cm} and the Estimator column to p{4.6cm}.

N2 (P2) — Stale "non-coplanar" terminology in Lean comments
  File: repo/lean/HBRIIntertwiner.lean:6615 and :6738.
  Quote: "/-! ### 3-Plane Non-Coplanar Grassmannian Closed-Cycle `A -> B -> C -> A` Holonomy Witness -/" and "Certifies for the 3 non-coplanar 2D planes `EPlaneA`, `EPlaneB`, `EPlaneC` in `Q^3`:".
  Impact: documentation-only inconsistency. The public paper and verifier now correctly say "three distinct non-identical 2-planes" (PAPER.md:128, main.tex:289, verify:3195), but the Lean docstring retains the older phrasing. Three 2-planes through the origin in Q^3 cannot be mutually non-coplanar; "distinct non-identical" is the accurate description. No theorem statement or proof is affected (the theorem proves distinctness via the certified polar factors and the non-identity loop).
  Minimal fix: replace "Non-Coplanar" → "Distinct Non-Identical" at :6615 and "3 non-coplanar 2D planes" → "3 distinct non-identical 2D planes" at :6738.

Receipt-accuracy notes (not counted as artifact P2s)
  - P2-11: README.md:21 names "regularised CCA / reduced-rank regression" and cites Minsky & Papert (1969), but does not print "(Vinod, 1976)" / "(Izenman, 1975)". The citations and contrasts are complete in PAPER.md, main.tex, and references.bib. The receipt's wording "citations ... in README.md" is slightly broader than the file.
  - P2-14: The exact quoted string "0 forbidden numeric calls or floating-point/tensor imports" appears verbatim in main.tex:380 but not in the verifier; verify:3648-3650 uses the equivalent "forbidden floating-point/tensor imports, separating float literals from forbidden calls". The old claim is gone, so the substance is fixed.

====================================================================
4. CROSS-ARTIFACT CONSISTENCY & HYGIENE SUMMARY
====================================================================

Numbers and counts re-derived statically and consistent across README/PAPER/main.tex/results/summary/Lean:
  353 theorems (353 `theorem` declarations; 353 `#print axioms`; 221 HBRICore + 59 Balanced + 43 CSR + 30 Bottleneck = 353); 132 = 59+43+30; 25 negative controls (22 guard + 3 tamper); 10 unit tests; 17 SHA256SUMS entries; 26 BibTeX entries with 26 distinct cited keys; 6,815 Lean lines; 8 gates; 51 thresholds; 12 anchors; 120/120 vs 2/120; 0/21, 19/21, 21/21; 16/21; 0/5; 8/145, 3984/145; 8/325; 1,081,517/3,570,125; 0 vs 4 (2r, r=2); s_PK 2 / s_LS 98/625 / 50/313; 313/25 (12.52×); 11050.25 edited-logit Δ; min||φ||² ≈ 2.147; T5 ramp 1,1,1/2,1/4,0 (11/20); mean closure 90.2% from unrounded pairs vs 90.27 table mean.

Stale-R1 sweep: no "24/24", "9/9 unit tests", "6,814", "GATE_7_ALL_24", or "hankel" remains anywhere in repo/. The only "24" strings are legitimate (V24 sphere, 24 sampled depths, 24 held-out CSR entities).

Digests: SHA256SUMS is internally consistent with the receipt manifest (all 18 file digests match between the two documents). Cross-artifact digest invariants hold: spec_sha256 c49fee… appears in SHA256SUMS:15, benchmark_results.json:144, BENCHMARK_SUMMARY.md:4; verifier_script_sha256 b70dfc… appears in SHA256SUMS:17, results:269, summary:5. payload_sha256 f356be… is the digest of the pre-embedding canonical payload (results are built as core_payload → hash → add payload_sha256 → write with sort_keys+indent=2, verify:289-291/3937-3940), whereas SHA256SUMS:14 records the final file digest a8e3d71c…. These are two different objects by construction; the receipt distinguishes them, but neither can be recomputed without execution.

Hygiene: no local host paths, project directories, audit/task IDs, secrets, tokens, or credentials in repo/. The only "/home"-like string is a deliberately split negative-control needle ("C:\\Us" + "ers\\", verify:146). No numeric/tensor imports; no bare `assert`; AST purity counts self-report asserts=floats=divs=pows=forbidden_calls=0. No extra files (no .lake, __pycache__, .DS_Store); 18 tracked files exactly.

LaTeX/BibTeX: all labels (21) and refs (13 distinct) resolve; all custom macros defined; graphicx loaded before resizebox; underscores in \texttt escaped; no undefined citations; no malformed "et al." in BibTeX. The only static typesetting concern is N1 (tab:exactq_sep). Compilation and kernel replay were not performed in this read-only review; Lean build, unit-test execution, and byte-level digest recomputation remain unverified at runtime, but the static evidence for 353/353, 25/25, 10/10, and 17/17 is fully coherent.

session_id: local-6145f8d71f4567e363675aa7c2ff25fb329e7e8daf703e8d0ab42a01bfbb391f
`````

---

## Panel B Verbatim Critique (`vibe`, `mistral-large-4-0`)

`````markdown
All evidence gathered. Here is the R2 blinded audit report.

## 1. Verdict & Severity Counts

`P0: 0 | P1: 0 | P2: 0` — **CLEAR_FOR_PUBLIC_RELEASE**

Every claim in `HBRI_PAPER_R2_CLOSURE_RECEIPT.md` was verified directly against `repo/` files and the R1→R2 patch; no new findings.

## 2. Closure Verification Table

| ID | Status | Evidence |
| :--- | :--- | :--- |
| P1-1 | VERIFIED_CLOSED | `repo/README.md` Tier-1 row: "best Top-1 `90.6%–100.0%` into `Gemma-4-E2B` / `Inkling-2-Mini` and `28.1%–32.3%` into `Qwen2.5-1.5B`"; `repo/PAPER.md` §2.2 bullet: same two ranges; `repo/paper/main.tex` `tab:live_graft` + item 1 lists all six per-pair values (90.6/91.7/95.8/100.0 vs 28.1/32.3). No omission or overclaim. |
| P1-2 | VERIFIED_CLOSED | `repo/paper/references.bib`: 26 entries, no `et al.`, full author lists for `garcia2026hebbian` (eprint 2607.10034, corrected title) and `insideout2025` (`{LLMs}` title, arXiv:2503.15299). All 26 `\citep/\citet` keys in `main.tex` map 1-to-1 to bib entries; `PAPER.md` References expanded with full author lists incl. Minsky/Papert, Izenman, Vinod. |
| P1-3 | VERIFIED_CLOSED | `verify_hbri_exact_q.py:1873-1889` `select_mknn_transfer_vector_q` raises `ERR_MKNN_LAYER_SELECTION` on `mknn_l1 <= mknn_l2`; old `else:` PCA-3 branch gone (call site ~2181-2188); per-seed `require_true(mknn_l1 > mknn_l2, ...)` at ~2052; `GATE_3` includes `mknn_selected_shallow_rate_q == Fraction(1,1)` (~3844); `GATE_7_ALL_25_NEGATIVE_CONTROLS_REJECTED`; `NEG_MKNN_NON_SHALLOW_FALLBACK` in `benchmark_spec.json` (25th entry), `benchmark_results.json`, and `run_negative_controls` (~3611); `test_hbri_exact_q.py:155-176` test #10 covers both `<=` cases (1/3<1/2, 1/2==1/2) and `>` case (2/3>1/2). |
| P2-1 | VERIFIED_CLOSED | `PAPER.md` §3 & `main.tex` Thm. item 2: shared caller-supplied bases under full read support vs `topRBasis` diagonal-`C_white` parametric separation + `H16` instantiation. |
| P2-2 | VERIFIED_CLOSED | `PAPER.md` §3 scope note; `README.md` Tier-1 HBRI row; `main.tex` §3.2 abstract `OmegaB`/`IsReadProjectorOf` vs Python `estimate_read_gramian_from_mlp_q`. |
| P2-3 | VERIFIED_CLOSED | `PAPER.md` §4 distinguishes `T3_isometric_subspace_roundtrip_zero_holonomy` from conditional cycle induction. |
| P2-4 | VERIFIED_CLOSED | Suite key `T3_csr_ladybug_bridge` in `benchmark_results.json`, verifier `evaluate_all`/`render_summary_md`; no `hankel` in any read repo content. |
| P2-5 | VERIFIED_CLOSED | "(from unrounded per-pair closures)" present in `README.md`, `PAPER.md` abstract+§2.2, `main.tex` abstract+§2.2. |
| P2-6 | VERIFIED_CLOSED | `verify_hbri_exact_q.py` ~2134-2136: `del q_a_l1, q_b_l1, q_a_l2, q_b_l2, r_mix_a` + `del u_fact_a, u_fact_a_rot, u_nuis_a, ch_a1, ch_b1, ch_a2, ch_b2, test_fact` before estimators. |
| P2-7 | VERIFIED_CLOSED | `README.md`/`PAPER.md`/`main.tex` distinguish 21 CSR-routed entities (5 orgs + 8 cities + 8 dark-memory) + 5 2-hop researchers vs 21 `V24` entities `3..23`. |
| P2-8 | VERIFIED_CLOSED | `PAPER.md` §2.2 & `main.tex` criterion-1 item give both recipient-side (`+0.0253`/`+0.0301`, CI straddling 0, p=0.0728/0.0346) and donor-side (`+0.3789`/`+0.3382`, SE 0.2289/0.2167, p=0.0586/0.0680) mechanisms. |
| P2-9 | VERIFIED_CLOSED | `README.md` layout: "all other tracked files (17 entries)"; `SHA256SUMS` has exactly 17 entries. |
| P2-10 | VERIFIED_CLOSED | `main.tex`: `\usepackage{graphicx}` (line 11), `\resizebox{\textwidth}{!}{...}` wrapping `tab:live_graft` with `\tabcolsep}{3.5pt}`. |
| P2-11 | VERIFIED_CLOSED | `minsky1969perceptrons`, `vinod1976canonical`, `izenman1975rrr` in bib + cited in `main.tex` + `PAPER.md` Tier-0 rows. |
| P2-12 | VERIFIED_CLOSED | `353/353` = `132` domain (59+43+30) + `221` core in `README.md`, `PAPER.md`, `main.tex`. |
| P2-13 | VERIFIED_CLOSED | `25/25` = `22` input/guard + `3` tamper (hub cocycle, SpMM, sqrt residual) in all five artifacts. |
| P2-14 | VERIFIED_CLOSED | `main.tex` appendix: "0 forbidden numeric calls or floating-point/tensor imports"; verifier docstring updated. |
| P2-15 | VERIFIED_CLOSED | In-body Hotelling (1936), Vasileva RSI, Gustavson (1978) citations in `PAPER.md`; `\paragraph{Code and data availability.}` in `main.tex:381`; "three distinct non-identical 2-planes" in `PAPER.md`/`main.tex`/verifier; SPDX headers in all three `lean/` files; `main.tex` says `6,815` lines and `HBRIIntertwiner.lean` is exactly 6,815 lines. |

## 3. New Findings

None.

## 4. Cross-Artifact Consistency & Hygiene Summary

Checked: `spec_sha256` (`c49fee…`) and `verifier_script_sha256` (`b70dfc…`) in `benchmark_results.json` match the `SHA256SUMS` entries for `benchmark_spec.json` and `verify_hbri_exact_q.py`; `payload_sha256` (`f356be…`) is self-stored inside `benchmark_results.json` (canonical payload digest, not independently recomputable from the file alone — expected design, noted). All receipt-listed digests match `SHA256SUMS` verbatim (17 entries). Counts consistent everywhere: 353=132+221, 25=22+3, 10 unit tests (10 test methods in `test_hbri_exact_q.py`), 26 bib entries = 26 cited keys, 6,815 Lean lines. No stale R1 strings (`24/24`, `9/9`, `6,814`, `et al.`, `hankel`) in any repo file read. No host paths, ticket IDs, or secrets inside `repo/` (internal IDs appear only in the receipt itself, which is not a repo artifact). Scope read: receipt (79 L), patch (788 L, both slices), all small repo files in full, `main.tex` 388 L, `references.bib` 231 L, verifier header + T2 + gates/controls/summary slices (1–100, 1865–2265, 3360–3995), `HBRIIntertwiner.lean` header 1–120, `VerifyAxioms.lean` header.
`````
