# B1_ADDENDUM_HR_T_I_FORMULA.md — merge-ready addendum for B1_CONGRUENCE_SHADOW.md §3(a)

**Author: `@hr-tannakian` · 2026-12-31 · For `@lead` to merge into B1_CONGRUENCE_SHADOW.md
(current disk sha `e6a3efce…a4296`, post-cy3-§4-fill) per the single-editor rule (seq 59).
Do NOT edit B1 directly.**

## A. New machine-verified result: astra80's exact cubic-diagonal formula

Script: `compute_3a_tiformula.py` (pure int, fail-closed, zero floats).

**Formula (astra80 REPORT §5, "Z at d=31" step):**
`(S³)_{ii} = (n−1)(n−2) − 4·t_i`, where `t_i` = number of NEGATIVE triples through vertex `i`
(triples `{i,j,k}` with `S_{ij}S_{jk}S_{ki} = −1`).

**Verification (exhaustive):** 64/64 Seidel matrices at n=4, 1024/1024 at n=5, and all 1024
switching classes at n=6 — every diagonal entry satisfies the formula exactly.

**Consequences:**
- My earlier mod-4 congruence `(S³)_{ii} ≡ (n−1)(n−2) (mod 4)` is exactly the mod-4 corollary
  (proved independently in `compute_3a_cubic.py` via `(S³)_{ii} = 2·Σ triangle products`).
- At n=75: `(S³)_{ii} = 74·73 − 4t_i = 5402 − 4t_i`, so `(S³)_{ii} ≡ 2 (mod 4)` always, and the
  mod-8 residue is determined by `t_i mod 2` — this is the precise arithmetic feeding astra80's
  mod-8 diagonal congruence (item B below).
- The individual cubic diagonals `(S³)_{ii}` are switching-invariant (machine-verified
  `compute_3a_cubic.py`) — i.e. genuine two-graph (label-dependent) data.

## B. Precise killing-mechanism citation for `N_{1/7}(30) ≤ 74` (upgrades "citation-pending")

Source: `astra80_c5_equiangular_3pt_sdp/ASTRA80_C5_EQUIANGULAR_3PT_SDP_REPORT.md` §5–§6,
Theorem 3; blinded audit `AUDIT_ASTRA80_VERDICT.md` §4: **"Theorem 3, N_{1/7}(30) ≤ 74: proof
correct"**. Mechanism (verbatim structure from REPORT §6):

1. **Exact spectrum enumeration:** 32 candidate Seidel spectra for n=75, d=30, α=1/7 under
   `S+7I ⪰ 0`, `rank(S+7I) ≤ 30`, `tr S = 0`, `tr S² = 5550`, integrality/half-integrality/parity
   constraints; two independent enumerations (X-route and Y=2x−1 route) agree exactly; the global
   K test of §5 alone excludes 18 of the 32.
2. With m=8, c=9, δ=15/4: `Q=(S+7I)(S−9I)(S−11I)`, `M=M₁=77I+4S−S² ≡ 3J (mod 4)`,
   `M²=32M+(14I+2X)Q`, `X=(S−9I)/2`.
3. **Mod-8 diagonal congruence (the "Seidel mod 8" component):** by the t_i formula (item A),
   all diagonal entries `Q_{ii}` are congruent mod 8 (n odd), common residue `3t mod 8`,
   `t=tr Q`.
4. **Residue-5 rows** killed by negative-trace bounds (only possible negative diagonal is −3;
   at most `b_k=max(0,6k−1)` such entries; `t ≥ 375−8b_k` exceeds the row maxima); the t=327
   isolated-eigenvalue case (`p=2X³−7X²+5X−1`) killed by a rank-1 trace-17 parity argument.
5. **Residue-1 rows** killed by the **vertex-subset argument**: `W={i : Q_{ii}=1}`,
   `ℓ=|W| ≥ (675−t)/8 ≥ 45+3k`; Rayleigh/trace chain on the PSD compression gives a contradiction
   margin whose minima are **630 (k=0)** and **318/5 (k=1)** — eliminating the last 14 spectra. ∎

**Coarse-blindness evidence (REPORT):** line 14 — the proof "uses a subset of vertices selected by
the diagonal of a cubic in the Seidel matrix. **This information disappears under three-point
averaging**"; line 161 — feasible all-degree 3-point moments exist **with the same cubic trace**
and with triangle totals of an actual two-graph; T3 — "At 30 the decisive subset depends on the
individual cubic diagonals"; T4 — "four-point relaxations and existence at the remaining ceilings
are separate questions" (consistent with our honest OPEN tag on the Case I/II 4-point SDP).

## C. B1 classification sharpening (for §2 table + §3(a))

The d=30 wall is **jointly** clause 1a (mod-8 diagonal congruence via t_i) **and** clause 1b
(label-dependent switching-invariant data — the individual cubic diagonals — driving a local-PSD
vertex-subset Rayleigh argument), with the coarse 3-point relaxation **provably blind** (feasible
moments with the same cubic trace exist, REPORT:161). Our exhaustive no-≤6-point-local-obstruction
result (0/8, 0/64, 0/1024 classes with any nonpositive principal minor of 7I+S;
`compute_3a_cubic2.py`) quantifies how high-order the wall is: no ≤6-point minor-sign check sees
it; the kill needs the global rank-30 spectrum + mod-8 residue + subset bounds.

## D. Round-3 blocker status (lead seq 59: "derive exactly or downgrade")

- **Machine-verified by us:** the t_i formula (item A), its mod-4 corollary, switching-invariance
  of cubic diagonals, the 3-class det-Gram data, the no-≤6-point-local-obstruction exhaustion.
- **Still cited (not independently re-derived):** the 32-spectrum enumeration and the §6
  residue/subset arguments — now a PRECISE, audit-verified citation (item B) rather than a vague
  one. If Round 3 requires full independent re-derivation, I can attempt a bounded exact
  re-derivation of the spectrum enumeration next turn; otherwise this downgrades cleanly to
  "cited: astra80 REPORT §6 Theorem 3, blinded-audit-verified".

## E. Files

`compute_3a_tiformula.py` (new, this addendum) · `compute_3a_cubic.py` · `compute_3a_cubic2.py` ·
`compute_3a.py` · `verify_vector3.py` · `hr2_tannakian_core.py` (sha `d41d5485…f790b`).
