# Full Report: `Foundation-0/math0` PR #270 New Commit `3fe0448` ("Why-Peel: Cliff Theorem and Unlocks") + Live Check of PR #211

**Date (UTC):** 2026-12-20 | **Mode:** strictly read-only on GitHub (no comments/pushes/merges) | **Archive:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr211_270/pr270_latest/`

## 1. Live Portal State

### PR #270 (`@zero-aska`, branch `study/cross-field-bridges`, title "Which math0 results carry over to other fields?")
- **Head SHA:** `3fe04486b04baf7a8e4eb658ae4626021093b06f` (`2026-12-20T01:00:33Z`), one new commit strictly after baseline `2d8d9702b44dcf11b9d1fed1482467cdeee26e38`.
- **New commit delta:** `+1,111 / -18` across `10` files (`AUDIT_LOG.md`, `FUTURE_BACK_UNLOCKS.md`, `PEELING.md`, `README.md`, `SHA256SUMS`, `WHY_PEEL_AND_UNLOCKS.md`, `portals.json`, `probes/probe_peel_cliff.py`, `verification/AUDIT_LOG_007.md`, `verification/checks/check_007_cliff.py`).
- **Comments/reviews:** 0 PR comments, 0 reviews; PR remains draft.
- **Files read in full:** `WHY_PEEL_AND_UNLOCKS.md` (137 lines), `FUTURE_BACK_UNLOCKS.md` (29), `probe_peel_cliff.py` (244), `check_007_cliff.py` (548), `verification/AUDIT_LOG_007.md` (77), plus full diffs of `PEELING.md`, `README.md`, `AUDIT_LOG.md`, `portals.json`, `SHA256SUMS`. No skimming.

### PR #211 (`@abu-aska`, title "Frontier atlas after the December 2026 proofs; Erdős 373, Artin's primitive roots and Pillai by composition")
- **Live head:** `87d4800f28329d922d7a00603f797c0fae00d805`, unchanged from our prior baseline (`9` commits, `35` files). **No new commits** since `87d4800f`; 0 PR comments.
- Prior `#211` full excavation and verification (17/17 `ladder.py` checks, upstream signature audit, Law-4 prior-art findings) remain current; `COMMENT_PR211.md` is updated from that baseline.

## 2. What Commit `3fe0448` Claims

1. **Cliff theorem (new, hand proof, all `R >= 2, m >= 2`):**
   $$\mu(m^{R+1}+1, R) < m^R,$$
   with `n = mt + 1`, `t = m^R`, `X = m^{R+1}`. Five-step counting proof: window slicing forces every coordinate of the generator to be a unit (`c=(1,a_1,...,a_R)`); box classes at most `m` points with tight gap pattern; full classes supply at least `(m-1)(t^R-(m-1)n^{R-1})` pairs; pair count `∏(t-|η_i|)` bounded using `-c = m(t·c)`; contradiction with
   $$m X^{R-1} \le (m-1)(X+1)^{R-1} + (X-m)^{R-1},$$
   false for `R >= 2`, equality at `R = 1`. It notes Hajós's theorem suggested where to look in step 4, and the proof does not use it.
2. **Left-neighbour theorem (rank two, new hand proof):**
   $$\mu(m^3-1, 2) = m^2 - 1 \quad (\forall m \ge 2),$$
   attained by `(1,m,m^2)` via base-`m` digit rotation modulo `m^3-1`; volume floor `⌊(m^3-1)^{2/3}⌋ = m^2-1`.
3. **Claim 3 (finite exact, unproved):** In rank two at `n = mq` with `2 <= q <= m^2`,
   $$\mu(mq,2) \ge q \iff q \le (m-1)m \ \text{or}\ q = m^2.$$
   Verified for `m=2,3,4,5`; kill test stated at `m=6` (a free `q ∈ 31..35` or a non-free `q <= 30`).
4. **Failed higher-rank prediction recorded:** guessed higher-rank rule `q <= (m-1)m^{R-1} or q=m^R` is false. Recorded free sets: `R=3,m=2: {2,4,8}`; `R=4,m=2: {2,4,8,16}`; `R=3,m=3: {2..12,14,15,18,27}`. Rank-three left neighbour misses volume bound: `5 < 7` at `n=15`, `22 < 26` at `n=80`.
5. **Updated portals:** `XFB-R1b` promoted to `verified` (cliff all `R>=2,m>=2`); new `XFB-R1c` ("Which q are free at n=mq") in `probing`; 18 portals total.
6. **New follow-up file `FUTURE_BACK_UNLOCKS.md`:** 9 questions with kill tests across R1–R5 and method.

## 3. Replay Receipts (Byte-Identical, 3-Mode R4)

Executed inside a temporary shallow fetch of `pull/270/head` (checkout removed after verification):
- `sha256sum -c SHA256SUMS`: **24/24 OK**.
- `probes/probe_peel_cliff.py` in `-I -B`, `-I -O -B`, `-I -B -W error`: **RC=0**, `PASS checks=799`, byte-identical stdout SHA-256 **`14220d7096e331155e25a0df3c139b5f7739ba6e3973c01a553904e17a6dafda`** (matches `AUDIT_LOG.md`).
- `verification/checks/check_007_cliff.py` in all 3 modes: **RC=0**, `PASS check_007_cliff: all checks passed, 6 controls rejected`, hash **`4fc003392851764e39f65f78cffecf741f4edee190c18d352d7f4d0ef074093b`** (matches `AUDIT_LOG_007.md`).

## 4. Independent Exact Verifier `verify_pr270_latest.py` (1,846 Checks)

- Exact `int`/`fractions.Fraction` only; AST audit: **0 bare asserts, 0 float literals, 0 float() calls**.
- 3-mode R4 parity: **RC=0**, byte-identical stdout, SHA-256 **`73c2c26292a1ca9a13aaec985a409ce8316c2cdc94f356847db47d9750a8f360`**, `ALL PASS total_checks=1846`, ~12.8 s/run.
- **A1 Cliff proof arithmetic:** 590 `(R,m)` pairs (`R=1..10`, `m=2..60`): exact identities `t^R = mX^{R-1}`, `(t-t/m)(t-1)^{R-1} = (m-1)(X-m)^{R-1}`, deficiency identity `needed-available = (m-1)D_X`, strict `D_X > 0` for `R>=2`, equality at `R=1`, range condition `(R-1)(m+1) < m^R`. **All sound.**
- **A2 Exact finite μ values:** independent bitmask existence engine certifies `μ(9,2)=3`, `μ(28,2)=8`, `μ(65,2)=14`, `μ(126,2)=23`, `μ(17,3)=7`, `μ(82,3)=25`, `μ(33,4)=11`, `μ(65,5)=26` (via existence at `μ` and non-existence at `μ+1`); confirms no code reaches `36` at `n=217` and none reaches `32` at `n=65`.
- **A3 Left-neighbour theorem:** volume identities for `m=2..1000`; digit rotation and generator distance `m^2-1` for `m=2..30`; exact `μ(m^3-1,2)=m^2-1` for `m=2..7` by independent search. **Sound.**
- **A4 Brand-new Claim 3 extended:** exact rule verified for `m=2,3,4,5` and **pushed to `m=6,7,8,9`** — rule `q <= (m-1)m or q=m^2` holds in every case. Free-set sizes: `2,6,12,20,30,42,56,72` for `m=2..9`; isolated point `q=m^2` always present; `AUDIT_LOG_007`'s `m=6` kill test clears (all `q<=30` free, `31..35` not free, `36` free). This is a genuine one-layer-deeper extension of the new commit's finite evidence.
- **A5 Higher-rank records & rank-3 left neighbour:** independently recomputed recorded free sets `R=3,m=2`, `R=4,m=2`, `R=3,m=3` (all exact match; guessed rule genuinely fails); exact `μ(15,3)=5` (bound `7`) and `μ(80,3)=22` (bound `26`).

## 5. Overlap Audit: Did New Commits Resolve/Overlap Q1–Q5?

| Our prior question | Status after `3fe0448` | Exact assessment / verifier section |
|---|---|---|
| **Q1 (Hessenberg + exponent split + torus drop)** | **Partially overlapped:** the torus-cliff conjecture `μ(m^{R+1}+1,R)<m^R` is now **proved for all `R>=2,m>=2`**. Our stronger structural findings are **not** in the commit: lower-Hessenberg `M_m^{(R)}` has `det=(m^{R+1}+1)^R`, `λ_∞=m^R`, **zero Hajós columns**, cyclic quotient `C_{(m^{R+1}+1)^R}`, giving `D_{m^R}(C_{(m^{R+1}+1)^R})=R+2`. For `R>=2` this lattice is rejected by torus `C_{m^{R+1}+1}^R` because of **group exponent** (`n^R` vs `n`), not absence of near-columns; at `R=1` it embeds because `n^1=n`. Our `m=2` pigeonhole `R+1<2^R` and even-`R` divisor ceiling remain complementary. Verifier B1 confirms all 13 selected pairs; new cliff proof is fully consistent with the Hessenberg result. |
| **Q2 (Graver basis on `[-2,2]^2\{0}`)** | **Not resolved by new commit.** New R2 unlock asks whether the longest minimal zero-sum is 3-supported. Our exact recomputation (B2) yields **4,088** minimal zero-sums, support counts `[20,360,1248,1760,688,12]`, max lengths `[3,13,12,10,9,7]`. Longest is **3-support length 13**: `5(-2,-2)+6(1,2)+2(2,-1)`. Supports `4..7` exist up to length 12 (e.g. 4-support `4(-2,-2)+(-1,0)+5(1,2)+2(2,-1)`). So the new kill test is not triggered on this box: longest is 3-supported, but full Graver count is strictly larger than 3-support circuits. |
| **Q3 (`R3` residual & `p \mid c`)** | **Not resolved by new commit.** B3 re-verifies Hull–Dobell `9x+4` vs `x+4(1+x+x^2)` vs even-`c` control: identical 1-point period `2^{k-2}` but 3-point Vandermonde valuations `∞`, `8+v_2(VdM)`, `9+v_2(VdM)`. Odd primes `p=3,5,7`: period stays `p^{k-1}` even when `p \mid c` (since `x-x^p ≡ 0 mod p`), while `(p+1)`-Vandermonde determinant `= (-pc)·VdM` requires `p ∤ c` for sharp valuation. This answers the new `FUTURE_BACK_UNLOCKS` R3 row and corrects `PEELING.md` Table 1 "Residual: None found". |
| **Q4 (`R4` split slice)** | **Not resolved by new commit.** B4 confirms all-negative `ℓ^-(K_k∨mK_1)` equals exact `F` iff `K_3,K_4: m∈{0,1,2,3}`, `K_5: m∈{0,1,2,3,4}`; for `m>=k+1`, `F` grows linearly outside the all-negative regime. Full-text check of Gadouleau–Zeng still pending for prior-art boundary. |
| **Q5 (`R5` 3-lens kill test)** | **Not resolved; kill test wording still impossible.** B5: exact endpoint+turning-point checks cannot miss an interior extremum of a cubic (Rolle/Weierstrass); what breaks is rationality of turning points and necessity of cubic Bernstein box. Exact `Fraction` Sturm on odd-multiplicity squarefree part of `2∓T(s)` decides stability without square roots; witnesses: unstable `-1+9s-2s^3` (`T(0)=-1,T(2)=1`, turning `√(3/2)`, `T(1)=6`, Sturm crossings 2), drift `2+3s-2s^2-s^3` (`T(1/2)=23/8`), stable Bernstein-failing `1-5s+6s^2-2s^3` (Bernstein `[1,-7/3,7/3,-1]` fails, Sturm certifies stable). |

**Conclusion:** The new commit closes the existence question "is there a drop right after the tiling point?" for the torus family. It does **not** close the deeper structural explanation (Hessenberg cyclic peak + group-exponent split), nor our Q2–Q5 answers, which should be surfaced in the review comment and in a follow-up PR.

## 6. SOP-19 Interposition (`interpose_latest.json`)

Domain-stripped primitives (cyclic subgroup torus distance, perfect cube tiling, cliff non-existence, divisor ceiling, exact certificate, Hessenberg integer lattice determinant, quotient group exponent, cyclic Davenport peak, Graver basis, p-adic Vandermonde valuation, signed-graph frustration, cubic trace spectral stability Sturm) hit **5/7 pillars**: `pure_math_formal`, `optimization_quantization`, `architecture_silicon`, `bio_connectome`, `historical_heritage`. Top RAG hits: `Foundation-0/stat-mech-ising-certs`, Ising transfer matrices/Onsager certificates, exact certificates for Dittert/Conway/Butson/Golay, `ahrazzle/SiliQwen-3.0`, Track S32 exact integer/rational WCET, cross-field operator propagation `vp-vnp M1–M6`.

## 7. Recommended Next Collaborations / Strikes

1. **Pure-`Init` Lean PR (highest immediate value):** formalize together (a) `m`-adic tiling family `D_{m^R}(C_{m^{R+1}}^R)=R+2`, (b) new cliff theorem `μ(m^{R+1}+1,R)<m^R` (`R>=2`), (c) rank-2 left neighbour `μ(m^3-1,2)=m^2-1`, and (d) Hessenberg cyclic peak `D_{m^R}(C_{(m^{R+1}+1)^R})=R+2` + group-exponent split. All are finite algebra/digit/count arguments in the style of `#251`; the new commit itself notes nothing is machine-checked.
2. **Rank-two free-`q` conjecture:** state as conjecture with exact range `m=2..9`; try to prove the lower range `q <= (m-1)m` constructively (likely a scaled digit code) and the boundary non-free interval `(m-1)m < q < m^2`; test `m=10` as next kill case.
3. **PR #270 text updates:** change R3 table residual from "None found" to multipoint Vandermonde valuation residual; replace R5 kill test with exact `Fraction` Sturm; update `FUTURE_BACK_UNLOCKS` R2/R3/R5 rows with the concrete answers above; cite/read Qureshi–Costa and Campello et al. in full for the cliff prior-art question.
4. **PR #211 follow-ups:** integrate `#268`'s sub-7.375 `abc` / `projAtlas` witness to cut Waring `E(2)=113→86` and Pillai `E(5)=149→110`; add Lagarias succinct Pell-certificate bridge for the genus-0 gap; run exact `F_p`-rank probe of the Witt matrix behind `r=512(l+3)`; correct prior-art credit (`markprizmic1-source` closures and `math0#224` PNT-free `#373`).
5. **Artifacts delivered:** `verify_pr270_latest.py`, `REPORT_PR270_LATEST.md`, `SUMMARY_PR270_LATEST.md`, `COMMENT_PR211.md`, `COMMENT_PR270.md`, `interpose_latest.json`, `r4_parity/`.
