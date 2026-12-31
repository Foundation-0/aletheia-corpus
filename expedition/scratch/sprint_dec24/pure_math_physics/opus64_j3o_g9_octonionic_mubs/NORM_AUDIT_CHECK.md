# NORM_AUDIT_CHECK — Independent Exact Normalization Replay of `R-4` (Savant 4M Sweep #12)

**Deliverable:** Part 2 of `VIBE-SOP27-SAVANT12-AND-HYGIENE` — standalone verified receipt for the
`G8` 128-vs-64 normalization conflict between `math0#519` (OPUS-63), `math0#521` (OPUS-64) and the
`math0#523` controls (`R-4` / `C-2`).
**Date:** 2026-12-31 (UTC). **Mode:** strictly read-only. Zero git push, zero GitHub API write, zero
network, zero edits to any sealed file in `opus63_glennie_g8_j3o_global/` or `opus64_j3o_g9_octonionic_mubs/`
(this receipt is a NEW file; no sealed file was modified).
**Replay script:** `scratch/sprint_dec24/norm_audit_replay_r4.py`
SHA-256 `e548d78f7623c78d60e78c8699323b094037feb5ef9d7ec138ac43d83fdb402b`
**Run command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B norm_audit_replay_r4.py` → **exit 0, 42/42 checks PASS, 0 `__pycache__` created** (verified by `find` after the run).

---

## 1. Verdict (crisp)

**`m64`'s `G8` is exactly `2×` the standard `G8` of the `math0#519` pinned manuscript — the same
normalization the `math0#523` issue controls use — and `4×` in `‖G8‖²`.** Concretely, all of the
following are the **same 27-vector** `V` (verified componentwise on random dense triples and on both
control triples):

| Object | Exact relation | Source |
|---|---|---|
| Textbook `G8` (math0#519 `MANUSCRIPT.md:25`; = math0#523 control `G8`; = `∇_C Q8`) | `G8_std = V/128` | this replay, oracle |
| `m63.G8_128` | `= V = 128·G8_std` | `verify_glennie_global_j3o.py:692-693` |
| `m64.G8x64` | `= V = 128·G8_std` ( **same vector as `m63.G8_128`**, despite the "64" name) | `verify_j3o_g9_mubs.py:421-422` |
| `m64.grad128` (`∇_C(128·Q8)`) | `= V = 128·G8_std` | `verify_j3o_g9_mubs.py:439-449` |
| `m64` manuscript/verifier "`G8`" | `= V/64 = 2·G8_std` | `verify_j3o_g9_mubs.py:1342` (`scal(F(1,64), G8x64(...))`) |

Consequences, all verified exactly:
- `m64`'s `⟨G8,C⟩ = 6Q8` is `2×` the standard `⟨G8_std,C⟩ = 3Q` (Euler; `Q = ⅓⟨G8,C⟩` per math0#519 `MANUSCRIPT.md:5,27`).
- `m64`'s `sup‖G8‖² = 32/81` is `4×` the standard control value `‖G8_std‖² = 8/81` (normalized canonical triple).
- **The root cause is one doubled slot:** math0#519 `MANUSCRIPT.md:25` defines
  `H₈(X,Y,Z) = {U_XU_YZ, Z, X∘Y} − U_XU_YU_Z(X∘Y)` with `X∘Y` (undoubled) in the last slot, while
  math0#521 `MANUSCRIPT.md:9` uses McCrimmon's `{x,y} = xy+yx = 2(X∘Y)` in that same slot
  ("so that ⟨G₈,C⟩ = 6Q₈"). That single factor-2 in the `{x,y}` slot doubles `H8`, hence `G8`.
- **`m64`'s Banach argument already proves the standard sharp bound.** Its proof
  (`MANUSCRIPT.md:210`) shows `‖G8_m64‖² = 4‖∇_C Q8‖² ≤ 4·36M² = 32/81` with `M = (4/27)·2^(−3/2)`.
  Dividing by 4: **`‖∇_C Q8‖² ≤ 36M² = 8/81`**, and since `G8_std = ∇_C Q8` (verified below) and the
  normalized canonical triple attains `‖G8_std‖² = 8/81` exactly, **`sup‖G8_std‖² = 8/81` is proved
  sharp by the shipped `math0#521` argument once the scale is corrected** — `math0#523` Part 1's
  open question ("is 8/81 the true global maximum?") is already answered YES modulo recording.

## 2. The exact textbook polynomial formula (stated with rational coefficients)

From the pinned math0#519 manuscript (`opus63_glennie_g8_j3o_global/MANUSCRIPT.md:25`), with honest
Jordan product `X∘Y = ½(XY+YX)` in `J₃(𝕆)`, `U_X Y = 2X∘(X∘Y) − X²∘Y`, and
`{X,Y,Z} = 2((X∘Y)∘Z + (Z∘Y)∘X − (X∘Z)∘Y)`:

```
H₈(X,Y,Z) = {U_X U_Y Z, Z, X∘Y} − U_X U_Y U_Z (X∘Y)
         = 2((U_XU_YZ ∘ Z)∘(X∘Y) + ((X∘Y)∘Z)∘(U_XU_YZ) − (U_XU_YZ ∘ (X∘Y))∘Z)
           − U_X(U_Y(U_Z(X∘Y)))
G₈(A,B,C) = H₈(A,B,C) − H₈(B,A,C)
Q(A,B,C)  = ⅓⟨G₈(A,B,C),C⟩ = ⟨C,(U_B U_A − U_A U_B) U_C (A∘B)⟩      (manuscript eq. 1.7)
```

In the free associative algebra this reduces to `H₈ = ½(xyzyxzxy + yxzxyzyx)` (multidegree `(3,3,2)`
in `(x,y,z)` — degree **2** in the third argument, consistent with `G8 = ∇_C Q8` where `Q8` has
multidegree `(3,3,3)`), so `G₈ = 0` on every special Jordan algebra. All coefficients are integers
(`2, 1, −1`) plus the `½` of `∘`. This replay's oracle implements exactly this formula from raw
Fano-plane octonion multiplication and honest 3×3 Hermitian octonion matrix products — **zero shared
code or tables with either verifier's fast 27-coordinate implementation** — inside a hand-rolled
exact ring `Q(√2,√3)` (basis `1, √2, √3, √6`, `fractions.Fraction` coefficients), so the normalized
controls (`1/√3`, `1/√6` scalings) are computed **directly**, not by homogeneity argument.

## 3. First-principles verifications performed (42/42 PASS)

- **Oracle sanity:** Fano octonions alternative + norm-multiplicative (20 random triples); fast
  `METRIC` trace form of both verifiers equals the honest matrix trace form `tr(X∘Y)` (10 random pairs).
- **Manuscript eq. (1.7):** both forms of `Q` agree on 6 random dense triples (oracle only).
- **Scale relations (componentwise, 6 random dense integer triples):**
  `m63.G8_128 = 128·G8_oracle`; `m64.G8x64 = m63.G8_128`; `m64.grad128 = m64.G8x64 = m63.grad128 = m63.G8_128`;
  `m63.Q128 = m64.Q128 = 128·Q_oracle`; `⟨G8_oracle,C⟩ = 3Q` (Euler, both via fast `ip` and honest oracle `ip`).
- **Gradient from first principles:** cubic extraction `Q(A,B,C+H) − Q(A,B,C−H) − 2Q(A,B,H) = 2⟨G8_oracle(A,B,C),H⟩`
  holds for **all 27 basis directions** on 3 random triples (81 evaluations, oracle only) — this proves
  `G8_std = ∇_C Q8` with no shortcut.
- **Multidegree:** `G8(2A,B,C) = 8·G8`, `G8(A,3B,C) = 27·G8`, `G8(A,B,2C) = 4·G8` (i.e. `(3,3,2)`), exact integer scales.
- **math0#523 Control 1** (`C=diag(1,0,−1)`, `A=(0|1,1,e₁)`, `B=(0|e₂,e₄,e₇)`, slot notation (23,31,12)):
  unnormalized `Q = −4`, `‖G8‖² = 72`, `⟨G8,C⟩ = −12 = 3Q`; cross-checks `m63.Q128 = m64.Q128 = −512`,
  `m63.G8_128 = m64.G8x64 = m64.grad128 = 128·G8_oracle`; `m64`-scale `‖G8x64/64‖² = 288 = 4×72`,
  `⟨G8x64/64,C⟩ = −24 = 6Q`.
- **Control 1 normalized** (`A/√3, B/√3`, computed directly in `Q(√2,√3)`): `Q = −4/27`,
  `‖G8‖² = 8/81`, `⟨G8,C⟩ = 3Q`. Cross-check vs `m64.witness_K()` (B negated → `Q = +4/27`):
  `‖G8x64/128‖² = 8/81` and `‖G8x64/64‖² = 32/81` (m64's claimed scale) — both confirmed in m64's own `K`-field arithmetic.
- **math0#523 Control 2** (`B=(0|1+e₂,1+e₄,1+e₆)`): unnormalized `Q = 0`, `‖G8‖² = 40` with `G8 ≠ 0`
  (confirms `Q=0` does not force `G8=0`); normalized (`A/√3, B/√6`, direct computation): `Q = 0`,
  `‖G8‖² = 5/729`; homogeneity cross-check `40/5832 = 5/729`.
- **`m63.canonical(1)` cross-check** (B negated vs issue control): `Q128 = 512`, `‖G8_128/128‖² = 72`,
  `⟨G8_128/128,C⟩ = 12 = 3Q`; `m64.G8x64` and `m64.grad128` equal `m63.G8_128` on it.
- **Banach arithmetic (exact `Fraction`):** `M² = (4/27)²·2^(−3) = 2/729`; `4·36·M² = 32/81`
  (m64's doubled-`G8` bound); `36·M² = 8/81` (standard bound); `32/81 = 4×(8/81)`; sharpness attained
  at the normalized canonical triple.

Full machine output (58 lines, 42 `PASS`, 0 `FAIL`, exit 0) is reproduced in §7.

## 4. Does `m64`'s Banach/Fréchet proof prove `sup‖G8‖² = 8/81` in the standard normalization?

**Yes — after dividing by 4.** The proof at `MANUSCRIPT.md:210` (mirrored in
`OPUS64_J3O_G9_MUBS_REPORT.md:210`, byte-identical file, SHA-256 `c5f70d12…e8842dfd` for both):
fixes `A,B`, sets `p(C) = Q₈(A,B,C)`, bounds `|p| ≤ M = (4/27)·2^(−3/2)` on the unit sphere
(Theorem 1's universal bound), applies Banach's theorem to get `‖∇p(C)‖ ≤ 3M‖C‖² = 6M` for spin-1 `C`
(`‖C‖² = 2`), and concludes `‖G₈‖² ≤ 4·36M² = 32/81` **for its own `G₈ = 2∇_C Q₈`**. Since the
standard `G8_std = ∇_C Q8` (proved in §3), the same chain gives `‖G8_std‖² ≤ 36M² = 8/81`, attained at
the canonical triple (Control 1 normalized). The verifier itself already computes the standard bound:
`verify_j3o_g9_mubs.py:1346` sets `grad2 = 9·(4/27)²·4·(1/8) = 8/81` (comment: `|grad Q8|^2 <= (3M|C|^2)^2`)
and only `:1347-1348` multiplies by 4 to present the doubled-`G8` headline `32/81`. So the shipped
argument contains the standard sharp bound; only the labels/headlines carry the 2×/4× scale.

## 5. Complete `file:line` inventory of every 2×/4×-scale usage in opus64

`MANUSCRIPT.md` and `OPUS64_J3O_G9_MUBS_REPORT.md` are byte-identical (SHA-256
`c5f70d128f64b673cbe205579095f28bd06606d6ad72529cbb45c6d8e8842dfd`), so line numbers coincide:

| File:line | Content | Scale issue |
|---|---|---|
| `MANUSCRIPT.md:9` | "G₈ and G₉ are Glennie's identities in McCrimmon's normalisation ({x,y} = xy+yx), so that ⟨G₈,C⟩ = 6Q₈" | `⟨G8,C⟩=6Q8` is 2× standard `3Q` |
| `MANUSCRIPT.md:21` | results-table row "G₈ = 2∇_C Q₈; … ⟨G₉,I⟩ = 6Q₈ …" | `G8 = 2∇Q8` is the doubled identity; standard is `G8 = ∇_C Q8` |
| `MANUSCRIPT.md:23` | results-table row "sup⟨G₉,I⟩ = 8/9 and sup‖G₈‖² = 32/81" | `32/81` is 4× standard `8/81` |
| `MANUSCRIPT.md:152` | "- G₈ = 2∇_C Q₈." | doubled identity |
| `MANUSCRIPT.md:153` | G₉ formula `G₉ = A∘G₈(B,C,A) + B∘G₈(C,A,B) − C∘G₈(A,B,C)` | consistent only with the doubled `G8` |
| `MANUSCRIPT.md:207` | suprema table "‖G₈‖² = 4‖∇_C Q₈‖² \| 32/81" | 4× / doubled |
| `MANUSCRIPT.md:210` | Banach proof "Hence ‖G₈‖² ≤ 4·36M² = 32/81 … ‖G₉‖² ≤ (3·√(32/81))² = 32/9" | headline in doubled scale (proof itself is scale-correct) |
| `MANUSCRIPT.md:257` | "Not found in our search: … G₈ = 2∇_C Q₈ …" | doubled identity |
| `verify_j3o_g9_mubs.py:415-422` | `H8x64` / `G8x64` definitions ("64 H8") | raw vector is actually `128×G8_std`; name says 64× their doubled G8 — both true, but the name invites the `math0#523` confusion |
| `verify_j3o_g9_mubs.py:1231,1234` | word checks `G8x64(*w)`, `H8x64(*w).t == {"xyzyxzxy": 64, …}` | raw-vector scale (64× doubled = 128× standard) |
| `verify_j3o_g9_mubs.py:1249,1254` | `G8x64(...).zero()` on special algebras; G9 nonzero | raw-vector scale |
| `verify_j3o_g9_mubs.py:1284-1287` | `gc = G8x64(A,B,C)`; CHECK label `"G.<G8,C>=6_Q8_and_…"` asserts `ip(gc,C) == q*3` | **label/assertion scale mismatch**: assertion is on the raw 128× vector (`ip = 3·Q128`), label quotes the /64-scaled `6Q8` |
| `verify_j3o_g9_mubs.py:1296-1298` | CHECK `"G.G8=2_grad_C_Q8"` asserting `G8x64 == grad128` componentwise | true for raw vectors; in standard scale it reads `G8_std = ∇_C Q8` |
| `verify_j3o_g9_mubs.py:1302-1303, 1334-1335` | G₉-from-G₈ formula using `G8x64` | raw-vector scale |
| `verify_j3o_g9_mubs.py:1342` | `g8 = scal(F(1, 64), G8x64(A,B,C))` | **the 2× rescale point** (`/64` instead of standard `/128`) |
| `verify_j3o_g9_mubs.py:1344` | CHECK `"G.\|G8\|^2=32/81_at_the_Q8_maximiser"` `== F(32,81)` | 4× standard `8/81` |
| `verify_j3o_g9_mubs.py:1346-1348` | `grad2 = 9·(4/27)²·4·(1/8)` (= `8/81`, the *standard* bound); `4*grad2 == F(32,81)`; detail string "`\|G8\|^2 <= 4\|grad\|^2 = 32/81 (sharp)`" | verifier computes `8/81` then headlines `32/81` |
| `verify_j3o_g9_mubs.py:1985,1991,2000` | `EXPECTED_CHECKS` table entries mirroring the labels above | labels to update with any rename |

## 6. Surgical patch plan for `Foundation-0/math0#521` (exact file:line list)

Goal: make `math0#521` consistent with the `math0#519` pinned manuscript / `math0#523` controls
**without touching any proven result** (4/27, 13 MUBs, G₉ identities, `v`). Recommended minimal plan
(relabel + declare + cross-check; zero change to computed vectors):

1. **`verify_j3o_g9_mubs.py:415-422`** — rename `H8x64`→`H8x128`, `G8x64`→`G8x128` and fix docstrings to
   state the raw vector is `128×` the standard (`math0#519` manuscript) `G8`, i.e. `64×` this study's
   doubled `G8`. (Pure rename; update all call sites `:1231,1234,1249,1254,1284,1302,1334,1342`.)
2. **`verify_j3o_g9_mubs.py:1287`** — fix the CHECK label/assertion scale mismatch: label should read
   `"G.<G8x128,C>=3_Q128 (i.e. <G8_std,C>=3Q8 after /128; <G8_this_study,C>=6Q8 after /64)"`; assertion
   `ip(gc,C) == q*3` is correct as-is for the raw vector.
3. **`verify_j3o_g9_mubs.py:1296-1298`** — relabel `"G.G8=2_grad_C_Q8"` →
   `"G.G8x128=grad128 (raw); equivalently G8_std=grad_C_Q8, G8_this_study=2*grad_C_Q8"`.
4. **`verify_j3o_g9_mubs.py:1342-1348`** — keep `g8 = scal(F(1,64), …)` but add the standard-scale
   twin `g8_std = scal(F(1,128), …)` and add checks `ip(g8_std,g8_std) == F(8,81)` and
   `ip(g8_std,C) == 3*q_std` next to the existing `32/81` check; update detail strings to name both scales.
5. **`verify_j3o_g9_mubs.py:1985,1991,2000`** (`EXPECTED_CHECKS`) — update the three label strings to
   match (1)-(4); regenerate `verify_report.json` / `SHA256SUMS.txt` via `run_r4.py --write`.
6. **Add a normalization cross-check to BOTH verifiers** (new check, appended to the manifest):
   on `m63.canonical(1)` (equivalently the `math0#523` Control-1 triple up to the `B` sign):
   `Q128 = ±512`, `‖G8_raw/128‖² = 72`, `⟨G8_raw/128, C⟩ = ±12 = 3Q`, and
   `G8_raw(m63) == G8_raw(m64) == grad128(m64)` componentwise. This kills any future silent rescale.
7. **`MANUSCRIPT.md:9`** — append one sentence: "This study's `G₈` is `2×` the `G₈` of the companion
   scalar study (math0#519 manuscript §1, used by the follow-up issue's controls): our `{x,y}=xy+yx`
   slot doubles `H₈`; in the companion normalization `⟨G₈,C⟩ = 3Q₈` and `sup‖G₈‖² = 8/81`."
8. **`MANUSCRIPT.md:21,23,152,207,210,257`** — annotate each `2∇_C Q₈` / `6Q₈` / `32/81` occurrence
   with "(this study's doubled normalization; standard: `∇_C Q₈` / `3Q₈` / `8/81`)" — or, if the
   maintainer prefers a single standard, apply the full rescale instead: `/64`→`/128` at `:1342`,
   `6_Q8`→`3_Q8`, `32/81`→`8/81`, `G₈ = 2∇_C Q₈`→`G₈ = ∇_C Q₈`, `‖G₈‖² = 4‖∇‖²`→`‖G₈‖² = ‖∇‖²`,
   and correspondingly halve `G₉` (`⟨G₉,I⟩ = 6Q₈`→`3Q₈`, `sup⟨G₉,I⟩ = 8/9`→`4/9`, `‖G₉‖²` values
   quartered) — **note the full rescale cascades into every G₉ headline and is NOT recommended**;
   the relabel+declare plan above is the surgical one.
9. **Notify `OPUS-68` (`sup‖G9‖²`) and `OPUS-69` (`math0#523`)** before they cite any `G8`/`G9`
   norm or contraction from `math0#521`: halve the vector (quarter the norm²) first.
10. **Law-4 note:** the proven results (4/27 bound, 13 MUBs, determinant law, stabilisers, G₉ formula,
    `v` lower bound) are scale-invariant statements about `Q₈`/frames or internally consistent in the
    doubled scale; only `G8`-norm headlines and pairings change meaning. No re-proof needed.

## 6b. Exact 10-line amendment block to inject into `BRIEF_OPUS69_MATH0_523.md`

```markdown
## AMENDMENT 2026-12-31 (Savant-12 R-4 normalization audit; receipt: opus64_j3o_g9_octonionic_mubs/NORM_AUDIT_CHECK.md; replay script scratch/sprint_dec24/norm_audit_replay_r4.py, 42/42 exact checks PASS)
1. VERIFIED: the standard G8 of this issue's controls equals nabla_C Q8 = m63.G8_128/128 = m64.G8x64/128 = m64.grad128/128 (same 27-vector V; m63.G8_128 == m64.G8x64 componentwise).
2. VERIFIED: math0#521's manuscript G8 (verify_j3o_g9_mubs.py:1342, scal(F(1,64),G8x64)) is exactly 2x this standard G8 (4x in norm^2); its <G8,C>=6Q8 and sup||G8||^2=32/81 are doubled-scale headlines.
3. VERIFIED by independent first-principles replay (raw Fano octonions, honest X o Y = (XY+YX)/2, exact Q(sqrt2,sqrt3) arithmetic): Control 1 unnormalized Q=-4, ||G8||^2=72; normalized (A/sqrt3,B/sqrt3) Q=-4/27, ||G8||^2=8/81; Control 2 unnormalized Q=0, ||G8||^2=40 (G8 != 0); normalized (A/sqrt3,B/sqrt6) ||G8||^2=5/729.
4. VERIFIED: G8 has multidegree (3,3,2) (degree 2 in C), consistent with G8 = nabla_C Q8; <G8,C> = 3Q by Euler.
5. RECORDED: math0#521's Banach argument (MANUSCRIPT.md:210) proves ||2 nabla_C Q8||^2 <= 4*36*M^2 = 32/81 with M=(4/27)2^(-3/2), hence ||nabla_C Q8||^2 <= 36*M^2 = 8/81; since the normalized canonical triple attains 8/81, sup||G8||^2 = 8/81 is ALREADY PROVED SHARP by the shipped math0#521 argument once rescaled.
6. Therefore Part 1's open question ("is 8/81 the true global maximum?") is answered YES; OPUS-69 must verify-and-record this bound (replay both controls + the Banach rescale) instead of recomputing from scratch, and focus effort on Parts 2-4.
7. KILL GATE: any G8/G9 norm, pairing, or contraction quoted from math0#521 without the 2x (vector) / 4x (norm^2) rescale is killed; any claimed standard-G8 bound below 8/81 is killed.
8. math0#521 is being surgically relabeled (see NORM_AUDIT_CHECK.md section 6) to declare the doubled normalization and add a canonical(1) cross-check (Q128=512, ||G8/128||^2=72, <G8/128,C>=12=3Q) to both verifiers.
9. All replays were read-only (python3 -I -B, PYTHONDONTWRITEBYTECODE=1, zero __pycache__, zero edits to sealed opus63/opus64 files, zero network/git).
10. Provenance: SAVANT_4M_SWEEP_12_REPORT.md R-4/C-2 (SHA-256 b5d9622d73ba03e7633c99ec7bb30aeeecc333b33cbc4e42322959c85dedf69b); this amendment does not modify any sealed file.
```

## 7. Full replay output (verbatim, exit 0)

```
=== R-4 exact normalization replay: first-principles oracle vs m63 (math0#519) vs m64 (math0#521) vs math0#523 controls ===
ring: Q(sqrt2,sqrt3) exact Fractions; oracle: raw Fano octonions + honest 3x3 matrix Jordan product

PASS O0.oracle_octonions_alternative_and_norm_multiplicative  -- 20 random triples
PASS O0b.trace_form_fast_METRIC_equals_honest_matrix_trace_form  -- 10 random vector pairs, m63.ip and m64.ip
PASS O1.manuscript_eq_1.7_both_forms_of_Q_agree  -- 6 random dense triples, oracle only
PASS S1.m63.G8_128_=_128_x_textbook_G8  -- 6 random dense triples, all 27 components
PASS S2.m64.G8x64_=_m63.G8_128_(same_vector_despite_names)  -- 6 random dense triples
PASS S3.m64.grad128_=_m64.G8x64_=_m63.grad128_=_m63.G8_128  -- 6 random dense triples
PASS S4.m63.Q128_=_m64.Q128_=_128_x_oracle_Q  -- 6 random dense triples
PASS S5.<textbook_G8,C>_=_3Q_(Euler,_fast_ip)  -- 6 random dense triples
PASS S5b.<textbook_G8,C>_=_3Q_(Euler,_honest_oracle_ip)  -- 6 random dense triples
PASS G1.textbook_G8_=_grad_C_Q_(cubic_extraction_all_27_directions)  -- 81 direction evaluations on 3 random triples, oracle only
PASS H1.G8_multidegree_(3,3,2)_exact_integer_scales  -- 2A/3B/2C scalings on 4 random triples (deg 3,3,2)
PASS C1.unnormalized_Q_=_-4  -- Q = -4
PASS C1.unnormalized_||G8||^2_=_72  -- ||G8||^2 = 72
PASS C1.unnormalized_<G8,C>_=_3Q_=_-12  -- <G8,C> = -12
PASS C1.xcheck_m63.Q128_=_-512  -- m63.Q128 = -512
PASS C1.xcheck_m64.Q128_=_-512
PASS C1.xcheck_m63.G8_128_=_128x_oracle
PASS C1.xcheck_m64.G8x64_=_m63.G8_128
PASS C1.xcheck_m64.grad128_=_m64.G8x64
PASS C1.m64_scale_(G8x64/64)_||.||^2_=_288_=_4x72  -- ||G8x64/64||^2 = 288
PASS C1.m64_scale_<G8x64/64,C>_=_6Q_=_-24  -- <G8x64/64,C> = -24
PASS C1n.normalized_Q_=_-4/27
PASS C1n.normalized_||G8||^2_=_8/81
PASS C1n.normalized_<G8,C>_=_3Q
PASS C1n.xcheck_m64.witness_K_Q_=_+4/27_(B_negated)
PASS C1n.xcheck_m64.witness_K_||G8x64/128||^2_=_8/81
PASS C1n.xcheck_m64.witness_K_||G8x64/64||^2_=_32/81_(m64_claimed_scale)
PASS C2.unnormalized_Q_=_0  -- Q = 0
PASS C2.unnormalized_||G8||^2_=_40_(Q=0_but_G8!=0)  -- ||G8||^2 = 40
PASS C2n.normalized_Q_=_0
PASS C2n.normalized_||G8||^2_=_5/729
PASS C2n.homogeneity_crosscheck_40/5832_=_5/729
PASS X1.m63.canonical(1)_Q128_=_512
PASS X1.m63.canonical(1)_||G8_128/128||^2_=_72
PASS X1.m63.canonical(1)_<G8_128/128,C>_=_12_=_3Q
PASS X1.m64.G8x64(canonical(1))_=_m63.G8_128(canonical(1))
PASS X1.m64.grad128(canonical(1))_=_m63.G8_128(canonical(1))
PASS B1.M^2_=_2/729  -- M^2 = 2/729
PASS B2.opus64_bound_4*36*M^2_=_32/81_(their_doubled_G8)  -- 4*36*M^2 = 32/81
PASS B3.standard_bound_36*M^2_=_8/81_(textbook_G8)  -- 36*M^2 = 8/81
PASS B4.ratio_32/81_=_4x_8/81_(the_4x_norm^2_discrepancy)
PASS B5.sharpness_8/81_attained_at_normalized_canonical_triple

RESULT: ALL CHECKS PASS (0 failures)
```

(Script prints exact `MQ(...)` representations for the normalized-control values; all irrational
coefficients are exactly zero, i.e. the values are the rational numbers stated.)

---

*End of NORM_AUDIT_CHECK. No sealed file in `opus63_glennie_g8_j3o_global/` or
`opus64_j3o_g9_octonionic_mubs/` was modified; this receipt and the replay script
(`scratch/sprint_dec24/norm_audit_replay_r4.py`) are the only new files.*
