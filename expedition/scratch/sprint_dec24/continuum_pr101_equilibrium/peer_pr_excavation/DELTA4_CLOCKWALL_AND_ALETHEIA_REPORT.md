# VERDICT: DELTA4_CAPTURED

Fetch window: since 2026-12-29T10:13Z. Captured at 2026-12-29T10:56–11:00Z.
Worker mode: CPU/network-only (`gh api` / `gh pr view` only, no clones, no GPU, no posts/pushes).

---

## 1. Live HEAD SHAs and commit summaries

### Foundation-0/continuum

| PR | Baseline head | Live head | New commits since baseline |
|----|--------------|-----------|---------------------------|
| #102 | `89289def` (09:41Z) | **`d4782cb29b`** (10:52:34Z) | `4af10d4568`, `3074709f02`, `d4782cb29b` |
| #103 | `758d91d1` | `758d91d1fe` (unchanged) | none (commit #6 already at baseline) |
| #104 | `c0f35dab` | `c0f35dab73` (unchanged) | none |
| **#105 (NEW)** | — | `0a249ffa20` (10:41:29Z) | `ab30ffc8e9`, `0a249ffa20` |

**#102 new commits (all three since 10:13Z):**
- `4af10d4568` 10:29:39Z — "Add the clock wall: a regular, ghost-free interior for charged black holes"
  (+167 CLOCK_WALL.md, +533 verify_clock_wall.py, workflow, DIRAC/ROTATION/TORSION touch-ups)
- `3074709f02` 10:35:53Z — "Show that spin alone keeps the clock-wall interior regular in five dimensions"
  (+44/-11 CLOCK_WALL.md §6, +166 verify_clock_spin.py, THEOREM.md, workflow)
- `d4782cb29b` 10:52:34Z — "Explain why the clock wall keeps waves healthy, and include spin" (NEW HEAD)
  (+42/-10 CLOCK_WALL.md §7, +246 verify_spin_waves.py, verify_clock_wall.py hang-fix +29/-1)

**#105 (new PR, site rebuild):** "Rebuild the site as an interactive journey and an atlas of all work"
- `ab30ffc8e9` 10:40:25Z — initial rebuild
- `0a249ffa20` 10:41:29Z — "Sharpen three of the solid-shape instruments"
- 100 files: `site/`, `scripts/build-pages.mjs`, `README.md`, `.github/workflows/pages.yml`, etc.

### CI status

| Commit | Status |
|--------|--------|
| #103 `758d91d1` (Commit #6) | **Pending: 18/30 checks completed, 12 queued/in-progress, 0 failures so far.** Completed checks all `success` (Pure-Z/Q 3-mode on 3.11/3.12/3.13, CodeQL neutral). Lean builds still queued. |
| #102 `d4782cb2` (head) | Mostly green: all completed checks `success`; a few `in_progress` (Symbolic Verification 3.13, Exact Z/Q 3.11/3.13). |
| #104 `c0f35dab` | **All completed, all `success`** — including `Lean 4.36.0 Pure-Init Build`. Fully green. |

---

## 2. Verbatim summaries of new comments and CLOCK_WALL.md

### New comments since 10:13Z (all by `orda-aska` unless noted)

**#102, comment 8182486132 @ 10:30:04Z** — Announces `4af10d4`: CLOCK_WALL.md + verify_clock_wall.py.
"The first construction here that survives non-spherical waves." Wall on clock expansion rate:
`E(φ) = E_c sin²(wφ)` (VCDM family). Key claims:
- Any charge Q ≠ 0 → regular interior for all later times, r² ≥ (√(1+2E_cQ²) − 1)/E_c. Steady radiation
  from both sides does not change this (proved).
- No ghost for any ℓ, wavelength, time. Even kinetic determinant `16 L²(L−2)(L+κ+r²φ̇)²/D`,
  all 81 terms of D positive for ℓ ≥ 2.
- Outside: usual charged/rotating black holes stay exact solutions, g = 2.
- Limits: interior is an extension beyond last outside slice (not forced by theory); zero charge →
  still singular; steady negative energy stream destroys solution in finite time; long twist waves
  amplified up to 230× through bounce before fading; rotation inside open.
- Quantum energy: simplest estimate = steady negative flux at inner horizon. In GR either sign makes
  mass run away. For #104: this is the negative steady flux on their list, but only for GR + clock wall,
  not the repaired curvature wall.
- Also for #104: triple-root remark now in ROTATION.md, square-integrability line in DIRAC.md, both credited.
- Asks for independent checks: (1) second-order action §5, (2) what singles out the extension,
  (3) quantum energy in bouncing interior.

**#102, comment 8182636331 @ 10:35:57Z** — Replies to ahrazzle's audit. Changes in `3074709`:
- Matrix logarithm: agrees diag(−1,−1,1,1) has real logarithms; verify.py only checks det=1 with
  negative spectrum, not principal-log domain. THEOREM.md wording fixed.
- 0.763 → fixed to 0.762 (root is 0.76269) in ROTATION.md.
- Citations: Stelle (1977, 1978) and Gohar added (Gohar title only confirmed, noted as such).
- **New: spin does the same job as charge** (CLOCK_WALL.md §6, verify_clock_spin.py):
  In 5D with two equal spins the interior is homogeneous → exact treatment. Myers–Perry black hole
  recovered in GR case. For any J ≠ 0: regular interior for all later times,
  r² ≥ (√(16 + 2E_c|J|^(2/3)) − 4)/E_c, no inner horizon. Proof is six lines.
  Limits: waves of this interior not studied; 4D only angle-averaged estimate.
  Replaces "rotation inside is open" for 5D only.
- Lanes: ahrazzle's plan for DIRAC.md §3, TORSION.md bounds, #104 items suits. If one more:
  second-order action in CLOCK_WALL.md §5 would gain most from zero-shared-code derivation.
  orda-aska will take waves of spinning interior next.

**#102, comment 8183061729 @ 10:52:48Z** — Cataloguing for #105 site rebuild. One small point at
`3074709`: PARTICLES.md §4 gives order-of-magnitude limit 0.64 Planck masses; DIRAC.md later computes
largest total mass near 1.17 Planck masses (two fermions). A pointer from first to second would stop
readers taking 0.64 as the result. Notes CLOCK_WALL.md is on the site with its limits stated.

**#102, comment 8183063605 @ 10:52:52Z** — New in `d4782cb`: why clock wall keeps waves healthy,
now including spin (CLOCK_WALL.md §7, verify_spin_waves.py):
- **Theorem 6.** At any moment, waves of a homogeneous interior obey the same second-order action as
  in GR, in any dimension. Wall function E(φ) drops out, only moves the background. Curvature walls
  changed the waves themselves — that's what broke them.
- **Theorem 7.** Kinetic matrix in closed form for any dimension, without matter. For 4D and Q=0 it
  reproduces polynomial D of §5 exactly, from a different gauge, by hand.
- **Spin in 5D.** One decoupled family of waves followed through bounce in nine runs: never doubled,
  then faded.
- Weak points: for a few long waves in 5D, one eigenvalue of inverse kinetic matrix dips just below
  zero (never below −1/24). Same formula gives this inside ordinary spinning BH too → poor choice of
  variables, not a disease. Spinning case has no second derivation yet. Nothing covers 4D rotation
  (interior not homogeneous there).
- Fix for ahrazzle if running scripts: in verify_clock_wall.py and verify_clock_spin.py, a check that
  failed inside a parallel worker made the script hang instead of exiting with error. PASS runs not
  affected. Both fixed.
- Narrows earlier request: most useful independent check is now **Theorem 7 for the spinning
  five-dimensional interior**.

**#102, comment 8183120504 @ 10:55:02Z** — (ahrazzle, our own comment) Commit `758d91d` on #103 adds
`analysis/peer_audit_wave2/`: four zero-shared-code scripts, claim-locked.

**#103, comment 8183061352 @ 10:52:47Z** — Cataloguing for #105. Two files still describe the package
as before Lean was added (head `3fea2df`):
- `analysis/REPORT.md` line 328: "zero Lean files are compiled in this draft commit"
- `analysis/LEAN4_BLUEPRINT.md` line 3: "Status: specification only"
Package now has 315 theorems (153 main + 162 witnesses) with receipts under `analysis/lean4/`.
Both lines understate it. The site uses the 315.

**#104** — No new comments after our comment `8183119255` (10:54:59Z). Head unchanged at `c0f35dab`.

### CLOCK_WALL.md — exact summary (full raw text saved at `delta4/files/CLOCK_WALL.md`, 21,733 bytes)

Title: "A wall on the clock instead of on the curvature (working draft)". Status: WIP, not peer reviewed.

- **The question:** every wall so far tried to make the inner horizon safe and failed (ROTATION.md:
  healthy waves leave no room for a second horizon in uncharged hole). Turn it around: is there a
  healthy theory where the inner horizon never forms?
- **Result (partly yes, first positive result surviving non-spherical waves):** put the wall on the
  expansion rate K of a clock with no waves of its own.
  - Charged BH gets regular interior: no inner horizon, no singularity; sphere shrinks to smallest
    size set by charge, bounces, grows again. Holds for any Q ≠ 0, also with steady radiation from
    both sides (Theorem 2, PROVED).
  - Waves healthy: two gravity + two light waves, no ghost, all at speed of light. Kinetic part PROVED
    for every angular number, wavelength, time.
  - Spin does the same job as charge: in 5D with two equal spins, any spin gives regular interior
    (Theorem 5, PROVED). 4D: only an estimate pointing the same way.
  - Simple reason it works: at any moment waves obey same action as GR (Theorem 6, PROVED). Wall
    changes only how interior as a whole moves. Curvature walls changed the waves themselves.
  - Outside nothing changes: charged/rotating BHs stay exact solutions with g = 2.
- **Limits (as important as the result):**
  1. Not a prediction from outside — time slices of outside observer pile up at a surface between
     horizons and stop; interior is a natural extension but not forced by theory.
  2. No charge + no spin → still ends in singularity (Theorem 3).
  3. Steady negative energy destroys it in finite time; quantum theory predicts negative energy
     of about this kind (§8).
  4. Rotation inside not solved in 4D. In 5D only one family of waves followed through bounce.
  5. Clock picks out a preferred time inside the BH.

**§1 Health allows only one horizon** — Theorem 1 (PROVED): static uncharged BH with healthy twist
modes (Z > 0, 𝒢^t_t ≥ 0) → no second horizon; if curvature bounded, r never reaches zero. Interior is
a changing universe, not a centre. Healthy regular BHs must look like "black universes" (Bronnikov
et al.), but they need a ghost field.

**§2 The theory** — Action `L = N√h [ R₃ + σ_ij σ^ij + (4/3) K φ + E(φ) ] + Maxwell`, φ = φ(t) only.
Clock wall: `E(φ) = E_c sin²(wφ)`, `w² = 2/(3E_c)`. Then `K² = (3/2) E (1 − E/E_c)` (CHECKED).
Expansion rate capped at √(3E_c/8), E ∈ [0, E_c]. Member of VCDM family (De Felice, Doll, Mukohyama).
Outside: with K = φ = 0, equations are GR in K=0 slices; charged/rotating BHs are exact solutions.

**§3 Interior equations** — ds² = −dt² + a² dz² + r² dΩ². With charge Q and radiation μ streaming
both ways along z:
`6s² − 2/r² + 2Q²/r⁴ + 2μ/(a²r²) = E(φ)`, `ṡ = −Ks + (1/r² − 2Q²/r⁴ + μ/(a²r²))/3`,
`φ̇ = 1/r² + 3s² + E(φ)`. Last line is sum of positive terms → **clock never stops**.
Starting surface: slice K = 0 between horizons at `2r² − 3Mr + Q² = 0`. For Q = 0: r = 3M/2.
Metric joins ordinary BH with three continuous derivatives (E differs from (2/3)φ² only at order φ⁴).

**§4 Charge makes the interior regular** — **Theorem 2 (PROVED):** Q ≠ 0, μ ≥ 0 → every solution
exists for all later times, `r² ≥ r_min² = (√(1 + 2E_cQ²) − 1)/E_c > 0`, `6s² ≤ E_c + 2/r_min²`.
Curvature bounded, no inner horizon. **Theorem 3 (PROVED):** Q = μ = 0 → once r < √(8/E_c), r reaches
zero in finite time, curvature diverges. Computed table: Q=0.9/E_c=30 regular (smallest r 0.618, floor
0.449); Q=0.1/E_c=1000 regular; strong radiation cases regular; Q=0 singular at t=1.41; Q=0.9 with
μ=−0.01 (negative energy) singular at t=3.97. Why charge matters: electric field energy grows as 1/r⁴,
faster than 1/r² of sphere curvature; clock wall caps the total. For Q² ≪ 1/E_c, r_min ≈ |Q|.

**§5 The waves are healthy** — Full action expanded to second order for ℓ = 2..6, all wavelengths
along z, coupled to light, on interior of §3 without radiation (μ = 0). Dependence on L = ℓ(ℓ+1) is
a cubic fitted with two points to spare. Two independent tests hold exactly (CHECKED): every symmetry
under space-coordinate changes and EM gauge, for arbitrary K(t); and for E = (2/3)φ², symmetry under
time changes as well.
- **Theorem 4 (PROVED, given that expansion):** κ = k²r²/a².
  - Even modes ℓ ≥ 2: two moving fields (gravity + light), `det(kinetic) = 16 L²(L−2) (L + κ + r²φ̇)² / D`.
    With L = 6 + n, D is a polynomial in n, κ, (rs)², Q²/r² with 81 terms, all positive → kinetic
    matrix positive always and everywhere.
  - Twist modes: kinetic matrix diag(L(L−2)/(L−2+κ), 4L), also positive.
  - ℓ = 1 carries only light; ℓ = 0 carries no wave.
  - Instantaneous part never breaks down: determinants vanish only if L + κ + r²φ̇ = 0 or D = 0;
    neither happens because r²φ̇ ≥ 1.
  - All four waves move at speed of light at high frequency (error falls as 1/frequency, CHECKED).
- **Through the bounce (COMPUTED):** waves cross with finite growth then fade. Long twist waves
  amplified up to 230× (Q=0.2, E_c=300, k=0.0001, ℓ=3). Growth levels off for longer waves; not a
  uniform bound — depends on Q and E_c.

**§6 Spin** — 4D rotating interior depends on angle, §3 equations don't apply. In **5D with two equal
spins** the interior is homogeneous: ds² = −dt² + a² dz² + (r²/4)(σ₁² + σ₂²) + (b²/4)(σ₃ + w dz)².
Clock wall becomes K = −(2/3)E′, E = E_c sin²(cφ), c² = 3/(4E_c). With Σ² shear and J conserved spin:
`Σ² + 2J²/(r⁴b⁴) − 8/r² + 2b²/r⁴ = E(φ)`, `φ̇ = E/3 + Σ² + 2J²/(r⁴b⁴)`. Clock never runs backwards.
For E = (3/4)φ² the Myers–Perry spinning BH solves these exactly (CHECKED); in GR it has an inner horizon.
- **Theorem 5 (PROVED):** J ≠ 0 → every solution exists for all later times, curvature bounded, no
  inner horizon, `r² ≥ (√(16 + 2E_c |J|^{2/3}) − 4)/E_c > 0`. Six-line proof via X = E_c + 8/r².
  Computed table: J=2/E_c=30 regular (smallest r 0.664, floor 0.467); J=0.4 and J=0.04 regular;
  J=0 singular at t=0.885.
- **4D (HAND, estimate):** to second order in spin, frame dragging has shear energy 12J²/r⁶ when
  averaged over sphere (CHECKED). Grows faster than 1/r² → should stop collapse too. But average leaves
  out angle dependence; near bounce spin terms no longer small. Reason to expect, not a derivation.

**§7 Why the waves stay healthy, also with spin** —
- **Theorem 6 (PROVED):** homogeneous interior in any dimension, matter not coupling to clock → for
  waves varying in space, second-order action at a given moment is the same function of the state as
  in GR in slices of uniform K. E(φ) does not appear. Proof: both theories have form
  `N√h[R + σ² + 2(1−1/d)Kφ + E(φ)]` + matter with φ uniform; GR corresponds to uniform-K slices;
  lapse equation operator λ + φ̇ > 0; after integration by parts φ enters only through E and φ̇, which
  the constraint fixes without mentioning E(φ).
- **Theorem 7 (PROVED for interiors without matter, spin included):** transverse trace-free tensor
  description. Λ = λ + φ̇ > 0. Inverse of kinetic matrix is identity except one direction per scalar
  harmonic: `1 − s²[(3d−2)Λ − 2dΣ²] / ((d−1)Λ²)`, 0 ≤ s² ≤ Σ². Full proof given (eliminate ψ then u).
  - 4D: reproduces polynomial D of §5 exactly for Q = 0 (CHECKED) — two derivations, different gauges,
    one by hand one by brute force. Spinning case has no second derivation yet.
  - 5D: positive for short waves whenever λ + E/3 > Σ². For a few long waves can dip slightly below
    zero, never below −1/24. Same dip occurs inside ordinary spinning BH in GR too (COMPUTED) → poor
    variable choice, not a disease. No better variables found.
  - Nothing diverges because Λ never vanishes → each wave grows by finite factor in finite time.
- **One family followed through bounce (COMPUTED):** two equal spins, highest-charge waves decouple:
  `(V ẋ)˙ + V ω² x = 0`, `ω² = (k + Pw)²/a² + 4P²/b² − 4P/r²`, `V = a r² b`. Nine runs J = 0.04..2:
  never doubled, faded to < 0.15 of starting size. Other waves covered by Theorems 6–7 but not followed
  in time.

**§8 The quantum energy of empty space** — TORSION.md named this as next candidate; it does not
protect the inner horizon.
- Charged BH with nothing sent in: 2D (Polyakov) estimate gives steady ingoing flux
  `−Nκ₋²/48π` at inner horizon, for N fields (CHECKED). Negative, does not fade, beats any radiation
  tail that does.
- Added by hand as constant flux ±10⁻⁴ to verify_torsion.py evolution: sends mass at v=40 to
  −1.7·10⁶ or +6·10⁵, against 4.6·10³ without it (COMPUTED scratch run). Either sign runs away.
  Not self-consistent quantum gravity.
- 4D: sign depends on charge. Zilberman, Ori et al. computed true fluxes (arXiv:2105.06521). Sign
  tells whether horizon is pushed outwards or crushed. Read only summaries.
- PR #104 studies positive steady flux for repaired curvature wall, where it helps in spherical symmetry.
- **In clock-wall interior, a steady negative stream is the one thing found that destroys the charged
  solution. Whether quantum energy there is steady and negative after the bounce is OPEN — the most
  important open question.**

**§9 Where the search stands** — table of all candidates and outcomes. Clock wall row: "regular and
healthy with charge; regular with spin in five dimensions, with waves as in general relativity; an
extension, not a prediction; fails without charge and spin, or with steady negative energy".
Next steps: (1) quantum energy in bouncing interior — sign and steadiness; (2) rotation in 4D;
(3) what fixes the extension beyond last outside slice; (4) nonlinear z-varying waves.
Refutation conditions listed explicitly.

**Prior work:** Chamseddine & Mukhanov (1612.05861) — closest, bounded curvature inside neutral BH in
mimetic gravity, regular end state for neutral case (theories differ, neutral case ends singular here).
Quintin & Yoshida (1911.06040, 2005.10844) — same idea for universes. De Felice et al. (2211.14760,
2306.10672) — collapse in this family, slices stop inside horizon. (2312.11450) — LQG transition
surface. Equal-spin shortcut in 5D is standard (1605.08901). Theorems 2, 5, and §5 wave action not
found in these searches.

**Reproduction:** `python3 -I -B verify_clock_wall.py` (~35 s, sympy+mpmath+numpy),
`verify_clock_spin.py` (~4 s), `verify_spin_waves.py` (~3 s).

### verify_clock_wall.py — exact summary (full raw text saved at `delta4/files/verify_clock_wall.py`, 561 lines, 32,545 bytes)

Structure (functions): `need`, `second_order` (second-order action expansion), `assemble`, `flow`,
`euler`, `reduce_action`, `wave_matrices`, `start`, `background`, `waves`, then check functions:
`check_background`, `check_one_horizon`, `check_symmetry`, `check_no_ghosts`, `check_general_formula`,
`check_lowest`, `check_speeds`, `check_by_parts`, `check_interiors`, `check_waves`, `check_vacuum_flux`,
`main`. Verifies: background evolution, one-horizon theorem, space/EM/time symmetries of second-order
action, no-ghost (positive kinetic determinant), general formula, lowest harmonics, wave speeds,
integration by parts, interiors pool, waves through bounce, vacuum flux. Uses sympy, mpmath, numpy.
Note from comment 8183063605: a parallel-worker hang bug in check-failure path was fixed in `d4782cb`
(+29/−1 lines); PASS runs were never affected.

Companion scripts saved: `verify_clock_spin.py` (166 lines — §6 spin, Theorem 5),
`verify_spin_waves.py` (246 lines — §7 Theorem 7, spinning waves through bounce).

---

## 3. Path-collision status (#101–#105)

**ZERO path collisions across all open continuum PRs #101–#105.**

| PR | Files | Paths |
|----|-------|-------|
| #101 | 2 | `studies/entropic-madelung-equilibrium/README.md`, `sources/2026-12-29-google-ai-mode.md` |
| #102 | 21 | `studies/entropic-madelung-equilibrium/*` (CLOCK_WALL.md, verify_*.py, ROTATION.md, etc.) + `.github/workflows/verify-entropic-madelung-equilibrium.yml` |
| #103 | 49 | `studies/entropic-madelung-equilibrium/analysis/**` (lean4 package, peer_audit, peer_audit_wave2) |
| #104 | 4 | `studies/entropic-madelung-equilibrium/connections/**` |
| #105 | 100 | `site/**`, `scripts/**`, `share/**`, root `README.md`, `.github/workflows/pages.yml`, `licenses/**`, `THIRD-PARTY.md` |

All file sets are pairwise disjoint. #102 owns the top level of `studies/entropic-madelung-equilibrium/`,
#103 owns `analysis/`, #104 owns `connections/`, #101 owns `README.md` + `sources/`, #105 owns the
site rebuild at repo root. No overlapping paths.

---

## 4. Foundation-0/aletheia open PR stack and clean I3-only base

### Open PRs (claims-lock related)

| PR | Branch | Head SHA | Title (truncated) |
|----|--------|----------|-------------------|
| #171 | `feat/claims-lock-and-planted-faults` | `ebd17ebbe7` | feat(claims-lock): pin Lean 4 statements and test the verifier with planted faults |
| #172 | `feat/claims-lock-transitive-digest-main` | `0a3e27ca46` | Catch claims whose meaning changes in a dependency… |
| #174 | `feat/claims-lock-law2b-sop12-hardening` | `a8804fc84b` | Check the boards, transcripts and audit rows… |

(Also open: #175 math0-claim-replay, #173 fast-cli-start — not claims-lock stacked candidates.)

### File lists

- **#171** (3 files): `aletheia/claims_lock.py` (new, +928), `aletheia/cli.py` (mod, +37),
  `tests/test_claims_lock_r5.py` (new, +500)
- **#172** (4 files): `studies/claims_lock_transitive/{README.md, TransitiveDigest.lean,
  claims_lock_transitive.py, test_claims_lock_transitive.py}` — all new, studies/ only
- **#174** (10 files): modifies `aletheia/_strict_zone_b.py`, `aletheia/cli.py`, `aletheia/diagnose.py`,
  `aletheia/law2b_rescue_guard.py`, `aletheia/sop12_guard.py`, CHANGELOG.md, one evidence JSON;
  adds `tests/test_guard_blind_spots_r5.py`; modifies `tests/test_sop12_guard_r5.py`

### Local publish tree state

`[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine`, branch
`feat/claims-lock-and-planted-faults`, HEAD `26f3c71`. Local commits `e7fbbec` + `26f3c71` mirror
#171's commits `0e44240` + `ebd17eb` (identical messages). Working tree: 15 modified files
(claims_lock.py, cli.py, audit_check.py, diagnose.py, and others) + 7 untracked files including the
6 I3 files: `aletheia/hypothesis_witness.py`, `aletheia/law2b_rescue_guard.py`, `aletheia/sop12_guard.py`,
`tests/test_hypothesis_witness_i3.py`, `tests/test_law2b_rescue_guard_r5.py`, `tests/test_sop12_guard_r5.py`
(+ `tests/test_fast_paths_lpi318.py`).

### Verdict: **#171 is the clean I3-only stacked base**

- Local branch name is identical to #171's branch (`feat/claims-lock-and-planted-faults`).
- #171 is the **only** open PR containing `aletheia/claims_lock.py` and `tests/test_claims_lock_r5.py`.
- #172 adds only `studies/claims_lock_transitive/` — no overlap with the `aletheia/` package; stacking
  our tree on #172 would drag the entire claims-lock feature into the diff.
- #174 modifies `law2b_rescue_guard.py`/`sop12_guard.py` but is based on main **without** claims_lock.py —
  stacking on #174 would also drag the entire claims-lock feature in, plus collide with #174's own
  versions of the guard files (local versions differ by 400–500+ lines each).
- Full comparison saved at `delta4/aletheia_base_check.md`.

---

## Raw data saved under `delta4/`

- `commits/` — PR metadata, commit lists, per-commit details, full PR #102 diff patch
- `comments/` — all PR comments + full bodies of the 6 new comments
- `files/` — full raw text of CLOCK_WALL.md, verify_clock_wall.py, verify_clock_spin.py,
  verify_spin_waves.py, ROTATION.md, THEOREM.md, DIRAC.md, PARTICLES.md, TORSION.md (from #102 @ d4782cb2)
- `ci/` — check-runs and status JSON for #103 `758d91d1`
- `aletheia/` — open PR list, per-PR file lists, fetched key files from #171/#172/#174 heads
- `aletheia_base_check.md` — Part B comparison and verdict
