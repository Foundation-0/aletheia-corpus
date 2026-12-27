# AUDIT FLASH VERDICT — Physics Axiom-Deletion Deliverable

## TOP-LINE VERDICT: PASS_WITH_PRE_SHIP_FIX

All mathematical, formal-verification, checksum, hygiene, and 3-mode parity checks pass
independently. One external prose-gate failure (A4 cliche, strict mode) in
`AXIOM_DELETION_PHYSICS_REPORT.md` line 64, plus 7 non-blocking A8 paragraph-length
warnings, must be fixed before ship. No mathematical or code fixes required.

Audit performed independently: every check was re-executed from scratch (fresh
`lake build`, fresh `leanchecker --fresh` kernel replay, fresh 3-mode Python runs,
fresh checksum and hygiene scans). Nothing was taken on trust from `FINDINGS.md`,
`lean_replay.txt`, or `receipt.json`.

## Check table

| # | Check | Result | Detail |
|---|-------|--------|--------|
| 1 | `sha256sum -c SHA256SUMS` | PASS | 13/13 OK, 0 failed, exit 0 |
| 2 | Bare `assert` scan (`rg -n '^\s*assert\b'`) | PASS | 0 hits in `verify_axiom_deletion.py`, `run_all.py` (only scanner strings inside `run_all.py` itself mention "assert") |
| 2 | Forbidden strings (`/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`) | PASS | 0 hits across all deliverable files |
| 2 | Em-dashes U+2014 | PASS | 0 files contain byte sequence E2 80 94 |
| 2 | Model/vendor/CLI names (claude, anthropic, openai, gpt, gemini, mistral, llama, ollama, cursor, copilot, vscode, codex, vibe, ...) | PASS | 0 hits (case-insensitive) |
| 3 | 3-mode parity `python3 -I -B` / `-I -O -B` / `-I -B -W error` | PASS | All 3 exit 0: "PASS: 17 models, 31 negative controls rejected as predicted"; receipts byte-identical, sha256 `d8b986ff2302dabe87730881d906db792c037ff4c8f2ea9e71e677d66046323a`, matching stored `receipt.json`; 17/17 models, 31/31 controls rejected for pre-named reasons |
| 3 | Temp-file cleanup | PASS | `run_all.py` uses `tempfile.TemporaryDirectory` (auto-cleaned); `verify_axiom_deletion.py` has zero `/tmp`/`tempfile` references; `check.sh` uses `mktemp -d` with `trap rm -rf EXIT`. Nothing left behind |
| 4 | Forbidden Lean tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`, `ofReduceBool`, `#eval`, `#reduce`, `Classical.`) | PASS | 0 hits in `AxiomDeletionPhysics.lean` (1718 lines) and `ExactRing.lean` (533 lines) |
| 4 | Fresh `lake build --wfail` | PASS | "build: ok, no warnings" |
| 4 | `check.sh` runs `--fresh` + axiom footprints | PASS | Verified by reading `check.sh`: it runs `lake env leanchecker --fresh AxiomDeletionPhysics` and audits `#print axioms` of every theorem in both modules |
| 4 | Fresh `leanchecker --fresh` replay (re-executed by auditor) | PASS | exit 0, "fresh kernel replay: ok" |
| 4 | Theorem count | PASS | 116 theorems in `AxiomDeletionPhysics.lean` + 84 in `ExactRing.lean` = 200 total; matches `lean_replay.txt` exactly |
| 4 | Axiom footprint | PASS | 77 theorems use no axioms; 118 use `[propext]`; 5 use `[propext, Quot.sound]`. ZERO `sorryAx`, ZERO custom axioms, ZERO `Classical.choice`. Footprint is at most `{propext, Quot.sound}` as claimed |
| 4 | `lean_replay.txt` consistency | PASS | Recorded source hashes match `SHA256SUMS`; recorded axiom list matches the fresh audit |
| 4 | Mathematical spot-audit of headline theorems | PASS | All inspected statements genuine, bidirectional where claimed, non-vacuous (detail below) |
| 5 | Prose gate `README.md` | PASS | 0 failures, 0 warnings |
| 5 | Prose gate `FINDINGS.md` | PASS (warnings) | 0 failures, 2 warnings (A8 paragraph-too-long, lines 3 and 7) |
| 5 | Prose gate `AXIOM_DELETION_PHYSICS_REPORT.md` | FAIL | 1 failure (A4 cliche "stated plainly", line 64) + 5 warnings (A8, lines 36, 52, 56, 83, 94) |

Note on check 5: the gate script was NOT at the auditor-instructed path
`~/.agents/skills/apros/scripts/verify_apros_gate.py` (that directory does not exist).
It was located and executed from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py`
with flags `--dupes --strict`.

## Mathematical spot-audit notes (line-referenced, statement types inspected directly)

Definitions verified first: `Null` (L34), `Sym` (L35), `Skew` (L36), `PSD` (L38),
`Representable` (L776: `∃ J M, Skew n J ∧ Sym n M ∧ PSD n M ∧ Null n (app n J s) ∧
Null n (app n M e) ∧ F = flow`), `FrictionOnly` (L781), `Along` (L785),
`EqualTurns` (L1409), `Planar` (L1513). The degeneracy hypotheses `M e = 0`, `J s = 0`
are present inside `Representable` exactly as claimed.

- **L393 `gradient_flow_has_no_rotation`** — `(hM : Sym n M) (hp : PSD n M) (hH : Sym n H)
  (hw : 0 < w) (h : ∀ i < n, M(H(M(H x))) i = -w * x i) → Null n x`. Genuine. `hw : 0 < w`
  makes the hypothesis non-vacuous (w ≠ 0 is used to cancel). Proof derives
  `w * zᵀMz = 0` from PSD-ness and cancels w. No vacuous hypotheses.
- **L422 `magnetic_law_not_gradient`** — `(hM : Sym 3 M) (hp : PSD 3 M) (hH : Sym 3 H)
  (h : ∀ v, ∀ i < 3, cross v b i = -M(H v) i) → Null 3 b`. Genuine no-go; hypothesis
  quantifies over ALL velocities v, so it cannot be satisfied trivially. Reduces to L393
  with `w = b·b`, handling `b·b = 0` separately via `null_of_dot_self`.
- **L825 `representable_iff`** — `Representable n F e s ↔ dot n F e = 0 ∧ (0 < dot n F s ∨
  Null n F ∨ (dot n F s = 0 ∧ ¬Along n e s))`. Genuine bidirectional iff. Forward
  direction extracts the three cases from PSD/skew structure; reverse direction builds
  explicit witnesses: `friction_only_iff` for the first two cases and an explicit wedge
  (rank-2 skew) construction `J i j = (w·w)⁻¹ (F i w j - w i F j)` with `w` = e projected
  off s, for the third. Symmetric PSD `M`, skew `J`, and degeneracy `M e = 0`, `J s = 0`
  all appear in `Representable`. Matches the claimed characterization exactly.
- **L699 `first_law_iff_degeneracy`** — `(∀ s, dot (flow J M e s) e = 0) ↔ Null n (app n M e)`.
  Genuine iff; the forward direction instantiates `s := M e`, so it is non-vacuous.
- **L720 `second_law_iff_degeneracy`** — `(∀ e, 0 ≤ dot (flow J M e s) s) ↔ Null n (app n J s)`.
  Genuine iff; forward direction constructs the explicit violating energy gradient
  `(P+1)/Y · J s` — non-vacuous.
- **L905 `reversible_iff_no_production`** — `(Representable F ∧ Representable (-F)) ↔
  F·e = 0 ∧ F·s = 0 ∧ (Null F ∨ ¬Along e s)`. Genuine iff, proved by rewriting through
  L825 twice.
- **L1087 `even_clock_has_no_arrow`** — symmetric relation `R`, symmetric `τ`, and
  `S b - S a = φ (τ a b)` imply `S a = S b`. Genuine; hypotheses are substantive
  (symmetry of R and τ), conclusion non-trivial.
- **L1105 `horizon_null_but_not_kernel`** — 4-part conjunction: horizon direction has zero
  length (`horizonForm 0 1 0 1 0 = 0`) yet is not in the kernel (`... 1 0 0 1 ≠ 0`); the
  FULL form is nondegenerate for every `f` (`(∀ c d, form f a b c d = 0) → a = 0 ∧ b = 0`);
  and for PSD `G`, zero quadratic value implies kernel. All parts verified by direct
  computation in the proof; non-vacuous.
- **L1198 `unified_clock_cessation`** — conjunction of iff's: hovering-clock rate zero ↔
  kernel ↔ `r = rs` (given `0 < r`, `rs ≤ r`, `c ≠ 0`), and entropy-clock `rateSq = 0 ↔
  Null (M s)`. Genuine; hypotheses `hr`, `hc` are used (r⁻¹ exists, c² ≠ 0 cancels).
- **L1449 `shell_defect_two_sided`** — given `EqualTurns m s T` and `δ(1+s²) = 2s²`:
  `(2m)²δ ≤ 8 ∧ 2 ≤ ((2m)²+1)δ`, i.e. exactly `2/(N²+1) ≤ δ ≤ 8/N²` for `N = 2m`.
  Non-vacuous: `EqualTurns` is inhabited (e.g. m=1, s=1, T = [0,1]) and the Python
  receipt independently exhibits 10 exact three-point triples. Both bounds proved from
  `equal_turns_step_size` (L1417: `1/(2m) ≤ s ≤ 1/m`).
- **L1518 `helical_separation`** — `((ν·v)(t'-t))² ≤ |ν|² |x(t')-x(t)|²` for planar orbits.
  Genuine; proved via `cauchy_schwarz` after computing `ν·(x(t')-x(t)) = (ν·v)(t'-t)`.
- **L1547 `helical_no_return`** — `Planar` + `ν·v ≠ 0` + `t ≠ t'` → no ambient return.
  Non-vacuous hypotheses, both used in the proof.
- **L1562 `in_plane_drift_can_return`** — concrete positive witness (unit circular orbit,
  half-period 2, in-plane drift speed 1 returns). An existence example with explicit
  hypotheses `h0`, `h2`; genuine counterpoint to L1547, not a vacuous truth.
- **L1599 `retained_energy_bounds`** — `1 - n g ≤ (1-g)ⁿ` and `(1 + n g)(1-g)ⁿ ≤ 1` for
  `0 ≤ g ≤ 1`, all n. Genuine, proved by induction.
- **L1639 `no_uniform_lossless_threshold`** — takes the Archimedean property as an EXPLICIT
  hypothesis argument `(arch : ∀ g > 0, ∃ n, 1 ≤ n·g)`; correctly non-vacuous (the
  statement does not smuggle in completeness of reals).
- **L1670 `conserved_iff_symmetry`** — `(J e)·c = 0 ↔ (J c)·e = 0` for skew J. Genuine iff
  via `skew_adjoint`.
- **L1704 `causal_cone_iff_local`** — `(∀ t a b x, agreement on t-step cone → equal run)
  ↔ (∀ a b x, agreement on neighbours → F a x = F b x)`, over arbitrary types X, S.
  Genuine bidirectional iff; both directions proved (forward by instantiating t=1,
  reverse by induction on t).

**Tactic soundness (`xring`/`xlc`, `ExactRing.lean` L343-391, L513-531):** `xring`
reifies both sides to a normal form `Tm`, has the KERNEL evaluate the certificate
(`Kernel.whnf` on `Tm.check ta tb`, requiring it to reduce to `Bool.true`), and closes
the goal with the proved theorem `Tm.sound`. This is sound reflection, not an unsafe
cast; `Tm.sound` itself appears in the axiom audit depending only on `[propext]`.
The fresh `leanchecker --fresh` replay independently re-verifies every proof term in a
new kernel, which covers any residual doubt about tactic implementation.

## Pre-ship fixes required (itemized)

1. **BLOCKER (prose gate, strict mode):** `AXIOM_DELETION_PHYSICS_REPORT.md` line 64 —
   heading `## 4. Novelty, stated plainly` triggers A4 cliche "stated plainly".
   Reword the heading (e.g. `## 4. Novelty` or `## 4. Novelty classes`).
2. **Non-blocking warnings (7 x A8 paragraph-too-long, limit 420 chars):**
   `FINDINGS.md` lines 3 (462 chars) and 7 (1612 chars);
   `AXIOM_DELETION_PHYSICS_REPORT.md` lines 36 (1799), 52 (469), 56 (451), 83 (514),
   94 (865). Splitting these paragraphs would clear all warnings; they are not
   gate failures.
3. **Checksum regeneration:** any edit to the three markdown files invalidates
   `SHA256SUMS`; re-run the receipt/checksum step after fixing items 1-2
   (`sha256sum` over all deliverable files, then re-verify `sha256sum -c` exits 0).
4. **Informational (no action required for the deliverable itself):** the apros gate
   script referenced as `~/.agents/skills/apros/scripts/verify_apros_gate.py` does not
   exist at that path; the working copy is
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py`.

No mathematical, Lean, Python, checksum, or hygiene fixes are required. All 200 theorems
replay in a fresh kernel with axiom footprint at most `{propext, Quot.sound}`; all 17
models pass and all 31 tampered controls are rejected for their pre-named reasons in
all three interpreter modes with byte-identical receipts.
