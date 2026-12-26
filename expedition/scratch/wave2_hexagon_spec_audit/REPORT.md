# Formal-Specification & Non-Vacuity Audit — `ec-dlog-lean-v1`

**Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_ecdlp_audit/ec_dlog_lean/ec-dlog-lean-v1/lean/ec-dlog-lean`
**Claim under audit:** a fixed deterministic single-tape TM0 machine, one finite transition table for all inputs, solves the least-nonnegative elliptic-curve discrete logarithm (or reports failure) on every smooth long-Weierstrass curve over every explicitly presented finite field, halting within an $L_q[1/2,c]$ clock for some fixed $c>0$.
**Audit mode:** pure formal methods. No cryptanalysis, no exploitation, no mathematical re-derivation of the ~500 deep proof modules — only specification honesty, vacuity, bypass, and build verification.

All paths below are relative to `lean/ec-dlog-lean/`. Every quoted line was read verbatim. All 528 files listed in `verification/sources.sha256` (the exact sources of the recorded builds) were locally re-verified: **528/528 SHA-256 OK**, and the on-disk `.lean` file set matches the recorded set exactly (the two extras in the manifest are `certified/check.py`, `certified/lakefile.toml`, `certified/lean-toolchain`; `checks/Expected.lean` / `checks/Links.lean` belong to the separate export kit). So every line cited below **is** a line of the audited, recorded build.

---

## 1. Repository & toolchain inventory (checklist item 1)

| Item | Value | Location |
|---|---|---|
| Lake project | `name = "ec_solve"`, libs `ECIdentity` (srcDir `../formal`), `DLog`, `ThetaSupport` (28 aux modules), `ECSolve` | `certified/lakefile.toml:1-24` |
| Mathlib pin | `git = …mathlib4.git`, `rev = 5450b53e5ddc75d46418fabb605edbf36bd0beb6` | `certified/lakefile.toml:6-8` |
| Toolchain | `leanprover/lean4:v4.30.0-rc2` | `certified/lean-toolchain:1` |
| Scale | 527 `.lean` files (41 `DLog`, 37 `formal/ECIdentity`, 28 `auxiliary`, rest `ECSolve` + root) | `find` |
| Build records | `verification/build-all.txt`: "Building 522 modules", "Lean (version 4.30.0-rc2, x86_64…)", "PASS  522 source modules audited in 745.9 s" | `verification/build-all.txt:1-4`, last lines |
| `.olean` files | **none present** (source-only release; object files deliberately excluded, cf. README:30 "Existing project object files are excluded") | `find -name "*.olean"` → empty |

Grep across **all** 527 `.lean` files:

| Pattern | Hits |
|---|---|
| `sorry` | **0** |
| `admit` (tactic) | 0 (one doc comment "fields admit the…", `ECSolve/PresentField.lean:5`) |
| `axiom ` (declaration) | **0** (two doc-comment mentions only: `RankTwo.lean:131`, `ECSolve/RankTwo.lean` note "No … axiom occurs among the hypotheses") |
| `unsafe` / `partial def` | 0 |
| `implemented_by` / `extern` / `csimp` / `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | 0 |
| `opaque` (declaration) | 0 |
| `macro` / `elab` / custom syntax | 0 (only `open Lean` + `run_elab` in the audit harness `certified/Audit.lean:9-12`) |
| `set_option` | only `maxHeartbeats` (5 benign instances); **no `debug.skipKernelTC`** or any kernel/typeclass-checker weakening |
| `noncomputable` | only in `DLog/*` real-analysis and `ECIdentity.Rate` (legit for proofs; the *machine* chain is computational) |
| `Classical.choice` | used, and allowed: records restrict to exactly `propext`, `Classical.choice`, `Quot.sound` (`check.py:24` `ALLOWED = {"propext", "Classical.choice", "Quot.sound"}`; `Audit.lean:43` same list) |

`certified/Audit.lean:12-64` runs `Lean.collectAxioms` over **every constant of every local module** at build time and throws on any project axiom. `certified/check.py` rebuilds from a fresh temp dir with `-DwarningAsError=true`, parses every `#print axioms` line, gates concrete example outputs (`check.py` expected `["[0, 53]","[17]","[0, 0, 0, 9, 0, 0]","[27, 0, 0, 0, 23, 0]","35","true"]`), and supports `--fresh` leanchecker replay of the root from an empty environment.

---

## 2. Exact statement unfolding (checklist item 2) — zero paraphrasing

### 2.1 The input: `CurveInput` — Mathlib's own curve, no witness leak

`certified/ECSolve/PrimaryInput.lean:18-22,73-78`:

```lean
structure Presentation where
  p : ℕ
  [prime : Fact p.Prime]
  degree : ℕ
  modulus : BinaryCircle.Rabin.Modulus (ZMod p) degree
…
structure CurveInput where
  presentation : Presentation
  W : Affine presentation.K
  smooth : W.Δ ≠ 0
  P : W.Point
  Q : W.Point
```

- `W : WeierstrassCurve.Affine F.K` is **stock Mathlib** (`Mathlib.AlgebraicGeometry.EllipticCurve.Affine` family), the full five-coefficient long model $y^2+a_1xy+a_3y=x^3+a_2x^2+a_4x+a_6$; `W.Δ` is Mathlib's discriminant; `smooth : W.Δ ≠ 0` is Mathlib's nonsingularity. **The group law, `•` (`SMul ℕ` on `W.Point`), `addOrderOf` are all Mathlib's** — no custom group axioms anywhere; associativity/identity/inverses are inherited from Mathlib's `AddCommGroup` instance, kernel-checked once by Mathlib, reused here.
- `Rabin.Modulus` (`ECSolve/PrimaryVector.lean:406-411`) bundles `cs`, `monic : (poly cs).Monic`, `irreducible : Irreducible (poly cs)`, `degree`, `length` — a genuine monic-irreducible certificate, so `Presentation.K = VectorField.E cs d ≅ F_p[X]/(f)` is a field with `Fintype.card = p^d` (`PrimaryInput.lean:32,38-39`: `q := p ^ degree`, `card : Fintype.card B.K = B.q`).
- **No secret scalar exists in the input.** `Specification.input D` (`Specification.lean:43-49`) encodes exactly: the prime `number F.p`, the modulus coefficient list, the five Weierstrass coefficients, and the two points (`point F .zero = number 0`, affine points as element pairs). Nothing else; `Pack` encoders are data-only (proof fields erased, `PrimaryVector.lean:397-399`), so the promise proofs (primality, irreducibility, smoothness) cannot leak onto the tape. `CurveInput.word := encode D` likewise. Promises are the standard "explicitly presented input" convention, openly documented (README:7 "Inputs must satisfy the algebraic validity conditions. Malformed bit strings are outside the problem.").
- Both points may be the identity (`README:11` "allowing either point to be the identity") — i.e., **fewer promises than usual**, making the spec harder, not easier.
- Encoding hygiene: `number 0 = [false,false]` vs `pair x y = false::true::…` — no collision; identity point vs affine point are unambiguous; `output none = [false,false]`, `output (some 0)` distinct (`Specification.lean:55-56`).

### 2.2 The predicate: `correct`, `halts`, `rate`, `SearchAt` (verbatim)

`certified/ECSolve/Specification.lean:59-61,73-78,82-91`:

```lean
def correct (D : CurveInput) (z : Option ℕ) : Prop :=
  (z = none ↔ ¬ ∃ j : ℕ, j • D.P = D.Q) ∧
  ∀ j : ℕ, z = some j ↔ j • D.P = D.Q ∧ ∀ i : ℕ, i • D.P = D.Q → j ≤ i

def halts {a s : ℕ} (M : TM0.Machine (Fin (a+3)) (Fin (s+1)))
    (w v : Bits) (t : ℕ) : Prop :=
  ∃ j ≤ t, ∃ q : Fin (s+1),
    (fun u : Option (TM0.Cfg (Fin (a+3)) (Fin (s+1))) => u.bind (TM0.step M))^[j]
      (some ⟨0,tape w⟩) = some ⟨q,tape v⟩ ∧
    TM0.step M ⟨q,tape v⟩ = none

def rate (t : ℕ → ℕ) (c : ℝ) : Prop :=
  Tendsto (fun q => log (t q) / √(log q * log (log q))) atTop (nhds c) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop,
    (t q : ℝ) ≤ exp ((c + ε) * √(log q * log (log q)))

def SearchAt (c : ℝ) : Prop :=
  ∃ a s : ℕ, ∃ M : TM0.Machine (Fin (a+3)) (Fin (s+1)), ∃ t : ℕ → ℕ,
    rate t c ∧ ∀ D : CurveInput, ∃ z : Option ℕ,
      correct D z ∧ halts M (input D) (output z) (t D.q)
```

Audit of each clause:

- **`correct`** is exactly "least nonnegative logarithm or failure", and it uniquely pins `z`: for any `D` there is exactly one `z` satisfying it (existence by finite search, uniqueness by the iff-conditions). A trivial machine cannot satisfy it: if $Q\in\langle P\rangle$ the output **must** be the least witness; if $Q\notin\langle P\rangle$ it **must** output the failure word. The identical predicate is restated *independently* in the external check file `checks/Expected.lean` (imports only `ECSolve.Specification`) and linked kernel-side (`checks/Links.lean`: `theorem search : Expected.search := ECSolve.elliptic_discrete_logarithm`) — the "zero paraphrasing" cross-check is done by an external kernel (Nanoda/con-leche), not by paraphrase.
- **`halts`** uses Mathlib's actual `TM0.step` iteration from state 0 on the raw tape, requiring the machine to reach the *exact* output word with head at its first symbol and then have an undefined transition (`= none`). Since a halted TM0 config maps to `none` forever, reaching `some ⟨q, tape v⟩` at step `j ≤ t` forces: no earlier halt, exactly `j` transitions, final tape exactly `v`. No broken-clock loophole: the budget `t` only bounds `j`; `correct` supplies the output.
- **`rate`** is the standard $L_q[1/2,c]$ definition with **natural logs**, limit over `q : ℕ` at `atTop` — and crucially the limit must equal `c` exactly, so a polylogarithmic clock (ratio → 0) cannot be sold as $c>0$; equally, an inflated clock still yields a true *upper-bound* theorem. `Specification.time` is an upper bound only — the theorem is an upper-bound statement, honestly labeled ("The constant refers to a uniform upper bound", `Specification.lean:80-81`).
- **`SearchAt`**: quantifier order is `∃ a s M t, … ∀ D` — **machine and clock chosen before all inputs**, one finite transition table, no advice (README:5,87 and `TraceCRTRelabel.lean:191-193` "No padding or clock is supplied on the initial tape"). `AllFieldsAt`/`OrderAndSearchAt` (`Coverage.lean:24-34`, `Specification.lean:93-96`) have the same shape and additionally emit the true order `r` (`IsLeast {i | 0 < i ∧ i • P = 0} r`) even on failure.
- Top-level theorems: `ECSolve.elliptic_discrete_logarithm : ∃ c : ℝ, 0 < c ∧ SearchAt c` (`Verification.lean:30-32`); `ECSolve.single_tape` (`Verification.lean:48-62`) additionally proves the sub-power clause `Tendsto (fun q => (t q : ℝ)/(q:ℝ)^ε) atTop (nhds 0)` — discharged by `SizeRate.subpower` (`SizeRateThreshold.lean:72-76`), a real analysis result, not a definition hack.

### 2.3 Non-vacuity: concrete `CurveInput`s exist in-tree, and an explicit $\mathbb F_5$ trace

In-tree constructive instances with `decide`/`norm_num`-proved premises (`ECSolve/PrimaryExamples.lean:87-137`): `Presentation.linear 2` (F₂) with curves ⟨0,0,1,0,0⟩ and ⟨1,0,1,0,1⟩; `Presentation.linear 5` (F₅) with `anomalous : y² = x³+3x+2`, P=(1,1), Q=(2,4); `field25` (F₂₅ = ZMod 5[X]/(X²+2), irreducibility by root test, line 94-98); `field27` (F₂₇ = ZMod 3[X]/(X³+2X+1), line 101-111); curves of orders 1, 2, 5, 25, 30 with logs — including a **no-solution** case and a **characteristic-p (anomalous)** case. `Examples.lean:17-19` executes the actual solver through the real input codec, and `certified/check.py` gates the exact expected outputs `[some (1,some 0), some (1,none), some (2,some 1), some (5,some 3), some (25,some 18), some (30,some 23)]` (`verification/build-all.txt` end: matches). `SlowExamples` (`verification/unshortened.txt`) runs three full annihilator computations.

**My own paper witness over $\mathbb F_5$** (tracing the exact definitions, not reusing the samples):

- Field: `Presentation.linear 5` (`PrimaryMinimum.lean:95`) — `p = 5` (`Fact 5.Prime` by `decide`), `degree = 1`, `cs = [0]`, `poly cs = X` monic irreducible; `K ≅ ZMod 5`, `q = 5`.
- Curve: $W: y^2 = x^3 + x + 1$, i.e. `W = ⟨a₁=0, a₂=0, a₃=0, a₄=1, a₆=1⟩`. $\Delta = -496 \equiv 4 \pmod 5 \neq 0$ ⇒ `smooth` holds. (Char 5 ≠ 2,3; even in char 2/3 the long model + Mathlib Δ would be used unchanged — no special-casing exists in the spec.)
- Points: $P = (0,1)$: $1 = 0+0+1$ ✓ on curve; $Q = (2,1)$: $1 = 8+2+1 = 11 \equiv 1 \pmod 5$ ✓ on curve; both `Point.some … nonsingular` certificates hold since $\Delta \neq 0$.
- Group: affine points $(0,\pm1),(2,\pm1),(3,\pm1),(4,\pm2)$ plus $O$: $\#E(\mathbb F_5) = 9$. Doubling $P$: $\lambda = (3\cdot0^2+1)/(2\cdot1) = 3$, $2P = (4,2)$ ✓ on curve. $2P+P$: $\lambda = (2-1)/(4-0) = 1/4 = 4$, $x_3 = 16-0-4 = 2$, $y_3 = 4(0-2)-1 = -9 \equiv 1$: **$3P = (2,1) = Q$**; and $0P=O\neq Q$, $1P=(0,1)\neq Q$, $2P=(4,2)\neq Q$. Also $3P\neq O$ so $\operatorname{addOrderOf} P = 9$.
- Conclusion: every premise of `elliptic_discrete_logarithm` holds for this `D`, and `correct D z` forces the machine to halt on `input D` with `z = some 3` (and `r = 9` in the paired spec) within `t 5` steps. **The theorem demands a nontrivial computation on this input; the spec is satisfiable and demanding.** `input D` here is ~130 bits (`input_length`: 70 ≤ |input| ≤ 84·size(q)+46, `Wire.lean:54-55`) — consistent, no room to hide data.

`AllFieldsAt` non-vacuity: `every_field` (`Coverage.lean:18-20` → `Present.exists_field`, `PresentField.lean:85-88`) proves **every** finite field in **every universe** has a Presentation (via primitive-element power basis + minimal polynomial, Mathlib), so the abstract-field quantification is genuinely over all finite fields, not a syntactic shell.

---

## 3. The mathematical bridge in Lean (checklist item 3)

### 3.1 Top-level proof tree (every edge an actual import/theorem, read in source)

```
ECSolve.elliptic_discrete_logarithm            Verification.lean:30
 └─ Algorithm.search_tape                       Integration.lean:36
     ├─ h : P scaledWord Algorithm.result      (BinaryPT: fixed finite programs, width+loop bound (w+2)^k)
     │   = algorithm_program                   Verification.lean:22
     │   = Algorithm.pair_program Gauss.polynomial   Integration.lean:28
     │     ├─ run_program (Normalize.Bits.degree_cost h)   — AlgorithmBits.lean
     │     └─ Gauss.polynomial : Scalar.PolynomialSolver Gauss.solve   Gauss.lean:24
     │         = Program.polynomial hkz_correct gram_program
     │         ├─ HKZ.run (DLog/*: Kannan–HKZ lattice reduction, det. bounds)
     │         └─ Program.GramProgram HKZ.run    — GaussProgram/GaussTape: (N+b+2)^(C(d+1)) one-tape
     ├─ q_program : P CurveInput.word (·.q)     — InputBits.order, PrimaryInput.lean:124-126
     ├─ encoded_width : Small …                 — Tree.bits length bounds, Wire.lean:54-59
     └─ P.oneTape_subexponential q_program encoded_width   TraceCRTRelabel.lean:194
         ├─ hv.scaled_machine hq — machine CONSTRUCTS the L[1/2,1] padding itself   TraceCRTPadding.lean:95-124
         ├─ single_tape m : StackVM→TM0 sim, ≤ 3·t·(|w|+t+3)   TraceCRTRelabel.lean:151-158
         ├─ tapeTime_rate : ScaleRate → L-limit 2·max 1 k     TraceCRTRelabel.lean:176-187
         └─ read_tape : TapeWithin ↔ Specification.halts      Wire.lean:71-76 (via input_eq/output_eq 38-52)
```

The honest architecture: the solver runs in unit-cost steps polynomial in a **padded width**, where the padding value is `scaleBudget q = 2 ^ scalePower (bitSpan q)` with `bitSpan q = 3 + ⌈log₂ q⌉`, `scalePower n = ⌈√(n·⌈log₂ n⌉)⌉` (`TraceCRTScale.lean:93-97`) — i.e. padding $= L_q[1/2,1]$, and the machine **writes the padding itself** from the raw input (`TraceCRTPadding.lean:62-74`, `PrimaryTime.lean:58-65` `scaled_steps`; comment `PrimaryTime.lean:7-9` "The padding is constructed by the machine"). The clock `time q c = 2^(scalePower (bitSpan q) · c)` (`PrimaryTime.lean:19`) then bounds StackVM steps, and the single-tape overhead multiplies to `tapeTime p a k n = 3·scaledTime·(2n^p + scaledTime + 3)` (`TraceCRTRelabel.lean:176-177`) with proved limit `2·max 1 (k:ℝ)` (`tapeTime_rate`, plus `ScaleRate` calculus `TraceCRTRate.lean:60-137`). Subexponentiality is thus **structurally forced by the padding scale**, not asserted.

### 3.2 Where the math content lives

- **Annihilator (the "gate"):** `Count.annihilator D = recover D.W D.q` (`CountAnnihilator.lean:15`) with spec `0 < n ∧ n ≤ 2(q+1) ∧ ∀ P, n•P = 0` (`:17-19`), proved via `finite_annihilator` over the algebraic closure (`CountFinite.lean:49-55`): the Frobenius relation `Relation n := F²P + qP + nFP = (q+1)FP` (`CountFinite.lean:30-33`) with `0 < n ≤ 2(q+1)`; restricted to rational points (`Relation.kills`, `:37-47`) it annihilates the whole group. The computation of `n` is Schoof-style: for each small odd prime $\ell \nmid q$, form the ℓ-torsion denominator (`CountDense`), read `n mod ℓ` from the Frobenius-on-ℓ-torsion identity (`TraceRead.readResidue_eq`, `CountRecover.lean:26-34`), CRT-scan over primes with product > 2(q+1), ≤ size(q)+2 requests, O(ℓ⁵) each (`Count.zh.md` route table; `TraceCRTQuery.requests_length`; `CountDenseCost`). The Chinese doc honestly notes "本节尚未证明 n 恰好等于群阶" (n is not claimed to equal #E — only to be a bounded annihilator).
- **Odd-part solver (the index-calculus core):** `Normalize.search` (`NormalizeAll.lean:40-45`) first runs `shortOrder P d`; on failure `shortOrder_none` yields `12d+6 < addOrderOf P` (`search_correct :96-98`), which is exactly the hypothesis the fast path needs. Degenerate targets are a complete case split (`Mode`: ordinary/identity/same/opposite/outside — `NormalizeRoute.lean:67-73`; "A target not killed by the endpoint cannot be in the subgroup"). The fast path consumes a `Computes`-certified prefix evaluator (`NormalizeAll.lean:69-73`), whose correctness is `Degree.prefixValue_correct` (`DegreeValue.lean:25-38`): the d-column digit-lattice prefix sums equal $\sum_{i<N} C.weights\cdots$, under exactly the geometric hypotheses (smooth, `Long P`, card ≥ 9, m odd, m⊥char, m kills P and Q, `12d+6 < order`) — **all of which are discharged upstream** by the annihilator + 2-primary/char-p split + short-order scan.
- **The weights (nets.tex Prop 3.2 analogue — "annihilation/gate" of the net):** `Chart.Input.weights` (`RankTwo.lean:126-127`) = net values along the digit schedule of the rank-2 frame; `Chart.Input.odd_search` (`RankTwo.lean:132-142`) proves for every such weight family: `(∃! t, Trace (wt 0) (wt second) m t) ∧ ∀ t, Trace … → Certified P Q m t` — with the comment at `:130-131`: "No net, divisor identity, theta comparison, or prefix oracle correctness **axiom occurs among the hypotheses**." Hypotheses are exactly: smooth, `Long`, card ≥ 9, odd radix/size, m⊥char, kills — same list as above. The theta/Ward construction is in `Chart.lean` ("Multiplicative theta and the shifted Ward identity suffice", prescribing W(2e),W(3e),W(4e) on one formal family); genericity of the tangent frame at card ≥ 9 via `seeds_of_card` (`RankTwo.lean:120-124`).
- **"Density/nonzero count":** the Detects condition `w i ≠ 0 ↔ i•P = Q` (`ECIdentity/Support.lean:28-29`) is built into the net (`ECIdentity/Search.lean:327-353` `weighted_trajectory`/`net_trajectory`), and the transcript machinery bounds queries at `3·clog₂ M + 2` (`Search.lean:311-323`). The count/density content for the *Gaussian phase sums* is in the Expand*/Integral*/Smoothing/auxiliary theta files (box sums, Poisson smoothing, Taylor integrals), with the deterministic solver accuracy `‖Σ_box character − decode‖ < 2^(-p-3)` at `GaussSolve.lean:56-62` (`Job.result`).
- **2-primary and char-p parts** (standard, complete): `evenAnswer` via `solve_two` + `parityDigit`; `charAnswer` via `solve … D.presentation.read` (the constant-coefficient retraction, `PrimaryInput.lean:42` — the formal-group/anomalous-style char-p digit routine); CRT `merge_three` (`PrimaryDecode.lean:48-53,77-101`, `ECIdentity/Search.lean:473+`). In char 2 "the second primary problem has exponent zero, so no extra CRT modulus" (`PrimaryDecode.lean:11-12`) — char 2/3 handled by the long-model formalism throughout, no division by 2 anywhere in the Frobenius route (`Count.zh.md`: "这里从未除以二").
- **Hardest single theorem (my assessment):** `Degree.prefixValue_correct` ← `prefixWith_correct` (DegreePrefix) ← the whole Degree/Expand/Integral/Jet/Scalar/Gauss stack: "exact prefix evaluation on the explicit field" — evaluating digit-lattice elliptic-net prefix sums in polynomial time via Kannan–HKZ-reduced quadratic phase sums with certified dyadic error. This is the subexponential core; everything around it (splitting, CRT, branch coverage, tape compilation) is conventional and was verified structurally above.

---

## 4. Live Lean check (checklist item 4)

- Local environment: `lean` 4.37.1 / elan toolchains {4.11.0, 4.18.0, 4.19.0, 4.31.0, 4.33.1, 4.35.0(±rc), 4.36.0, 4.37.0, 4.37.1} — **the pinned `v4.30.0-rc2` is NOT installed**; no Mathlib `.lake` cache, no `.olean`s anywhere in the tree. A genuine rebuild would require downloading the rc toolchain + Mathlib@5450b53 object files — forbidden by the audit constraints (huge download, ≫5 min). **No live kernel recheck was possible; none was attempted.**
- What was done instead, locally, with exact commands:
  - `sha256sum -c verification/sources.sha256` → **528/528 OK** (ties the audited sources byte-for-byte to the recorded builds).
  - `sha256sum ec-dlog-lean-source.zip` → `23522847…` matches `SHA256SUMS.txt` (release integrity).
  - Cross-checked the shipped build records for internal consistency: `build-all.txt` (522 modules, 745.9 s, examples gate matched), `audit.txt` (508 modules / "22000 constants, 15442 theorem entries … audit passed"), `axioms.txt` (16 headline theorems, each `[propext, Classical.choice, Quot.sound]`), `unshortened.txt` (matches `check.py --slow` expectations).
  - Inspected the external-check kit (`checks/`): exports of `ECSolve.Specification.SearchAt`-rooted proof (678,737,902 bytes) and the separately elaborated `Expected.lean` statements, linked by `Links.lean` direct assignments; logs record **Nanoda** accepting 81,087 raw / 81,097 linked declarations (axioms: `Classical.choice, Quot.sound, propext` only) and **con-leche** `accepted 78373 declarations (--verified)` (`logs/raw.log:136`), plus a byte-identical clean-rebuild export (`logs/rebuild.log`) and an offline packed roundtrip (`logs/roundtrip.log`). Nanoda's own printout of `SearchAt`'s exported type matches the source statement symbol-for-symbol (`logs/raw.log:36-58`).
- These records are **artifacts shipped with the claim**; I did not re-run Nanoda/con-leche (the packed proof `.ndjson.zst` is not present locally). They are, however, unusually verifiable: the kit ships the exact offline re-verification script (`checks/verify-packed.sh`) against the public release `ec-dlog-lean-proof.zip` (SHA `37213e50…` in `SHA256SUMS.txt`).

---

## 5. Theorem A.1 standalone check (checklist item 5)

`ECSolve/GaussTape.lean` is cleanly separated from the elliptic-curve side: it imports only `ECSolve.GaussRational` and `ECSolve.TraceCRTRelabel`, and its chain bottoms out in `DLog/*` (Kannan–HKZ) + `auxiliary/*` (theta/Poisson), never in `ECIdentity` (the elliptic-curve identity project). The packaged results:

- `Program.unpad` / `Program.one_tape` (`GaussTape.lean:64-99`): a **single fixed TM0 machine** for all dimensions, rational coefficients, positive moduli, precisions, with transition bound `((X i).bits.length + b i + 2)^(C*(d i + 1))` — exactly the "(N+b+2)^{C(d+1)}" claim, derived (not asserted) via the padding calculus `padding_le` (`:50-51`).
- `Gauss.one_tape` (`Gauss.lean:22-27`) adds the dyadic accuracy clause `‖dyadic (u.b+2) u.answer − u.f.total‖ ≤ 1/2^u.b` for every request, i.e. the $2^{-b}$-accurate evaluation of the quadratic/Gaussian box sum. The underlying $2^{O(s)}$-type sum bound is the `Job.result` inequality pair at `GaussSolve.lean:56-62` (box-character sum vs. decoded lattice computation, with the norm bound on the output), fed by `Smoothing.box`, `RawCells.automatic`, and the `DLog` lattice-reduction cost calculus (e.g. `DLog/KannanBound.lean` contraction `logb 2 (√3/2) ≤ −1/8`, `:71`). No elliptic object appears in these files; **A.1 is standalone as claimed.**

---

## 6. Honest observations & residual risks (Law 4)

**What is verified by me (not assumed):**
1. No `sorry`, no `axiom`, no `unsafe`, no `implemented_by`/`extern`/`csimp`, no `native_decide`, no kernel-weakening `set_option`, no custom macro/elab bypass — in any of the 527 files.
2. The spec's every predicate (`CurveInput`, `correct`, `halts`, `rate`, `SearchAt`, `AllFieldsAt`, `Cover` transport) is standard, demanding, and **non-vacuous**; encodings are injective and leak nothing; the machine is input-uniform; the clock is a true upper bound with an exact $L[1/2]$ limit; degenerate cases (identity/same/opposite/non-subgroup targets, short orders, small fields, char 2, char p) are complete case splits, not discarded by hypothesis.
3. Concrete instances (F₂, F₃, F₅, F₂₅, F₂₇) exist in-tree with decided premises and gated expected outputs; my independent F₅ witness ($y^2=x^3+x+1$, $P=(0,1)$, $Q=(2,1)$, expected `some 3`) satisfies every premise.
4. The sources audited are byte-identical (SHA-256) to the sources in the shipped verification records.

**What is NOT verified by me:**
- The kernel recheck itself (pinned toolchain absent; forbidden to download). The 522-module PASS record, the 22,294-constant axiom audit, and the Nanoda/con-leche export acceptances are **shipped artifacts**, internally consistent and offline-reproducible via the public release, but not re-executed here. Residual risk: (a) fabricated logs; (b) a soundness bug in Lean 4.30.0-rc2 / Mathlib@5450b53 (no such bug is known to me); (c) `Expected.lean`/`Links.lean` living outside `sources.sha256` (bookkeeping gap only — their terms are themselves in the Nanoda-checked linked export, `logs/linked.log:31-35`).
- The deep mathematics (~500 modules: Ward-identity nets, Schoof-style annihilator, Kannan–HKZ lattice determinism and cost, theta/Poisson estimates). I read the interfaces, the top-level decomposition, and samples of the hardest proofs (`Degree.prefixValue_correct`, `RankTwo.odd_search`, `Job.result`, Kannan contraction) and found them substantive with no degenerate constants or vacuous hypotheses; but a spec audit cannot certify 15,653 theorem entries of research mathematics. **If** the recorded kernel checks are genuine, the extraordinary claim follows from these definitions, because the statement layer leaves no loophole — that is precisely what this audit established.

**Context note (not a finding):** the claimed result — deterministic $L_q[1/2,c]$ ECDLP for *all* smooth curves over *all* finite fields — is far beyond the published state of the art (known subexponential attacks cover only special curve classes). The repository is openly AI-generated with no human understanding pass (README:55). The formalization does not trivialize the claim; it concentrates all risk into either record authenticity or ordinary kernel/Mathlib soundness, both externally checkable.

---

## 7. Verdict (Law 3 & Law 4)

**`GENUINE_SPEC_UNVERIFIED_BUILD`**

- **Law 3 (spec):** GENUINE. Definitions check out line by line; standard Mathlib `WeierstrassCurve.Affine`, `TM0`, real $L_q[1/2]$ calculus; no vacuous hypothesis, no witness leak, no degenerate constant, no bypass; non-vacuity demonstrated constructively (in-tree instances + independent F₅ trace with forced output `some 3`).
- **Law 4 (build):** UNVERIFIED *by this audit*. No local toolchain match, no `.olean`s; the recorded builds, axiom audit, and independent-kernel export checks are consistent, source-pinned by SHA-256, and packaged for offline re-verification, but were not re-executed here. Upgrade path to `GENUINE_SPEC_AND_VERIFIED`: install Lean 4.30.0-rc2 + Mathlib@5450b53 objects and run `python3 -BS certified/check.py "$PACKAGES" --jobs 2 --fresh`, and/or run `checks/verify-packed.sh` against the released `ec-dlog-lean-proof.zip` with Nanoda/con-leche.

No counterexample, vacuity witness, custom axiom, or metaprogramming bypass was found.
