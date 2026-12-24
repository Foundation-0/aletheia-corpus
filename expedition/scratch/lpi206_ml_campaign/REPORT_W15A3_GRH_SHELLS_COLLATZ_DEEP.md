# W15-A3: GRH shells and Collatz rotating cuts

Evidence is from the already-present snapshots under `w15a_portals/repos`, not a fresh upstream checkout. The first conclusion is about the statement's **type**, not an independent proof verification. The Collatz Lean files prove an implication from a `Grid`; they do not instantiate the large grid, the Barina verification, or the strict logarithmic bound. The compiled-project verdict for this checkout is open.

## GRH: statement and provenance

In `repos/binary-goldbach-chowla/Migrated/lsernau/grh-lean/grh_show_term/src/Statements.lean`, which imports `Mathlib`, the exact definition is:

```lean
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0
```

`New/Reduction/OneSidedBound.lean` ends with `theorem grh : DirichletLNonvanishingRightOfHalf := by`. The type quantifies over all positive moduli via `[NeZero N]`, all complex Dirichlet characters, and complex s with Re s > 1/2; the sole explicit exception is the pair of principal character and s = 1. The disjunction does not mean that every principal character is excluded. This is the usual half-plane formulation for Dirichlet L-functions, with Mathlib's value at the pole excluded. It is not the GRH for every number-field Dedekind zeta function or every automorphic L-function. The exact other challenge definitions and theorems are in `Statements.lean` and `Main.lean`; `New.Main` derives critical-strip zeros on the line by functional equation and the zeta statement by symmetry. A type inspection is not a proof audit of Mathlib definitions or the full transitive closure.

The local `shortgrh.html` is a **separate, dated external self-report**, source commit `72fead10`, Lean 4.35.0, Mathlib `56a00585`. It reports challenge matching, standard axioms `propext`, `Classical.choice`, `Quot.sound`, kernel replay and external checker passes; the second readable-edition run stopped for memory and has no verdict. The migrated Goldbach snapshot uses Lean 4.36.0, under parent repository commit `ed8973cdab5372e520a9be0f301d96791eddc615`. Its ancestry and precise equivalence to that earlier checked source are not established here. No local full build, closure scan, challenge comparison, or `#print axioms` was run. Counts of `sorry` do not substitute for those checks; neither source prose nor this report establishes independent mathematical acceptance.

## The stripped operators

The complete `New.grh` proof uses much more than the two selected frame files. One visible chain is:

1. On a finite-index unitary frame, form Gram matrices and leading minors; bound minors under partial unitriangular changes and build short dual lifts via determinants/Cramer's rule. A gauge takes a vector through `g⁻¹` and measures coordinate sizes. `GaugesDifferLe r g g' l t` compares quotient lifts of the two gauges modulo `r`.
2. `GaugesDifferLe.of_succ` decomposes `ω = αζ + ω₀`, lifts the orthogonal remainder one level up, then corrects the lifted coefficient by `μ f'`. The size exponent changes from `t` to `t + 4c + 12`; iterating across j floors gives `t + (4c + 12)j`. This is recursion on a flag/orthogonal quotient, not a mere relabeling of a Strassen dual certificate.
3. `IsCutBessel` extends `IsCutPair b f rep (FullOrCut.select F₀ F)` and `RealPlaceSizes 𝔰 ρ s b`, plus the condition that every matrix commuting with the representation is scalar. The cut has bounded support and controlled L² error/decay. `dyadicShell` partitions positions by the least i with every entry of `x−1` bounded by `2^i`. Local pairing estimates are integrated over shells to prove finiteness of a nonnegative majorant and bounds on floor forms. Despite the filename, the group is at the complex place over a real place.
4. For the proof's special modulus/prime data the visible reduction defines a weighted prime remainder `R_q(x)`, gets `R_q(x) ≤ φ(q) log(b)^6/m + |R_q(x₁)| + log(b)|R_1(x₁)|`, takes `m ≍ √x` and distant cutoff x₁, uses prime-number-theorem bounds, and obtains `R_q(y) ≤ y^(-1/2+ε)` eventually. The one-sided criterion then yields the displayed nonvanishing theorem. The necessary long chain connecting the frame integrals to the main inequality includes substantial additional number-theoretic and representation-theoretic files and is **not independently audited here**.

The prior local `scratch/portal_lsernau_abc_lean/ENGINE_DISSECTION_AND_SOP27.md` describes `abc-lean` Seed via tensor preorder/Strassen duality and a self-referential +1/4 circle construction, and later full-norm/Hilbert geometry. These selected GRH files instead expose flag recursion, determinants, cut Bessel functions and Haar/shell integration. The distinct operations and types disprove an identification **at these inspected seams**; a universal absence claim over both enormous import closures would require a closure-wide dependency audit. `DAZE` local notes describe resolvent/Schur or Green constructions and an attempted zeta bridge; no intertwining map from those operators to these Bessel floor forms or from their hypotheses to the one-sided remainder is supplied. Similar words such as dual, kernel, and norm are not a transfer theorem.

## Other portals and `leck`

The 26 entries of `papers_inventory.tsv` are a website inventory, not 26 independently verified formal proofs. Promising review candidates include the smooth-intervals repository and its precise target/assumptions; the Corrádi–Kátai statement explicitly assumes GRH; the twin-prime titles specify finite fields, not the integer twin-prime conjecture. An Elliott title is an author claim, not a checked Elliott–Halberstam theorem. `GBPF-DepRebuild` has a branch snapshot but no local checkout here; no conclusions about its content are justified. Check target statements, axioms, dependency pins and independent replay before contribution decisions.

`repos/leck/README.md` describes an incremental Lean 4 verifier: official Lean kernel by default, dependency replay/store and goal/type/axiom matching. It also contains `leck-kernel`, a separately implemented Rust kernel, experimental for project verification and usable standalone on supported exports. These are different trust and performance paths; importing an export is not independent validation of the intended statement. Upstream reports benchmark numbers for selected Goldbach workloads, not measurements on this host. A useful comparison with `leanchecker` and the actual `verge` target requires matching input commits, toolchains, frozen goal and axiom policy, cold/warm stores, peak memory, and negative controls. No benchmark was performed here.

## Collatz: exact audited assumptions

Both complete sources were read. Repository HEAD `7dfd90ae7c7b3bc4edf8199f19466fdd67497181`; `lean/lean-toolchain` pins `leanprover/lean4:v4.19.0`; `lakefile.toml` pins Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. In the project directory the installed binaries report Lean 4.19.0 and Lake 5.0.0-6caaee8. However `.lake/packages/mathlib` is absent. A 4.36.0 Mathlib cache elsewhere is a different revision/toolchain. A build would fetch/build dependencies, so it was not run; no successful local Lean check or axiom output is claimed. The files print axioms when compiled, but source text cannot establish the printed result.

The exact transition and counted odd inputs are `T n := if n % 2 = 0 then n / 2 else (3*n+1)/2` and recursive `count`. The `Grid q h D W K L b` proposition requires `0<D`, `0<W`, `h<q`, `4*D*W ≤ b j ∧ b j < 12*D*W` for every `j<q`; its `high` field is the all-high-level arithmetic guard, and `low` universally requires a below-D iterate within L for all low-level crossing candidates. All are explicit input assumptions, not computed certificates in the Lean source.

The precise grid fields in `FibreBarrier.lean` are:

```lean
structure Grid (q h D W K L : ℕ) (b : ℕ → ℕ) : Prop where
  positive : 0 < D
  scale : 0 < W
  slope : h < q
  band : ∀ j<q, 4*D*W ≤ b j ∧ b j < 12*D*W
  high : ∀ j<q, 3^K*(3^(borrow h j)*b j) + 3^(borrow h j)*W ≤
                  3^K*(2*b (other q h j))
  low : ∀ j<q, ∀ k<K, ∀ x : ℕ, D≤x → W*(4*x+1)≤3^k*b j →
          3^k*b (other q h j)<3^(borrow h j)*W*(2*x+1) →
          ∃ t≤L, T^[t] x < D
```

Here `borrow h j := if j < h then 1 else 0` and `other q h j := if j < h then q+j-h else j-h`. The theorem `first` also uses the nonnegative exponents and positivity encoded by the grid; `floor` requires the orbit to stay at least D through `p+L` and `x ≤ T^[p] x`. These requirements are strengthened to a permanent floor and a loop in `cycle_bounds`.

```lean
theorem jump_law (n x y : ℕ) :
    T^[n] (x+2^n*y)=T^[n] x+3^(count n x)*y

theorem cycle_bounds {q h D W K L P H n x : ℕ} {b : ℕ → ℕ}
    (G : Grid q h D W K L b) (det : q*H=h*P+1)
    (a : ∀ t, D≤T^[t] x) (loop : T^[n] x=x)
    (high : count n x*P<n*H) :
    n*h≤q*count n x ∧ q≤n ∧ h≤count n x
```

`third_grid` proves only the arithmetic determinant `(2605281674813:Nat)*753110839881=1643749725074*1193652440098+1` by `decide`. It is **not** a `Grid` witness. Barina's verification below `2^71`, the positive cycle product and strict `high`, the actual row-2 guards and crossing descents, and passage from a nontrivial cycle to the floor are external inputs. The author's row 2 report gives one full native run and 12 independently checked chunks, not a second full independent run. Equality in the derived length bound is allowed; the work does not prove existence of a cycle. The advertised ordinary step count is 4,249,031,399,887, the sum of shortcut and odd counts.

## Continued fractions and floor changes

The reproducible exact rational probe and three byte-identical outputs are in `w15a3_work/`. It brackets log 2 and log 3 by finite positive atanh series with rigorous geometric tails, obtains the same partial quotient at both ends, and computes n=1..30 using `Fraction` alone. Here n=0 is the integer part. A denominator q below means odd count; a row's paper variables `(q,h)` mean (shortcut steps, odd count).

| Item | (steps, odd count) | CF location |
|---|---:|---|
| row 0 | (217,976,794,617, 137,528,045,312) | upper principal n=23 |
| lower neighbor P/H | (1,193,652,440,098, 753,110,839,881) | lower principal n=24 |
| row 1 | (1,411,629,234,715, 890,638,885,193) | n=25 intermediate m=1 of 7 |
| row 2 | (2,605,281,674,813, 1,643,749,725,074) | n=25 intermediate m=2 of 7 |
| next upper intermediate | (3,798,934,114,911, 2,396,860,564,955) | n=25 intermediate m=3 of 7 |
| next upper principal | (8,573,543,875,303, 5,409,303,924,479) | n=25 m=7 |

Each row equals row 0 plus m copies of the lower neighbor and has determinant one with it. **2^71 does not itself select row 2**: the paper chooses and tests that grid. The elementary Eliahou/Sinisalo necessary inequality is `0 < (t/k) ln 2 − ln 3 < 1/(3D)`. At D=2^71 its least candidate odd count is 72,057,431,991; Hercher's separate odd-run result removes that candidate and gives row 0 when combined with the scalar constraints. The rotating cuts give the stronger row-2 bound conditional on their separate finite verification.

For the elementary scalar inequality, the probe's candidate search gives: D=2^72, 2^73, 2^75 -> `(217976794617,137528045312)`; D=2^80 -> `(3798934114911,2396860564955)`. This uses the standard best-upper-intermediate property of continued fractions to identify the least denominator among all rational slopes; the script directly checks the enumerated upper intermediates and interval signs, not a formal Lean proof of that theorem. A hypothetical floor requires independent convergence verification. The paper gives thresholds ~5.10125e22 and ~3.80764e23 for the classical argument to eliminate row 0 and row 1 respectively. For a row-3/4 slope, arithmetic adjacency is necessary infrastructure, not a certificate: provide the full integer cuts and independently verified `high`/`low` sweeps at a justified floor. The paper observes that establishing both tests uniformly along all upper convergents at fixed D would imply eventual descent below D for every x≥D; with the lower range verified, this is the full convergence assertion. It is a real obstruction, not evidence that any particular next finite row must fail.
