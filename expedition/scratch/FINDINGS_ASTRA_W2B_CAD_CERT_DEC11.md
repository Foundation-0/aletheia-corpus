# Wave 2B Strike 2 · CAD certificates · Dec 11
Local `astra-w2b-cad-cert` · `wave2b-strike2` · `c4d6550b38b4b7bf3c93c73156887fbdd4af6164` · synthetic only
For v = Au use the page metric A⁻ᵀA⁻¹. [Law-4][PROVED] Rows (x²,y²,xy) act on (a,c,2b). SPD iff a > 0 and ac − b² > 0.
Δ(v₁,v₂,v₃) = (v₁ × v₂)(v₂ × v₃)(v₃ × v₁). Singular data admit a second SPD fit whenever a first exists.
```lean
theorem factor (u v w : V K) : det (row u) (row v) (row w) = cross u v * cross v w * cross w u := by
theorem rationalRecovery (u v w : V Q) (L : T Q) :
    Identified u v w (squares L) ↔ Δ u v w ≠ 0 ∧ SPD (recover u v w (squares L)) :=
theorem ambiguity {u v w : V K} {s : T K} {m : M K} (h : Δ u v w = 0)
    (g : Good u v w s m) : ∃ n, Good u v w s n ∧ n ≠ m := by
theorem abstainIff (u v w : V Q) (L : T Q) :
    calibrate u v w L = none ↔ ¬Identified u v w (squares L) := by
theorem union_spec (xs : List (Interval K)) :
    Chain (normalize xs) ∧ ∀ x, Covers x (normalize xs) ↔ Covers x xs := by
theorem canonical (bs : List (Box K)) (es : List (Edge K)) :
    let xs := canonicalize bs es
    xs.Nodup ∧ (∀ p, Covers xs p ↔ ∃ e ∈ es, Retained bs e p) ∧
    ∀ s ∈ xs, ∀ t ∈ xs, ∀ p, Interior s p → On t p → s = t := by
theorem shoelaceConserved {rs : List (Split K)}
    (h : ∀ r, r ∈ rs → Cuts 0 1 r.2) :
    shoelace (subdivide rs) = shoelace (rs.map Prod.fst) := by
theorem atomCertificate {m : M Q} (hm : SPD m) {d : Nat} (hd : 0 < d) (s : Stroke Q) :
    let i := item m d s
    0 < measure m s ∧ i.square = measure m s ∧
      Bracket (measure m s) i.lo i.hi ∧ i.hi - i.lo ≤ 1/num d := by
```
[Law-4][PROVED] With successful calibration, d > 0 and rate ≥ 0, Kernel.quote bounds both widths by ε when dε ≥ max(N,rate·N). Cost.takeoffCertificate encloses nonnegative roots. A fraction t of a stroke has square t²q.
[Law-4][CHECKED] Lean 4.36.0 Pure Init · lake build + leanchecker --fresh Cad passed under flock · 840 constants (409 theorem declarations), axioms [], 561 top-level Prop binders, 0 unused · peak 1279262720 bytes.
[Law-4][TESTED] Fraction oracle 1678 passed, 21 malformed rejected, 16/16 producer + 22/22 certificate mutants killed. Seven Lean/Python jobs agree on 21 atoms. Three isolated modes byte-identical.
[Law-4][LIMIT] Linear strokes and signed double page area. Python and wire equivalence tested empirically. Clipping loss blocks a quote by default. Visible-only billing requires opt-in.
SHA-256 of `SHA256SUMS` (all sources) a3aebeef65bdc811920789969aeeea28a665a0af3b2ef50735332d45c8852d93
SHA-256 of `cad.py` 37432ff41e039c74becb6f2c9922ea4ee54df9c090a8e371cc6e21fd06dd4540
SHA-256 of `test_cad.py` 3a51ff7b378b06422a0d031153f7c41f5675c364585e6caca25349cf4e39399a
SHA-256 of certificate transcript 3bb6e384fc555542afcfaf82c61fa22e0019d07bb57234530d10833b85b941ab
SHA-256 of each stdout 0e9ab027c6a6c7e64331da6599da0449275b969032bf83e17bc3f2b0b690bde8
