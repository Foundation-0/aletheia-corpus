import CodingHomology.Mds
/-
Chain complexes with three terms, `C₂ → C₁ → C₀`, given by two check matrices with `Hx Hzᵀ = 0`:
`∂₂ = Hzᵀ` and `∂₁ = Hx`. Cycles, boundaries, homology, cohomology and their pairing.
-/
namespace CodingHomology

section Complex
variable {K : Type} [Field K] {n a b k rx rz : Nat}

/-- The chain condition `∂₁ ∂₂ = 0`, that is `Hx Hzᵀ = 0`. -/
def IsComplex (Hx : Mat K a n) (Hz : Mat K b n) : Prop := mm Hx (tr Hz) = 0

/-- Cycles are killed by `Hx`. -/
abbrev Cycle (Hx : Mat K a n) : Vec K n → Prop := Ker Hx

/-- Boundaries are combinations of the rows of `Hz`. -/
abbrev Boundary (Hz : Mat K b n) : Vec K n → Prop := Im (tr Hz)

/-- The first homology has dimension `k`. -/
def Homology (Hx : Mat K a n) (Hz : Mat K b n) (k : Nat) : Prop := QuotDim (Cycle Hx) (Boundary Hz) k

variable {Hx : Mat K a n} {Hz : Mat K b n}

/-- The chain condition says that every boundary is a cycle. -/
theorem isComplex_iff : IsComplex Hx Hz ↔ ∀ v, Boundary Hz v → Cycle Hx v := by
  unfold IsComplex
  rw [mm_eq_zero]
  constructor
  · rintro h _ ⟨x, rfl⟩; exact h x
  · intro h x; exact h _ ⟨x, rfl⟩

/-- Exchanging the two matrices gives the dual complex. -/
theorem IsComplex.symm (h : IsComplex Hx Hz) : IsComplex Hz Hx := by
  have := congrArg tr h
  unfold IsComplex
  rwa [tr_mm, tr_tr] at this

/-- One entry of `Hx Hzᵀ` other than 0 gives a boundary that is not a cycle. -/
theorem clash (i : Fin a) (j : Fin b) (h : mm Hx (tr Hz) i j ≠ 0) :
    ¬ IsComplex Hx Hz ∧ Boundary Hz (Hz j) ∧ ¬ Cycle Hx (Hz j) := by
  refine ⟨fun e => h (congrFun (congrFun e i) j), ⟨unit j, mv_unit _ _⟩, fun e => h ?_⟩
  exact congrFun e i

/-- **Dimension of the homology.** `k = n - rank Hx - rank Hz`. -/
theorem homology_iff (h : IsComplex Hx Hz) (hx : Rank Hx rx) (hz : Rank Hz rz) :
    Homology Hx Hz k ↔ rx + rz + k = n := by
  have h1 := quotDim_iff (k := k) (rank_tr hz) (ker_dim hx) (im_subspace _) (ker_subspace _) (isComplex_iff.1 h)
  have h2 := hx.le_columns
  unfold Homology
  rw [h1]; omega

theorem homology_dim (h : IsComplex Hx Hz) (hx : Rank Hx rx) (hz : Rank Hz rz) : Homology Hx Hz (n - rx - rz) := by
  rw [homology_iff h hx hz]
  have := (rank_tr hz).mono (ker_dim hx) (isComplex_iff.1 h)
  have := hx.le_columns
  omega

theorem Homology.unique (h : IsComplex Hx Hz) {j : Nat} (h1 : Homology Hx Hz j) (h2 : Homology Hx Hz k) : j = k := by
  obtain ⟨rx, _, hx⟩ := exists_rank Hx
  obtain ⟨rz, _, hz⟩ := exists_rank Hz
  have := (homology_iff h hx hz).1 h1
  have := (homology_iff h hx hz).1 h2
  omega

/-- **Homology and cohomology have the same dimension.** Cohomology is the homology of the dual complex. -/
theorem cohomology_dim (h : IsComplex Hx Hz) : Homology Hx Hz k ↔ Homology Hz Hx k := by
  obtain ⟨rx, _, hx⟩ := exists_rank Hx
  obtain ⟨rz, _, hz⟩ := exists_rank Hz
  rw [homology_iff h hx hz, homology_iff h.symm hz hx]; omega

/-! ### The pairing of cohomology with homology -/

/-- The scalar product of a cocycle and a cycle does not change when boundaries are added. -/
theorem pairing_well_defined {x x' z z' : Vec K n} (hx : Cycle Hz x) (hz' : Cycle Hx z')
    (h1 : Boundary Hx (x - x')) (h2 : Boundary Hz (z - z')) : dot x z = dot x' z' := by
  have e1 : dot x (z - z') = 0 := by
    have := (perp_im (tr Hz) x).2 hx _ h2
    rwa [dot_comm] at this
  have e2 : dot (x - x') z' = 0 := (perp_im (tr Hx) z').2 hz' _ h1
  rw [dot_sub] at e1
  rw [sub_dot] at e2
  grind

/-- **The pairing is perfect.** A cycle is a boundary iff it is orthogonal to all cocycles. -/
theorem boundary_iff (z : Vec K n) : Boundary Hz z ↔ ∀ x, Cycle Hz x → dot x z = 0 := (perp_ker Hz z).symm

/-- A cycle that is not a boundary, a nontrivial class. -/
def Nontrivial (Hx : Mat K a n) (Hz : Mat K b n) (z : Vec K n) : Prop := Cycle Hx z ∧ ¬ Boundary Hz z

/-- **The quotient test.** A cycle is nontrivial iff some cocycle has a nonzero product with it. -/
theorem nontrivial_iff (z : Vec K n) : Nontrivial Hx Hz z ↔ Cycle Hx z ∧ ∃ x, Cycle Hz x ∧ dot x z ≠ 0 := by
  unfold Nontrivial
  rw [boundary_iff]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨x, hx⟩ := Classical.not_forall.1 h2
    exact ⟨h1, x, (Classical.not_imp.1 hx).1, (Classical.not_imp.1 hx).2⟩
  · rintro ⟨h1, x, hx, h2⟩
    exact ⟨h1, fun h => h2 (h x hx)⟩

/-! ### The homology as a type -/

/-- Two cycles are equivalent if their difference is a boundary. -/
def homologous (Hx : Mat K a n) (Hz : Mat K b n) : Setoid { z : Vec K n // Cycle Hx z } where
  r z w := Boundary Hz (z.1 - w.1)
  iseqv :=
    ⟨fun z => by rw [vec_sub_self]; exact (im_subspace _).zero,
     fun {z w} h => by
      have := (im_subspace (tr Hz)).sub (im_subspace (tr Hz)).zero h
      rwa [show 0 - (z.1 - w.1) = w.1 - z.1 from funext fun i => by simp only [sub_at, zero_at]; grind] at this,
     fun {z w u} h1 h2 => by
      have := (im_subspace (tr Hz)).add h1 h2
      rwa [show z.1 - w.1 + (w.1 - u.1) = z.1 - u.1 from funext fun i => by simp only [sub_at, add_at]; grind] at this⟩

/-- The first homology `ker ∂₁ / im ∂₂`. -/
def H1 (Hx : Mat K a n) (Hz : Mat K b n) : Type := Quotient (homologous Hx Hz)

/-- The class of a cycle. -/
def H1.mk (z : { z : Vec K n // Cycle Hx z }) : H1 Hx Hz := Quotient.mk (homologous Hx Hz) z

/-- If the homology has dimension `k`, its classes correspond one to one to the vectors of length `k`: some matrix `L`
of cycles sends each vector `c` to the class of `L c`, every class occurs, and only once. -/
theorem homology_classes (h : Homology Hx Hz k) : ∃ (L : Mat K n k) (hL : ∀ c, Cycle Hx (mv L c)),
    (∀ c c', H1.mk (Hz := Hz) ⟨mv L c, hL c⟩ = H1.mk ⟨mv L c', hL c'⟩ → c = c') ∧
    ∀ q : H1 Hx Hz, ∃ c, q = H1.mk ⟨mv L c, hL c⟩ := by
  obtain ⟨L, h1, h2, h3⟩ := h
  refine ⟨L, h1, fun c c' e => ?_, fun q => ?_⟩
  · have e : Boundary Hz (mv L c - mv L c') := @Quotient.exact _ (homologous Hx Hz) _ _ e
    rw [← mv_sub] at e
    exact vec_sub_eq_zero.1 (h2 _ e)
  · refine Quotient.inductionOn q fun z => ?_
    obtain ⟨c, hc⟩ := h3 z.1 z.2
    exact ⟨c, @Quotient.sound _ (homologous Hx Hz) _ _ hc⟩

/-! ### Distance -/

variable [DecidableEq K]

/-- Every nontrivial cycle has weight at least `d`. -/
def CycleGe (Hx : Mat K a n) (Hz : Mat K b n) (d : Nat) : Prop := ∀ z, Nontrivial Hx Hz z → d ≤ wt z

/-- The least weight of a nontrivial cycle is `d`. -/
def CycleDist (Hx : Mat K a n) (Hz : Mat K b n) (d : Nat) : Prop :=
  CycleGe Hx Hz d ∧ ∃ z, Nontrivial Hx Hz z ∧ wt z = d

/-- The pair of check matrices of an `[[n, k, d]]` code: a complex with homology of dimension `k` in which the lightest
nontrivial cycle or cocycle has weight `d`. -/
structure IsCss (Hx : Mat K a n) (Hz : Mat K b n) (k d : Nat) : Prop where
  chain : IsComplex Hx Hz
  dim : Homology Hx Hz k
  cycles : CycleGe Hx Hz d
  cocycles : CycleGe Hz Hx d
  attained : (∃ z, Nontrivial Hx Hz z ∧ wt z = d) ∨ ∃ x, Nontrivial Hz Hx x ∧ wt x = d

theorem CycleDist.unique {d e : Nat} (h1 : CycleDist Hx Hz d) (h2 : CycleDist Hx Hz e) : d = e := by
  obtain ⟨h1, x, hx, rfl⟩ := h1
  obtain ⟨h2, y, hy, rfl⟩ := h2
  exact Nat.le_antisymm (h1 y hy) (h2 x hx)

/-- The distance is at least that of the classical code of all cycles. -/
theorem cycleGe_of_distGe {d : Nat} (h : DistGe (Ker Hx) d) : CycleGe Hx Hz d := fun z hz =>
  h z hz.1 fun e => hz.2 (by rw [e]; exact (im_subspace _).zero)

end Complex

end CodingHomology
