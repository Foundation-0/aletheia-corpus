
/-! ## Assembly -/
def lineABD : Option LineCert → Int × Int × Int
  | none => (1, 0, 1)
  | some ℓ => (ℓ.A, ℓ.B, ℓ.D)

def mkSegs : List (Option LineCert) → List (Int × Int) → List Seg
  | o :: os, (nu, mu) :: (nv, mv) :: ks =>
    ⟨(lineABD o).1, (lineABD o).2.1, (lineABD o).2.2, nu, mu, nv, mv⟩ :: mkSegs os ((nv, mv) :: ks)
  | _, _ => []

theorem mem_mkSegs : ∀ (os : List (Option LineCert)) (ks : List (Int × Int)) (t : Seg),
    t ∈ mkSegs os ks → ∃ o ∈ os, t.A = (lineABD o).1 ∧ t.B = (lineABD o).2.1 ∧ t.D = (lineABD o).2.2
  | o :: os, (nu, mu) :: (nv, mv) :: ks, t, h => by
    simp only [mkSegs, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨o, List.mem_cons_self .., rfl, rfl, rfl⟩
    · obtain ⟨o', ho', e⟩ := mem_mkSegs os ((nv, mv) :: ks) t h
      exact ⟨o', List.mem_cons_of_mem _ ho', e⟩
  | [], _, t, h => by simp [mkSegs] at h
  | _ :: _, [], t, h => by simp [mkSegs] at h
  | _ :: _, [_], t, h => by simp [mkSegs] at h

def chainOK' : List Seg → Bool
  | [] => false
  | s :: r => chainOK s r
def firstLo : List Seg → Int × Int
  | [] => (0, 0)
  | s :: _ => (s.nu, s.mu)
def lastHi' : List Seg → Int × Int
  | [] => (0, 0)
  | s :: r => lastHi s r

def active : List (Option LineCert) := none :: measureLines.map some
def landauSegs : List Seg := mkSegs active knots

theorem segs_ok : chainOK' landauSegs = true := by decide +kernel
theorem segs_lo : firstLo landauSegs = (1, 1) := by decide +kernel
theorem segs_hi : 2 * (lastHi' landauSegs).2 * (lastHi' landauSegs).2 ≤
    (lastHi' landauSegs).1 * (lastHi' landauSegs).1 ∧ 0 ≤ (lastHi' landauSegs).1 ∧
    0 < (lastHi' landauSegs).2 := by decide +kernel

section Main
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast

theorem cover' (segs : List Seg) (h : chainOK' segs = true) (x : R)
    (hlo : ((firstLo segs).1 : R) ≤ ((firstLo segs).2 : R) * x)
    (hhi : ((lastHi' segs).2 : R) * x ≤ ((lastHi' segs).1 : R)) :
    ∃ t ∈ segs, (LN : R) * (t.D : R) * (x - 1) ^ 2 ≤ (LD : R) * ((t.A : R) * x ^ 2 + (t.B : R)) := by
  match segs, h, hlo, hhi with
  | s :: r, h, hlo, hhi => exact cover x s r h hlo hhi

theorem line_of_active (o : Option LineCert) (ho : o ∈ active) (a0 a1 : R) (as : List R)
    (has : ∀ a ∈ as, 0 ≤ a) (pair : ∀ ℓ ∈ measureLines, Pairing ℓ a0 a1 as) :
    ((lineABD o).1 : R) * a1 + ((lineABD o).2.1 : R) * a0 ≤ ((lineABD o).2.2 : R) * (a1 + lsum as) ∧
      0 < (lineABD o).2.2 := by
  rcases List.mem_cons.mp ho with rfl | hm
  · have := lsum_nonneg as has
    refine ⟨?_, by decide⟩
    show ((1 : Int) : R) * a1 + ((0 : Int) : R) * a0 ≤ ((1 : Int) : R) * (a1 + lsum as)
    rw [Ring.intCast_one, Ring.intCast_zero]; grind
  · obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hm
    have hok := lines_ok ℓ hℓ
    simp only [lineOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨line_bound ℓ hok.1 hok.2 a0 a1 as has (pair ℓ hℓ), hok.2⟩

/-- **K-10 Landau Tier-1 theorem.** Let `P = Σ_{k ≤ N} a_k cos kθ ≥ 0` with `a_k ≥ 0`,
`a₁ = x² a₀` and `1 ≤ x ≤ √2`. If `P` pairs nonnegatively with each of the eight META-01
smoothed measures (whose moment caps are kernel-checked here), then
`10^11 (a₁ + Σ_{k≥2} a_k) ≥ 3448812211044 a₀ (x - 1)²`, i.e. `S ≥ 34.48812211044 Δ`. -/
theorem landau_tier1 (a0 a1 x : R) (as : List R) (ha0 : 0 ≤ a0) (has : ∀ a ∈ as, 0 ≤ a)
    (hx1 : 1 ≤ x) (hx2 : x * x ≤ 2) (hr : a1 = x * x * a0)
    (pair : ∀ ℓ ∈ measureLines, Pairing ℓ a0 a1 as) :
    (LN : R) * a0 * (x - 1) ^ 2 ≤ (LD : R) * (a1 + lsum as) := by
  subst hr
  have hlo : ((firstLo landauSegs).1 : R) ≤ ((firstLo landauSegs).2 : R) * x := by
    rw [segs_lo]; simp only [Ring.intCast_one]; grind
  have hhi : ((lastHi' landauSegs).2 : R) * x ≤ ((lastHi' landauSegs).1 : R) := by
    obtain ⟨h2, hn, hm⟩ := segs_hi
    generalize (lastHi' landauSegs).1 = n at h2 hn hm ⊢
    generalize (lastHi' landauSegs).2 = m at h2 hn hm ⊢
    have h2R := intCast_le (R := R) h2
    simp only [Ring.intCast_mul] at h2R
    have hnR : (0 : R) ≤ (n : R) := by
      have := intCast_le (R := R) hn; rw [Ring.intCast_zero] at this; exact this
    have hmR := OrderedRing.pos_intCast_of_pos (R := R) m hm
    have e2 : ((2 : Int) : R) = 2 := Ring.intCast_ofNat 2
    rw [e2] at h2R
    apply LinearOrder.le_of_not_lt
    intro hlt
    have p1 := OrderedRing.mul_pos (OrderedAdd.sub_pos_iff.mpr hlt) (show 0 < (m : R) * x + (n : R) by
      have := OrderedRing.mul_pos hmR (show (0 : R) < x by grind); grind)
    have p2 := OrderedRing.mul_le_mul_of_nonneg_left hx2
      (Std.le_of_lt (OrderedRing.mul_pos hmR hmR))
    grind
  obtain ⟨t, ht, ht'⟩ := cover' landauSegs segs_ok x hlo hhi
  obtain ⟨o, ho, eA, eB, eD⟩ := mem_mkSegs active knots t ht
  obtain ⟨hline, hD⟩ := line_of_active o ho a0 a1 as has pair
  rw [← eA, ← eB, ← eD] at hline
  rw [← eD] at hD
  have hDR := OrderedRing.pos_intCast_of_pos (R := R) _ hD
  have hLD : (0 : R) < (LD : R) := OrderedRing.pos_intCast_of_pos (R := R) _ (by decide)
  have m1 := OrderedRing.mul_le_mul_of_nonneg_left ht' ha0
  have m2 := OrderedRing.mul_le_mul_of_nonneg_left hline (Std.le_of_lt hLD)
  have e : (LD : R) * ((t.A : R) * (x * x * a0) + (t.B : R) * a0) =
      a0 * ((LD : R) * ((t.A : R) * x ^ 2 + (t.B : R))) := by grind
  rw [e] at m2
  have chain := Std.le_trans m1 m2
  clear m1 m2 e ht' hline pair
  apply LinearOrder.le_of_not_lt
  intro hlt
  have p := OrderedRing.mul_pos hDR (OrderedAdd.sub_pos_iff.mpr hlt)
  grind
end Main

end CoreCertV2.Landau
