import Ising.Shared.Lattice.Clusters.ClusterDefs

/-!
# An even bond set has an even number of bonds in each direction
-/

namespace Ising3D

/-- The two endpoints of a bond are distinct. -/
theorem bond_fst_ne_snd (b : Bond) : b.1 ≠ b.1 + unitVec b.2 := by
  intro h
  have h' := congrFun (left_eq_add.mp h) b.2
  simp [unitVec] at h'

/-- Double counting of bond endpoints: summing a site function over both endpoints of each bond
of `E` equals summing it over the sites met by `E`, weighted by their degree in `E`. -/
theorem sum_endpoints_eq_sum_bondDegree {M : Type*} [AddCommMonoid M] (E : Finset Bond)
    (f : Site → M) :
    ∑ b ∈ E, (f b.1 + f (b.1 + unitVec b.2)) = ∑ x ∈ sitesOf E, bondDegree E x • f x := by
  calc ∑ b ∈ E, (f b.1 + f (b.1 + unitVec b.2))
      = ∑ b ∈ E, ∑ x ∈ {b.1, b.1 + unitVec b.2}, f x := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_pair (bond_fst_ne_snd b)]
    _ = ∑ x ∈ sitesOf E, ∑ b ∈ E.filter (fun b ↦ b.1 = x ∨ b.1 + unitVec b.2 = x), f x := by
        refine Finset.sum_comm' fun b x ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, sitesOf,
          Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hb, hx | hx⟩
          · exact ⟨⟨hb, Or.inl hx.symm⟩, Or.inl ⟨b, hb, hx.symm⟩⟩
          · exact ⟨⟨hb, Or.inr hx.symm⟩, Or.inr ⟨b, hb, hx.symm⟩⟩
        · rintro ⟨⟨hb, hx | hx⟩, _⟩
          · exact ⟨hb, Or.inl hx.symm⟩
          · exact ⟨hb, Or.inr hx.symm⟩
    _ = ∑ x ∈ sitesOf E, bondDegree E x • f x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_const, bondDegree]

/-- In a finite bond set in which every site has even degree, the number of bonds in each
direction is even (every cut between two consecutive layers is crossed an even number of
times). -/
theorem even_dirCount (E : Finset Bond) (hE : IsEvenSet E) (d : Fin 3) : Even (dirCount E d) := by
  have key := sum_endpoints_eq_sum_bondDegree E (fun x : Site ↦ x d)
  have h1 : ∑ b ∈ E, (b.1 d + (b.1 + unitVec b.2) d) =
      2 * ∑ b ∈ E, b.1 d + (dirCount E d : ℤ) := by
    rw [dirCount, Finset.card_filter, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b.2 = d
    · subst hb
      simp [unitVec]
      ring
    · simp [unitVec, Ne.symm hb, hb]
      ring
  have h2 : Even (∑ x ∈ sitesOf E, bondDegree E x • x d) :=
    Finset.even_sum _ fun x _ ↦ (hE x).nsmul_left _
  rw [← key, h1, Int.even_add] at h2
  exact (Int.even_natCast _).mp (h2.mp (even_two_mul _))

end Ising3D
