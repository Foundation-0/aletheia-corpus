import Door29.FiniteTypes
import Door29.Weyl

/-! # Finite simple-reflection certificates for the exceptional diagrams -/

namespace Door21.Torus

variable {n h : Nat} {A : Fin n → V n} {P : List (V n)} {rho : V n}

local instance finiteEq : DecidableEq (V n) := fun x y =>
  if he : ∀ i, x i = y i then isTrue (funext he)
  else isFalse (fun hx => he (fun i => congrFun hx i))

abbrev FlipCheck (A : Fin n → V n) (P : List (V n)) :=
  ∀ i : Fin n, basis i ∈ P ∧
    ((P.erase (basis i)).map (refl A i)).Perm (P.erase (basis i))

theorem flip_checked (hc : FlipCheck A P) (i : Fin n) :
    ∃ L, P.Perm (basis i :: L) ∧ (L.map (refl A i)).Perm L :=
  ⟨_, List.perm_cons_erase (hc i).1, (hc i).2⟩

theorem DenData.simple_mem (d : DenData A P rho h) (i : Fin n) : basis i ∈ P := by
  obtain ⟨L, he, _⟩ := d.flip i
  exact he.mem_iff.mpr List.mem_cons_self

theorem signed_cons (v : V n) (L : List (V n)) :
    ((v :: L) ++ (v :: L).map neg).Perm (v :: neg v :: (L ++ L.map neg)) :=
  List.Perm.cons _ List.perm_middle

/-- On the signed root list only the pair of opposite simple roots
requires a swap; the other two lists are permuted separately. -/
theorem DenData.signed_perm (d : DenData A P rho h) (i : Fin n) :
    ((P ++ P.map neg).map (refl A i)).Perm (P ++ P.map neg) := by
  obtain ⟨L, he, hl⟩ := d.flip i
  have hp := (he.append (he.map neg)).trans (signed_cons (basis i) L)
  apply (hp.map (refl A i)).trans
  apply List.Perm.trans _ hp.symm
  rw [List.map_cons, List.map_cons, Weyl.r_neg, Weyl.r_self d.diag,
    Weyl.neg_twice, List.map_append]
  have hn : ((L.map neg).map (refl A i)).Perm (L.map neg) := by
    have hh := hl.map neg
    simpa only [List.map_map, Function.comp_def, Weyl.r_neg] using hh
  exact (List.Perm.cons _ (List.Perm.cons _ (hl.append hn))).trans (List.Perm.swap _ _ _)

set_option maxHeartbeats 100000000
set_option maxRecDepth 16384


theorem pos6 : ∀ r ∈ P6, 0 < ht r := by decide +kernel
theorem pair6 : ∀ i, dot (A6 i) rho6 = 2 := by decide +kernel
theorem diag6 : ∀ i, A6 i i = 2 := by decide +kernel
theorem symm6 : ∀ i j, A6 i j = A6 j i := by decide +kernel
theorem high6 : ∀ r ∈ P6, ht r ≤ (12 : Int) - 1 := by decide +kernel
theorem flip6 : ∀ i, ∃ L, P6.Perm (basis i :: L) ∧ (L.map (refl A6 i)).Perm L :=
  flip_checked (by decide +kernel)

theorem pos7 : ∀ r ∈ P7, 0 < ht r := by decide +kernel
theorem pair7 : ∀ i, dot (A7 i) rho7 = 2 := by decide +kernel
theorem diag7 : ∀ i, A7 i i = 2 := by decide +kernel
theorem symm7 : ∀ i j, A7 i j = A7 j i := by decide +kernel
theorem high7 : ∀ r ∈ P7, ht r ≤ (18 : Int) - 1 := by decide +kernel
theorem flip7 : ∀ i, ∃ L, P7.Perm (basis i :: L) ∧ (L.map (refl A7 i)).Perm L :=
  flip_checked (by decide +kernel)

theorem pos8 : ∀ r ∈ P8, 0 < ht r := by decide +kernel
theorem pair8 : ∀ i, dot (A8 i) rho8 = 2 := by decide +kernel
theorem diag8 : ∀ i, A8 i i = 2 := by decide +kernel
theorem symm8 : ∀ i j, A8 i j = A8 j i := by decide +kernel
theorem high8 : ∀ r ∈ P8, ht r ≤ (30 : Int) - 1 := by decide +kernel
theorem flip8 : ∀ i, ∃ L, P8.Perm (basis i :: L) ∧ (L.map (refl A8 i)).Perm L :=
  flip_checked (by decide +kernel)

end Door21.Torus
