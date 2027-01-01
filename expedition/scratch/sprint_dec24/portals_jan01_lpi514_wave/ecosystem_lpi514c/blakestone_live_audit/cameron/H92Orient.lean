import H92Mono
namespace CameronH92
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V] (P:CyclicIncidence V)
def ExteriorSmallNeighbor (x:V):Prop:=
  ∃ z,z∉Double P x∧Adj P x z∧(TClass P z).card≤(TClass P x).card
def GraphCompound (x:V):Prop:=
  ∃ p r s,ArithmeticSignature P x p r s∧(s≠0∨¬ExteriorSmallNeighbor P x)
theorem graph_compound_iff {x:V} (hu:UniqueUniversal P) (hx:x≠P.e):
    GraphCompound P x↔Compound P x := by
  classical
  constructor
  · rintro ⟨p,r,s,hs,hs'⟩
    by_contra h
    have hpl:Plain P x:=h
    have H:=plain_signature_critical P hx hpl hs
    have h0:s=0:=H.2
    subst s
    rcases hs' with hne|hn
    · exact hne rfl
    · exact hn ((critical_plain_iff_neighbor P hu hx hs).mp hpl)
  · intro hc
    obtain ⟨p,r,s,hs⟩:=compound_has_signature P hu hx hc
    refine ⟨p,r,s,hs,?_⟩
    by_cases h:s=0
    · right
      subst s
      intro hn
      exact ((critical_plain_iff_neighbor P hu hx hs).mpr hn) hc
    · exact Or.inl h
theorem orientation_unequal_sizes {x y:V} (h:Adj P x y)
    (hc:(GClass P x).card<(GClass P y).card):P.C x⊆P.C y := by
  rcases h with h|h
  · exact h
  · have H:=totient_mono_dvd (ord_pos P x) (ord_dvd P h)
    rw [←gclass_card P x,←gclass_card P y] at H
    omega
theorem singleton_generator_iff_involution {x:V} (hx:x≠P.e):
    (GClass P x).card=1↔ord P x=2 := by
  rw [gclass_card,Nat.totient_eq_one_iff]
  exact ⟨fun h=>h.resolve_left (fun he=>hx ((ord_one_iff P x).mp he)),Or.inr⟩
theorem adjacent_involution_iff {x:V} (hx:2<(ord P x)):
    (∃ z,ord P z=2∧Adj P x z)↔2∣ord P x := by
  constructor
  · rintro ⟨z,hz,h⟩
    rcases h with h|h
    · have H:=ord_le P h
      omega
    · exact hz ▸ ord_dvd P h
  · intro h
    obtain ⟨z,hz,he⟩:=P.divisor_realized x 2 (by decide) h
    exact ⟨z,he,Or.inr ((P.mem_iff_subset x z).mp hz)⟩
theorem generator_count_gt_one_order_gt_two {x:V} (h:1<(GClass P x).card):2<ord P x := by
  by_contra! hn
  have hp:=ord_pos P x
  have hcase:ord P x=1∨ord P x=2:=by omega
  have H:(GClass P x).card=1:=by rw [gclass_card];exact Nat.totient_eq_one_iff.mpr hcase
  omega
theorem equal_generator_orders {x y:V} (hs:P.C x⊆P.C y) (hne:P.C x≠P.C y)
    (he:(GClass P x).card=(GClass P y).card) :
    ord P y=2*ord P x∧Odd (ord P x) := by
  have hd:=ord_dvd P hs
  rw [gclass_card,gclass_card] at he
  have hn:ord P x≠ord P y:=fun H=>hne (Finset.eq_of_subset_of_card_le hs H.ge)
  have H:=((Nat.eq_or_eq_of_totient_eq_totient hd he).resolve_left hn).symm
  refine ⟨H,?_⟩
  by_contra ho
  exact hn ((Nat.not_odd_iff_even.mp ho).eq_of_totient_eq_totient hd he)
theorem orientation_equal_sizes {x y:V} (ha:Adj P x y) (hne:P.C x≠P.C y)
    (he:(GClass P x).card=(GClass P y).card) (hg:1<(GClass P x).card):
    P.C x⊆P.C y↔∃ z,ord P z=2∧Adj P y z := by
  have hox:=generator_count_gt_one_order_gt_two P hg
  have hoy:=generator_count_gt_one_order_gt_two P (he ▸ hg)
  rw [adjacent_involution_iff P hoy]
  constructor
  · intro hs
    have H:=equal_generator_orders P hs hne he
    rw [H.1]
    exact dvd_mul_right _ _
  · intro hd
    rcases ha with h|h
    · exact h
    · have H:=equal_generator_orders P h hne.symm he.symm
      have Ho:=H.2
      exact False.elim (Ho.not_two_dvd_nat hd)
end CameronH92

#print axioms CameronH92.ExteriorSmallNeighbor
#print axioms CameronH92.GraphCompound
#print axioms CameronH92.graph_compound_iff
#print axioms CameronH92.orientation_unequal_sizes
#print axioms CameronH92.singleton_generator_iff_involution
#print axioms CameronH92.adjacent_involution_iff
#print axioms CameronH92.generator_count_gt_one_order_gt_two
#print axioms CameronH92.equal_generator_orders
#print axioms CameronH92.orientation_equal_sizes
