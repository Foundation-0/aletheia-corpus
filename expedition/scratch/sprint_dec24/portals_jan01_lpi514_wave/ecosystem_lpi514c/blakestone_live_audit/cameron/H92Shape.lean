import H92Inc
namespace CameronH92
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V] (P:CyclicIncidence V)
def Compound (x:V):Prop:=∃ y,Twin P x y∧P.C y≠P.C x
def Plain (x:V):Prop:=¬Compound P x
theorem plain_iff_gclass (x:V):Plain P x↔TClass P x=GClass P x := by
  constructor
  · intro h
    apply Finset.Subset.antisymm _ (gclass_subset_tclass P x)
    intro y hy
    apply (gclass_mem P).mpr
    by_contra hne
    exact h ⟨y,(tclass_mem P).mp hy,hne⟩
  · intro h
    rintro ⟨y,hy,hne⟩
    have H:y∈TClass P x:=(tclass_mem P).mpr hy
    rw [h] at H
    exact hne ((gclass_mem P).mp H)
theorem compound_extrema {x:V} (hc:Compound P x):
    ∃ lo hi:V,Twin P x lo∧Twin P x hi∧ord P lo<ord P hi∧
      ∀ z,Twin P x z→ ord P lo≤ord P z∧ord P z≤ord P hi := by
  classical
  have hnon:(TClass P x).Nonempty:=⟨x,(tclass_mem P).mpr (twin_refl P x)⟩
  obtain ⟨lo,hlo,hmin⟩:=Finset.exists_min_image (TClass P x) (ord P) hnon
  obtain ⟨hi,hhi,hmax⟩:=Finset.exists_max_image (TClass P x) (ord P) hnon
  have hle:=hmin hi hhi
  have hlt:ord P lo<ord P hi:=by
    by_contra! H
    obtain ⟨y,hy,hne⟩:=hc
    have hx:=(tclass_mem P).mpr (twin_refl P x)
    have hym:=(tclass_mem P).mpr hy
    have Hx:=hmin x hx
    have Hy:=hmin y hym
    have Hx':=hmax x hx
    have Hy':=hmax y hym
    have he:ord P x=ord P y:=by omega
    have hxy:=twin_adj P hy
    have hs:=subset_of_adj_order P hxy he.le
    exact hne (Finset.eq_of_subset_of_card_le hs he.ge).symm
  exact ⟨lo,hi,(tclass_mem P).mp hlo,(tclass_mem P).mp hhi,hlt,fun z hz=>
      ⟨hmin z ((tclass_mem P).mpr hz),hmax z ((tclass_mem P).mpr hz)⟩⟩
theorem compound_shape {x:V} (hu:UniqueUniversal P) (hx:x≠P.e) (hc:Compound P x):
    ∃ lo hi:V,∃ p a b:ℕ,p.Prime∧0<a∧a<b∧ord P lo=p^a∧ord P hi=p^b∧
      Twin P x lo∧Twin P x hi∧
      (∀ z,Twin P x z→ ord P lo≤ord P z∧ord P z≤ord P hi)∧
      ∀ z,Twin P x z↔z∈P.C hi∧ord P lo≤ord P z := by
  obtain ⟨lo,hi,hl,hh,hlt,hbounds⟩:=compound_extrema P hc
  have hlo:=twin_nonidentity P hu hx hl
  have ht:=twin_trans P (twin_sym P hl) hh
  obtain ⟨p,a,b,hp,ha,hab,hoa,hob⟩:=twins_between_orders P ht hlt hu hlo
  have hsub:=subset_of_adj_order P (twin_adj P ht) hlt.le
  refine ⟨lo,hi,p,a,b,hp,ha,hab,hoa,hob,hl,hh,hbounds,?_⟩
  intro z
  constructor
  · intro hz
    have hzh:=twin_trans P (twin_sym P hz) hh
    obtain ⟨h1,h2⟩:=hbounds z hz
    exact ⟨(P.mem_iff_subset hi z).mpr (subset_of_adj_order P (twin_adj P hzh) h2),h1⟩
  · rintro ⟨hz,hzlo⟩
    have hs: P.C z⊆P.C hi:=(P.mem_iff_subset hi z).mp hz
    obtain ⟨j,hj,hoj⟩:=primepow_divisor hp (ord_pos P z) (hob ▸ ord_dvd P hs)
    have haj:a≤j:=by
      rw [hoa,hoj] at hzlo
      exact (pow_le_pow_iff_right₀ hp.one_lt).mp hzlo
    have hls:P.C lo⊆P.C z:=(subset_inside_iff P ((P.mem_iff_subset hi lo).mpr hsub) hz).mpr
      (by rw [hoa,hoj]; exact pow_dvd_pow p haj)
    exact twin_trans P hl (all_intermediate_twins P hp hob ht hls hs)
theorem compound_card {x:V} (hu:UniqueUniversal P) (hx:x≠P.e) (hc:Compound P x):
    ∃ p a b:ℕ,p.Prime∧0<a∧a<b∧(TClass P x).card=p^b-p^(a-1) := by
  obtain ⟨lo,hi,p,a,b,hp,ha,hab,hoa,hob,hl,hh,hbounds,hshape⟩:=compound_shape P hu hx hc
  have hda:p^(a-1)∣ord P hi:=by rw [hob];exact pow_dvd_pow p (by omega)
  obtain ⟨z,hz,hoz⟩:=P.divisor_realized hi (p^(a-1)) (pow_pos hp.pos _) hda
  change ord P z=p^(a-1) at hoz
  have hzs:P.C z⊆P.C hi:=(P.mem_iff_subset hi z).mp hz
  have he:TClass P x=P.C hi\P.C z:=by
    ext t
    rw [tclass_mem,hshape,Finset.mem_sdiff]
    constructor
    · rintro ⟨ht,hle⟩
      refine ⟨ht,fun h=>?_⟩
      have H:=ord_le P ((P.mem_iff_subset z t).mp h)
      rw [hoa] at hle
      rw [hoz] at H
      have Hlt:p^(a-1)<p^a:=pow_lt_pow_right₀ hp.one_lt (by omega)
      omega
    · rintro ⟨ht,hn⟩
      refine ⟨ht,?_⟩
      obtain ⟨j,_,hoj⟩:=primepow_divisor hp (ord_pos P t) (hob ▸ ord_dvd P ((P.mem_iff_subset hi t).mp ht))
      by_contra! hlt
      rw [hoa,hoj] at hlt
      have hj:j<a:=(pow_lt_pow_iff_right₀ hp.one_lt).mp hlt
      apply hn
      apply (P.mem_iff_subset z t).mpr
      apply (subset_inside_iff P ht hz).mpr
      rw [hoj,hoz]
      exact pow_dvd_pow p (by omega)
  refine ⟨p,a,b,hp,ha,hab,?_⟩
  rw [he,Finset.card_sdiff_of_subset hzs,←ord,←ord,hob,hoz]
end CameronH92

#print axioms CameronH92.Compound
#print axioms CameronH92.Plain
#print axioms CameronH92.plain_iff_gclass
#print axioms CameronH92.compound_extrema
#print axioms CameronH92.compound_shape
#print axioms CameronH92.compound_card
