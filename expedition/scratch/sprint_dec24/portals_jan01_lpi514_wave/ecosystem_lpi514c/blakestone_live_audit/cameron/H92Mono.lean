import H92Recognize
namespace CameronH92
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V] (P:CyclicIncidence V)
theorem gclass_strict_tclass {x:V} (hc:Compound P x):
    (GClass P x).card<(TClass P x).card := by
  obtain ⟨z,hz,hne⟩:=hc
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨gclass_subset_tclass P x,?_⟩
  intro he
  have H:z∈TClass P x:=(tclass_mem P).mpr hz
  rw [←he] at H
  exact hne ((gclass_mem P).mp H)
theorem compound_lower_order {x y:V} (hu:UniqueUniversal P) (hx:x≠P.e)
    (hc:Compound P x) (hs:P.C x⊆P.C y) (hn:¬Twin P x y):
    (TClass P x).card<(TClass P y).card := by
  obtain ⟨lo,hi,p,a,b,hp,ha,hab,hoa,hob,hl,hh,hcl,hcard,hd,hshape⟩:=compound_signature P hu hx hc
  have hAdj:Adj P hi y:=(hh y).mp (Or.inl hs)
  have hxh:x∈P.C hi:=(hshape x).mp (twin_refl P x) |>.1
  have hls:ord P lo≤ord P x:=(hshape x).mp (twin_refl P x) |>.2
  have hsy:P.C hi⊆P.C y:=by
    rcases hAdj with h|h
    · exact h
    · exfalso
      exact hn ((hshape y).mpr ⟨h (P.self_mem y),hls.trans (ord_le P hs)⟩)
  have hlt:ord P hi<ord P y:=by
    have hle:=ord_le P hsy
    by_contra! H
    have he:P.C hi=P.C y:=Finset.eq_of_subset_of_card_le hsy H
    exact hn (twin_trans P hh (equal_C_twin P he))
  obtain ⟨r,hor⟩:=containing_compound_is_primepower P hp ha hab hoa hob (twin_trans P (twin_sym P hl) hh) hsy
  have hbr:b<r:=by
    rw [hob,hor] at hlt
    exact (pow_lt_pow_iff_right₀ hp.one_lt).mp hlt
  have htot: p^b≤Nat.totient (ord P y):=by
    have H:Nat.totient (p^(b+1))≤Nat.totient (ord P y):=
      totient_mono_dvd (ord_pos P y) (by rw [hor];exact pow_dvd_pow p (by omega))
    rw [Nat.totient_prime_pow_succ hp] at H
    have HH:p^b≤p^b*(p-1):=by
      nth_rw 1 [←mul_one (p^b)]
      exact Nat.mul_le_mul_left _ (by have:=hp.two_le;omega)
    exact HH.trans H
  have Hpos:0<p^(a-1):=pow_pos hp.pos _
  have Hle:p^(a-1)≤p^b:=pow_le_pow_right₀ hp.one_lt.le (by omega)
  have HC:=generator_card_le_twin P y
  omega
theorem plain_to_compound {x y:V} (hu:UniqueUniversal P) (hy:y≠P.e)
    (hpl:Plain P x) (hc:Compound P y) (hs:P.C x⊆P.C y) (hn:¬Twin P x y):
    (TClass P x).card<(TClass P y).card := by
  obtain ⟨lo,hi,p,a,b,hp,ha,hab,hoa,hob,hl,hh,hcl,hcard,hd,hshape⟩:=compound_signature P hu hy hc
  have hyhi:y∈P.C hi:=(hshape y).mp (twin_refl P y) |>.1
  have hxhi:x∈P.C hi:=((P.mem_iff_subset hi y).mp hyhi) (hs (P.self_mem x))
  have hlt:ord P x<ord P lo:=by
    by_contra! h
    exact hn (twin_sym P ((hshape x).mpr ⟨hxhi,h⟩))
  obtain ⟨j,_,hoj⟩:=primepow_divisor hp (ord_pos P x) (hob ▸ ord_dvd P ((P.mem_iff_subset hi x).mp hxhi))
  have hja:j<a:=by
    rw [hoj,hoa] at hlt
    exact (pow_lt_pow_iff_right₀ hp.one_lt).mp hlt
  have hd:ord P x∣ord P lo:=by rw [hoj,hoa];exact pow_dvd_pow p hja.le
  have H:=totient_mono_dvd (ord_pos P lo) hd
  have hlc:Compound P lo:=by
    refine ⟨hi,twin_trans P (twin_sym P hl) hh,?_⟩
    intro he
    have H':ord P hi=ord P lo:=by unfold ord;rw [he]
    rw [hoa,hob] at H'
    have Hlt:=pow_lt_pow_right₀ hp.one_lt hab
    omega
  have H':=gclass_strict_tclass P hlc
  rw [gclass_card P lo,←tclass_eq_of_twin P hl] at H'
  rw [(plain_iff_gclass P x).mp hpl,gclass_card]
  exact H.trans_lt H'
theorem twinclass_monotone {x y:V} (hu:UniqueUniversal P) (hx:x≠P.e) (hy:y≠P.e)
    (hs:P.C x⊆P.C y) (hn:¬Twin P x y):
    (TClass P x).card≤(TClass P y).card∧
    ((TClass P x).card=(TClass P y).card→Plain P x∧Plain P y∧ord P y=2*ord P x∧Odd (ord P x)) := by
  by_cases hc:Compound P x
  · have H:=compound_lower_order P hu hx hc hs hn
    exact ⟨H.le,fun he=>(H.ne he).elim⟩
  · have hpl:Plain P x:=hc
    by_cases hc':Compound P y
    · have H:=plain_to_compound P hu hy hpl hc' hs hn
      exact ⟨H.le,fun he=>(H.ne he).elim⟩
    · have hpl':Plain P y:=hc'
      have heq1:(TClass P x).card=Nat.totient (ord P x):=by rw [(plain_iff_gclass P x).mp hpl,gclass_card]
      have heq2:(TClass P y).card=Nat.totient (ord P y):=by rw [(plain_iff_gclass P y).mp hpl',gclass_card]
      have hd:=ord_dvd P hs
      refine ⟨by rw [heq1,heq2];exact totient_mono_dvd (ord_pos P y) hd,?_⟩
      intro he
      rw [heq1,heq2] at he
      have hne:ord P x≠ord P y:=fun H=>hn (equal_C_twin P (Finset.eq_of_subset_of_card_le hs H.ge))
      have Htwo:ord P y=2*ord P x:=((Nat.eq_or_eq_of_totient_eq_totient hd he).resolve_left hne).symm
      have Ho:Odd (ord P x):=by
        by_contra Ho
        have He:Even (ord P x):=Nat.not_odd_iff_even.mp Ho
        exact hne (He.eq_of_totient_eq_totient hd he)
      exact ⟨hpl,hpl',Htwo,Ho⟩
theorem critical_plain_iff_neighbor {x:V} (hu:UniqueUniversal P) (hx:x≠P.e)
    {p r:ℕ} (hs:ArithmeticSignature P x p r 0) :
    Plain P x↔∃ z,z∉Double P x∧Adj P x z∧(TClass P z).card≤(TClass P x).card := by
  constructor
  · intro hpl
    have hnon:=plain_signature_not_primepower P hpl hs
    have h0:1<ord P x:=by
      have H:=ord_pos P x
      have H':ord P x≠1:=fun h=>hx ((ord_one_iff P x).mp h)
      omega
    have hnprime:¬(ord P x).Prime:=fun h=>hnon ⟨ord P x,1,h,by simp⟩
    obtain ⟨q,hq,hqd⟩:=Nat.exists_prime_and_dvd (show ord P x≠1 by omega)
    have hqlt:q<ord P x:=lt_of_le_of_ne (Nat.le_of_dvd (ord_pos P x) hqd) (fun h=>hnprime (h ▸ hq))
    obtain ⟨z,hz,hoz⟩:=P.divisor_realized x q hq.pos hqd
    change ord P z=q at hoz
    have hzne:z≠P.e:=by
      intro he
      rw [he,ord_identity] at hoz
      exact hq.ne_one hoz.symm
    have ht:¬Twin P x z:=by
      intro H
      have hc:P.C z=P.C x:=(gclass_mem P).mp ((plain_iff_gclass P x).mp hpl ▸ (tclass_mem P).mpr H)
      have H':ord P z=ord P x:=by unfold ord;rw [hc]
      omega
    have hcl:Double P x=TClass P x∪{P.e}:=(plain_signature_critical P hx hpl hs).1
    refine ⟨z,?_,Or.inr ((P.mem_iff_subset x z).mp hz),?_⟩
    · rw [hcl,mem_union,mem_singleton,tclass_mem]
      exact not_or.mpr ⟨ht,hzne⟩
    · exact (twinclass_monotone P hu hzne hx ((P.mem_iff_subset x z).mp hz) (fun h=>ht (twin_sym P h))).1
  · rintro ⟨z,hz,ha,hcard⟩ hc
    obtain ⟨lo,hi,q,a,b,hq,ha0,hab,hoa,hob,hl,hh,hcl,hcard',hd,hshape⟩:=compound_signature P hu hx hc
    have hzne:z≠P.e:=fun h=>hz (h ▸ identity_in_double P x)
    have hnt:¬Twin P x z:=fun h=>hz (tclass_subset_double P x ((tclass_mem P).mpr h))
    have hs:P.C x⊆P.C z:=by
      rcases ha with h|h
      · exact h
      · exfalso
        have hxhi:x∈P.C hi:=(hshape x).mp (twin_refl P x) |>.1
        have hsub:P.C x⊆P.C hi:=(P.mem_iff_subset hi x).mp hxhi
        rw [hcl] at hz
        exact hz (hsub (h (P.self_mem z)))
    have hl:=compound_lower_order P hu hx hc hs hnt
    omega
end CameronH92

#print axioms CameronH92.gclass_strict_tclass
#print axioms CameronH92.compound_lower_order
#print axioms CameronH92.plain_to_compound
#print axioms CameronH92.twinclass_monotone
#print axioms CameronH92.critical_plain_iff_neighbor
