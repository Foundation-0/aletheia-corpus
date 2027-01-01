import H92Close
namespace CameronH92
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V] (P:CyclicIncidence V)
theorem card_of_shape {x lo hi:V} {p a b:ℕ} (hp:p.Prime) (ha:0<a) (hab:a<b)
    (hoa:ord P lo=p^a) (hob:ord P hi=p^b)
    (hshape:∀ z,Twin P x z↔z∈P.C hi∧ord P lo≤ord P z):
    (TClass P x).card=p^b-p^(a-1) := by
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
  rw [he,Finset.card_sdiff_of_subset hzs,←ord,←ord,hob,hoz]
theorem compound_signature {x:V} (hu:UniqueUniversal P) (hx:x≠P.e) (hc:Compound P x):
    ∃ lo hi:V,∃ p a b:ℕ,p.Prime∧0<a∧a<b∧ord P lo=p^a∧ord P hi=p^b∧
      Twin P x lo∧Twin P x hi∧Double P x=P.C hi∧
      (TClass P x).card=p^b-p^(a-1)∧(Double P x).card=p^b∧
      (∀ z,Twin P x z↔z∈P.C hi∧ord P lo≤ord P z) := by
  obtain ⟨lo,hi,p,a,b,hp,ha,hab,hoa,hob,hl,hh,hbounds,hshape⟩:=compound_shape P hu hx hc
  have hcl:=compound_closure_bounds P hp ha hab hoa hob hl hh (fun z hz=>(hbounds z hz).2)
  exact ⟨lo,hi,p,a,b,hp,ha,hab,hoa,hob,hl,hh,hcl,
    card_of_shape P hp ha hab hoa hob hshape,by rw [hcl,←ord,hob],hshape⟩
def ArithmeticSignature (x:V) (p r s:ℕ):Prop:=
  p.Prime∧s+2≤r∧(TClass P x).card=p^r-p^s∧(Double P x).card=p^r
theorem compound_has_signature {x:V} (hu:UniqueUniversal P) (hx:x≠P.e) (hc:Compound P x):
    ∃ p r s,ArithmeticSignature P x p r s := by
  obtain ⟨lo,hi,p,a,b,hp,ha,hab,hoa,hob,hl,hh,hcl,hcard,hd,hshape⟩:=compound_signature P hu hx hc
  exact ⟨p,b,a-1,hp,by omega,hcard,hd⟩
theorem tclass_subset_double (x:V):TClass P x⊆Double P x := by
  intro z hz
  exact (double_mem P).mpr (fun w hw=>((tclass_mem P).mp hz w).mp hw)
theorem identity_in_double (x:V):P.e∈Double P x:=(double_mem P).mpr (fun w _=>identity_universal P w)
theorem gclass_subset_double_of_mem {x z:V} (hz:z∈Double P x):GClass P z⊆Double P x := by
  intro w hw
  have H:=equal_C_twin P ((gclass_mem P).mp hw)
  rw [double_mem] at hz ⊢
  exact fun t ht=>(H t).mpr (hz t ht)
theorem signature_big {x:V} {p r s:ℕ} (hs:ArithmeticSignature P x p r s):
    (Double P x).card<2*(TClass P x).card := by
  obtain ⟨hp,hrs,hc,hd⟩:=hs
  rw [hc,hd]
  have H:p^s*p^2≤p^r:=by rw [←pow_add];exact (pow_le_pow_iff_right₀ hp.one_lt).mpr hrs
  have H2:4≤p^2:=by nlinarith [hp.two_le]
  have H3:=Nat.mul_le_mul_left (p^s) H2
  have H4:0<p^s:=pow_pos hp.pos _
  omega
theorem plain_signature_inside {x:V} {p r s:ℕ} (hpl:Plain P x)
    (hs:ArithmeticSignature P x p r s):Double P x⊆P.C x := by
  intro z hz
  have hzAdj:Adj P z x:=(double_mem P).mp hz x (adj_refl P x)
  rcases hzAdj with h|h
  · exact h (P.self_mem z)
  · by_contra hn
    have hne:P.C z≠P.C x:=fun he=>hn (he ▸ P.self_mem z)
    have hdis:Disjoint (TClass P x) (GClass P z):=Finset.disjoint_left.mpr (by
      intro w hw hw'
      have hC:P.C w=P.C x:=(gclass_mem P).mp ((plain_iff_gclass P x).mp hpl ▸ hw)
      have hC':P.C w=P.C z:=(gclass_mem P).mp hw'
      exact hne (hC'.symm.trans hC))
    have hsub:TClass P x∪GClass P z⊆Double P x:=
      Finset.union_subset (tclass_subset_double P x) (gclass_subset_double_of_mem P hz)
    have hcard:=Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis,gclass_card P z] at hcard
    have hm:=totient_mono_dvd (ord_pos P z) (ord_dvd P h)
    rw [←gclass_card P x,←(plain_iff_gclass P x).mp hpl] at hm
    have H:=signature_big P hs
    omega
theorem plain_signature_not_primepower {x:V} {p r s:ℕ} (hpl:Plain P x)
    (hs:ArithmeticSignature P x p r s):¬∃ q t,q.Prime∧ord P x=q^t := by
  rintro ⟨q,t,hq,ho⟩
  have he:Double P x=P.C x:=Finset.Subset.antisymm (plain_signature_inside P hpl hs) (by
    intro z hz
    exact (double_mem P).mpr (primepow_neighborhood_nested P hq ho ((P.mem_iff_subset x z).mp hz)))
  obtain ⟨hp,hrs,hc,hd⟩:=hs
  have horder:ord P x=p^r:=by unfold ord;rw [←he];exact hd
  have H:(TClass P x).card=Nat.totient (ord P x):=by rw [(plain_iff_gclass P x).mp hpl,gclass_card]
  rw [horder,Nat.totient_prime_pow hp (by omega)] at H
  have Hpow:p^(r-1)*p=p^r:=by rw [←pow_succ];congr;omega
  have Hdiff:p^(r-1)*(p-1)=p^r-p^(r-1):=by rw [Nat.mul_sub_left_distrib,Nat.mul_one,Hpow]
  rw [Hdiff,hc] at H
  have hlt:p^s<p^(r-1):=pow_lt_pow_right₀ hp.one_lt (by omega)
  have hle:p^(r-1)≤p^r:=pow_le_pow_right₀ hp.one_lt.le (by omega)
  omega
theorem plain_signature_critical {x:V} {p r s:ℕ} (hx:x≠P.e) (hpl:Plain P x)
    (hs:ArithmeticSignature P x p r s):
    Double P x=TClass P x∪{P.e}∧s=0 := by
  have hsub:=plain_signature_inside P hpl hs
  have hnot:=plain_signature_not_primepower P hpl hs
  have he:Double P x=TClass P x∪{P.e}:=by
    apply Finset.Subset.antisymm _ (Finset.union_subset (tclass_subset_double P x) (singleton_subset_iff.mpr (identity_in_double P x)))
    intro z hz
    by_cases hze:z=P.e
    · simp [hze]
    · apply mem_union_left
      by_contra hn
      have hzc:P.C z⊆P.C x:=(P.mem_iff_subset x z).mp (hsub hz)
      have hlt:ord P z<ord P x:=by
        have hle:=ord_le P hzc
        by_contra! H
        have he:P.C z=P.C x:=Finset.eq_of_subset_of_card_le hzc H
        exact hn ((tclass_mem P).mpr (equal_C_twin P he.symm))
      have h1:1<ord P z:=by
        have H:=ord_pos P z
        have H':ord P z≠1:=fun h=>hze ((ord_one_iff P z).mp h)
        omega
      have H:∀ d,d∣ord P x→d∣ord P z∨ord P z∣d:=by
        intro d hd
        obtain ⟨w,hw,ho⟩:=P.divisor_realized x d (Nat.pos_of_dvd_of_pos hd (ord_pos P x)) hd
        have hwAdj:Adj P x w:=Or.inr ((P.mem_iff_subset x w).mp hw)
        have H:Adj P z w:=(double_mem P).mp hz w hwAdj
        have H':ord P z∣ord P w∨ord P w∣ord P z:=H.elim
          (fun H=>Or.inl (ord_dvd P H)) (fun H=>Or.inr (ord_dvd P H))
        change ord P w=d at ho
        rw [ho] at H'
        exact H'.symm
      obtain ⟨q,a,b,hq,ha,hab,hoa,hob⟩:=middle_comparable_primepowers h1 hlt (ord_dvd P hzc) H
      exact hnot ⟨q,b,hq,hob⟩
  refine ⟨he,?_⟩
  obtain ⟨hp,hrs,hc,hd⟩:=hs
  -- identity cannot share a plain generator class with x
  have hne:P.e∉TClass P x:=by
    rw [(plain_iff_gclass P x).mp hpl,gclass_mem]
    intro h
    have h1:ord P x=1:=by unfold ord;rw [←h,P.identity_singleton];simp
    exact hx ((ord_one_iff P x).mp h1)
  have hdis:Disjoint (TClass P x) {P.e}:=Finset.disjoint_singleton_right.mpr hne
  rw [he,Finset.card_union_of_disjoint hdis,Finset.card_singleton,hc] at hd
  have Hpos:0<p^s:=pow_pos hp.pos _
  have Hle:p^s≤p^r:=pow_le_pow_right₀ hp.one_lt.le (by omega)
  have h1:p^s=1:=by omega
  by_contra! h
  have Hlt:1<p^s:=by
    simpa using (pow_lt_pow_right₀ hp.one_lt (Nat.pos_of_ne_zero h) : p^0<p^s)
  omega
end CameronH92

#print axioms CameronH92.card_of_shape
#print axioms CameronH92.compound_signature
#print axioms CameronH92.ArithmeticSignature
#print axioms CameronH92.compound_has_signature
#print axioms CameronH92.tclass_subset_double
#print axioms CameronH92.identity_in_double
#print axioms CameronH92.gclass_subset_double_of_mem
#print axioms CameronH92.signature_big
#print axioms CameronH92.plain_signature_inside
#print axioms CameronH92.plain_signature_not_primepower
#print axioms CameronH92.plain_signature_critical
