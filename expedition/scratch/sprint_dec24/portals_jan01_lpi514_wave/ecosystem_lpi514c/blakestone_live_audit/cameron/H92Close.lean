import H92Shape
namespace CameronH92
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V] (P:CyclicIncidence V)
theorem exists_other_prime {p n:ℕ} (hp:p.Prime) (hpn:p∣n)
    (hn:¬∃ r,n=p^r):∃ q,q.Prime∧q∣n∧q≠p := by
  by_contra! H
  have hPow:IsPrimePow n:=isPrimePow_iff_unique_prime_dvd.mpr
    ⟨p,⟨hp,hpn⟩,fun q hq=>H q hq.1 hq.2⟩
  obtain ⟨q,r,hq,hr,he⟩:=(isPrimePow_nat_iff n).mp hPow
  have hqdiv:q∣n:=by rw [←he];exact dvd_pow_self _ hr.ne'
  have hqp:=H q hq hqdiv
  subst q
  exact hn ⟨r,he.symm⟩
theorem containing_compound_is_primepower {p a b:ℕ} (hp:p.Prime) (ha:0<a) (hab:a<b)
    {lo hi z:V} (hlo:ord P lo=p^a) (hhi:ord P hi=p^b)
    (ht:Twin P lo hi) (hsub:P.C hi⊆P.C z):
    ∃ r,ord P z=p^r := by
  have hb:0<b:=by omega
  have hpow:p^b∣ord P z:=hhi ▸ ord_dvd P hsub
  have hpdiv:p∣ord P z:=(dvd_pow_self p hb.ne').trans hpow
  by_contra hn
  obtain ⟨q,hq,hqdiv,hqp⟩:=exists_other_prime hp hpdiv hn
  have hda:p^(b-1)∣ord P hi:=by rw [hhi];exact pow_dvd_pow p (by omega)
  obtain ⟨w,hw,how⟩:=P.divisor_realized hi (p^(b-1)) (pow_pos hp.pos _) hda
  change ord P w=p^(b-1) at how
  have hls:P.C lo⊆P.C hi:=subset_of_adj_order P (twin_adj P ht)
    (by rw [hlo,hhi];exact (pow_le_pow_iff_right₀ hp.one_lt).mpr hab.le)
  have hlw:P.C lo⊆P.C w:=(subset_inside_iff P ((P.mem_iff_subset hi lo).mpr hls) hw).mpr
    (by rw [hlo,how];exact pow_dvd_pow p (by omega))
  have htw:=all_intermediate_twins P hp hhi ht hlw ((P.mem_iff_subset hi w).mp hw)
  have hcp:Nat.Coprime (p^(b-1)) q:=((Nat.coprime_primes hp hq).mpr hqp.symm).pow_left _
  have hd:p^(b-1)*q∣ord P z:=hcp.mul_dvd_of_dvd_of_dvd ((pow_dvd_pow p (by omega : b-1≤b)).trans hpow) hqdiv
  obtain ⟨t,htz,hot⟩:=P.divisor_realized z (p^(b-1)*q) (Nat.mul_pos (pow_pos hp.pos _) hq.pos) hd
  change ord P t=p^(b-1)*q at hot
  have hwt:Adj P w t:=(adj_inside_iff P (hsub hw) htz).mpr
    (Or.inl (by rw [how,hot];exact dvd_mul_right _ _))
  have hwh:=twin_trans P (twin_sym P htw) ht
  have hhit:Adj P hi t:=(hwh t).mp hwt
  have hc:ord P hi∣ord P t∨ord P t∣ord P hi:=hhit.elim
    (fun h=>Or.inl (ord_dvd P h)) (fun h=>Or.inr (ord_dvd P h))
  rw [hhi,hot,←show p^(b-1)*p=p^b by rw [←pow_succ];congr;omega] at hc
  have hpos:0<p^(b-1):=pow_pos hp.pos _
  rcases hc with hc|hc
  · exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((Nat.mul_dvd_mul_iff_left hpos).mp hc)).symm
  · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp ((Nat.mul_dvd_mul_iff_left hpos).mp hc))
theorem compound_closure_bounds {p a b:ℕ} (hp:p.Prime) (ha:0<a) (hab:a<b)
    {x lo hi:V} (haord:ord P lo=p^a) (hbord:ord P hi=p^b)
    (hl:Twin P x lo) (hh:Twin P x hi)
    (hmax:∀ z,Twin P x z→ ord P z≤ord P hi) :
    Double P x=P.C hi := by
  rw [double_eq_of_twin P hh]
  ext z
  rw [double_mem]
  constructor
  · intro hz
    by_contra hzn
    have hAdj:Adj P z hi:=hz hi (adj_refl P hi)
    have hs:P.C hi⊆P.C z:=by
      rcases hAdj with h|h
      · exact (hzn ((P.mem_iff_subset hi z).mpr h)).elim
      · exact h
    obtain ⟨r,hr⟩:=containing_compound_is_primepower P hp ha hab haord hbord (twin_trans P (twin_sym P hl) hh) hs
    have ht:Twin P hi z:=fun w=>⟨hz w,primepow_neighborhood_nested P hp hr hs w⟩
    have H:=hmax z (twin_trans P hh ht)
    have he:P.C hi=P.C z:=Finset.eq_of_subset_of_card_le hs H
    exact hzn ((P.mem_iff_subset hi z).mpr he.symm.subset)
  · intro hz
    exact primepow_neighborhood_nested P hp hbord ((P.mem_iff_subset hi z).mp hz)
theorem compound_closure {x:V} (hu:UniqueUniversal P) (hx:x≠P.e) (hc:Compound P x):
    ∃ lo hi:V,∃ p a b:ℕ,p.Prime∧0<a∧a<b∧ord P lo=p^a∧ord P hi=p^b∧
      Twin P x lo∧Twin P x hi∧Double P x=P.C hi∧
      (∀ z,Twin P x z→ ord P lo≤ord P z∧ord P z≤ord P hi) := by
  obtain ⟨lo,hi,p,a,b,hp,ha,hab,hoa,hob,hl,hh,hbounds,hshape⟩:=compound_shape P hu hx hc
  exact ⟨lo,hi,p,a,b,hp,ha,hab,hoa,hob,hl,hh,
    compound_closure_bounds P hp ha hab hoa hob hl hh (fun z hz=>(hbounds z hz).2),hbounds⟩
end CameronH92

#print axioms CameronH92.exists_other_prime
#print axioms CameronH92.containing_compound_is_primepower
#print axioms CameronH92.compound_closure_bounds
#print axioms CameronH92.compound_closure
