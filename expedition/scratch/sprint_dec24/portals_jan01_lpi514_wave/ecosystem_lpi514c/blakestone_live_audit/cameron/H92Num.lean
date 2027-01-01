import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic
namespace CameronH92
open Finset
theorem comparable_primes {k l t p q:ℕ} (hk:0<k) (hl:l=k*t)
    (hp:p.Prime) (hq:q.Prime) (hpk:p∣k) (hqt:q∣t)
    (hcomp:∀ d,d∣l→d∣k∨k∣d):p=q := by
  obtain ⟨u,hu⟩:=hpk
  obtain ⟨v,hv⟩:=hqt
  have hu0:0<u:=by
    by_contra! h
    have he:u=0:=by omega
    simp [he] at hu
    omega
  have hd:u*q∣l:=⟨p*v,by rw [hl,hu,hv];ring⟩
  rcases hcomp (u*q) hd with h|h
  · rw [hu,mul_comm p u] at h
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp ((Nat.mul_dvd_mul_iff_left hu0).mp h) |>.symm
  · rw [hu,mul_comm p u] at h
    exact (Nat.prime_dvd_prime_iff_eq hp hq).mp ((Nat.mul_dvd_mul_iff_left hu0).mp h)
theorem middle_comparable_primepowers {k l:ℕ} (hk:1<k) (hkl:k<l) (hd:k∣l)
    (hcomp:∀ d,d∣l→d∣k∨k∣d):
    ∃ p a b:ℕ,p.Prime∧0<a∧a<b∧k=p^a∧l=p^b := by
  obtain ⟨t,ht⟩:=hd
  have ht1:1<t:=by
    by_contra! H
    have H':k*t≤k*1:=Nat.mul_le_mul_left _ H
    rw [mul_one,←ht] at H'
    omega
  obtain ⟨p,hp,hpk⟩:=Nat.exists_prime_and_dvd (show k≠1 by omega)
  obtain ⟨q,hq,hqt⟩:=Nat.exists_prime_and_dvd (show t≠1 by omega)
  have hpq:=comparable_primes (by omega) ht hp hq hpk hqt hcomp
  have Hk:IsPrimePow k:=isPrimePow_iff_unique_prime_dvd.mpr
    ⟨p,⟨hp,hpk⟩,fun r hr=> (comparable_primes (by omega) ht hr.1 hq hr.2 hqt hcomp).trans hpq.symm⟩
  have Ht:IsPrimePow t:=isPrimePow_iff_unique_prime_dvd.mpr
    ⟨p,⟨hp,hpq.symm ▸ hqt⟩,fun r hr=>(comparable_primes (by omega) ht hp hr.1 hpk hr.2 hcomp).symm⟩
  obtain ⟨p',a,hp',ha,hka⟩:=(isPrimePow_nat_iff k).mp Hk
  obtain ⟨q',b,hq',hb,htb⟩:=(isPrimePow_nat_iff t).mp Ht
  have hka':k=p'^a:=hka.symm
  have htb':t=q'^b:=htb.symm
  have hkp':p'∣k:=by rw [hka'];exact dvd_pow_self _ ha.ne'
  have htq':q'∣t:=by rw [htb'];exact dvd_pow_self _ hb.ne'
  have hp'e:p'=p:=(comparable_primes (by omega) ht hp' hq hkp' hqt hcomp).trans hpq.symm
  have hq'e:q'=p:=(comparable_primes (by omega) ht hp hq' hpk htq' hcomp).symm
  subst p';subst q'
  exact ⟨p,a,a+b,hp,ha,by omega,hka',by rw [ht,hka',htb',pow_add]⟩
theorem primepow_divisor {p r d:ℕ} (hp:p.Prime) (_hd:0<d) (h:d∣p^r):
    ∃ j≤r,d=p^j := by
  obtain ⟨j,hj,he⟩:= (Nat.dvd_prime_pow hp).mp h
  exact ⟨j,hj,he⟩
theorem same_prime_of_pow_eq {p q a b:ℕ} (hp:p.Prime) (hq:q.Prime) (ha:0<a)
    (h:p^a=q^b):p=q := by
  apply (Nat.prime_dvd_prime_iff_eq hp hq).mp
  apply hp.dvd_of_dvd_pow (n:=b)
  rw [←h]
  exact dvd_pow_self _ ha.ne'
theorem totient_mono_dvd {k l:ℕ} (hl:0<l) (hkl:k∣l):
    Nat.totient k≤Nat.totient l := Nat.le_of_dvd (Nat.totient_pos.mpr hl) (Nat.totient_dvd_of_dvd hkl)
end CameronH92

#print axioms CameronH92.comparable_primes
#print axioms CameronH92.middle_comparable_primepowers
#print axioms CameronH92.primepow_divisor
#print axioms CameronH92.same_prime_of_pow_eq
#print axioms CameronH92.totient_mono_dvd
