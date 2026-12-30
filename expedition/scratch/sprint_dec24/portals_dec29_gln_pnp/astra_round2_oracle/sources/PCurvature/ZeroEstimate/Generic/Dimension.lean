import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Inverse

namespace PCurvatureTheory.Zero.Generic
open Module IsLocalRing MvPowerSeries Function

variable {κ R : Type} [Field κ] [CommRing R] [Algebra κ R] {d e : ℕ}

theorem le_of_growth {C : ℕ} (h : ∀ k, 0 < k → k ^ d ≤ C * k ^ e) : d ≤ e := by
  by_contra! hd
  have := (Nat.pow_le_pow_right C.succ_pos hd).trans (h _ C.succ_pos)
  rw [pow_succ'] at this
  exact C.not_succ_le_self (Nat.le_of_mul_le_mul_right this (by positivity))

theorem rank_le_mul {I : Ideal R} {x : R} {k : ℕ} (h : x ^ k ∈ I) :
    Module.rank κ (R ⧸ I) ≤ k * Module.rank κ (R ⧸ Ideal.span {x} ⊔ I) := by
  set J := Ideal.span {x} ⊔ I
  obtain ⟨σ, hσ⟩ := (Ideal.Quotient.mkₐ κ J).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 Ideal.Quotient.mk_surjective)
  have key (n : ℕ) (r : R) : ∃ (v : Fin n → R ⧸ J) (z : R), r - ∑ i : Fin n, x ^ (i : ℕ) * σ (v i) - z * x ^ n ∈ I := by
    induction n with
    | zero => exact ⟨0, r, by simp⟩
    | succ n ih =>
      obtain ⟨v, z, hv⟩ := ih
      obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.1
        (Ideal.Quotient.eq.1 (LinearMap.congr_fun hσ (Ideal.Quotient.mk J z)).symm)
      refine ⟨Fin.snoc v (Ideal.Quotient.mk J z), a, ?_⟩
      convert I.add_mem hv (I.mul_mem_left (x ^ n) hb) using 1
      simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      linear_combination -x ^ n * hab
  let f : (Fin k → R ⧸ J) →ₗ[κ] R := ∑ i : Fin k, x ^ (i : ℕ) • σ ∘ₗ .proj i
  refine (((Ideal.Quotient.mkₐ κ I).toLinearMap ∘ₗ f).rank_le_of_surjective fun r => ?_).trans (by simp [rank_pi])
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨v, z, hv⟩ := key k r
  exact ⟨v, (Ideal.Quotient.eq.2 (by simpa [f] using I.add_mem hv (I.mul_mem_left z h))).symm⟩

theorem rank_le_pow {I J : Ideal R} {s : Finset R} {k : ℕ} (h : ∀ x ∈ s, x ^ k ∈ I) (hJ : J ≤ Ideal.span s ⊔ I) :
    Module.rank κ (R ⧸ I) ≤ k ^ s.card * Module.rank κ (R ⧸ J) := by
  induction s using Finset.cons_induction generalizing I with
  | empty =>
    have hJ : J ≤ I := by simpa using hJ
    simpa using (Ideal.Quotient.factorₐ κ hJ).toLinearMap.rank_le_of_surjective (Ideal.Quotient.factor_surjective hJ)
  | cons x s hx ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.coe_cons, Ideal.span_insert, sup_assoc, sup_left_comm] at hJ
    grw [rank_le_mul h.1, ih (fun y hy => Ideal.mem_sup_right (h.2 y hy)) hJ, Finset.card_cons, pow_succ', mul_assoc]

theorem le_height_of_thick [IsLocalRing R] [IsNoetherianRing R] {C : ℕ}
    (h : ∀ k, k ^ d ≤ C * finrank κ (R ⧸ maximalIdeal R ^ k)) : d ≤ (maximalIdeal R).height := by
  obtain ⟨s, hs, hc⟩ := (maximalIdeal R).exists_finset_card_eq_height_of_isNoetherianRing
  have : maximalIdeal R ≤ (Ideal.span (s : Set R)).radical := by
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun p hp => hs.2 hp.symm (le_maximalIdeal hp.2.ne_top)
  obtain ⟨a, ha⟩ := Ideal.exists_pow_le_of_le_radical_of_fg this (IsNoetherian.noetherian _)
  have : Module.Finite κ (R ⧸ maximalIdeal R ^ (a + 1)) :=
    Module.finite_of_finrank_pos (Nat.pos_of_mul_pos_left ((pow_pos a.succ_pos d).trans_le (h _)))
  rw [← hc, Nat.cast_le]
  refine le_of_growth (C := C * finrank κ (R ⧸ maximalIdeal R ^ (a + 1))) fun k _ => (h k).trans ?_
  rw [mul_assoc]
  refine Nat.mul_le_mul_left _ (finrank_le_of_rank_le ?_)
  rw [Nat.cast_mul, finrank_eq_rank, Nat.cast_pow, mul_comm]
  exact rank_le_pow (fun x hx => Ideal.pow_mem_pow (hs.1.2 (Ideal.subset_span hx)) k)
    (le_sup_of_le_left ((Ideal.pow_le_pow_right a.le_succ).trans ha))

theorem mem_span_X {σ : Type} (s : Finset σ) (f : MvPowerSeries σ R) (h : ∀ m : σ →₀ ℕ, (∀ i ∈ s, m i = 0) → coeff m f = 0) :
    f ∈ Ideal.span (Set.range X) := by
  induction s using Finset.cons_induction generalizing f with
  | empty => simp [show f = 0 from ext fun m => h m (by simp)]
  | cons i s _ ih =>
    obtain ⟨g, hg⟩ : ∃ g, ∀ m, coeff m g = if m i = 0 then coeff m f else 0 := ⟨fun m => if m i = 0 then coeff m f else 0, fun _ => rfl⟩
    rw [← sub_add_cancel f g]
    refine add_mem (Ideal.mem_of_dvd _ (X_dvd_iff.2 fun m hm => ?_) (Ideal.subset_span ⟨i, rfl⟩)) (ih g fun m hm => ?_)
    · simp [hg, hm]
    · simpa [hg] using fun hi => h m ((Finset.forall_mem_cons ..).2 ⟨hi, hm⟩)

theorem height_le (p : Ideal (MvPowerSeries (Fin e) κ)) [hp : p.IsPrime] : p.height ≤ e := by
  have h : Ideal.span (Set.range X) = maximalIdeal (MvPowerSeries (Fin e) κ) := by
    refine le_antisymm (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simp [isUnit_iff_constantCoeff]))
      fun f hf => mem_span_X .univ f fun m hm => ?_
    obtain rfl : m = 0 := Finsupp.ext (by simpa using hm)
    simpa [isUnit_iff_constantCoeff] using hf
  grw [Ideal.height_mono (le_maximalIdeal hp.ne_top), ← h,
    Ideal.height_span_le_encard_of_span_ne_top (h ▸ Ideal.IsPrime.ne_top'), ← Set.image_univ, Set.encard_image_le]
  simp

theorem exists_prime {π : MvPowerSeries (Fin e) κ →ₐ[κ] R} (hπ : Surjective π) (z : R →ₐ[κ] κ) {C : ℕ}
    (h : ∀ k, k ^ d ≤ C * finrank κ (R ⧸ RingHom.ker z ^ k)) : ∃ p : Ideal R, p.IsPrime ∧ (p.comap π).height + d ≤ e := by
  have := z.toRingHom.domain_nontrivial
  have := IsLocalRing.of_surjective' π.toRingHom hπ
  have := isNoetherianRing_of_surjective _ _ π.toRingHom hπ
  rw [show RingHom.ker z = _ from ker_eq_maximalIdeal z.toRingHom fun c => ⟨_, z.commutes c⟩] at h
  have key (n : ℕ) (q : Ideal R) (hq : q.IsPrime) (hn : n ≤ q.height) :
      ∃ p : Ideal R, p.IsPrime ∧ (p.comap π).height + n ≤ (q.comap π).height := by
    induction n generalizing q with
    | zero => exact ⟨q, hq, by simp⟩
    | succ n ih =>
      have : ¬q.height ≤ n := fun h => n.not_succ_le_self (Nat.cast_le.1 (hn.trans h))
      rw [Ideal.height_le_iff] at this
      push Not at this
      obtain ⟨r, hr, lt, hn⟩ := this
      obtain ⟨p, hp, le⟩ := ih r hr hn
      refine ⟨p, hp, ?_⟩
      grw [Nat.cast_succ, ← add_assoc, le]
      exact Ideal.height_add_one_le_of_lt_of_isPrime
        ((Ideal.comap_mono lt.le).lt_of_ne ((Ideal.comap_injective_of_surjective π hπ).ne lt.ne))
  obtain ⟨p, hp, le⟩ := key d _ inferInstance (le_height_of_thick h)
  exact ⟨p, hp, le.trans (height_le _)⟩

end PCurvatureTheory.Zero.Generic
