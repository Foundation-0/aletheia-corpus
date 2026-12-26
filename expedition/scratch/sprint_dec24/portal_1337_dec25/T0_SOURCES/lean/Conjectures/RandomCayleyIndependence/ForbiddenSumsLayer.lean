import Conjectures.RandomCayleyIndependence.ForbiddenSumsExtractor

/-!
# Forbidden sums: layer

Layer hitting sets (Section 2 of `FORBIDDEN-SUMS.md`): from the extractor to sets `T e` hitting every pair of sets of size at least `2^e`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace RandomCayleyIndependence.ForbiddenSums

lemma sum_cover {M : Type*} [AddCommGroup M] [Fintype M] [DecidableEq M] (A B : Finset M)
    (hA : Fintype.card M < 2 * A.card) (hB : Fintype.card M < 2 * B.card) (t : M) :
    ∃ a ∈ A, ∃ b ∈ B, a + b = t := by
  classical
  have hB' : (B.image fun b => t - b).card = B.card :=
    Finset.card_image_of_injective _ (fun x y h => by simpa using h)
  have : (A ∩ B.image fun b => t - b).Nonempty := by
    refine Finset.inter_nonempty_of_card_lt_card_add_card (s := univ) (Finset.subset_univ _)
      (Finset.subset_univ _) ?_
    rw [Finset.card_univ, hB']
    omega
  obtain ⟨a, ha⟩ := this
  rw [Finset.mem_inter, Finset.mem_image] at ha
  obtain ⟨b, hb, hab⟩ := ha.2
  exact ⟨a, ha.1, b, hb, by rw [← hab]; abel⟩

lemma fiber_le_ker {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [DecidableEq A]
    [DecidableEq B] (f : A →+ B) (hf : Function.Surjective f) (c : B) :
    (univ.filter fun a => f a = c).card ≤ (univ.filter fun a => f a = 0).card := by
  obtain ⟨a0, ha0⟩ := hf c
  refine Finset.card_le_card_of_injOn (fun a => a - a0) ?_ ?_
  · intro a ha
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, map_sub] at ha ⊢
    rw [ha, ha0, sub_self]
  · intro a _ b _ h
    simpa using h

/-- **Section 2.** Hitting sets for one layer. -/
theorem layer_T {Q : Type*} [AddCommGroup Q] [Finite Q] (p : ℕ) [Fact p.Prime] (d : ℕ)
    (F : Q → (Fin d → ZMod p)) (hF : Function.Injective F)
    (W : Finset (Fin d → ZMod p))
    (hW : ∀ x y c, F (x + y + c) - F x - F y - F c ∈ W)
    (κ : ℕ)
    (hκ : 1024 * (d + 1) ^ 3 * p ^ 3 * 2 ^ seedBits p d * W.card * p ^ d ≤ Nat.card Q * 2 ^ κ) :
    ∃ T : ℕ → Finset Q,
      (∀ e (U V : Finset Q), 2 ^ e ≤ U.card → 2 ^ e ≤ V.card → ∀ z : Q,
        ∃ u ∈ U, ∃ v ∈ V, u + v + z ∈ T e) ∧
      ∀ e, (T e).card * 2 ^ e ≤ Nat.card Q * 2 ^ κ := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hppos : 0 < p := by omega
  have hQ : Nat.card Q = Fintype.card Q := Nat.card_eq_fintype_card
  have hQle : Fintype.card Q ≤ p ^ d := by
    have := Fintype.card_le_of_injective F hF
    simpa [ZMod.card] using this
  have hQle' : Nat.card Q ≤ p ^ d := by rw [hQ]; exact hQle
  have hWne : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW 0 0 0⟩
  have hΦ : 1024 * (d + 1) ^ 3 * p ^ 3 ≤ 2 ^ κ := by
    have h1 : 1024 * (d + 1) ^ 3 * p ^ 3 * 2 ^ seedBits p d * W.card * p ^ d
        ≤ p ^ d * 2 ^ κ := by
      calc _ ≤ Nat.card Q * 2 ^ κ := hκ
        _ ≤ p ^ d * 2 ^ κ := by rw [hQ]; exact Nat.mul_le_mul_right _ hQle
    have h2 : (1024 * (d + 1) ^ 3 * p ^ 3) * (2 ^ seedBits p d * W.card) * p ^ d
        ≤ 2 ^ κ * p ^ d := by
      calc _ = 1024 * (d + 1) ^ 3 * p ^ 3 * 2 ^ seedBits p d * W.card * p ^ d := by ring
        _ ≤ p ^ d * 2 ^ κ := h1
        _ = _ := by ring
    have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
    have h4 : 1 ≤ 2 ^ seedBits p d * W.card := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc 1024 * (d + 1) ^ 3 * p ^ 3 = 1024 * (d + 1) ^ 3 * p ^ 3 * 1 := by ring
      _ ≤ 1024 * (d + 1) ^ 3 * p ^ 3 * (2 ^ seedBits p d * W.card) := by gcongr
      _ ≤ _ := h3
  suffices hall : ∀ e : ℕ, ∃ T : Finset Q,
      (∀ (U V : Finset Q), 2 ^ e ≤ U.card → 2 ^ e ≤ V.card → ∀ z : Q,
        ∃ u ∈ U, ∃ v ∈ V, u + v + z ∈ T) ∧ T.card * 2 ^ e ≤ Nat.card Q * 2 ^ κ by
    choose T hT using hall
    exact ⟨T, fun e => (hT e).1, fun e => (hT e).2⟩
  intro e
  by_cases hA : Nat.card Q < 2 ^ e
  · refine ⟨∅, ?_, by simp⟩
    intro U V hU
    exfalso
    have := Finset.card_le_univ U
    omega
  push Not at hA
  set r := Nat.findGreatest (fun r => 1024 * r ^ 3 * p ^ (r + 2) < 2 ^ e) d with hr
  by_cases hr0 : r = 0
  · refine ⟨univ, ?_, ?_⟩
    · intro U V hU hV z
      have hU' : U.Nonempty := Finset.card_pos.1 (by have := Nat.one_le_two_pow (n := e); omega)
      have hV' : V.Nonempty := Finset.card_pos.1 (by have := Nat.one_le_two_pow (n := e); omega)
      obtain ⟨u, hu⟩ := hU'
      obtain ⟨v, hv⟩ := hV'
      exact ⟨u, hu, v, hv, mem_univ _⟩
    · have he : 2 ^ e ≤ 1024 * (d + 1) ^ 3 * p ^ 3 := by
        rcases Nat.eq_zero_or_pos d with hd | hd
        · subst hd
          have : 2 ^ e ≤ 1 := by
            have h5 := hA.trans hQle'
            simpa using h5
          have h3 : 1 ≤ p ^ 3 := Nat.one_le_pow _ _ hppos
          nlinarith
        · have hn : ¬ (1024 * 1 ^ 3 * p ^ (1 + 2) < 2 ^ e) := by
            refine Nat.findGreatest_is_greatest (P := fun r => 1024 * r ^ 3 * p ^ (r + 2) < 2 ^ e)
              (n := d) (k := 1) (by omega) hd
          push Not at hn
          calc 2 ^ e ≤ 1024 * 1 ^ 3 * p ^ (1 + 2) := hn
            _ ≤ _ := by
              have : 1 ≤ (d + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
              norm_num
              nlinarith [Nat.one_le_pow 3 p hppos]
      have : (Finset.univ : Finset Q).card = Nat.card Q := by rw [hQ, Finset.card_univ]
      rw [this]
      exact Nat.mul_le_mul_left _ (he.trans hΦ)
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.2 hr0
    have hrd : r ≤ d := Nat.findGreatest_le d
    have hPr : 1024 * r ^ 3 * p ^ (r + 2) < 2 ^ e :=
      Nat.findGreatest_spec (P := fun r => 1024 * r ^ 3 * p ^ (r + 2) < 2 ^ e) (m := 0)
        (Nat.zero_le d) (by simp)
    have hrd' : r < d := by
      by_contra hcon
      have hrd2 : r = d := by omega
      have h1 : p ^ d ≤ 1024 * r ^ 3 * p ^ (r + 2) := by
        rw [hrd2]
        have : 1 ≤ d ^ 3 := Nat.one_le_pow _ _ (by omega)
        calc p ^ d ≤ 1 * p ^ (d + 2) := by
              rw [one_mul]; exact Nat.pow_le_pow_right hppos (by omega)
          _ ≤ 1024 * d ^ 3 * p ^ (d + 2) := by gcongr; nlinarith
      omega
    have hnr : ¬ (1024 * (r + 1) ^ 3 * p ^ (r + 1 + 2) < 2 ^ e) :=
      Nat.findGreatest_is_greatest (P := fun r => 1024 * r ^ 3 * p ^ (r + 2) < 2 ^ e) (n := d)
        (k := r + 1) (by show r < r + 1; omega) (by omega)
    push Not at hnr
    obtain ⟨FF, hFFcard, hFF⟩ := extractor p d r hr1 hrd
    refine ⟨univ.filter fun x => ∃ P ∈ FF, Function.Surjective P ∧ ∃ w ∈ W, P (F x) = P w, ?_, ?_⟩
    · intro U V hU hV z
      have hU1 : 1024 * r ^ 3 * p ^ (r + 2) < (U.image F).card := by
        rw [Finset.card_image_of_injective _ hF]; omega
      have hV1 : 1024 * r ^ 3 * p ^ (r + 2) < (V.image F).card := by
        rw [Finset.card_image_of_injective _ hF]; omega
      obtain ⟨P, hPF, hPU, hPV⟩ := hFF _ _ hU1 hV1
      have hcardM : Fintype.card (Fin r → ZMod p) = p ^ r := by simp [ZMod.card]
      have hAc : Fintype.card (Fin r → ZMod p) < 2 * ((U.image F).image P).card := by
        rw [hcardM]; exact hPU
      have hBc : Fintype.card (Fin r → ZMod p) < 2 * ((V.image F).image P).card := by
        rw [hcardM]; exact hPV
      have hsurj : Function.Surjective P := by
        intro t
        obtain ⟨a, ha, b, hb, hab⟩ := sum_cover _ _ hAc hAc t
        rw [Finset.mem_image] at ha hb
        obtain ⟨_, _, rfl⟩ := ha
        obtain ⟨_, _, rfl⟩ := hb
        exact ⟨_ + _, by rw [map_add]; exact hab⟩
      obtain ⟨a, ha, b, hb, hab⟩ := sum_cover _ _ hAc hBc (-(P (F z)))
      rw [Finset.mem_image] at ha hb
      obtain ⟨_, hu, rfl⟩ := ha
      obtain ⟨_, hv, rfl⟩ := hb
      rw [Finset.mem_image] at hu hv
      obtain ⟨u, hu, rfl⟩ := hu
      obtain ⟨v, hv, rfl⟩ := hv
      refine ⟨u, hu, v, hv, ?_⟩
      rw [Finset.mem_filter]
      have h0 : P (F u) + P (F v) + P (F z) = 0 := by rw [hab, neg_add_cancel]
      refine ⟨mem_univ _, P, hPF, hsurj, F (u + v + z) - F u - F v - F z, hW u v z, ?_⟩
      have e1 : P (F (u + v + z) - F u - F v - F z)
          = P (F (u + v + z)) - (P (F u) + P (F v) + P (F z)) := by
        rw [map_sub, map_sub, map_sub]; abel
      rw [e1, h0, sub_zero]
    · set FS : Finset ((Fin d → ZMod p) →+ (Fin r → ZMod p)) :=
        FF.filter (fun P => Function.Surjective P) with hFSdef
      set T : Finset Q := univ.filter fun x => ∃ P ∈ FF, Function.Surjective P ∧
        ∃ w ∈ W, P (F x) = P w with hT
      have hker : ∀ P ∈ FF, Function.Surjective P → ∀ w ∈ W,
          (univ.filter fun x : Q => P (F x) = P w).card * 2 ^ e
            ≤ 1024 * (d + 1) ^ 3 * p ^ 3 * p ^ d := by
        intro P _ hs w _
        have hk := card_ker_mul_card P hs
        have hcardM : Fintype.card (Fin r → ZMod p) = p ^ r := by simp [ZMod.card]
        have hcardA : Fintype.card (Fin d → ZMod p) = p ^ d := by simp [ZMod.card]
        rw [hcardM, hcardA] at hk
        have h1 : (univ.filter fun x : Q => P (F x) = P w).card
            ≤ (univ.filter fun y : Fin d → ZMod p => P y = 0).card := by
          refine le_trans ?_ (fiber_le_ker P hs (P w))
          refine Finset.card_le_card_of_injOn F ?_ (fun a _ b _ h => hF h)
          intro x hx
          simpa using hx
        calc (univ.filter fun x : Q => P (F x) = P w).card * 2 ^ e
            ≤ (univ.filter fun y : Fin d → ZMod p => P y = 0).card * (1024 * (r + 1) ^ 3 * p ^ (r + 1 + 2)) :=
              Nat.mul_le_mul h1 hnr
          _ = 1024 * (r + 1) ^ 3 * p ^ 3 * ((univ.filter fun y : Fin d → ZMod p => P y = 0).card * p ^ r) := by
              ring
          _ = 1024 * (r + 1) ^ 3 * p ^ 3 * p ^ d := by rw [hk]
          _ ≤ _ := by gcongr
      have hsub : T ⊆ FS.biUnion fun P =>
          W.biUnion fun w => univ.filter fun x : Q => P (F x) = P w := by
        intro x hx
        rw [hT, Finset.mem_filter] at hx
        obtain ⟨_, P, hPF, hs, w, hw, hx⟩ := hx
        simp only [hFSdef, Finset.mem_biUnion, Finset.mem_filter, mem_univ, true_and]
        exact ⟨P, ⟨hPF, hs⟩, w, hw, hx⟩
      calc T.card * 2 ^ e ≤ (FS.biUnion fun P =>
          W.biUnion fun w => univ.filter fun x : Q => P (F x) = P w).card * 2 ^ e :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        _ ≤ (∑ P ∈ FS,
            (W.biUnion fun w => univ.filter fun x : Q => P (F x) = P w).card) * 2 ^ e :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ ≤ (∑ P ∈ FS,
            ∑ w ∈ W, (univ.filter fun x : Q => P (F x) = P w).card) * 2 ^ e := by
            refine Nat.mul_le_mul_right _ (Finset.sum_le_sum fun P _ => Finset.card_biUnion_le)
        _ = ∑ P ∈ FS,
            ∑ w ∈ W, (univ.filter fun x : Q => P (F x) = P w).card * 2 ^ e := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun P _ => ?_; rw [Finset.sum_mul]
        _ ≤ ∑ P ∈ FS,
            ∑ w ∈ W, 1024 * (d + 1) ^ 3 * p ^ 3 * p ^ d := by
            refine Finset.sum_le_sum fun P hP => Finset.sum_le_sum fun w hw => ?_
            rw [hFSdef, Finset.mem_filter] at hP
            exact hker P hP.1 hP.2 w hw
        _ = FS.card * W.card *
            (1024 * (d + 1) ^ 3 * p ^ 3 * p ^ d) := by
            simp [Finset.sum_const, mul_comm, mul_assoc]
        _ ≤ 2 ^ seedBits p d * W.card * (1024 * (d + 1) ^ 3 * p ^ 3 * p ^ d) := by
            gcongr
            exact (Finset.card_filter_le _ _).trans hFFcard
        _ = 1024 * (d + 1) ^ 3 * p ^ 3 * 2 ^ seedBits p d * W.card * p ^ d := by ring
        _ ≤ _ := hκ

end RandomCayleyIndependence.ForbiddenSums
