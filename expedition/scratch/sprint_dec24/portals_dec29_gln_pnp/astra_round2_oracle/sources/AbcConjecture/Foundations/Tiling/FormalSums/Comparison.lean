module

public import AbcConjecture.Foundations.Tiling.FormalSums.Basic

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.FormalSums
open Flat (V1)

def oz (L : Type) [DecidableEq L] : Finset (Leg L) := {.o, .z}

theorem origin_mem_endLegs {L : Type} [DecidableEq L] : Leg.o ∈ oz L := by simp [oz]

theorem Hid.le_intrinsicVolume_endLegs (H : Hid) {h : ℝ} (hh : 0 ≤ h) (s : ℝ) : h ≤ V1 fun v : oz H.L => H.place h s v :=
  (dist_zero_up hh).ge.trans (dist_le_V1 (fun v : oz H.L => H.place h s v) ⟨.o, origin_mem_endLegs⟩ ⟨.z, by simp [oz]⟩)

theorem Hid.V1_place_le (H : Hid) {h s R : ℝ} (hh : 0 ≤ h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    V1 (H.place h s) ≤ s + Real.pi * R := by
  refine V1_le_near _ (hh.trans hs) hR ?_
  rintro (_ | _ | _ | l)
  exacts [.inl (norm_zero.trans_le hR), .inr ⟨h, ⟨hh, hs⟩, rfl⟩, .inr ⟨s, ⟨hh.trans hs, le_rfl⟩, rfl⟩, .inl (hd l)]

namespace Sm
variable {H : Hid} {K : Type} [Fintype K] {A B C : Sm H K} (F : Flat) {h s G : ℝ}

abbrev ex (A : Sm H K) (F : Flat) (h s G : ℝ) : ℝ := (A.toWeightedTensor h s).ex F G

theorem Res.ex_le (hr : A.Res B) (hG : 0 < G) : A.ex F h s G ≤ B.ex F h s G := (hr.img h s).ex_le F hG

open Classical in
@[reducible] def cut (A : Sm H K) (p : A.O → A.Z → Prop) : Sm H K :=
  { A with T := fun a b k x => if p a b then A.T a b k x else 0 }

theorem ex_lowest (A : Sm H K) (α : A.O → ℕ) (β : A.Z → ℕ) (e : ℕ) (he : ∀ a b k x, A.T a b k x ≠ 0 → e ≤ α a + β b)
    (hG : 0 < G) : (A.cut fun a b => α a + β b = e).ex F h s G ≤ A.ex F h s G := by
  let g : ∀ v, (A.toWeightedTensor h s).X v → ℕ := Leg.rec α β (fun _ => 0) fun _ _ => 0
  have hg : ∀ x : ∀ v, (A.toWeightedTensor h s).X v, ∑ v, g v (x v) = α (x .o) + β (x .z) := fun x => by
    rw [Leg.sum_eq]
    simp [g]
  have := (deg_lowest (A.toWeightedTensor h s) g e fun x hx => hg x ▸ he _ _ _ _ hx).ex_le F hG
  simp only [hg] at this
  convert this using 1
  refine congrArg (fun T => ((A.toWeightedTensor h s).withTensor T).ex F G) (funext fun x => ?_)
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

def lab (A B : Sm H K) (h s : ℝ) : ∀ v, ((A ⊞ B).toWeightedTensor h s).X v → Bool :=
  Leg.rec Sum.isLeft Sum.isLeft (fun _ => true) fun _ _ => true

theorem knows (A B : Sm H K) (h s : ℝ) : ((A ⊞ B).toWeightedTensor h s).Knows (oz H.L) (lab A B h s) := by
  intro x hx
  obtain ⟨a, b, k, x, rfl⟩ := Leg.exists_tuple x
  have hab : a.isLeft = b.isLeft := by
    rcases a with a | a <;> rcases b with b | b <;> first | rfl | exact absurd rfl hx
  intro u hu v hv
  simp only [oz, mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  exacts [rfl, hab, hab.symm, rfl]

omit [Fintype K] in
theorem res_cut_left (A B : Sm H K) : A.Res ((A ⊞ B).cut fun a _ => a.isLeft = true) :=
  .of_maps .inl .inl (fun _ _ => by funext k x; simp) fun _ => le_rfl

omit [Fintype K] in
theorem res_cut_right (A B : Sm H K) : B.Res ((A ⊞ B).cut fun a _ => a.isLeft = false) :=
  .of_maps .inr .inr (fun _ _ => by funext k x; simp) fun _ => le_rfl

omit [Fintype K] in
theorem cut_left_res (A B : Sm H K) : ((A ⊞ B).cut fun a _ => a.isLeft = true).Res A := by
  classical
  refine ⟨Sum.elim (fun a a' => if a' = a then 1 else 0) 0, Sum.elim (fun b b' => if b' = b then 1 else 0) 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl
    · exact absurd rfl h

omit [Fintype K] in
theorem cut_right_res (A B : Sm H K) : ((A ⊞ B).cut fun a _ => a.isLeft = false).Res B := by
  classical
  refine ⟨Sum.elim 0 fun a a' => if a' = a then 1 else 0, Sum.elim 0 fun b b' => if b' = b then 1 else 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' h
    · exact absurd rfl h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl

theorem ex_add_le (A B : Sm H K) (hG : 0 < G) (hV : V1 (H.place h s) ≤ G) :
    (A ⊞ B).ex F h s G ≤ A.ex F h s G + B.ex F h s G := by
  let T : Bool → (∀ v, ((A ⊞ B).toWeightedTensor h s).X v) → ℚ := fun c =>
    (((A ⊞ B).cut fun a _ => a.isLeft = c).toWeightedTensor h s).T
  have hT : ∑ c, T c = ((A ⊞ B).toWeightedTensor h s).T := by
    funext x
    rw [Fintype.sum_bool]
    cases hx : (x .o).isLeft <;> simp [T, hx]
  have := WeightedPlacedTensor.ex_sum F ((A ⊞ B).toWeightedTensor h s) T hG hV
  rw [hT, Fintype.sum_bool] at this
  exact this.trans (add_le_add ((cut_left_res A B).ex_le F hG) ((cut_right_res A B).ex_le F hG))

theorem le_ex_add (A B : Sm H K) (hG : 0 < G) (hh : G ≤ h) :
    A.ex F h s G + B.ex F h s G ≤ (A ⊞ B).ex F h s G := by
  have := WeightedPlacedTensor.ex_chain F ((A ⊞ B).toWeightedTensor h s) (oz H.L) (lab A B h s) (knows A B h s) origin_mem_endLegs hG
    (hh.trans (H.le_intrinsicVolume_endLegs (hG.le.trans hh) s))
  rw [Fintype.sum_bool] at this
  exact (add_le_add ((res_cut_left A B).ex_le F hG) ((res_cut_right A B).ex_le F hG)).trans this

def SummandLe (F : Flat) (h s G c : ℝ) (A B : Sm H K) : Prop := ∀ Z : Sm H K, (A ⊞ Z).ex F h s G ≤ c * (B ⊞ Z).ex F h s G

variable {F} {c c' : ℝ}

theorem Res.le (hr : A.Res B) (hG : 0 < G) : SummandLe F h s G 1 A B := fun Z => by
  rw [one_mul]
  exact (hr.add_right Z).ex_le F hG

theorem SummandLe.trans (h₁ : SummandLe F h s G c A B) (h₂ : SummandLe F h s G c' B C) (hc : 0 ≤ c) : SummandLe F h s G (c * c') A C := fun Z =>
  (h₁ Z).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂ Z) hc)

theorem SummandLe.trans_res (h₁ : SummandLe F h s G c A B) (h₂ : B.Res C) (hc : 0 ≤ c) (hG : 0 < G) : SummandLe F h s G c A C := by
  simpa only [mul_one] using h₁.trans (h₂.le hG) hc

theorem Res.trans_le (h₁ : A.Res B) (h₂ : SummandLe F h s G c B C) (hG : 0 < G) : SummandLe F h s G c A C := by
  simpa only [one_mul] using (h₁.le hG).trans h₂ zero_le_one

theorem SummandLe.add_right (h₁ : SummandLe F h s G c A B) (C : Sm H K) (hc : 0 ≤ c) (hG : 0 < G) :
    SummandLe F h s G c (A ⊞ C) (B ⊞ C) := fun Z =>
  ((res_assoc A C Z).ex_le F hG).trans ((h₁ _).trans (mul_le_mul_of_nonneg_left ((res_assoc' B C Z).ex_le F hG) hc))

theorem SummandLe.add_left (h₁ : SummandLe F h s G c A B) (C : Sm H K) (hc : 0 ≤ c) (hG : 0 < G) :
    SummandLe F h s G c (C ⊞ A) (C ⊞ B) :=
  (res_comm C A).trans_le ((h₁.add_right C hc hG).trans_res (res_comm B C) hc hG) hG

end Sm
end AbcFoundations.Tiling.FormalSums
