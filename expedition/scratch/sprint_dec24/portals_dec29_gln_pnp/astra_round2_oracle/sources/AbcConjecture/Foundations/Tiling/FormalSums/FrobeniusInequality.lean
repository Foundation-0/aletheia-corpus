module

public import AbcConjecture.Foundations.Tiling.FormalSums.Comparison

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.FormalSums.Sm
variable {H : Hid} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def dbl (K : Type) [Fintype K] (P : Sm H K') : Sm H K where
  O := P.O
  Z := (P.Z × K') × K
  T a b k x := if b.2 = k then P.T a b.1.1 b.1.2 x else 0
  w := P.w

@[reducible] def sub (Y : Sm H K) {ι : Type} [Fintype ι] (J : ι → Y.O) : Sm H K where
  O := ι
  Z := Y.Z
  T i := Y.T (J i)
  w i := Y.w (J i)

theorem dbl_add_res (P P' : Sm H K') : ((P ⊞ P').dbl K).Res (P.dbl K ⊞ P'.dbl K) := by
  refine .of_maps id (fun b => b.1.1.map (fun c => ((c, b.1.2), b.2)) fun c => ((c, b.1.2), b.2)) ?_ fun _ => le_rfl
  rintro (a | a) ⟨⟨b | b, k'⟩, k''⟩ <;> funext k x <;> simp

variable (Y : Sm H K) {ι : Type} [Fintype ι] (J : ι → Y.O)

@[reducible] def tri : Sm H K where
  O := Y.O ⊕ ι
  Z := Y.Z ⊕ (Y.Z × K) × K
  T | .inl a, .inl b => Y.T a b
    | .inl a, .inr b => (Y.dbl K).T a b
    | .inr _, .inl _ => 0
    | .inr i, .inr b => ((Y.sub J).dbl K).T i b
  w := Sum.elim Y.w (Y.sub J).w

theorem tri_res : (tri Y J).Res (Y.dbl K ⊞ Y.sub J) := by
  classical
  refine ⟨Sum.elim (fun a => Sum.elim (fun a' => if a' = a then 1 else 0) 0)
      fun i => Sum.elim (fun a' => if a' = J i then 1 else 0) fun i' => if i' = i then -1 else 0,
    Sum.elim (fun b => Sum.elim (fun c => if c.1.1 = b then if c.1.2 = c.2 then 1 else 0 else 0)
      fun b' => if b' = b then 1 else 0) fun c => Sum.elim (fun c' => if c' = c then 1 else 0) 0, ?_, ?_⟩
  · intro a b k x
    simp only [Fintype.sum_sum_type]
    rcases a with a | a <;> rcases b with b | b
    · simp [Fintype.sum_prod_type]
    · simp [-mul_ite]
    · simp [Fintype.sum_prod_type]
    · simp [-mul_ite]
  · rintro (a | i) (a' | i') h
    · exact (congrArg Y.w (ite_ne_right_iff.1 h).1).ge
    · exact absurd rfl h
    · exact (congrArg Y.w (ite_ne_right_iff.1 h).1).ge
    · exact (congrArg (Y.sub J).w (ite_ne_right_iff.1 h).1).ge

variable {F : Flat} {h s G : ℝ}

theorem le_tri (hG : 0 < G) : SummandLe F h s G 1 (Y ⊞ (Y.sub J).dbl K) (tri Y J) := by
  intro Z
  let α : (tri Y J ⊞ Z).O → ℕ := Sum.elim (Sum.elim 1 0) 1
  let β : (tri Y J ⊞ Z).Z → ℕ := Sum.elim (Sum.elim 0 1) 0
  rw [one_mul]
  refine le_trans (Res.ex_le F ?_ hG) (ex_lowest F (tri Y J ⊞ Z) α β 1 ?_ hG)
  · refine .of_maps id id ?_ fun _ => le_rfl
    rintro ((a | a) | a) ((b | b) | b) <;> funext k x <;> simp [α, β]
  · rintro ((a | a) | a) ((b | b) | b) k x hx <;> first | exact absurd rfl hx | simp [α, β]

theorem frob (hG : 0 < G) : SummandLe F h s G 1 (Y ⊞ (Y.sub J).dbl K) (Y.dbl K ⊞ Y.sub J) :=
  (le_tri Y J hG).trans_res (tri_res Y J) zero_le_one hG

end AbcFoundations.Tiling.FormalSums.Sm
