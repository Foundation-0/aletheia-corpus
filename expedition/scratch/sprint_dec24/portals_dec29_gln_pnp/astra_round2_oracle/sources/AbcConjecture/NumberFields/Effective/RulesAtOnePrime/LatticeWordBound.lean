import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthStatement

noncomputable section
namespace AbcNumberFields.E.MachineQ.RulesAtPrimeProofs
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord Scale)

theorem eval_O_le_eval_M (T : AbcNumberFields.Template) (s : Scale) {𝔏 : Type} [Lattice 𝔏] (val : At T → 𝔏) :
    (G.Scale.O T.dep s (V := PointWithRole T)).eval val ≤ (G.Scale.M T.dep s (V := PointWithRole T)).eval val := by
  rw [G.Scale.O, LatticeWord.eval_inf]
  exact inf_le_left

theorem eval_S_le_eval_M (T : AbcNumberFields.Template) (s : Scale) {𝔏 : Type} [Lattice 𝔏] (val : At T → 𝔏)
    (a : AbcNumberFields.Letter T.ι (PointWithRole T)) :
    (G.Scale.S T.dep s a).eval val ≤ (G.Scale.M T.dep s (V := PointWithRole T)).eval val := by
  cases a <;>
  · rw [G.Scale.S, LatticeWord.eval_sup, LatticeWord.eval_inf]
    exact sup_le inf_le_left (eval_O_le_eval_M T s val)

theorem eval_up_le_eval_M : LiftedWordsLeM := by
  intro T s 𝔏 _ val b x
  rw [up, LatticeWord.eval_bind]
  induction x with
  | atom a => exact eval_S_le_eval_M T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem eval_mβ_le (T : AbcNumberFields.Template) (s : Scale) {𝔏 : Type} [Lattice 𝔏] (val : At T → 𝔏)
    (β : G.Blk T.dep) :
    (G.Scale.mβ T.dep s β (V := PointWithRole T)).eval val ≤ val ⟨(0 : PointWithRole T), 0, Pi.single β 1, 0⟩ := by
  rw [G.Scale.mβ, LatticeWord.eval_inf, LatticeWord.eval_atom, LatticeWord.eval_atom]
  exact inf_le_right

theorem eval_M_le_corner : LeZetaNonnegPart := by
  intro T s 𝔏 _ val β
  have hβ : β ∈ (Finset.univ : Finset (G.Blk T.dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold G.Scale.M
  split
  · next h =>
    rw [h] at hβ
    exact absurd hβ List.not_mem_nil
  · next β₀ l h =>
    rw [h] at hβ
    have hle := (LatticeWord.le_eval_infs val).1
      (le_refl ((LatticeWord.infs (G.Scale.mβ T.dep s β₀ (V := PointWithRole T)) (l.map (G.Scale.mβ T.dep s))).eval val))
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact hle.1.trans (eval_mβ_le T s val _)
    · exact (hle.2 _ (List.mem_map_of_mem hm)).trans (eval_mβ_le T s val _)

end AbcNumberFields.E.MachineQ.RulesAtPrimeProofs
