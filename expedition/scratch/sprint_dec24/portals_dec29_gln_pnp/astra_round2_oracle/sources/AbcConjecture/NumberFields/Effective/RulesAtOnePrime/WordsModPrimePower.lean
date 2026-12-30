import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthStatement

noncomputable section
namespace AbcNumberFields.E.MachineQ
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord Scale)

section Words
variable {α β : Type}

theorem map_inf_eq (g : α → β) (x y : LatticeWord α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl

theorem map_sup_eq (g : α → β) (x y : LatticeWord α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl

theorem map_atom_eq (g : α → β) (a : α) : (LatticeWord.atom a).map g = LatticeWord.atom (g a) := rfl

theorem map_infs (g : α → β) (x₀ : LatticeWord α) (l : List (LatticeWord α)) :
    (LatticeWord.infs x₀ l).map g = LatticeWord.infs (x₀.map g) (l.map (LatticeWord.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (LatticeWord.inf (y.map g)) ih

theorem map_sups (g : α → β) (x₀ : LatticeWord α) (l : List (LatticeWord α)) :
    (LatticeWord.sups x₀ l).map g = LatticeWord.sups (x₀.map g) (l.map (LatticeWord.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (LatticeWord.sup (y.map g)) ih

theorem map_bind_eq {γ : Type} (g : α → LatticeWord β) (h : β → γ) (x : LatticeWord α) :
    (x.bind g).map h = x.bind fun a => (g a).map h :=
  LatticeWord.bind_bind _ _ _
end Words

section Scale
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (s : Scale) {V V' : Type} [Zero V] [Zero V']
  (f : V → V') (hf : f 0 = 0)
include hf

theorem atom_map_of_y_eq_zero (a : G.Atom dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.Atom dep V') := by
  unfold G.Atom.map
  rw [ha, hf]

theorem map_scaleM : (G.Scale.M dep s (V := V)).map (G.Atom.map f) = G.Scale.M dep s (V := V') := by
  have hmβ : ∀ b, (G.Scale.mβ dep s b : LatticeWord (G.Atom dep V)).map (G.Atom.map f) = G.Scale.mβ dep s b := fun b =>
    congrArg₂ LatticeWord.inf (congrArg LatticeWord.atom (atom_map_of_y_eq_zero f hf _ rfl))
      (congrArg LatticeWord.atom (atom_map_of_y_eq_zero f hf _ rfl))
  unfold G.Scale.M
  generalize (Finset.univ : Finset (G.Blk dep)).toList = L
  cases L with
  | nil => exact congrArg LatticeWord.atom (atom_map_of_y_eq_zero f hf _ rfl)
  | cons b l =>
    rw [map_infs, hmβ, List.map_map, show (LatticeWord.map (G.Atom.map f) ∘ G.Scale.mβ dep s) = G.Scale.mβ dep s from
      funext hmβ]

theorem map_scaleO : (G.Scale.O dep s (V := V)).map (G.Atom.map f) = G.Scale.O dep s (V := V') := by
  unfold G.Scale.O
  rw [map_inf_eq, map_scaleM s f hf, map_sups, List.map_map, map_atom_eq, atom_map_of_y_eq_zero f hf _ rfl]
  congr 2
  refine List.map_congr_left fun b _ => ?_
  exact congrArg LatticeWord.atom (atom_map_of_y_eq_zero f hf _ rfl)

theorem map_scaleS {W : Type} (g : W → V) (a : AbcNumberFields.Letter ι W) :
    (G.Scale.S dep s (G.mapPt g a)).map (G.Atom.map f) = G.Scale.S dep s (G.mapPt (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.mapPt, G.Scale.S]
    rw [map_sup_eq, map_inf_eq, map_scaleM s f hf, map_scaleO s f hf, map_atom_eq]
    rfl
  | c ω γ =>
    simp only [G.mapPt, G.Scale.S]
    rw [map_sup_eq, map_inf_eq, map_scaleM s f hf, map_scaleO s f hf, map_atom_eq, atom_map_of_y_eq_zero f hf _ rfl]
    rfl
end Scale

theorem wordValueModPrime_eq_eval_up : EvP := by
  intro T s p _ _ W ζ σ E y' h0 b x
  have hf : (fun v : PointWithRole T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) 0 = 0 := funext h0
  unfold G.evP up
  rw [map_bind_eq]
  refine congrArg (LatticeWord.eval _) (congrArg (fun F => LatticeWord.bind F x) (funext fun a => ?_))
  exact (map_scaleS s (fun v : PointWithRole T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) hf
    (fun v => ((v, b) : PointWithRole T)) a).symm

theorem rep_origin_eq_zero : ZeroRep := by
  intro T Q J q y e p y' hWF hV hR l
  have hy : y T.o l = 0 := by rw [hV.zero]; rfl
  have he : e T.o l = 0 := by rw [hV.small T.o hWF.zero]; rfl
  have h := hR T.o l
  rw [hy, he, pow_zero, one_mul] at h
  have h' : ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = ((0 : ℤ) : ZMod (p ^ T.n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by rw [Nat.cast_pow]; exact h)
  rw [h', Int.cast_zero]

end AbcNumberFields.E.MachineQ
