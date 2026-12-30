import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthStatement

noncomputable section
namespace AbcNumberFields.E.MachineQ
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord Scale)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

theorem all_inf_iff {α : Type} (q : α → Prop) (a b : LatticeWord α) : (a ⊓ b).All q ↔ a.All q ∧ b.All q := Iff.rfl

theorem wordSize_bind_le {α β : Type} (g : α → LatticeWord β) (c : ℕ) (hg : ∀ a, wordSize₂ (g a) ≤ c) (x : LatticeWord α) :
    wordSize₂ (x.bind g) ≤ c * wordSize₂ x := by
  induction x with
  | atom a => simpa [LatticeWord.bind, wordSize₂] using hg a
  | sup x y ih ih' =>
    simp only [LatticeWord.bind, wordSize₂]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'
  | inf x y ih ih' =>
    simp only [LatticeWord.bind, wordSize₂]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'

theorem wordSize_sups₂ {α : Type} (x₀ : LatticeWord α) : ∀ l : List (LatticeWord α), wordSize₂ (LatticeWord.sups x₀ l) = wordSize₂ x₀ + (l.map wordSize₂).sum
  | [] => by simp [LatticeWord.sups]
  | a :: l => by
    have ih := wordSize_sups₂ x₀ l
    simp only [LatticeWord.sups] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, wordSize₂, ih]
    omega

theorem wordSize_infs {α : Type} (x₀ : LatticeWord α) : ∀ l : List (LatticeWord α), wordSize₂ (LatticeWord.infs x₀ l) = wordSize₂ x₀ + (l.map wordSize₂).sum
  | [] => by simp [LatticeWord.infs]
  | a :: l => by
    have ih := wordSize_infs x₀ l
    simp only [LatticeWord.infs] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, wordSize₂, ih]
    omega

theorem sum_wordSize_map_atom {α β : Type} (f : β → α) :
    ∀ l : List β, ((l.map fun b => LatticeWord.atom (f b)).map wordSize₂).sum = l.length
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_wordSize_map_atom f l, wordSize₂]
    omega

section Scale
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (s : Scale) {V : Type} [Zero V]

theorem wordSize_M_le : wordSize₂ (G.Scale.M dep s : LatticeWord (G.Atom dep V)) ≤ 2 * max (Fintype.card (G.Blk dep)) 1 := by
  have hlen := Finset.length_toList (Finset.univ : Finset (G.Blk dep))
  rw [Finset.card_univ] at hlen
  unfold G.Scale.M
  split
  · simp only [wordSize₂]
    omega
  · next β l h =>
    rw [h, List.length_cons] at hlen
    rw [wordSize_infs, List.map_map]
    have hfun : (wordSize₂ ∘ G.Scale.mβ dep s (V := V) : G.Blk dep → ℕ) = fun _ => 2 := funext fun _ => rfl
    rw [hfun, List.map_const', List.sum_replicate, smul_eq_mul, ← hlen]
    have h2 : wordSize₂ (G.Scale.mβ dep s β : LatticeWord (G.Atom dep V)) = 2 := rfl
    rw [h2]
    omega

theorem wordSize_wordO : wordSize₂ (G.Scale.O dep s : LatticeWord (G.Atom dep V)) =
    wordSize₂ (G.Scale.M dep s : LatticeWord (G.Atom dep V)) + 1 + Fintype.card (G.Blk dep) := by
  have h := wordSize_sups₂ (LatticeWord.atom (G.Scale.cut dep s 1 1 : G.Atom dep V))
    ((Finset.univ : Finset (G.Blk dep)).toList.map fun β => LatticeWord.atom (G.Scale.vol dep β (s.A + s.ε * s.N)))
  rw [sum_wordSize_map_atom, Finset.length_toList, Finset.card_univ] at h
  show wordSize₂ (G.Scale.M dep s : LatticeWord (G.Atom dep V)) + wordSize₂ (LatticeWord.sups _ _) = _
  rw [h]
  simp only [wordSize₂]
  omega

theorem wordSize_letterWord (a : AbcNumberFields.Letter ι V) : wordSize₂ (G.Scale.S dep s a) =
    wordSize₂ (G.Scale.M dep s : LatticeWord (G.Atom dep V)) + 1 + wordSize₂ (G.Scale.O dep s : LatticeWord (G.Atom dep V)) := by
  cases a <;> rfl

theorem wordSize_S_le (a : AbcNumberFields.Letter ι V) :
    wordSize₂ (G.Scale.S dep s a) ≤ 5 * max (Fintype.card (G.Blk dep)) 1 + 2 := by
  rw [wordSize_letterWord, wordSize_wordO]
  have h1 := wordSize_M_le dep s (V := V)
  have h2 : Fintype.card (G.Blk dep) ≤ max (Fintype.card (G.Blk dep)) 1 := le_max_left _ _
  omega

theorem card_blk_le (n : ℕ) (h : ∀ l, dep l ≤ n) : Fintype.card (G.Blk dep) ≤ Fintype.card ι * n := by
  have hc : Fintype.card (G.Blk dep) ≤ Fintype.card (ι × Fin n) :=
    Fintype.card_le_of_injective (fun v : G.Blk dep => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (h _)⟩ : Fin n)))
      (by
        intro v w hvw
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hvw
        exact Subtype.ext (Prod.ext hvw.1 hvw.2))
  simpa [Fintype.card_prod, Fintype.card_fin] using hc

end Scale

theorem wszUp : WordSizeUpBound := by
  intro T s m h b x
  have hk := h.wf.card
  have hblk : Fintype.card (G.Blk T.dep) ≤ m ^ 2 := by
    have h1 := card_blk_le T.dep T.n fun l => (h.wf.dep l).2
    have h2 : Fintype.card T.ι * T.n ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
    rw [sq]
    exact h1.trans h2
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hS : ∀ a : AbcNumberFields.Letter T.ι T.V,
      wordSize₂ (G.Scale.S (V := PointWithRole T) T.dep s (G.mapPt (fun v => ((v, b) : PointWithRole T)) a)) ≤ 7 * m ^ 2 := by
    intro a
    have h3 := wordSize_S_le (V := PointWithRole T) T.dep s (G.mapPt (fun v => ((v, b) : PointWithRole T)) a)
    have h4 : max (Fintype.card (G.Blk T.dep)) 1 ≤ m ^ 2 := max_le hblk hm2
    generalize m ^ 2 = M at *
    omega
  exact wordSize_bind_le _ _ hS x

theorem ruleSize : RuleSize := by
  intro T hT r hr
  have hK := (hT.rule r hr).2.1
  unfold AbcNumberFields.Rule.K at hK
  rw [LatticeWord.all_sups] at hK
  refine ⟨?_, fun f hf => ?_⟩
  · unfold AbcNumberFields.Rule.K
    rw [wordSize_sups₂, List.map_map]
    rfl
  · have hf' := (all_inf_iff _ _ _).1 (hK.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩))
    exact ⟨hf'.1, ((LatticeWord.all_atom _ _).1 hf'.2).1⟩

end AbcNumberFields.E.MachineQ
