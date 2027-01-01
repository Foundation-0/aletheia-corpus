import Foundations.SimultaneousCode

/-! Reflect the choice of local capture data into each large
sample. The diagonal club then supplies the starting point. -/
namespace UniversalDet.Foundations.Simultaneous
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda

def Useful (M S D : Z) := ∀ X ∈ S, ∃ L ∈ S, ∃ B ∈ S, ∃ C ∈ S, Local M D X L B C

def Informed (M S E a : Z) :=
  ∀ D ∈ a, D ∈ E → ∀ X ∈ a, X ∈ S → ∃ L ∈ a, L ∈ S ∧
    ∃ B ∈ S, ∃ C ∈ S, Local M D X L B C ∧ a ∩ ambient M L ∈ B

def chooseData : Rule3 (Fin 5) := fun M v D X z =>
  D ∈ v 0 → X ∈ v 1 →
    ∃ L ∈ v 1, ∃ B ∈ v 1, ∃ C ∈ v 1, ∃ U ∈ v 2,
      setup M (v 3) (v 4) D X L U B C ∧
        L ∈ z ∧ pair U B ∈ z ∧ ∀ t ∈ z, t = L ∨ t = pair U B

theorem choose_code : Described3 chooseData := by
  intro β v x y z
  unfold chooseData
  iterate 2 apply Expressible.impl (by firstOrder)
  iterate 4 apply Expressible.bounded
  apply Expressible.conj (setup_code _ _ _ _ _ _ _ _)
  firstOrder

theorem power_in (s : Stage M (rankIn M κ) W) (hl : L ∈ rankIn M κ) :
    ambient M L ∈ rankIn M κ := by
  unfold ambient
  rw [← Simulation.power_eq hl]
  exact s.small.power _ hl

theorem informed (s : Stage M (rankIn M κ) W) (hs : S ∈ M) (sub : S ⊆ rankIn M κ)
    (he : E ∈ M) (u : ∀ D ∈ E, Useful M S D) :
    Sustains M (rankIn M κ) W (Informed M S E) := by
  let K := rankIn M κ
  have m := s.model.1
  have k := s.old s.cut
  have h : InModel M ![E,S,K,omegaZ,∅] := by
    intro i; fin_cases i; exact he; exact hs; exact k; exact m.omega_mem; exact m.empty
  have t := s.answers choose_code h (by
    intro D d X _
    by_cases f : D ∈ E ∧ X ∈ S
    · obtain ⟨L,l,B,b,C,c,r⟩ := u _ f.1 _ f.2
      have p := power_in s (sub l)
      have q := s.small.ordered p (sub b)
      have i := (setup_iff m (low p) (low (sub b)) (low (sub c))).mpr ⟨rfl,r⟩
      exact ⟨_,s.sub (s.small.pair _ (sub l) _ q),fun _ _ =>
        ⟨_,l,_,b,_,c,_,p,i,mem_pair.mpr (.inl rfl),mem_pair.mpr (.inr rfl),
          fun _ x => mem_pair.mp x⟩⟩
    exact ⟨_,d,fun y z => (f ⟨y,z⟩).elim⟩)
  apply ((t.and s (s.covers s.cut)).and s (diagonal s)).mono
  rintro a _ ⟨⟨t,v⟩,j⟩ D d de X x xs
  obtain ⟨z,hz,f⟩ := t _ d _ x
  obtain ⟨L,l,B,b,C,c,U,p,o,i,y,q⟩ := f de xs
  have lk := sub l
  have bk := sub b
  have pk := s.small.ordered p bk
  have zc : z ∈ CountableIn M K := by
    have eq : z = insert L (insert (pair U B) ∅) := by
      ext r
      simp only [mem_insert_iff,notMem_empty,or_false]
      exact ⟨q _,fun h => h.elim (fun e => e.symm ▸ i) (fun e => e.symm ▸ y)⟩
    rw [eq]
    exact adjoin_countable m k (adjoin_countable m k (Fixed.empty_count m) pk) lk
  obtain ⟨e,r⟩ := (setup_iff m (low p) (low bk) (low (sub c))).mp o
  subst U
  exact ⟨_,v _ hz zc i,l,_,b,_,c,r,j _ p _ bk (v _ hz zc y) r.starts⟩

end
end UniversalDet.Foundations.Simultaneous
