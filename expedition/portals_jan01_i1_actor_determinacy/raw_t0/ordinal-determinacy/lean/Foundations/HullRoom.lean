import Foundations.HullRules
import UniversalDet.ComparisonHullCollapse

/-! A fixed parameter space suffices for all arities. Extra pairs
allow a ternary operation to be handled by two binary operations. -/
namespace UniversalDet.Foundations.Hull
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

def room (Y : Z) := Y ∪ prod Y Y

abbrev Four (γ : Type) := Z → (γ → Z) → Z → Z → Z → Z → Prop

def Coded {γ : Type} (T : Four γ) :=
  ∀ {α : Type} (f : γ → α) (a b c z : α),
    Expressible (fun W v => T W (v ∘ f) (v a) (v b) (v c) (v z))

theorem room_mem (m : ModelsZF M) (h : Y ∈ M) : room Y ∈ M := m.un h (m.product h h)

theorem incl : Y ⊆ room Y := fun _ p => mem_union.mpr (.inl p)

theorem paired (m : ModelsZFC M) (h : Y ∈ M) :
    Require M (room Y) (fun H => ∀ a ∈ H ∩ Y, ∀ b ∈ H ∩ Y, pair a b ∈ H) := by
  let T : Rule3 (Fin 0) := fun _ _ a b z => z = pair a b
  have c : Described3 T := by intro α i a b z; unfold T; firstOrder
  apply (Require.witnesses m (room_mem m.1 h) c
    (v' := Fin.elim0) (fun i => Fin.elim0 i)).mono
  intro H _ k a i b j
  have p : pair a b ∈ room Y := mem_union.mpr
    (.inr (pair_mem_prod.mpr ⟨(mem_inter.mp i).2,(mem_inter.mp j).2⟩))
  obtain ⟨_,s,rfl⟩ := k _ (mem_inter.mp i).1 _ (mem_inter.mp j).1 ⟨_,p,rfl⟩
  exact s

def Picks {γ : Type} (T : Four γ) (M Y : Z) (v : γ → Z) (H : Z) :=
  ∀ a ∈ H ∩ Y, ∀ b ∈ H ∩ Y, ∀ c ∈ H ∩ Y,
    (∃ z ∈ Y, T M v a b c z) → ∃ z ∈ H ∩ Y, T M v a b c z

theorem ternary {γ : Type} [Fintype γ] {T' : Four γ} {v' : γ → Z}
    (m : ModelsZFC M) (h : Y ∈ M) (d : Coded T') (u : InModel M v') :
    Require M (room Y) (Picks T' M Y v') := by
  let T : Rule3 (Option γ) := fun M v p c z =>
    z ∈ v none ∧ ∃ a ∈ v none, ∃ b ∈ v none, p = pair a b ∧ T' M (v ∘ some) a b c z
  have e : Described3 T := by
    intro β f p c z
    unfold T
    apply Expressible.conj (by firstOrder)
    iterate 2 apply Expressible.bounded
    apply Expressible.conj (by firstOrder)
    exact d (some ∘ some ∘ f ∘ some) (some none) none (some (some c)) (some (some z))
  apply ((paired m h).and m (Require.witnesses m (room_mem m.1 h) e (u.cons h))).mono
  rintro H _ ⟨k,t⟩ a i b j c l ⟨z,r,f⟩
  obtain ⟨_,s,y,_,_,_,_,q,g⟩ := t _ (k _ i _ j) _ (mem_inter.mp l).1
    ⟨_,incl r,r,_,(mem_inter.mp i).2,_,(mem_inter.mp j).2,rfl,f⟩
  obtain ⟨rfl,rfl⟩ := pair_inj.mp q
  exact ⟨_,mem_inter.mpr ⟨s,y⟩,g⟩

end
end UniversalDet.Foundations.Hull
