import Foundations.Hierarchy

/-! Compute a stage by first-order recursion in an arbitrary transitive
ZF model. The unique proposed value is proved to exist at every index. -/
namespace UniversalDet.Foundations.Construct
noncomputable section
open ZFSet Recurrence
variable {M X F H Y A : Z} {α β : Ord} {ι : Type}

def At (M w X F i H x : Z) :=
  x ∈ X ∨ ∃ b ∈ i, ∃ B ∈ M, pair b B ∈ H ∧ Test M w B F x

def rule : Rule := fun M z i H Y =>
  ∃ X ∈ M, ∃ F ∈ M, z = pair X F ∧ ∃ w ∈ M, Seed.Omega w ∧
    ∀ x ∈ M, x ∈ Y ↔ At M w X F i H x

theorem at_code (w x f i h a : ι) :
    Expressible (fun M v => At M (v w) (v x) (v f) (v i) (v h) (v a)) := by
  unfold At
  apply Expressible.disj
  · firstOrder
  apply Expressible.bounded
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply test_code

theorem rule_code : Code rule := by
  intro ι z i h y
  unfold rule
  iterate 2 apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply at_code

theorem unique (m : ModelsZF M) (hy : Y ∈ M) (ha : A ∈ M)
    (h : rule M (pair X F) α.toZFSet H Y) (k : rule M (pair X F) α.toZFSet H A) : Y = A := by
  obtain ⟨_,_,_,_,e,_,_,u,p⟩ := h
  obtain ⟨_,_,_,_,d,_,_,v,q⟩ := k
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp d
  obtain rfl := Seed.omega_iff.mp u
  obtain rfl := Seed.omega_iff.mp v
  ext x
  exact ⟨fun h => (q _ (m.trans _ hy h)).mpr ((p _ (m.trans _ hy h)).mp h),
    fun h => (p _ (m.trans _ ha h)).mpr ((q _ (m.trans _ ha h)).mp h)⟩

def Correct (M X F H : Z) (α : Ord) :=
  ∀ β < α, stage X F β ∈ M ∧ pair β.toZFSet (stage X F β) ∈ H

theorem at_iff (m : ModelsZF M) (hf : F ∈ M)
    (h : History rule M (pair X F) α.toZFSet H) (c : Correct M X F H α) (x : Z) :
    At M omegaZ X F α.toZFSet H x ↔ x ∈ stage X F α := by
  rw [mem_stage]
  apply or_congr_right
  constructor
  · rintro ⟨b,hb,B,hm,k,t⟩
    obtain ⟨β,lt,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
    obtain rfl := h.unique k (c _ lt).2
    exact ⟨_,lt,(test_iff m hm hf).mp t⟩
  rintro ⟨β,lt,t⟩
  obtain ⟨hm,k⟩ := c β lt
  exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr lt,_,hm,k,(test_iff m hm hf).mpr t⟩

theorem stage_in_history (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M)
    (hi : α.toZFSet ∈ M) (hh : H ∈ M)
    (h : History rule M (pair X F) α.toZFSet H) (c : Correct M X F H α) :
    stage X F α ∈ M := by
  let D := ⋃₀ ⋃₀ ⋃₀ H
  have hd : D ∈ M := m.union _ (m.union _ (m.union _ hh))
  let U := X ∪ (D.powerset ∩ M)
  have hu : U ∈ M := m.un hx (m.power _ hd)
  have sub : stage X F α ⊆ U := by
    intro x k
    rcases mem_stage.mp k with z|⟨β,l,t⟩
    · exact mem_union.mpr (.inl z)
    obtain ⟨hm,e⟩ := c _ l
    have y : stage X F β ∈ ⋃₀ ⋃₀ H :=
      mem_sUnion_of_mem (mem_pair.mpr (.inr rfl) : stage X F β ∈ ({β.toZFSet,stage X F β} : Z))
        (mem_sUnion_of_mem (by simp [pair]) e)
    exact mem_union.mpr (.inr (mem_inter.mpr ⟨mem_powerset.mpr
      (fun _ b => mem_sUnion_of_mem (t.1 b) y),definable_in m hm hf t⟩))
  have eq : stage X F α = U.sep (At M omegaZ X F α.toZFSet H) := by
    ext x
    rw [mem_sep,at_iff m hf h c]
    exact ⟨fun k => ⟨sub k,k⟩,And.right⟩
  rw [eq]
  exact (at_code (ι := Option (Fin 5)) (some 0) (some 1) (some 2) (some 3) (some 4) none).sep
    m hu ![omegaZ,X,F,α.toZFSet,H] (by
      intro i; fin_cases i; exact m.omega_mem; exact hx; exact hf; exact hi; exact hh)

end
end UniversalDet.Foundations.Construct
