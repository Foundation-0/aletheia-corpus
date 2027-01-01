import UniversalDet.ElementaryUp
/-! ZFC transfers to a transitive elementary extension. -/
namespace UniversalDet
noncomputable section
open ZFSet Limit.Down
variable {M N : Z} {S : Z → Prop} {j : Z → Z}

theorem Elementary.zf_up (e : Elementary S M N j) (m : ModelsZF M)
    (d : N.IsTransitive) (omega : omegaZ ∈ N) : ModelsZF N := by
  have em : (∅ : Z) ∈ N := by
    have h := d _ omega (natZ_in_omega 0)
    simpa only [natZ,Nat.cast_zero,Ordinal.toZFSet_zero] using h
  refine ⟨d,em,?_,?_,?_,omegaZ_eq ▸ omega,e.sep_up m d,e.repl_up m d⟩
  · have expr : Expressible (fun W (_ : Fin 0 → Z) => Pairing W) := by
      unfold Pairing; firstOrder
    have h : Pairing N := (elementary_sentence expr e m.trans d).mp
      (fun x hx y hy => ⟨_,m.pair x hx y hy,fun _ _ => mem_pair⟩)
    intro x hx y hy
    obtain ⟨u,hu,k⟩ := h x hx y hy
    have eq : u = ({x,y} : Z) := by
      ext z
      rw [mem_pair]
      refine ⟨fun h => (k _ (d _ hu h)).mp h,?_⟩
      rintro (rfl|rfl)
      · exact (k _ hx).mpr (.inl rfl)
      · exact (k _ hy).mpr (.inr rfl)
    exact eq ▸ hu
  · have expr : Expressible (fun W (_ : Fin 0 → Z) => Limit.Down.Union W) := by
      unfold Limit.Down.Union; firstOrder
    have h : Limit.Down.Union N := (elementary_sentence expr e m.trans d).mp
      (fun x hx => ⟨_,m.union x hx,fun _ _ => mem_sUnion⟩)
    intro x hx
    obtain ⟨u,hu,k⟩ := h x hx
    have eq : u = ⋃₀ x := by
      ext z
      rw [mem_sUnion]
      exact ⟨fun h => (k _ (d _ hu h)).mp h,
        fun ⟨y,l,r⟩ => (k _ (d _ (d _ hx l) r)).mpr ⟨y,l,r⟩⟩
    exact eq ▸ hu
  · have expr : Expressible (fun W (_ : Fin 0 → Z) => Power W) := by
      unfold Power; firstOrder
    have h : Power N := (elementary_sentence expr e m.trans d).mp (by
      intro x hx
      refine ⟨_,m.power _ hx,?_⟩
      intro z hz
      rw [mem_inter,mem_powerset,and_iff_left hz]
      exact ⟨fun h _ hy => h hy,fun h _ hy => h _ hy⟩)
    intro x hx
    obtain ⟨u,hu,k⟩ := h x hx
    have eq : u = x.powerset ∩ N := by
      ext z
      rw [mem_inter,mem_powerset]
      exact ⟨fun h => ⟨fun _ hz => (k _ (d _ hu h)).mp h _ hz,d _ hu h⟩,
        fun h => (k _ h.2).mpr (fun _ hy => h.1 hy)⟩
    exact eq ▸ hu

def ChoiceSentence (W : Z) :=
  ∀ a ∈ W, (∀ x ∈ a, ∃ y ∈ x, y = y) →
    ∃ f ∈ W, ∃ u ∈ W, IsFunc a u f ∧ ∀ x ∈ a, ∀ y ∈ u, pair x y ∈ f → y ∈ x

theorem choice_sentence (m : ModelsZF M) : ChoiceSentence M ↔ ChoiceIn M := by
  constructor
  · intro h a ha ne
    obtain ⟨f,hf,u,_,k,l⟩ := h _ ha fun x hx => by
      obtain ⟨z,hz⟩ := ne x hx
      exact ⟨z,hz,rfl⟩
    have good : ∀ x ∈ a, ∀ y, pair x y ∈ f → y ∈ x :=
      fun x hx y w => l x hx y (pair_mem_prod.mp (k.1 w)).2 w
    refine ⟨f,hf,⟨?_,k.2⟩,good⟩
    intro z hz
    obtain ⟨x,hx,y,_,rfl⟩ := mem_prod.mp (k.1 hz)
    exact pair_mem_prod.mpr ⟨hx,mem_sUnion.mpr ⟨x,hx,good x hx y hz⟩⟩
  · intro h a ha ne
    obtain ⟨f,hf,k,l⟩ := h _ ha fun x hx => by
      obtain ⟨z,hz,_⟩ := ne _ hx
      exact ⟨z,hz⟩
    exact ⟨f,hf,_,m.union _ ha,k,fun x hx y _ => l x hx y⟩

theorem Elementary.choice (e : Elementary S M N j) (m : ModelsZF M)
    (d : ModelsZF N) : ChoiceIn M ↔ ChoiceIn N := by
  have h : Expressible (fun W (_ : Fin 0 → Z) => ChoiceSentence W) := by
    unfold ChoiceSentence
    firstOrder
  exact (choice_sentence m).symm.trans
    ((elementary_sentence h e m.trans d.trans).trans (choice_sentence d))

theorem Elementary.zfc_up (e : Elementary S M N id) (m : ModelsZFC M)
    (d : N.IsTransitive) : ModelsZFC N :=
  let n := e.zf_up m.1 d (e.maps m.1.omega_mem)
  ⟨n,(e.choice m.1 n).mp m.2⟩
end
end UniversalDet
