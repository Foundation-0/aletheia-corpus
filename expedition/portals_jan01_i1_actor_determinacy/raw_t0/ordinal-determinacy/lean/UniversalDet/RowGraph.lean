import UniversalDet.RowPair

/-! The graph represented by a ground row, evaluated with the
actual prefix generic. -/
namespace UniversalDet.Row
noncomputable section
open ZFSet Iteration Forcing
variable {M P X U L N p x y g w z : Z} {α : Type}

def Typed (P X U L : Z) : Prop := L ⊆ prod P (prod X U)
def Depicts (M L N : Z) := ∀ z ∈ M, z ∈ N ↔ ∃ w ∈ L, Item M w z

theorem depicts_code (l n : α) :
    Expressible (fun W v => Depicts W (v l) (v n)) := by
  unfold Depicts
  apply Expressible.univ
  apply Expressible.iff
  · apply Expressible.member
  apply Expressible.bounded
  apply item_code

theorem Typed.parts (t : Typed P X U L) (hw : w ∈ L) :
    ∃ p ∈ P, ∃ x ∈ X, ∃ y ∈ U, w = triple p x y := by
  obtain ⟨p,hp,u,hu,rfl⟩ := mem_prod.mp (t hw)
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hu
  exact ⟨p,hp,x,hx,y,hy,rfl⟩

theorem Typed.types (t : Typed P X U L) (hp : triple p x y ∈ L) :
    p ∈ P ∧ x ∈ X ∧ y ∈ U := by
  obtain ⟨h,k⟩ := pair_mem_prod.mp (t hp)
  exact ⟨h,pair_mem_prod.mp k⟩

theorem triple_mem (m : M.IsTransitive) (hl : L ∈ M) (h : triple p x y ∈ L) :
    p ∈ M ∧ x ∈ M ∧ y ∈ M := by
  have u := m _ hl h
  exact ⟨fst_in m u,fst_in m (snd_in m u),snd_in m (snd_in m u)⟩

theorem Typed.name (s : Typed P X U L) (m : ModelsZF M) (hl : L ∈ M) :
    ∃ N ∈ M, Depicts M L N := by
  let v : Fin 0 → Z := Fin.elim0
  have tot (w : Z) (hw : w ∈ L) : ∃! z, z ∈ M ∧ Item M w z := by
    obtain ⟨p,_,x,_,y,_,rfl⟩ := s.parts hw
    obtain ⟨hp,hx,hy⟩ := triple_mem m.trans hl hw
    simp only [item_iff m hp hx hy]
    exact ⟨_,⟨atom_mem m hp hx hy,rfl⟩,fun _ h => h.2⟩
  obtain ⟨N,hn,h⟩ := (item_code (some none) none).repl m hl v (fun i => Fin.elim0 i) tot
  exact ⟨N,hn,fun z hz => (h z).trans (and_iff_right hz)⟩

theorem Depicts.entries (s : Depicts M L N) (m : ModelsZF M) (hl : L ∈ M) (hn : N ∈ M)
    (d : Typed P X U L) : z ∈ N ↔ ∃ p x y, triple p x y ∈ L ∧ z = atom p x y := by
  constructor
  · intro h
    obtain ⟨w,hw,i⟩ := (s z (m.trans _ hn h)).mp h
    obtain ⟨p,_,x,_,y,_,rfl⟩ := d.parts hw
    obtain ⟨hp,hx,hy⟩ := triple_mem m.trans hl hw
    exact ⟨p,x,y,hw,(item_iff m hp hx hy).mp i⟩
  · rintro ⟨p,x,y,a,rfl⟩
    obtain ⟨hp,hx,hy⟩ := triple_mem m.trans hl a
    exact (s _ (atom_mem m hp hx hy)).mpr ⟨_,a,(item_iff m hp hx hy).mpr rfl⟩

def Active (L g x y : Z) := ∃ p ∈ g, ∃ w, triple p x w ∈ L ∧ val g w = y

theorem Depicts.read (s : Depicts M L N) (m : ModelsZF M) (hl : L ∈ M) (hn : N ∈ M)
    (d : Typed P X U L) : z ∈ val g N ↔ ∃ x y, Active L g x y ∧ z = pair x y := by
  rw [mem_val]
  constructor
  · rintro ⟨b,p,hp,a,rfl⟩
    obtain ⟨q,x,y,h,e⟩ := (s.entries m hl hn d).mp a
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨x,val g y,⟨p,hp,y,h,rfl⟩,by rw [val_duo hp,val_check hp]⟩
  · rintro ⟨x,_,⟨p,hp,y,h,rfl⟩,rfl⟩
    exact ⟨_,p,hp,(s.entries m hl hn d).mpr ⟨p,x,y,h,rfl⟩,by rw [val_duo hp,val_check hp]⟩

theorem Depicts.link (s : Depicts M L N) (m : ModelsZF M) (hl : L ∈ M) (hn : N ∈ M)
    (d : Typed P X U L) : pair x y ∈ val g N ↔ Active L g x y := by
  rw [s.read m hl hn d]
  constructor
  · rintro ⟨a,b,h,e⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact h
  · exact fun h => ⟨_,_,h,rfl⟩

end
end UniversalDet.Row
