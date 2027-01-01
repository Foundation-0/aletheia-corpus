import UniversalDet.ColumnDense
import UniversalDet.IterationIndex

/-! Surjections in the actual extension. No entire generic map is
postulated to exist and no totality at unused entries is required. -/
namespace UniversalDet.Columns
open ZFSet Iteration Order Search.Code.Collapse Forcing
noncomputable section
variable {W M L I g b t i z : Z} {γ δ β : Ord}

def read (W I L b t : Z) := (prod I L).sep fun e =>
  ∃ i ∈ I, ∃ z ∈ L, e = pair i z ∧ ∃ x ∈ W, x = pair i b ∧ pair x z ∈ t

theorem read_mem (m : ModelsZF W) (hi : I ∈ W) (hb : b ∈ W) (hl : L ∈ W) (ht : t ∈ W) :
    read W I L b t ∈ W := by
  have e : Expressible (fun V (v : Option (Fin 4) → Z) =>
      ∃ a ∈ v (some 0), ∃ y ∈ v (some 1), v none = pair a y ∧
        ∃ x ∈ V, x = pair a (v (some 2)) ∧ pair x y ∈ v (some 3)) := by
    firstOrder
  exact e.sep m (m.product hi hl) ![I,L,b,t] (by
    intro j; fin_cases j; exact hi; exact hl; exact hb; exact ht)

theorem read_out (h : pair i z ∈ read W I L b t) : pair (pair i b) z ∈ t := by
  obtain ⟨a,_,y,_,e,_,_,rfl,k⟩ := (mem_sep.mp h).2
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact k

namespace Ground
variable (r : Ground M γ δ)
    (lim : IsSuccLimit γ) (pos : 0 < γ) (card : CardinalIn M γ)
    (gen : Generic M (order M γ δ) (reverse (order M γ δ)) g)
include r lim pos card gen

theorem onto (lt : β < δ) (hl : L ∈ M) (bound : L ⊆ rankIn M β) (ne : L.Nonempty) :
    ∃ f ∈ extension M g, Approx.Surjects γ.toZFSet L f := by
  have m := r.base.zf gen
  have k := r.base.ground gen
  have hb := Ordinal.toZFSet_mem_toZFSet_iff.mpr lt
  have hm := k (r.model.trans _ r.height hb)
  apply total m (k r.row) (k hl) ne
    (read_mem m (k r.row) hm (k hl) (m.union _ (r.base.generic_mem gen)))
  · exact fun {_ _ _} h h' => r.unique gen (read_out h) (read_out h')
  intro z hz
  obtain ⟨hM,rank⟩ := rankIn_iff.mp (bound hz)
  obtain ⟨i,hi,e⟩ := r.hit lim pos card gen hb hM (.inl (Ordinal.toZFSet_mem_toZFSet_iff.mpr rank))
  exact ⟨i,hi,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hi,hz⟩,i,hi,z,hz,rfl,_,
    m.ordered (m.trans _ (k r.row) hi) hm,rfl,e⟩⟩

theorem covers (hl : L ∈ rankIn M δ) (ne : L.Nonempty) :
    ∃ f ∈ extension M g, Approx.Surjects γ.toZFSet L f := by
  obtain ⟨hM,lt⟩ := rankIn_iff.mp hl
  exact r.onto lim pos card gen lt hM
    (fun _ h => rankIn_iff.mpr ⟨r.model.trans _ hM h,rank_lt_of_mem h⟩) ne

theorem transported (small : γ < δ) (hl : L ∈ rankIn M δ) (ne : L.Nonempty)
    (sub : extension M g ⊆ W) : Column W δ L := by
  obtain ⟨f,hf,e⟩ := r.covers lim pos card gen hl ne
  exact ⟨γ,small,f,sub hf,e⟩

end Ground
end
end UniversalDet.Columns
