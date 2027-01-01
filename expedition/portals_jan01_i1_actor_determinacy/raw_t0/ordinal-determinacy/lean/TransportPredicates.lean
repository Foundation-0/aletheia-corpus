import SieveInventory
import TransportFibers

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


namespace Tower
open Search.Code.Listing
variable {ι : Type} {K N : Z}

theorem extW (m : ModelsZF W) (hx : X ∈ W) (hy : Y ∈ W)
    (h : ∀ x ∈ W, x ∈ X ↔ x ∈ Y) : X = Y :=
  ZFSet.ext fun x => ⟨fun a => (h x (m.trans _ hx a)).mp a,
    fun a => (h x (m.trans _ hy a)).mpr a⟩

def Count (W N X Y : Z) := ∀ t ∈ W, t ∈ Y ↔ (∀ i ∈ t, i ∈ X) ∧
    ((¬ ∃ z ∈ t, z = z) ∨ ∃ f ∈ W, IsFunc N t f ∧ ∀ z ∈ t, ∃ i ∈ N, pair i z ∈ f)
def Power (W X Y : Z) := ∀ t ∈ W, t ∈ Y ↔ ∀ i ∈ t, i ∈ X
def Product (W X Y B : Z) := ∀ t ∈ W, t ∈ B ↔ ∃ i ∈ X, ∃ j ∈ Y, t = pair i j
def Embed (W X Y : Z) := ∃ F ∈ W, IsFunc X Y F ∧
  ∀ i ∈ X, ∀ j ∈ X, ∀ y ∈ Y, pair i y ∈ F → pair j y ∈ F → i = j
def Stop (W X Y : Z) := OrdinalTest Y ∧ ¬ Embed W Y X ∧ ∀ i ∈ Y, Embed W i X
def Value (W F i y : Z) := ∀ z ∈ W, z ∈ y ↔ ∃ t ∈ W, pair i t ∈ F ∧ z ∈ t

theorem count_eq (m : ModelsZF W) (hx : X ∈ W) (hy : Y ∈ W) :
    Count W omegaZ X Y ↔ Y = CountableIn W X := by
  have e (t : Z) (ht : t ∈ W) : t ∈ X.powerset ∩ W ↔ ∀ i ∈ t, i ∈ X :=
    mem_powers.trans ⟨fun h _ v => h.2 v,fun h => ⟨ht,fun _ => h _⟩⟩
  exact ⟨fun h => extW m hy (countable_in m hx) fun t ht =>
    by rw [CountableIn,mem_sep,e t ht]; exact h t ht,
    by rintro rfl; exact fun t ht => mem_sep.trans (and_congr (e t ht) Iff.rfl)⟩

theorem power_eq (m : ModelsZF W) (hx : X ∈ W) (hy : Y ∈ W) :
    Power W X Y ↔ Y = powers W X := by
  have e (t : Z) (ht : t ∈ W) : t ∈ powers W X ↔ ∀ i ∈ t, i ∈ X :=
    mem_powers.trans ⟨fun h _ v => h.2 v,fun h => ⟨ht,fun _ => h _⟩⟩
  exact ⟨fun h => extW m hy (m.power _ hx) fun t ht => (h t ht).trans (e t ht).symm,
    by rintro rfl; exact e⟩

theorem product_eq (m : ModelsZF W) (hx : X ∈ W) (hy : Y ∈ W) (hb : B ∈ W) :
    Product W X Y B ↔ B = prod X Y := by
  have e (t : Z) : t ∈ prod X Y ↔ ∃ i ∈ X, ∃ j ∈ Y, t = pair i j := by
    rw [mem_prod]

  exact ⟨fun h => extW m hb (m.product hx hy) fun t ht => (h t ht).trans (e t).symm,
    by rintro rfl; exact fun _ _ => e _⟩

theorem embed_iff (m : ModelsZF W) (hx : X ∈ W) : Embed W X Y ↔ Emb W X Y := by
  constructor
  · rintro ⟨f,hf,g,k⟩
    exact ⟨f,hf,fun _ a => value g a,fun i a j b e =>
      k i a j b _ (value g a) (entry g a) (e.symm ▸ entry g b)⟩
  · rintro ⟨f,hf,g,k⟩
    refine ⟨graphOn X (ev f),graph_mem m hx (by model),graph_fn g,?_⟩
    exact fun i a j b _ _ t u => k i a j b ((pair_graphOn.mp t).2.symm.trans (pair_graphOn.mp u).2)

theorem stop_eq (m : ModelsZF W) (hx : X ∈ W) (hy : Y ∈ W) :
    Stop W X Y ↔ Y = hart W X := by
  have e : Stop W X Y ↔ Hart W X Y :=
    and_congr ordinal_iff (and_congr (not_congr (embed_iff m hy))
      (forall_congr' fun _ => forall_congr' fun a => embed_iff m (m.trans _ hy a)))
  have t := (hart_spec m hx).2
  exact e.trans ⟨fun h => h.unique t,by rintro rfl; exact t⟩

theorem ev_old (m : ModelsZF W) (hf : F ∈ W) (hi : i ∈ W) : ev F i ∈ W :=
  Fn.val (f := ev F) (by model) hi

theorem value_eq (m : ModelsZF W) (hf : F ∈ W) (hi : i ∈ W) (hy : y ∈ W) :
    Value W F i y ↔ y = ev F i := by
  have e (z : Z) : z ∈ ev F i ↔ ∃ t ∈ W, pair i t ∈ F ∧ z ∈ t := by
    have t {x : Z} (a : pair i x ∈ F) : x ∈ ⋃₀ (⋃₀ F) :=
      mem_sUnion.mpr ⟨({i,x} : Z),mem_sUnion.mpr ⟨_,a,by simp [pair]⟩,by simp⟩
    rw [ev,mem_sUnion]
    exact ⟨fun ⟨x,a,b⟩ => ⟨x,m.trans _ (m.union _ (m.union _ hf)) (mem_sep.mp a).1,
      (mem_sep.mp a).2,b⟩,fun ⟨x,_,a,b⟩ => ⟨x,mem_sep.mpr ⟨t a,a⟩,b⟩⟩
  exact ⟨fun h => extW m hy (ev_old m hf hi) fun z hz => (h z hz).trans (e z).symm,
    by rintro rfl; exact fun _ _ => e _⟩
end Tower


end
end SieveTransport
