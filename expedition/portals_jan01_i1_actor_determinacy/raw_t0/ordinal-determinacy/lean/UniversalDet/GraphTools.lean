import UniversalDet.Separation

namespace UniversalDet
noncomputable section
open ZFSet
variable {M N W X Y : Z} {S : Z → Prop} {q : Z → Z}

theorem fst_in (h : W.IsTransitive) {x y : Z} (hp : pair x y ∈ W) : x ∈ W :=
  h _ (h _ hp (show ({x, y} : Z) ∈ pair x y by simp [pair])) (mem_pair.mpr (.inl rfl))
theorem snd_in (h : W.IsTransitive) {x y : Z} (hp : pair x y ∈ W) : y ∈ W :=
  h _ (h _ hp (show ({x, y} : Z) ∈ pair x y by simp [pair])) (mem_pair.mpr (.inr rfl))

theorem mem_graphOn {p : Z} :
    p ∈ graphOn X q ↔ ∃ x ∈ X, p = pair x (q x) := by
  simp only [graphOn, mem_range]
  exact ⟨fun ⟨x,h⟩ => ⟨x.val,x.property,h.symm⟩, fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e.symm⟩⟩

theorem pair_graphOn {x y : Z} :
    pair x y ∈ graphOn X q ↔ x ∈ X ∧ y = q x := by
  simp [mem_graphOn]

def filterPairs (A : Z) (P : Z → Z → Prop) : Z :=
  A.sep fun t => ∃ x y : Z, t = pair x y ∧ P x y

theorem pair_filterPairs {x y A : Z} {P : Z → Z → Prop} :
    pair x y ∈ filterPairs A P ↔ pair x y ∈ A ∧ P x y := by
  simp [filterPairs]

theorem ModelsZF.filter (m : ModelsZF W) {A : Z} (hA : A ∈ W) (P : Z → Z → Prop)
    {n : ℕ} (v : Fin n → Z) (hv : InModel W v)
    (p : Form (Option (Option (Option (Fin n)))))
    (truth : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ A,
      Holds W p (bindVar y (bindVar x (bindVar z v))) ↔ P x y) :
    filterPairs A P ∈ W := by
  apply m.chooseSubset hA (ZFSet.sep_subset) v hv
    (.ex (.ex (.conj (.ordered (some none) none (some (some none))) p)))
  intro z hz
  have hz' := m.trans _ hA hz
  rw [mem_sep, and_iff_right hz]
  simp only [Holds, Form.sat]
  constructor
  · rintro ⟨x,hx,y,hy,e,h⟩
    have he : z = ZFSet.pair x y :=
      (Form.sat_ordered m.trans _ (bindVar y (bindVar x (bindVar z v)))
        (some none) none (some (some none)) hz').mp e
    exact ⟨x,y,he,(truth x hx y hy z hz).mp h⟩
  · rintro ⟨x,y,rfl,h⟩
    have hx := fst_in m.trans hz'
    have hy := snd_in m.trans hz'
    exact ⟨x,hx,y,hy,(Form.sat_ordered m.trans _
      (bindVar y (bindVar x (bindVar (ZFSet.pair x y) v)))
      (some none) none (some (some none)) hz').mpr rfl,
      (truth _ hx _ hy _ hz).mpr h⟩

theorem ModelsZF.restrictGraph (m : ModelsZF W) (h : graphOn X q ∈ W)
    (hy : Y ∈ W) (sub : Y ⊆ X) : graphOn Y q ∈ W := by
  have eq : graphOn Y q = filterPairs (graphOn X q) (fun x _ => x ∈ Y) := by
    ext p
    rw [mem_graphOn, filterPairs, mem_sep]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨pair_graphOn.mpr ⟨sub hx,rfl⟩,x,q x,rfl,hx⟩
    · rintro ⟨h1,x,y,rfl,h2⟩
      exact ⟨x,h2,by rw [(pair_graphOn.mp h1).2]⟩
  rw [eq]
  exact m.filter h _ (fun _ : Fin 1 => Y) (fun _ => hy)
    (.mem (some none) (some (some (some 0)))) (fun _ _ _ _ _ _ => Iff.rfl)

def UniqueValues (f : Z) : Prop :=
  ∀ ⦃x y z : Z⦄, pair x y ∈ f → pair x z ∈ f → y = z

def Form.uniqueValues {α : Type} (f : α) : Form α :=
  let r := some (some (some f))
  all (all (all (imp (link (some (some none)) (some none) r)
    (imp (link (some (some none)) none r) (.eq (some none) none)))))

theorem Form.sat_unique {α : Type} (hW : W.IsTransitive) (S : Z → Prop)
    (v : α → Z) (f : α) (hf : v f ∈ W) :
    (uniqueValues f).sat W S v ↔ UniqueValues (v f) := by
  simp only [uniqueValues, sat_all, sat_imp, Form.sat, bindVar]
  have e (x y z : Z) := sat_link hW S (bindVar z (bindVar y (bindVar x v)))
    (some (some none)) (some none) (some (some (some f))) hf
  have d (x y z : Z) := sat_link hW S (bindVar z (bindVar y (bindVar x v)))
    (some (some none)) none (some (some (some f))) hf
  constructor
  · intro h x y z h1 h2
    exact h x (fst_in hW (hW _ hf h1)) y (snd_in hW (hW _ hf h1))
      z (snd_in hW (hW _ hf h2)) ((e x y z).mpr h1) ((d x y z).mpr h2)
  · intro h x _ y _ z _ h1 h2
    exact h ((e x y z).mp h1) ((d x y z).mp h2)

theorem Elementary.unique (e : Elementary S M N q) (hm : M.IsTransitive)
    (hn : N.IsTransitive) {f : Z} (hf : f ∈ M) (h : UniqueValues f) :
    UniqueValues (q f) :=
  let v : Fin 1 → Z := fun _ => f
  (Form.sat_unique hn S (q ∘ v) 0 (e.maps hf)).mp
    ((e.2 1 (.uniqueValues 0) v (fun _ => hf)).mp
      ((Form.sat_unique hm S v 0 hf).mpr h))

theorem Elementary.entry (e : Elementary S M N q) (hm : M.IsTransitive)
    (hn : N.IsTransitive) {x y f : Z} (hf : f ∈ M) (h : pair x y ∈ f) :
    pair (q x) (q y) ∈ q f := by
  have hp := hm _ hf h
  rw [← e.ordered hm hn (fst_in hm hp) (snd_in hm hp) hp]
  exact (e.mem hp hf).mp h
end
end UniversalDet
