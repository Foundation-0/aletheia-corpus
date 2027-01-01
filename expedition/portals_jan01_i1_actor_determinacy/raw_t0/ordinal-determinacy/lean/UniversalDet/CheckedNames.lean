import UniversalDet.Hereditary
import UniversalDet.ForcingRegular
/-! Arbitrary checked parameters and their defining formula in the ground. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Iteration
variable {M p x y : Z}

theorem collects_code : LocalRule Collects := by
  intro α p f x y
  unfold Collects
  firstOrder

theorem check_recursive (m : ModelsZF M) (hp : p ∈ M) :
    Recursive Collects M p (check p) := by
  refine ⟨m,hp,collects_code,?_,?_⟩
  · intro x hx f _ ih y _ t
    ext z
    rw [mem_check]
    constructor
    · intro hz
      obtain ⟨a,ha,b,hb,k,rfl⟩ := t.2 _ hz
      exact ⟨a,ha,by rw [ih _ (m.trans _ hx ha) (rank_lt_of_mem ha) _ hb k]⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨b,hb,k,w⟩ := t.1 _ ha
      rwa [← ih _ (m.trans _ hx ha) (rank_lt_of_mem ha) _ hb k]
  · intro x hx f hf ih
    have g (a) (ha : a ∈ x) := ih a (m.trans _ hx ha) (rank_lt_of_mem ha)
    constructor
    · have e : Expressible (fun W (r : Option (Option (Fin 2)) → Z) =>
          ∃ y ∈ W, pair (r (some none)) y ∈ r (some (some 0)) ∧
            r none = pair y (r (some (some 1)))) := by firstOrder
      let v : Fin 2 → Z := ![f,p]
      have hv : InModel M v := by intro i; fin_cases i; exact hf; exact hp
      rw [check]
      apply image_in m hx v hv e (fun a => pair (check p a) p)
        (fun a ha => m.ordered (g _ ha).1 hp)
      intro a ha z _
      constructor
      · rintro ⟨y,hy,k,l⟩
        have he := ((g _ ha).2 _ hy).mp k
        exact (congrArg (fun w => pair w p) he.symm).trans l.symm
      · intro h
        have u := (g _ ha).1
        exact ⟨_,u,((g _ ha).2 _ u).mpr rfl,h.symm⟩
    · constructor
      · intro a ha
        have k := (g _ ha).1
        exact ⟨_,k,((g _ ha).2 _ k).mpr rfl,mem_check.mpr ⟨a,ha,rfl⟩⟩
      · intro z hz
        obtain ⟨a,ha,rfl⟩ := mem_check.mp hz
        have k := (g _ ha).1
        exact ⟨a,ha,_,k,((g _ ha).2 _ k).mpr rfl,rfl⟩

theorem check_mem (m : ModelsZF M) (hp : p ∈ M) (hx : x ∈ M) :
    check p x ∈ M := ((check_recursive m hp).total hx).1

theorem check_iff (m : ModelsZF M) (hp : p ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    Trace Collects M p x y ↔ y = check p x := (check_recursive m hp).iff hx hy

theorem ground_in {W g : Z} (m : ModelsZF M) (e : Evaluates M W g)
    (hp : p ∈ g) (h : p ∈ M) : M ⊆ W :=
  fun x hx => (e x).mpr ⟨_,check_mem m h hx,val_check hp x⟩

end
end UniversalDet.Forcing
