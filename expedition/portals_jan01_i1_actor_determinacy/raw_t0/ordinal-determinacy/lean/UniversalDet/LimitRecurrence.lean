import UniversalDet.LimitRule

/-!
# Internal transfinite recursion with no range bound

At length I, Replacement collects the ordered pair of each i below
I with the unique value from its internally correct shorter history.
Coherence is proved from the exact graph condition, before constructing
any long graph. Every history, value and replacement test is first-order.
-/
namespace UniversalDet.Recurrence
noncomputable section
open ZFSet Iteration
variable {R : Rule} {M z i I X H G p x y : Z}

theorem History.agree (m : ModelsZF M) (ord : I.IsOrdinal)
    (h : History R M z I H) (g : History R M z I G) : H = G := by
  induction I using ZFSet.inductionOn generalizing H G with
  | _ I ih =>
    have agree (i : Z) (hi : i ∈ I) (x y : Z) (a : pair i x ∈ H) (b : pair i y ∈ G) :
        x = y := by
      have k := h.step a
      rw [ih i hi (ord.mem hi) (h.restrict ord hi) (g.restrict ord hi)] at k
      exact default_unique (h.entry_in m a) (g.entry_in m b) k (g.step b)
    obtain ⟨_,_,f⟩ := h.function
    obtain ⟨_,_,e⟩ := g.function
    ext q
    constructor
    · intro a
      obtain ⟨i,hi,x,_,rfl⟩ := mem_prod.mp (f.1 a)
      obtain ⟨y,_,b⟩ := g.entry m hi
      rw [agree _ hi x y a b]
      exact b
    · intro b
      obtain ⟨i,hi,y,_,rfl⟩ := mem_prod.mp (e.1 b)
      obtain ⟨x,_,a⟩ := h.entry m hi
      rw [← agree _ hi x y a b]
      exact a

theorem History.value (h : History R M z I H) (m : ModelsZF M) (o : I.IsOrdinal)
    (hi : I ∈ M) (hh : H ∈ M) (e : pair i y ∈ H) : Value R M z i y :=
  ⟨_,take_mem m (m.trans _ hi (h.entry_dom e)) hh,h.restrict o (h.entry_dom e),h.step e⟩

theorem Value.unique (m : ModelsZF M) (o : i.IsOrdinal) (hx : x ∈ M) (hy : y ∈ M)
    (v : Value R M z i x) (w : Value R M z i y) : x = y := by
  obtain ⟨_,_,f,a⟩ := v
  obtain ⟨_,_,g,b⟩ := w
  obtain rfl := f.agree m o g
  exact default_unique hx hy a b

theorem Entry.unique (m : ModelsZF M) (o : i.IsOrdinal)
    (v : Entry R M z i x) (w : Entry R M z i y) : x = y := by
  obtain ⟨a,ha,f,rfl⟩ := v
  obtain ⟨b,hb,g,rfl⟩ := w
  exact pair_inj.mpr ⟨rfl,f.unique m o ha hb g⟩

theorem entry_exists (m : ModelsZF M) (o : i.IsOrdinal) (hi : i ∈ M)
    (h : ∃ F ∈ M, History R M z i F) : ∃! p, p ∈ M ∧ Entry R M z i p := by
  obtain ⟨F,hf,run⟩ := h
  obtain ⟨a,ha,t⟩ := default_exists (R := R) (i := i) (z := z) (F := F) m
  have v : Entry R M z i (pair i a) := ⟨a,ha,⟨F,hf,run,t⟩,rfl⟩
  exact ⟨_,⟨m.ordered hi ha,v⟩,fun _ k => k.2.unique m o v⟩

theorem exists_history (c : Code R) (m : ModelsZF M) (hz : z ∈ M)
    (o : I.IsOrdinal) (hi : I ∈ M) : ∃ H ∈ M, History R M z I H := by
  induction I using ZFSet.inductionOn with
  | _ I ih =>
    have tot : ∀ i ∈ I, ∃! p, p ∈ M ∧ Entry R M z i p :=
      fun i a => entry_exists m (o.mem a) (m.trans _ hi a)
        (ih i a (o.mem a) (m.trans _ hi a))
    let v : Fin 1 → Z := fun _ => z
    obtain ⟨H,hh,eq⟩ := (entry_code c (some (some 0)) (some none) none).repl m hi v
      (fun _ => hz) tot
    change ∀ p, p ∈ H ↔ p ∈ M ∧ ∃ i ∈ I, Entry R M z i p at eq
    let X := ⋃₀ (⋃₀ H)
    have hx : X ∈ M := m.union _ (m.union _ hh)
    have inside {j y : Z} (h : pair j y ∈ H) : y ∈ X :=
      mem_sUnion_of_mem (show y ∈ ({j,y} : Z) from mem_pair.mpr (.inr rfl))
        (mem_sUnion_of_mem (show ({j,y} : Z) ∈ pair j y by simp [pair]) h)
    have entry {i y : Z} (h : pair i y ∈ H) : i ∈ I ∧ y ∈ M ∧ Value R M z i y := by
      obtain ⟨_,_,a,_,b,d,e⟩ := (eq _).mp h
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      exact ⟨a,b,d⟩
    have fn : IsFunc I X H := by
      constructor
      · intro p hp
        obtain ⟨_,_,a,_,_,_,rfl⟩ := (eq _).mp hp
        exact pair_mem_prod.mpr ⟨a,inside hp⟩
      · intro i a
        obtain ⟨_,⟨hp,x,hx',d,rfl⟩,_⟩ := tot _ a
        have r := (eq _).mpr ⟨hp,i,a,x,hx',d,rfl⟩
        exact ⟨_,r,fun _ q => (entry q).2.2.unique m (o.mem a) (entry q).2.1 hx' d⟩
    refine ⟨H,hh,X,hx,fn,?_⟩
    intro i a y _ e
    obtain ⟨F,hf,g,d⟩ := (entry e).2.2
    obtain ⟨_,_,k⟩ := g.function
    have sub : F ⊆ H := by
      intro p hp
      obtain ⟨j,b,x,_,rfl⟩ := mem_prod.mp (k.1 hp)
      have him := m.trans _ hi a
      exact (eq _).mpr ⟨m.trans _ hf hp,j,o.mem_trans b a,x,g.entry_in m hp,
        g.value m (o.mem a) him hf hp,rfl⟩
    refine ⟨F,hf,⟨?_,k.2⟩,fun _ p => sub p,d⟩
    intro p hp
    obtain ⟨_,b,_,_,rfl⟩ := mem_prod.mp (k.1 hp)
    exact pair_mem_prod.mpr ⟨b,inside (sub hp)⟩

theorem exists_unique (c : Code R) (m : ModelsZF M) (hz : z ∈ M)
    (o : I.IsOrdinal) (hi : I ∈ M) : ∃! H, H ∈ M ∧ History R M z I H := by
  obtain ⟨H,hh,h⟩ := exists_history c m hz o hi
  exact ⟨H,⟨hh,h⟩,fun _ k => k.2.agree m o h⟩

theorem value_exists_unique (c : Code R) (m : ModelsZF M) (hz : z ∈ M)
    (o : I.IsOrdinal) (hi : I ∈ M) : ∃! y, y ∈ M ∧ Value R M z I y := by
  obtain ⟨H,hh,h⟩ := exists_history c m hz o hi
  obtain ⟨y,hy,e⟩ := default_exists (R := R) (i := I) (z := z) (F := H) m
  have v : Value R M z I y := ⟨H,hh,h,e⟩
  exact ⟨y,⟨hy,v⟩,fun _ k => k.2.unique m o k.1 hy v⟩

end
end UniversalDet.Recurrence
