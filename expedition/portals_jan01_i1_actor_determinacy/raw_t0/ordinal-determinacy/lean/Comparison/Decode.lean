import Comparison.Hull

/-! Decoding from one ordinal value. Every non-code is assigned the
same specified default. No inverse choice function is required. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

variable {G R : Z}

structure Index (L G d : Z) : Prop where
  ord : G.IsOrdinal
  fn : IsFunc L G d
  inj : ∀ {x y k : Z}, pair x k ∈ d → pair y k ∈ d → x = y

def Reads (G d f i T : Z) := ∃ k ∈ G, pair i k ∈ f ∧ pair T k ∈ d
def Decodes (L G d f U i T : Z) :=
  Reads G d f i T ∨ (T = U ∧ ¬ ∃ S ∈ L, Reads G d f i S)

def decode (I L G d f U : Z) := filterPairs (prod I L) (Decodes L G d f U)

theorem decode_pair : pair i T ∈ decode I L G d f U ↔
    (i ∈ I ∧ T ∈ L) ∧ Decodes L G d f U i T := by
  rw [decode,pair_filterPairs,pair_mem_prod]

theorem decode_in (m : ModelsZF D) (hi : I ∈ D) (hl : L ∈ D) (hg : G ∈ D)
    (hd : d ∈ D) (hf : f ∈ D) (hu : U ∈ D) : decode I L G d f U ∈ D := by
  let k := fun j : Fin 5 => some (some (some j))
  have p : Expressible (fun _ (v : Option (Option (Option (Fin 5))) → Z) =>
      Decodes (v (k 0)) (v (k 1)) (v (k 2)) (v (k 3)) (v (k 4)) (v (some none)) (v none)) := by
    unfold Decodes Reads
    firstOrder
  have w : InModel D ![L,G,d,f,U] := by
    intro j; fin_cases j; exact hl; exact hg; exact hd; exact hf; exact hu
  obtain ⟨φ,spec⟩ := p
  have hp := m.product hi hl
  apply m.filter hp _ _ w φ
  intro x hx y hy z hz
  exact spec D m.trans _ _ (((w.cons (m.trans _ hp hz)).cons hx).cons hy)

theorem Index.read_unique (idx : Index L G d) (u : UniqueValues f)
    (h : Reads G d f i A) (k : Reads G d f i B) : A = B := by
  obtain ⟨x,_,p,q⟩ := h
  obtain ⟨y,_,r,t⟩ := k
  obtain rfl := u p r
  exact idx.inj q t

theorem Index.decode_fn (idx : Index L G d) (un : UniqueValues f) (hu : U ∈ L) :
    IsFunc I L (decode I L G d f U) := by
  refine ⟨by unfold decode filterPairs; exact sep_subset,?_⟩
  intro x hx
  by_cases ok : ∃ S ∈ L, Reads G d f x S
  · obtain ⟨y,hy,r⟩ := ok
    refine ⟨y,decode_pair.mpr ⟨⟨hx,hy⟩,.inl r⟩,?_⟩
    intro z hz
    rcases (decode_pair.mp hz).2 with k|⟨_,no⟩
    · exact idx.read_unique un k r
    · exact (no ⟨y,hy,r⟩).elim
  · refine ⟨U,decode_pair.mpr ⟨⟨hx,hu⟩,.inr ⟨rfl,ok⟩⟩,?_⟩
    intro z hz
    obtain ⟨⟨_,h⟩,e⟩ := decode_pair.mp hz
    exact (e.resolve_left (fun r => ok ⟨_,h,r⟩)).1

theorem decode_value (hi : i ∈ I) (ht : T ∈ L) (r : Reads G d f i T) :
    pair i T ∈ decode I L G d f U := decode_pair.mpr ⟨⟨hi,ht⟩,.inl r⟩

def DecodeSpec (I L G d f U F : Z) :=
  ∀ x ∈ I, ∀ y ∈ L, pair x y ∈ F ↔ Decodes L G d f U x y

theorem decode_spec (sub : F ⊆ prod I L) :
    DecodeSpec I L G d f U F ↔ F = decode I L G d f U := by
  constructor
  · intro h
    ext p
    constructor
    · intro k
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (sub k)
      exact decode_pair.mpr ⟨⟨hx,hy⟩,(h x hx y hy).mp k⟩
    · intro k
      have ksub : decode I L G d f U ⊆ prod I L := by unfold decode filterPairs; exact sep_subset
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (ksub k)
      exact (h x hx y hy).mpr (decode_pair.mp k).2
  · rintro rfl x hx y hy
    exact decode_pair.trans (and_iff_right ⟨hx,hy⟩)

theorem Hull.decode_mem (h : Hull M Y) (m : ModelsZF D) (sub : Y ⊆ D)
    (hi : I ∈ M) (hl : L ∈ M) (hg : G ∈ M) (hd : d ∈ M) (hf : f ∈ M) (hu : U ∈ M)
    (box : powers D (prod I L) ∈ M) : decode I L G d f U ∈ M := by
  have code : Expressible (fun _ (v : Option (Fin 7) → Z) =>
      v none ∈ v (some 6) ∧ DecodeSpec (v (some 0)) (v (some 1)) (v (some 2))
        (v (some 3)) (v (some 4)) (v (some 5)) (v none)) := by
    unfold DecodeSpec Decodes Reads
    firstOrder
  have hv : InModel M ![I,L,G,d,f,U,powers D (prod I L)] := by
    intro j; fin_cases j; exact hi; exact hl; exact hg; exact hd; exact hf; exact hu; exact box
  have inside : decode I L G d f U ∈ powers D (prod I L) := mem_powers.mpr
    ⟨decode_in m (sub (h.sub hi)) (sub (h.sub hl)) (sub (h.sub hg))
      (sub (h.sub hd)) (sub (h.sub hf)) (sub (h.sub hu)),by unfold decode filterPairs; exact sep_subset⟩
  apply h.unique code _ hv (h.trans _ (h.sub box) inside)
  change ∀ x ∈ Y, x ∈ powers D (prod I L) ∧ DecodeSpec I L G d f U x ↔ x = _
  intro x _
  exact ⟨fun k => (decode_spec (mem_powers.mp k.1).2).mp k.2,by
    rintro rfl
    exact ⟨inside,(decode_spec (mem_powers.mp inside).2).mpr rfl⟩⟩

end
end UniversalDet.TA
