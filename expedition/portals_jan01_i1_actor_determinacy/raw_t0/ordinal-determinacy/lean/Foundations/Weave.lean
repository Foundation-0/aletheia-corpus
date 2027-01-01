import Foundations.MarkedPair

/-! Put two ordinal sets in columns zero and one. The code is
absolute for any elementary image of the six ingredients. -/
namespace UniversalDet.Foundations.Join
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration
variable {M K F z o A B i : Z} {ι : Type}

def Selected (F z o A B i : Z) :=
  (∃ x ∈ A, pair i (pair z x) ∈ F) ∨ ∃ x ∈ B, pair i (pair o x) ∈ F

def weave (K F z o A B : Z) := insert K (K.sep (Selected F z o A B))

theorem selected_code (f z o a b i : ι) :
    Expressible (fun _ v => Selected (v f) (v z) (v o) (v a) (v b) (v i)) := by
  unfold Selected
  apply Expressible.disj <;> apply Expressible.bounded <;> apply Construct.triple_code

theorem mem_weave : i ∈ weave K F z o A B ↔ i = K ∨ i ∈ K ∧ Selected F z o A B i := by
  rw [weave,insert_eq,mem_union,mem_singleton,mem_sep]

theorem weave_mem (m : ModelsZF M) (hk : K ∈ M) (hf : F ∈ M) (hz : z ∈ M)
    (ho : o ∈ M) (ha : A ∈ M) (hb : B ∈ M) : weave K F z o A B ∈ M :=
  m.adjoin hk ((selected_code (ι := Option (Fin 5)) (some 0) (some 1) (some 2)
    (some 3) (some 4) none).sep m hk ![F,z,o,A,B] (by
      intro i; fin_cases i; exact hf; exact hz; exact ho; exact ha; exact hb))

theorem weave_image (m : ModelsZF M) (j : Image M) (hk : K ∈ M) (hf : F ∈ M)
    (hz : z ∈ M) (ho : o ∈ M) (ha : A ∈ M) (hb : B ∈ M) :
    j.map (weave K F z o A B) =
      weave (j.map K) (j.map F) (j.map z) (j.map o) (j.map A) (j.map B) := by
  have c : Expressible (fun W (v : Fin 7 → Z) => ∀ i ∈ W, i ∈ v 6 ↔
      i = v 0 ∨ i ∈ v 0 ∧ Selected (v 1) (v 2) (v 3) (v 4) (v 5) i) := by
    apply Expressible.univ
    apply Expressible.iff
    · firstOrder
    apply Expressible.disj
    · firstOrder
    apply Expressible.conj
    · firstOrder
    apply selected_code
  have hm := weave_mem m hk hf hz ho ha hb
  have eq : ∀ i ∈ j.target, i ∈ j.map (weave K F z o A B) ↔ i = j.map K ∨
      i ∈ j.map K ∧ Selected (j.map F) (j.map z) (j.map o) (j.map A) (j.map B) i :=
    (c.transfer j.elem m.trans j.trans ![K,F,z,o,A,B,weave K F z o A B] (by
      intro i; fin_cases i; exact hk; exact hf; exact hz; exact ho; exact ha; exact hb; exact hm)).mp
      (fun _ _ => mem_weave)
  ext x
  rw [mem_weave]
  refine ⟨fun h => (eq _ (j.trans _ (j.elem.maps hm) h)).mp h,fun k => (eq _ ?_).mpr k⟩
  rcases k with rfl|h
  · exact j.elem.maps hk
  exact j.trans _ (j.elem.maps hk) h.1

theorem column_read (f : IsFunc K (prod K K) F) (c : Covers K (prod K K) F)
    {x n : Z} (hx : x ∈ K) (hn : n ∈ K) :
    Read F (weave K F z o A B) n x ↔ (n = z ∧ x ∈ A) ∨ (n = o ∧ x ∈ B) := by
  constructor
  · rintro ⟨i,h,e⟩
    rcases mem_weave.mp h with rfl|⟨_,⟨y,h,a⟩|⟨y,h,a⟩⟩
    · exact (mem_irrefl _ (pair_mem_prod.mp (f.1 e)).1).elim
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp (isFunc_unique f e a)
      exact .inl ⟨rfl,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (isFunc_unique f e a)
    exact .inr ⟨rfl,h⟩
  intro h
  obtain ⟨i,hi,k⟩ := c _ (pair_mem_prod.mpr ⟨hn,hx⟩)
  refine ⟨i,mem_weave.mpr (.inr ⟨hi,?_⟩),k⟩
  rcases h with ⟨rfl,a⟩|⟨rfl,b⟩
  · exact .inl ⟨_,a,k⟩
  exact .inr ⟨_,b,k⟩

theorem split_weave (m : ModelsZF M) (hk : K ∈ M) (ord : K.IsOrdinal)
    (big : omegaZ ⊆ K) (hf : F ∈ M) (p : Ordered M K (prod K K) K F)
    (c : Covers K (prod K K) F) (a : A ⊆ K) (b : B ⊆ K) :
    Split M (weave K F (natZ 0) (natZ 1) A B) A B := by
  have e : K ∈ weave K F (natZ 0) (natZ 1) A B := mem_weave.mpr (.inl rfl)
  have z := big (natZ_in_omega 0)
  have o := big (natZ_in_omega 1)
  refine ⟨K,e,⟨Listing.ordinal_iff.mpr ord,e,?_⟩,F,hf,(grid_iff m hk).mpr p,
    _,z,numeral_iff.mpr rfl,_,o,numeral_iff.mpr rfl,
    ⟨fun _ h => a h,?_⟩,fun _ h => b h,?_⟩
  · exact fun _ h => (mem_weave.mp h).imp_right And.left
  · intro x h
    rw [column_read p.1 c h z]
    simp [natZ_inj]
  intro x h
  rw [column_read p.1 c h o]
  simp [natZ_inj]

end
end UniversalDet.Foundations.Join
