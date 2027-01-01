import UniversalDet.IterationHistoryStep

/-! Read a promised run. Restricting the ground plan to a shorter
ordinal and interpreting its labels produces exactly the restriction of
the final graph. No outside choice enters the internal answer. -/
namespace UniversalDet.Iteration.History
open ZFSet
noncomputable section
variable {W P G I A X L K F i p a y : Z}

def output (W I X F K : Z) :=
  filterPairs (prod I X) fun j y =>
    ∃ e ∈ W, pair j e ∈ F ∧ ∃ p ∈ W, ∃ a ∈ W, e = pair p a ∧ pair a y ∈ K

theorem output_mem (m : ModelsZF W) (hi : I ∈ W) (hx : X ∈ W) (hf : F ∈ W)
    (hk : K ∈ W) : output W I X F K ∈ W := by
  let v := ![F,K]
  have hv : InModel W v := by intro j; fin_cases j; exact hf; exact hk
  let k := fun i : Fin 2 => some (some (some i))
  have e : Expressible (fun V (u : Option (Option (Option (Fin 2))) → Z) =>
      ∃ r ∈ V, pair (u (some none)) r ∈ u (k 0) ∧ ∃ p ∈ V, ∃ a ∈ V,
        r = pair p a ∧ pair a (u none) ∈ u (k 1)) := by firstOrder
  obtain ⟨φ,hφ⟩ := e
  have bound := m.product hi hx
  apply m.filter bound _ v hv φ
  intro l hl r hr z hz
  apply hφ W m.trans _ (bindVar r (bindVar l (bindVar z v)))
  rintro (_|_|_|j)
  · exact hr
  · exact hl
  · exact m.trans _ bound hz
  · exact hv j

theorem output_iff (m : ModelsZF W) (hf : F ∈ W) (func : IsFunc I (prod P A) F)
    (e : pair i (pair p a) ∈ F) :
    pair i y ∈ output W I X F (graphOn A (val G)) ↔ y ∈ X ∧ val G a = y := by
  rw [output,pair_filterPairs,pair_mem_prod]
  constructor
  · rintro ⟨⟨_,hy⟩,_,_,l,q,_,u,_,rfl,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (isFunc_unique func e l)
    exact ⟨hy,(pair_graphOn.mp h).2.symm⟩
  · rintro ⟨hy,rfl⟩
    obtain ⟨hi,k⟩ := pair_mem_prod.mp (func.1 e)
    have hpa := snd_in m.trans (m.trans _ hf e)
    exact ⟨⟨hi,hy⟩,_,hpa,e,_,fst_in m.trans hpa,_,snd_in m.trans hpa,rfl,
      pair_graphOn.mpr ⟨(pair_mem_prod.mp k).2,rfl⟩⟩

theorem output_sub : output W I X F K ⊆ prod I X := by
  unfold output filterPairs
  exact sep_subset

theorem output_cut (m : ModelsZF W) (hf : F ∈ W) (func : IsFunc I (prod P A) F)
    (sub : i ⊆ I) (ok : ∀ j ∈ i, ∀ p a, pair j (pair p a) ∈ F → val G a ∈ X) :
    IsFunc i X (takeBelow i (output W I X F (graphOn A (val G)))) := by
  constructor
  · intro z hz
    unfold takeBelow filterPairs at hz
    obtain ⟨h,j,x,rfl,k⟩ := mem_sep.mp hz
    exact pair_mem_prod.mpr ⟨k,(pair_mem_prod.mp (output_sub h)).2⟩
  · intro j hj
    obtain ⟨e,h,_⟩ := func.2 _ (sub hj)
    obtain ⟨p,_,a,_,rfl⟩ := mem_prod.mp (pair_mem_prod.mp (func.1 h)).2
    exact ⟨_,take_pair.mpr ⟨(output_iff m hf func h).mpr ⟨ok _ hj _ _ h,rfl⟩,hj⟩,
      fun _ k => ((output_iff m hf func h).mp (take_pair.mp k).1).2.symm⟩

theorem output_answers (m : ModelsZF W) (hi : i ∈ W) (hf : F ∈ W)
    (hk : graphOn A (val G) ∈ W) (hx : X ∈ W) (hI : I ∈ W)
    (func : IsFunc I (prod P A) F) (sub : i ⊆ I)
    (ok : ∀ j ∈ i, ∀ p a, pair j (pair p a) ∈ F → val G a ∈ X) :
    Answers W i (takeBelow i F) (graphOn A (val G)) X L y ↔
      y ∈ X ∧ pair (takeBelow i (output W I X F (graphOn A (val G)))) y ∈ L := by
  have cut := output_cut m hf func sub ok
  constructor
  · rintro ⟨hy,u,_,f,h,agrees⟩
    refine ⟨hy,?_⟩
    have eq : takeBelow i (output W I X F (graphOn A (val G))) = u := by
      apply Seed.sub_iff cut f
      intro z hz
      obtain ⟨j,hj,x,_,rfl⟩ := mem_prod.mp (cut.1 hz)
      obtain ⟨e,he,_⟩ := func.2 _ (sub hj)
      obtain ⟨p,_,a,ha,rfl⟩ := mem_prod.mp (pair_mem_prod.mp (func.1 he)).2
      obtain ⟨hX,eq⟩ := (output_iff m hf func he).mp (take_pair.mp hz).1
      have hpa := snd_in m.trans (m.trans _ hf he)
      exact agrees _ hj _ hpa (take_pair.mpr ⟨he,hj⟩) _ (fst_in m.trans hpa)
        _ (snd_in m.trans hpa) rfl _ (m.trans _ hx hX) (pair_graphOn.mpr ⟨ha,eq.symm⟩)
    rwa [eq]
  · rintro ⟨hy,h⟩
    refine ⟨hy,_,take_mem m hi (output_mem m hI hx hf hk),cut,h,?_⟩
    rintro j hj _ _ he p _ a _ rfl x _ hm
    have k := (take_pair.mp he).1
    have e := (pair_graphOn.mp hm).2
    exact take_pair.mpr ⟨(output_iff m hf func k).mpr ⟨e.symm ▸ ok _ hj _ _ k,e.symm⟩,hj⟩

theorem answer_run (m : ModelsZF W) (hI : I ∈ W) (tr : I.IsTransitive)
    (hk : graphOn A (val G) ∈ W) (hx : X ∈ W) (cover : ∀ x ∈ X, ∃ a ∈ A, val G a = x)
    (total : Seed.Total W I X L)
    (hf : F ∈ W) (func : IsFunc I (prod P A) F)
    (promise : Promises W G I A (graphOn A (val G)) X L F) :
    ∃ U ∈ W, IsFunc I X U ∧ ∀ i ∈ I, ∀ y, pair i y ∈ U → pair (takeBelow i U) y ∈ L := by
  let U := output W I X F (graphOn A (val G))
  have hu := output_mem m hI hx hf hk
  have all : ∀ i ∈ I, ∀ p a, pair i (pair p a) ∈ F →
      val G a ∈ X ∧ pair (takeBelow i U) (val G a) ∈ L := by
    intro i
    induction i using ZFSet.inductionOn with
    | _ i ih =>
      intro hi p a e
      have ok : ∀ j ∈ i, ∀ r t, pair j (pair r t) ∈ F → val G t ∈ X :=
        fun j hj r t k => (ih j hj (tr _ hi hj) r t k).1
      have h := m.trans _ hI hi
      have test := fun y => output_answers (y := y) (L := L) m h hf hk hx hI func (tr _ hi) ok
      obtain ⟨x,hx',l⟩ := total _ hi _ (take_mem m h hu) (output_cut m hf func (tr _ hi) ok)
      obtain ⟨t,ht,rfl⟩ := cover x hx'
      exact (test _).mp (promise _ hi _ _ e ⟨_,ht,(test _).mpr ⟨hx',l⟩⟩)
  have f := output_cut m hf func (i := I) (fun _ h => h)
    (fun j hj r t k => (all j hj r t k).1)
  refine ⟨U,hu,⟨output_sub,?_⟩,?_⟩
  · intro i hi
    obtain ⟨y,hy,u⟩ := f.2 _ hi
    exact ⟨y,(take_pair.mp hy).1,fun _ h => u _ (take_pair.mpr ⟨h,hi⟩)⟩
  · intro i hi y h
    obtain ⟨e,he,_⟩ := func.2 _ hi
    obtain ⟨p,_,a,_,rfl⟩ := mem_prod.mp (pair_mem_prod.mp (func.1 he)).2
    rw [← ((output_iff m hf func he).mp h).2]
    exact (all _ hi p a he).2

end
end UniversalDet.Iteration.History
