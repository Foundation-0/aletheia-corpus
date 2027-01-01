import UniversalDet.ColumnClosed
import UniversalDet.OrdinalChoice

/-! Deterministic transfinite recursion in a transitive model of ZF.
The run condition uses genuine initial restrictions. The first-order
definition works over any transitive carrier, including rank cuts. -/
namespace UniversalDet.Seed
open ZFSet Iteration Forcing
noncomputable section
variable {M I J R X F G f i x : Z}

def Run (M I X R F : Z) :=
  IsFunc I X F ∧ ∀ i ∈ I, ∀ x ∈ X, pair i x ∈ F →
    ∃ f ∈ M, IsFunc i X f ∧ (∀ z ∈ f, z ∈ F) ∧ pair f x ∈ R

def Total (M I X R : Z) :=
  ∀ i ∈ I, ∀ f ∈ M, IsFunc i X f → ∃ x ∈ X, pair f x ∈ R

theorem run_code {α : Type} (i x r t : α) :
    Expressible (fun M v => Run M (v i) (v x) (v r) (v t)) := by
  unfold Run
  firstOrder

theorem sub_iff (h : IsFunc I X F) (k : IsFunc I X G) (s : F ⊆ G) : F = G := by
  ext z
  refine ⟨fun e => s e,fun e => ?_⟩
  obtain ⟨i,hi,x,_,rfl⟩ := mem_prod.mp (k.1 e)
  obtain ⟨y,hy,_⟩ := h.2 i hi
  rwa [isFunc_unique k e (s hy)]

theorem restrict_eq (h : IsFunc I X F) (k : IsFunc J X G) (s : F ⊆ G) (le : I ⊆ J) :
    F = takeBelow I G := by
  apply sub_iff h (take_function k le)
  intro z hz
  obtain ⟨i,hi,x,_,rfl⟩ := mem_prod.mp (h.1 hz)
  exact take_pair.mpr ⟨s hz,hi⟩

theorem Run.read (h : Run M I X R F) (tr : I.IsTransitive) (hi : i ∈ I) (e : pair i x ∈ F) :
    pair (takeBelow i F) x ∈ R := by
  obtain ⟨f,_,hf,sub,hr⟩ := h.2 _ hi _ (pair_mem_prod.mp (h.1.1 e)).2 e
  rwa [← restrict_eq hf h.1 (fun _ hz => sub _ hz) (tr _ hi)]

theorem Run.cut (h : Run M I X R F) (ord : I.IsOrdinal) (hi : i ∈ I) :
    Run M i X R (takeBelow i F) := by
  refine ⟨take_function h.1 (ord.isTransitive _ hi),?_⟩
  intro j hj x hx e
  obtain ⟨f,hf,k,s,hr⟩ := h.2 _ (ord.mem_trans hj hi) _ hx (take_pair.mp e).1
  refine ⟨f,hf,k,?_,hr⟩
  intro z hz
  obtain ⟨a,ha,_,_,rfl⟩ := mem_prod.mp (k.1 hz)
  exact take_pair.mpr ⟨s _ hz,(ord.mem hi).mem_trans ha hj⟩

theorem Run.agree (u : UniqueValues R) (ord : I.IsOrdinal) (h : Run M I X R F)
    (k : Run M I X R G) : F = G := by
  induction I using ZFSet.inductionOn generalizing F G with
  | _ I ih =>
    apply sub_iff h.1 k.1
    intro z hz
    obtain ⟨i,hi,x,_,rfl⟩ := mem_prod.mp (h.1.1 hz)
    obtain ⟨y,hy,_⟩ := k.1.2 _ hi
    have e := h.read ord.isTransitive hi hz
    rw [ih i hi (ord.mem hi) (h.cut ord hi) (k.cut ord hi)] at e
    rwa [u e (k.read ord.isTransitive hi hy)]

def steps (M I X R : Z) := (prod I X).sep fun t =>
  ∃ i ∈ I, ∃ x ∈ X, t = pair i x ∧ ∃ f ∈ M, Run M i X R f ∧ pair f x ∈ R

theorem steps_mem (m : ModelsZF M) (hi : I ∈ M) (hx : X ∈ M) (hr : R ∈ M) :
    steps M I X R ∈ M := by
  have e : Expressible (fun W (v : Option (Fin 3) → Z) =>
      ∃ i ∈ v (some 0), ∃ x ∈ v (some 1), v none = pair i x ∧
        ∃ f ∈ W, Run W i (v (some 1)) (v (some 2)) f ∧ pair f x ∈ v (some 2)) := by
    unfold Run
    firstOrder
  exact e.sep m (m.product hi hx) ![I,X,R] (by
    intro j; fin_cases j; exact hi; exact hx; exact hr)

theorem steps_pair :
    pair i x ∈ steps M I X R ↔ i ∈ I ∧ x ∈ X ∧ ∃ f ∈ M, Run M i X R f ∧ pair f x ∈ R := by
  constructor
  · intro h
    obtain ⟨j,hj,y,hy,e,h⟩ := (mem_sep.mp h).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨hj,hy,h⟩
  · exact fun h => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨h.1,h.2.1⟩,_,h.1,_,h.2.1,rfl,h.2.2⟩

theorem deterministic (m : ModelsZF M) (ord : I.IsOrdinal) (hi : I ∈ M)
    (hx : X ∈ M) (hr : R ∈ M) (u : UniqueValues R) (tot : Total M I X R) :
    ∃ F ∈ M, Run M I X R F := by
  induction I using ZFSet.inductionOn with
  | _ I ih =>
    refine ⟨_,steps_mem m hi hx hr,⟨sep_subset,?_⟩,?_⟩
    · intro i h
      obtain ⟨f,hf,hf'⟩ := ih i h (ord.mem h) (m.trans _ hi h)
        (fun j hj => tot j (ord.mem_trans hj h))
      obtain ⟨x,hx,k⟩ := tot _ h _ hf hf'.1
      refine ⟨x,steps_pair.mpr ⟨h,hx,f,hf,hf',k⟩,?_⟩
      intro y hy
      obtain ⟨_,_,g,_,hg,l⟩ := steps_pair.mp hy
      rw [Run.agree u (ord.mem h) hg hf'] at l
      exact u l k
    · intro i h x _ e
      obtain ⟨_,_,f,hf,hf',k⟩ := steps_pair.mp e
      refine ⟨f,hf,hf'.1,?_,k⟩
      intro z hz
      obtain ⟨j,hj,y,hy,rfl⟩ := mem_prod.mp (hf'.1.1 hz)
      have o := ord.mem h
      exact steps_pair.mpr ⟨ord.mem_trans hj h,hy,_,take_mem m (m.trans _ (m.trans _ hi h) hj) hf,
        hf'.cut o hj,hf'.read o.isTransitive hj hz⟩

end
end UniversalDet.Seed
