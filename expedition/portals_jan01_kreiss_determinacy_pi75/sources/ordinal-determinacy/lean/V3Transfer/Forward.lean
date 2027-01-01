import V3Transfer.Restrict
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}
open UniversalDet.MitchellChoice.Descent

def Tests (M I U V F : Z) := ∀ A ∈ powers M I, A ∈ U ↔ trial I F A ∈ V

theorem order_test (m : ModelsZF M) (h : I ∈ M) (ord : I.IsOrdinal)
    (u : OrdNormal M I U) (v : OrdNormal M I V) :
    Mitchell M I U V ↔ ∃ F ∈ MitchellChoice.Descent.space M I, Tests M I U V F := by
  rw [normal_test m h ord u.toIsMeasure v,reduces_iff m h v.toIsMeasure]
  exact exists_congr fun _ => and_congr_right fun _ => works_iff m h v.toIsMeasure

theorem section_in (m : ModelsZF M) (h : I ∈ M) (j : i ∈ I) (t : A ∈ powers M I) :
    A ∩ i ∈ powers M I := mem_powers.mpr
  ⟨inter_in m (mem_powers.mp t).1 (m.trans _ h j), fun _ x => (mem_powers.mp t).2 (mem_inter.mp x).1⟩

theorem extend_set (m : ModelsZF M) (h : I ∈ M) (u : OrdNormal M I U) (t : A ∈ powers M I)
    (s : S ∈ U) (q : ∀ i ∈ S, pair i (A ∩ i) ∈ F) (f : F ∈ M) : trial I F A ∈ U :=
  u.upward _ s _ (trial_in m h f t)
    (fun _ k => mem_sep.mpr ⟨(u.toIsMeasure.parts s).2 k,q _ k⟩)

theorem two (u : OrdNormal M I U) (s : S ∈ U) (t : T ∈ U) :
    ∃ i ∈ S, i ∈ T := by
  obtain ⟨i,k⟩ := u.toIsMeasure.nonempty (u.inter _ s _ t)
  exact ⟨_,mem_inter.mp k⟩

theorem force_disjoint (m : ModelsZFC M) (h : I ∈ M) (ord : I.IsOrdinal)
    (u : OrdNormal M I U) (v : OrdNormal M I V) (f : F ∈ M) (e : Tests M I U V F)
    (a : A ∈ U) (s : S ∈ V)
    (r : ∀ i ∈ S, ∃ X ∈ powers M I, pair i X ∈ F ∧ X ⊆ i ∧ ∀ y ∈ X, y ∉ A) : False := by
  have m₀ := m.1
  have b : powers M I ∈ M := m₀.power _ h
  have t := (v.toIsMeasure.parts s).1
  have d := (u.toIsMeasure.parts a).1
  let φ := fun (i X : Z) => pair i X ∈ F ∧ (∀ y ∈ X, y ∈ i) ∧ ∀ y ∈ X, y ∉ A
  obtain ⟨E,w,q,p⟩ := choose m t b (f := φ) (by unfold Pred₂ φ; zf)
    (fun i k => by obtain ⟨X,x,l,y,j⟩ := r _ k; exact ⟨_,x,l,fun _ c => y c,j⟩)
  let H := filterPairs (prod I I) (fun i y => ∃ X ∈ powers M I, pair i X ∈ E ∧ y ∈ X)
  have hh : H ∈ M := rel_pairs m₀ h h (by unfold Pred₂; zf)
  obtain ⟨C,c,T,g,z⟩ := v.predict m₀ h ord hh
  have both := v.inter _ s _ g
  have eq (i) (l : i ∈ S ∩ T) : pair i (C ∩ i) ∈ F ∧ ∀ y ∈ C ∩ i, y ∉ A := by
    obtain ⟨i₁,i₂⟩ := mem_inter.mp l
    obtain ⟨X,x,y⟩ := q.2 i i₁
    have i₀ := (v.toIsMeasure.parts s).2 i₁
    obtain ⟨f',l',d'⟩ := p _ _ x
    have id : C ∩ i = X := by
      ext j
      rw [mem_inter]
      refine ⟨?_,fun y => ⟨(z i i₂ j (l' _ y)).mp (pair_filterPairs.mpr
        ⟨pair_mem_prod.mpr ⟨i₀,ord.1 _ i₀ (l' _ y)⟩,_,(pair_mem_prod.mp (q.1 x)).2,x,y⟩),l' _ y⟩⟩
      rintro ⟨a,b⟩
      obtain ⟨_,_,_,k,n⟩ := pair_filterPairs.mp ((z i i₂ j b).mpr a)
      exact y _ k ▸ n
    rw [id]
    exact ⟨f',d'⟩
  have t' := (e _ c).mpr (extend_set m₀ h v c both (fun _ l => (eq _ l).1) f)
  obtain ⟨j,j₁,j₂⟩ := two u t' a
  obtain ⟨i,i₁,i₂⟩ := two v both (v.tails _ ((mem_powers.mp c).2 j₁))
  exact (eq _ i₁).2 _ (mem_inter.mpr ⟨j₁,(mem_sep.mp i₂).2⟩) j₂

theorem order_up (m : ModelsZFC M) (w : ModelsZF W) (s : M ⊆ W) (h : I ∈ M) (ord : I.IsOrdinal)
    (u : OrdNormal M I U) (v : OrdNormal M I V)
    (u' : OrdNormal W I (plus W I U)) (v' : OrdNormal W I (plus W I V))
    (x : Mitchell M I U V) : Mitchell W I (plus W I U) (plus W I V) := by
  obtain ⟨F,d,t⟩ := (order_test m.1 h ord u v).mp x
  have f := (mem_powers.mp d).1
  have f' := s f
  have h' := s h
  have b : powers M I ∈ W := s (m.1.power _ h)
  have b' : powers W I ∈ W := w.power _ h'
  let φ := fun (i X : Z) => ∃ Y ∈ powers M I, pair i Y ∈ F ∧ ∀ y ∈ Y, y ∈ X
  let E := filterPairs (prod I (powers W I)) φ
  have l : E ∈ W := rel_pairs w h' b' (by unfold Pred₂ φ; zf)
  refine (order_test w h' ord u' v').mpr ⟨_,mem_powers.mpr ⟨l,fun _ k => (mem_sep.mp k).1⟩,?_⟩
  intro A a
  constructor
  · intro y
    obtain ⟨_,B,g,q⟩ := mem_sep.mp y
    have z := u.onAlgebra g
    have r := (t _ z).mp g
    refine extend_set w h' v' a (inside s v r) ?_ l
    intro i c
    obtain ⟨j,k⟩ := mem_sep.mp c
    refine pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,section_in w h' j a⟩,_,section_in m.1 h j z,k,?_⟩
    exact fun _ p => mem_inter.mpr ⟨q (mem_inter.mp p).1,(mem_inter.mp p).2⟩
  intro y
  by_contra n
  obtain ⟨_,B,g,q⟩ := mem_sep.mp ((u'.decides _ a).resolve_left n)
  obtain ⟨_,S,p,r⟩ := mem_sep.mp y
  refine force_disjoint m h ord u v f t g p ?_
  intro i c
  obtain ⟨_,Y,z,k,d⟩ := pair_filterPairs.mp (mem_sep.mp (r c)).2
  exact ⟨_,z,k,fun _ l => (mem_inter.mp (d _ l)).2,
    fun _ l a' => (mem_sdiff.mp (q a')).2 (mem_inter.mp (d _ l)).1⟩

end
end V3Transfer
