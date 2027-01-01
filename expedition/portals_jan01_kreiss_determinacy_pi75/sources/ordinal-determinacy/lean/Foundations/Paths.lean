import UniversalDet.DefBinder
import UniversalDet.SearchRecursive

/-! Finite reachability in an internal graph is absolute. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Search.Code
variable {M S R a x y : Z}

def paths (M S R a : Z) := S.sep fun z =>
  ∃ n ∈ omegaZ, ∃ k ∈ M, ∃ f ∈ M, Succ n k ∧ IsFunc k S f ∧
    pair (natZ 0) a ∈ f ∧ pair n z ∈ f ∧
    ∀ i ∈ n, ∃ j ∈ k, ∃ x ∈ S, ∃ y ∈ S, Succ i j ∧
      pair i x ∈ f ∧ pair j y ∈ f ∧ pair x y ∈ R

theorem paths_mem (m : ModelsZF M) (hs : S ∈ M) (hr : R ∈ M) (ha : a ∈ S) :
    paths M S R a ∈ M := by
  have c : Expressible (fun W (v : Option (Fin 5) → Z) =>
    ∃ n ∈ v (some 0), ∃ k ∈ W, ∃ f ∈ W, Succ n k ∧ IsFunc k (v (some 1)) f ∧
      pair (v (some 2)) (v (some 3)) ∈ f ∧ pair n (v none) ∈ f ∧
      ∀ i ∈ n, ∃ j ∈ k, ∃ x ∈ v (some 1), ∃ y ∈ v (some 1), Succ i j ∧
        pair i x ∈ f ∧ pair j y ∈ f ∧ pair x y ∈ v (some 4)) := by
    unfold Succ
    firstOrder
  exact c.sep m hs ![omegaZ,S,natZ 0,a,R] (by
    intro i; fin_cases i; exact m.omega_mem; exact hs; exact natZ_mem m 0; exact m.trans _ hs ha; exact hr)

theorem paths_start (m : ModelsZF M) (hs : S ∈ M) (ha : a ∈ S) :
    a ∈ paths M S R a := by
  let l : List (Letter S) := [⟨a,ha⟩]
  have h : pair (natZ 0) a ∈ posZ l := (posZ_iff l 0 a).mpr ⟨Nat.zero_lt_succ _,rfl⟩
  exact mem_sep.mpr ⟨ha,_,natZ_in_omega 0,_,natZ_mem m 1,_,posZ_internal m hs l,
    (succ_iff 0 _).mpr rfl,posZ_isFunc l,h,h,by simp [natZ]⟩

theorem paths_step (m : ModelsZF M) (hs : S ∈ M) (h : x ∈ paths M S R a)
    (hy : y ∈ S) (edge : pair x y ∈ R) : y ∈ paths M S R a := by
  obtain ⟨hx,n,hn,k,_,f,hf,t,fn,i0,last,step⟩ := mem_sep.mp h
  obtain ⟨n,rfl⟩ := omegaZ_cases hn
  obtain rfl := (succ_iff _ _).mp t
  have hh := m.adjoin (m.ordered (natZ_mem m (n+1)) (m.trans _ hs hy)) hf
  refine mem_sep.mpr ⟨hy,_,natZ_in_omega (n+1),_,natZ_mem m (n+1+1),_,hh,
    (succ_iff _ _).mpr rfl,OrdinalDefinition.extend fn hy,mem_insert_of_mem _ i0,mem_insert _ _,?_⟩
  intro i hi
  rcases ((succ_iff _ _).mpr (rfl : natZ (n+1) = natZ (n+1))).2.2 _ hi with lt|eq
  · obtain ⟨j,hj,u,hu,v,hv,s,p,q,r⟩ := step _ lt
    exact ⟨j,((succ_iff (n+1) _).mpr rfl).2.1 _ hj,u,hu,v,hv,s,
      mem_insert_of_mem _ p,mem_insert_of_mem _ q,r⟩
  subst i
  exact ⟨_,natZ_lt.mpr (Nat.lt_succ_self (n+1)),_,hx,_,hy,(succ_iff _ _).mpr rfl,
    mem_insert_of_mem _ last,mem_insert _ _,edge⟩

theorem paths_induct {C : Z → Prop} (h : x ∈ paths M S R a) (start : C a)
    (step : ∀ u ∈ S, ∀ v ∈ S, pair u v ∈ R → C u → C v) : C x := by
  obtain ⟨_,n,hn,k,_,f,_,t,fn,i0,last,edges⟩ := mem_sep.mp h
  obtain ⟨n,rfl⟩ := omegaZ_cases hn
  obtain rfl := (succ_iff _ _).mp t
  have good (i : ℕ) (hi : i ≤ n) (z : Z) (e : pair (natZ i) z ∈ f) : C z := by
    induction i generalizing z with
    | zero =>
      obtain rfl := (isFunc_iff.mp fn).2.1 i0 e
      exact start
    | succ i ih =>
      obtain ⟨j,_,u,hu,v,hv,s,p,q,r⟩ := edges _ (natZ_lt.mpr (show i < n from hi))
      obtain rfl := (succ_iff i _).mp s
      obtain rfl := (isFunc_iff.mp fn).2.1 q e
      exact step u hu v hv r (ih (Nat.le_of_succ_le hi) _ p)
  exact good _ le_rfl _ last

end
end UniversalDet.Foundations
