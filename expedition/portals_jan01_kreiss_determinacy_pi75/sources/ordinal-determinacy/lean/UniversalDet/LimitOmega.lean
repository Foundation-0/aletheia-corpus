import UniversalDet.LimitAdvance
import UniversalDet.ClosedOrder

/-!
# Ordinary internal dependent choice gives full-history DC at ω

Use the relation extending a legal partial graph through the next
unanswered index, if such an index exists. A countable chain given by
ordinary DC in M has an internal union covering every natural number.
-/
namespace UniversalDet.Limit.Runs
noncomputable section
open ZFSet Iteration
variable {M K X R U V Y : Z}

def Grow (K X U V : Z) :=
  (∀ z ∈ U, z ∈ V) ∧ ∀ i ∈ K, (∀ j ∈ i, ∃ y ∈ X, pair j y ∈ U) → ∃ y ∈ X, pair i y ∈ V

theorem grow_mem (m : ModelsZF M) (hk : K ∈ M) (hx : X ∈ M) (hy : Y ∈ M) :
    filterPairs (prod Y Y) (Grow K X) ∈ M := by
  let k := fun j : Fin 2 => some (some (some j))
  have c : Expressible (fun _ (v : Option (Option (Option (Fin 2))) → Z) =>
      Grow (v (k 0)) (v (k 1)) (v (some none)) (v none)) := by
    unfold Grow
    firstOrder
  obtain ⟨p,hp⟩ := c
  have bound := m.product hy hy
  have hv : InModel M ![K,X] := by intro n; fin_cases n; exact hk; exact hx
  apply m.filter bound _ _ hv p
  intro x a y b z d
  exact hp M m.trans (fun _ => False) (bindVar y (bindVar x (bindVar z ![K,X])))
    (((hv.cons (m.trans _ bound d)).cons a).cons b)

theorem grow (m : ModelsZF M) (hk : K ∈ M) (o : K.IsOrdinal)
    (hx : X ∈ M) (tot : Total M K X R) (h : U ∈ pool M K X R) :
    ∃ V ∈ pool M K X R, Grow K X U V := by
  by_cases full : ∀ i ∈ K, ∃ y ∈ X, pair i y ∈ U
  · exact ⟨U,h,fun _ k => k,fun _ a _ => full _ a⟩
  rw [not_forall] at full
  have miss : ∃ i ∈ K, ¬ ∃ y ∈ X, pair i y ∈ U := by
    obtain ⟨i,p⟩ := full
    exact ⟨i,not_imp.mp p⟩
  obtain ⟨i,⟨hi,bad⟩,lo⟩ := ZFSet.mem_wf.has_min
    {i | i ∈ K ∧ ¬ ∃ y ∈ X, pair i y ∈ U} miss
  have early : ∀ j ∈ i, ∃ y ∈ X, pair j y ∈ U := by
    intro j hj
    exact Classical.byContradiction fun t => lo j ⟨o.mem_trans hj hi,t⟩ hj
  obtain ⟨sub,hu,u,w⟩ := mem_pool.mp h
  have fn : IsFunc i X U := by
    constructor
    · intro p hp
      obtain ⟨j,hj,y,hy,rfl⟩ := mem_prod.mp (sub hp)
      refine pair_mem_prod.mpr ⟨?_,hy⟩
      rcases (o.mem hj).mem_trichotomous (o.mem hi) with t|t|t
      · exact t
      · subst j; exact (bad ⟨_,hy,hp⟩).elim
      obtain ⟨f,_,ff,k,_⟩ := w _ hj _ hy hp
      obtain ⟨z,e,_⟩ := ff.2 i t
      exact (bad ⟨z,(pair_mem_prod.mp (ff.1 e)).2,k _ e⟩).elim
    · intro j hj
      obtain ⟨_,_,p⟩ := early _ hj
      exact ⟨_,p,fun _ q => u q p⟩
  obtain ⟨V,hV,s,e⟩ := append m hi (m.trans _ hk hi) hx hu h fn tot
  refine ⟨V,hV,fun _ a => s a,?_⟩
  intro j hj a
  rcases (o.mem hj).mem_trichotomous (o.mem hi) with t|t|t
  · obtain ⟨_,p,q⟩ := early j t
    exact ⟨_,p,s q⟩
  · exact t.symm ▸ e
  · exact (bad (a i t)).elim

theorem omega_dc (m : ModelsZF M) (dc : Forcing.DC M) : HistoryDC M Ordinal.omega0 := by
  intro X hx R hr tot
  let Y := pool M omegaZ X R
  have o := isOrdinal_toZFSet Ordinal.omega0
  have hy := pool_mem m m.omega_mem hx hr
  have total : ∀ U ∈ Y, ∃ V ∈ Y, pair U V ∈ filterPairs (prod Y Y) (Grow omegaZ X) := by
    intro U hu
    obtain ⟨V,hv,s⟩ := grow m m.omega_mem o hx tot hu
    exact ⟨V,hv,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hu,hv⟩,s⟩⟩
  obtain ⟨f,hf,_,step⟩ := dc Y hy _ (grow_mem m m.omega_mem hx hy) total ⟨∅,empty_pool m⟩
  have st (i : ℕ) := (pair_filterPairs.mp (step i)).2
  have mono (i j : ℕ) (le : i ≤ j) : (f i).val ⊆ (f j).val := by
    induction j, le using Nat.le_induction with
    | base => exact fun _ p => p
    | succ n _ ih => exact fun _ p => (st n).1 _ (ih p)
  have ch : Chain omegaZ Y (playZ f) := by
    intro j hj U _ u i hi V _ v
    obtain ⟨b,rfl⟩ := omegaZ_cases hj
    obtain ⟨a,lt,rfl⟩ := natZ_cases hi
    obtain rfl := (seqZ_apply (fun i => (f i).val) _ _).mp u
    obtain rfl := (seqZ_apply (fun i => (f i).val) _ _).mp v
    exact mono a b lt.le
  have reach (n : ℕ) : ∃ y ∈ X, pair (natZ n) y ∈ (f (n+1)).val := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      apply (st n).2 _ (natZ_in_omega n)
      intro j hj
      obtain ⟨i,lt,rfl⟩ := natZ_cases hj
      obtain ⟨_,a,p⟩ := ih i lt
      exact ⟨_,a,mono _ _ lt p⟩
  refine ⟨_,complete (join_pool m m.omega_mem o hy hf (play_isFunc f) ch) ?_⟩
  intro i hi
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  obtain ⟨y,hy',e⟩ := reach n
  exact ⟨y,hy',in_sub (natZ_in_omega (n+1)) (f (n+1)).property
    ((seqZ_apply (fun i => (f i).val) _ _).mpr rfl) e⟩

end
end UniversalDet.Limit.Runs
