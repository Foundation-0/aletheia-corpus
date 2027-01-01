import Foundations.TowerLiftOp

/-! A countable list containing a chosen operation and closed under
lifting. All operations and the entire list belong to the ground. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}

def Iterate (K W J R : Z) := ∀ F ∈ R, ∃ H ∈ R, Lifts K W J F H

theorem iterate_exists (m : ModelsZFC M) (hk : K ∈ M) (hw : W ∈ M)
    (n : W.Nonempty) (k : prod K K ⊆ K) (j : book M K W ⊆ W)
    (t : F ∈ ops M W) :
    ∃ R ∈ CountableIn M (ops M W), F ∈ R ∧ Iterate K W (book M K W) R := by
  let J := book M K W
  let O := ops M W
  have hj := book_mem m.1 hk hw
  have ho := book_mem m.1 (m.1.product hw hw) hw
  let D := filterPairs (prod O O) (Lifts K W J)
  have hd : D ∈ M := by
    let x := fun i : Fin 3 => some (some (some i))
    have e : InModel M ![K,W,J] := by intro i; fin_cases i; exact hk; exact hw; exact hj
    apply table_mem m.1 (m.1.product ho ho) _ e _
      (fun _ v => Lifts (v (x 0)) (v (x 1)) (v (x 2)) (v (some none)) (v none))
    · exact lifts_code _ _ _ _ _
    exact fun _ _ _ _ _ _ => Iff.rfl
  obtain ⟨f,hf,e,w⟩ := Foundation.dependent_choice m.1 m.2 ho hd (by
    intro G h
    obtain ⟨H,r,s⟩ := lifts_exists m hk hw n k j h
    exact ⟨_,r,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,r⟩,s⟩⟩) ⟨F,t⟩
  let R := values omegaZ O (playZ f)
  have l := values_list m.1 m.1.omega_mem ho hf (Limit.Packing.Lists.idle m.1 m.1.omega_mem)
    (isFunc_unique (play_isFunc f))
  have p (i : ℕ) : (f i).val ∈ R :=
    mem_sep.mpr ⟨(f i).property,_,natZ_in_omega i,(seqZ_apply _ _ _).mpr rfl⟩
  have z : (f 0).val = F := congrArg Subtype.val e
  refine ⟨R,count_of_lists m.1 (values_mem m.1 m.1.omega_mem ho hf) (fun _ a => (mem_sep.mp a).1) l,
    z ▸ p 0,?_⟩
  intro G h
  obtain ⟨x,hx,s⟩ := (mem_sep.mp h).2
  obtain ⟨i,rfl⟩ := omegaZ_cases hx
  obtain rfl := (seqZ_apply _ _ _).mp s
  exact ⟨_,p (i+1),(pair_filterPairs.mp (w i)).2⟩

def Closed (W F a : Z) := ∀ x ∈ a, ∀ y ∈ a, ∀ z ∈ W, Link F x y z → z ∈ a

theorem closed_code (w f a : ι) : Expressible (fun _ v => Closed (v w) (v f) (v a)) := by
  unfold Closed
  iterate 3 apply Expressible.boundedAll
  exact (link_code _ _ _ _).impl (Expressible.member _ _)

def closures (M W F : Z) := (CountableIn M W).sep (Closed W F)

theorem closures_mem (m : ModelsZF M) (hw : W ∈ M) (hf : F ∈ M) :
    closures M W F ∈ M :=
  (closed_code (ι := Option (Fin 2)) (some 0) (some 1) none).sep m
    (countable_in m hw) ![W,F] (by intro l; fin_cases l; exact hw; exact hf)

theorem closures_club (m : ModelsZFC M) (hw : W ∈ M) (hf : F ∈ ops M W) :
    ClosedUnbounded M W (closures M W F) := by
  obtain ⟨h,u⟩ := book_iff.mp hf
  refine ⟨closures_mem m.1 hw h,by unfold closures; exact sep_subset,?_,?_⟩
  · let V := CountableIn M W
    let S := filterPairs (prod (prod W W) V) fun p b => ∀ z ∈ W, pair p z ∈ F → z ∈ b
    have hs : S ∈ M := by
      let i := fun j : Fin 2 => some (some (some j))
      have e : InModel M ![W,F] := by intro j; fin_cases j; exact hw; exact h
      apply table_mem m.1 (m.1.product (m.1.product hw hw) (countable_in m.1 hw)) _ e _
        (fun _ v => ∀ z ∈ v (i 0), pair (v (some none)) z ∈ v (i 1) → z ∈ v none)
      · firstOrder
      exact fun _ _ _ _ _ _ => Iff.rfl
    obtain ⟨C,c,k⟩ := witnesses m hw (Fixed.empty_count m.1) hs (by
      intro x hx y hy
      have p := pair_mem_prod.mpr ⟨hx,hy⟩
      obtain ⟨z,l,_⟩ := u.2 _ p
      have t := adjoin_countable m.1 hw (Fixed.empty_count m.1) (pair_mem_prod.mp (u.1 l)).2
      exact ⟨_,t,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨p,t⟩,
        fun _ _ e => mem_insert_iff.mpr (.inl (isFunc_unique u e l))⟩⟩)
    intro a ha
    obtain ⟨b,hb,t⟩ := c.cofinal _ ha
    refine ⟨_,mem_sep.mpr ⟨c.domain hb,?_⟩,t⟩
    intro x hx y hy z hz l
    obtain ⟨d,_,e,s⟩ := (k _ hb).2 _ hx _ hy
    exact s ((pair_filterPairs.mp e).2 _ hz l)
  intro f hf k inc
  refine mem_sep.mpr ⟨count_chain m hw f hf (fun n => (mem_sep.mp (k n)).1),?_⟩
  intro x hx y hy z hz l
  obtain ⟨i,a⟩ := chain_iff.mp hx
  obtain ⟨j,b⟩ := chain_iff.mp hy
  exact chain_iff.mpr ⟨max i j,(mem_sep.mp (k (max i j))).2 _
    (chain_mono inc (le_max_left i j) a) _ (chain_mono inc (le_max_right i j) b) _ hz l⟩

end
end UniversalDet.Foundations.Tower
