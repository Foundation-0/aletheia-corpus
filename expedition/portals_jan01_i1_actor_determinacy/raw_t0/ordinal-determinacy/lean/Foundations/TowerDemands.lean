import Foundations.TowerRules

/-! A single binary rule for a whole indexed family of clubs.
Each trace contains its countable members and can extend any of
them by a point or into any club whose index has been sampled. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}

def Demand (M Y V F a i b : Z) :=
  a ∈ V → (∀ x ∈ a, x ∈ b) ∧
    (i ∈ Y → ∃ c ∈ b, c ∈ V ∧ i ∈ c ∧ ∀ x ∈ a, x ∈ c) ∧
    ∀ C ∈ M, pair i C ∈ F → ∃ c ∈ b, c ∈ C ∧ ∀ x ∈ a, x ∈ c

def requests (M U Y V F : Z) :=
  filterPairs (prod (prod U U) (CountableIn M U)) fun p b =>
    ∃ a ∈ U, ∃ i ∈ U, p = pair a i ∧ Demand M Y V F a i b

theorem requests_mem (m : ModelsZF M) (hu : U ∈ M) (hy : Y ∈ M) (hv : V ∈ M)
    (hf : F ∈ M) : requests M U Y V F ∈ M := by
  let j := fun i : Fin 4 => some (some (some i))
  have h : InModel M ![U,Y,V,F] := by intro i; fin_cases i; exact hu; exact hy; exact hv; exact hf
  apply table_mem m (m.product (m.product hu hu) (countable_in m hu)) _ h _
    (fun W v => ∃ a ∈ v (j 0), ∃ i ∈ v (j 0), v (some none) = pair a i ∧
      Demand W (v (j 1)) (v (j 2)) (v (j 3)) a i (v none))
  · unfold Demand
    firstOrder
  exact fun _ _ _ _ _ _ => Iff.rfl

theorem demand_of_request {i : Z} (e : pair (pair a i) b ∈ requests M U Y V F) :
    Demand M Y V F a i b := by
  obtain ⟨_,_,_,_,_,eq,k⟩ := pair_filterPairs.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  exact k

structure ClubList (M Y F : Z) : Prop where
  member : F ∈ M
  unique : UniqueValues F
  club : ∀ ⦃i C⦄, pair i C ∈ F → ClosedUnbounded M Y C

theorem ClubList.total (m : ModelsZF M) (hu : U ∈ M) (hy : Y ∈ M) (sub : Y ⊆ U)
    (v : CountableIn M Y ⊆ U) (h : ClubList M Y F) (a : Z) (ha : a ∈ U) (i : Z) (hi : i ∈ U) :
    ∃ b ∈ CountableIn M U, pair (pair a i) b ∈ requests M U Y (CountableIn M Y) F := by
  suffices ∃ b ∈ CountableIn M U, Demand M Y (CountableIn M Y) F a i b by
    obtain ⟨b,hb,g⟩ := this
    exact ⟨_,hb,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨ha,hi⟩,hb⟩,
      a,ha,i,hi,rfl,g⟩⟩
  by_cases l : a ∈ CountableIn M Y
  · have e : ∃ d ∈ CountableIn M Y, a ⊆ d ∧ (i ∈ Y → i ∈ d) := by
      by_cases p : i ∈ Y
      · exact ⟨_,adjoin_countable m hy l p,fun _ t => mem_insert_of_mem i t,fun _ => mem_insert _ _⟩
      exact ⟨_,l,fun _ t => t,fun w => (p w).elim⟩
    obtain ⟨d,hd,ad,t⟩ := e
    have q : ∃ c ∈ CountableIn M Y, d ⊆ c ∧ ∀ C ∈ M, pair i C ∈ F → c ∈ C := by
      by_cases p : ∃ C, pair i C ∈ F
      · obtain ⟨C,hc⟩ := p
        obtain ⟨c,k,j⟩ := (h.club hc).cofinal _ hd
        exact ⟨_,(h.club hc).domain k,j,fun _ _ r => h.unique hc r ▸ k⟩
      exact ⟨_,hd,fun _ w => w,fun _ _ r => (p ⟨_,r⟩).elim⟩
    obtain ⟨c,hc,s,k⟩ := q
    have ac : ∀ x ∈ a, x ∈ c := fun _ e => s (ad e)
    exact ⟨_,adjoin_countable m hu (count_mono l sub) (v hc),fun _ =>
      ⟨fun _ e => mem_insert_of_mem _ e,fun e => ⟨_,mem_insert _ _,hc,s (t e),ac⟩,
        fun _ w r => ⟨_,mem_insert _ _,k _ w r,ac⟩⟩⟩
  exact ⟨_,Fixed.empty_count m,fun e => (l e).elim⟩

end
end UniversalDet.Foundations.Tower
