import Foundations.TowerPath

/-! Localize a descending path to a single ground name and condition
whose interpretation works in every generic through that condition. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
variable {n o : Z}

def Falling (W o D g S F : Z) :=
  IsFunc o S F ∧ ∀ i ∈ o, ∀ j ∈ o, Succ i j →
    ∀ p ∈ S, ∀ q ∈ S, pair i p ∈ F → pair j q ∈ F → Arrow W D g p q

theorem falling_code (o d g s f : ι) :
    Expressible (fun W v => Falling W (v o) (v d) (v g) (v s) (v f)) := by
  unfold Falling
  apply Expressible.conj (by firstOrder)
  apply Expressible.boundedAll
  apply Expressible.boundedAll
  apply Expressible.impl (by unfold Succ; firstOrder)
  apply Expressible.boundedAll
  apply Expressible.boundedAll
  apply Expressible.impl (by firstOrder)
  apply Expressible.impl (by firstOrder)
  exact arrow_code _ _ _ _

theorem falling_iff (d : Play (Letter S)) :
    Falling W omegaZ D g S (playZ d) ↔
      ∀ i, pair (d i).val (d (i+1)).val ∈ edges W D g S := by
  constructor
  · intro k i
    refine pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨(d i).property,(d (i+1)).property⟩,?_⟩
    exact k.2 _ (natZ_in_omega i) _ (natZ_in_omega (i+1)) ((succ_iff i _).mpr rfl)
      _ (d i).property _ (d (i+1)).property
      (mem_range.mpr ⟨i,rfl⟩) (mem_range.mpr ⟨i+1,rfl⟩)
  intro k
  refine ⟨play_isFunc d,?_⟩
  intro i hi j _ l p _ q _ a b
  obtain ⟨i,rfl⟩ := omegaZ_cases hi
  obtain rfl := (succ_iff i _).mp l
  have u : (d i).val = p := (seqZ_apply _ _ _).mp a
  have v : (d (i+1)).val = q := (seqZ_apply _ _ _).mp b
  rw [← u,← v]
  exact (pair_filterPairs.mp (k i)).2

def FallName (M : Z) (κ : Ord) (S n p : Z) :=
  ∀ g, Generic M (space M κ) (order M κ) g → p ∈ g →
    Falling (extension M g) omegaZ (Samples M κ) g S (val g n)

theorem Run.localize (u : Run M κ g) (hs : S ∈ M) (hn : n ∈ M)
    (k : Falling (extension M g) omegaZ (Samples M κ) g S (val g n)) :
    ∃ p ∈ g, FallName M κ S n p := by
  have m := u.model.1
  have b := u.forcing
  have tp := top m u.card
  have it := b.point tp.1
  let v : Fin 5 → Z := ![check unitCondition omegaZ,check unitCondition (Samples M κ),
    filterName (space M κ),check unitCondition S,n]
  have hv : InModel M v := by
    intro i; fin_cases i
    · exact check_mem m it m.omega_mem
    · exact check_mem m it (countable_in m (m.rank_mem u.card.2.1.1))
    · exact filterName_mem m b.order.conditions
    · exact check_mem m it hs
    exact hn
  obtain ⟨φ,c⟩ := falling_code (0 : Fin 5) 1 2 3 4
  have iff (G) (gen : Generic M (space M κ) (order M κ) G) :
      Holds (extension M G) φ (val G ∘ v) ↔
        Falling (extension M G) omegaZ (Samples M κ) G S (val G n) := by
    have l : InModel (extension M G) (val G ∘ v) :=
      fun i => (eval_extension _ _ _).mpr ⟨_,hv i,rfl⟩
    apply (c _ (b.zf gen).trans (fun _ => False) _ l).trans
    change Falling _ (val G (check unitCondition omegaZ)) (val G (check unitCondition (Samples M κ)))
      (val G (filterName (space M κ))) (val G (check unitCondition S)) (val G n) ↔ _
    have d : G ⊆ space M κ := fun _ e => gen.cond _ e
    rw [val_check (tp.member gen),val_check (tp.member gen),val_filterName d,val_check (tp.member gen)]
  obtain ⟨p,hp,l⟩ := (b.truth u.gen φ _ hv).mp ((iff _ u.gen).mpr k)
  exact ⟨_,hp,fun _ gen e => (iff _ gen).mp (b.sound gen e φ _ hv l)⟩

theorem Run.failure (u : Run M κ g) (h : ¬ WellFounded (Belongs g : Rep M κ → Rep M κ → Prop)) :
    ∃ B ∈ M, ∃ n ∈ M, ∃ p ∈ space M κ, FallName M κ (roster M κ B) n p := by
  obtain ⟨B,hb,f,hf,k⟩ := u.bad_path h
  obtain ⟨n,hn,e⟩ := (eval_extension _ _ _).mp hf
  obtain ⟨p,hp,l⟩ := u.localize (roster_mem u.model.1 u.card hb) hn
    (by rw [e]; exact (falling_iff f).mpr k)
  exact ⟨_,hb,_,hn,_,u.gen.cond _ hp,l⟩

end
end UniversalDet.Foundations.Tower
