import V3Reflection.Second
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x


open UniversalDet.Boundary (numTable)
open V3Main

/-- The ordinary track belongs to the assigned payoff for the complete,
    recursively encoded record. -/
def earned (M F : Z) := (reals M).sep fun z =>
  ∃ A ∈ M, pair z A ∈ F ∧ ∃ u ∈ reals M, Primary M W₀ (numTable M) z u ∧ u ∈ A

theorem earned_def (m : ModelsZF M) (d : OD M F) : Def M (Params {∅}) (earned M F) := by
  let P := fun M (v : Option (Fin 4) → Z) => v none ∈ v (some 0) ∧
    ∃ A ∈ M, pair (v none) A ∈ v (some 1) ∧ ∃ u ∈ v (some 0),
      Primary M (v (some 2)) (v (some 3)) (v none) u ∧ u ∈ A
  have c : Expressible P := by unfold P Primary Triple; firstOrder
  apply Def.subsets m (reals_def m) (show earned M F ⊆ reals M from sep_subset)
    c ![reals M,F,W₀,numTable M]
  · intro j;fin_cases j;exact reals_def m;exact plain d;exact omega_def m;exact plain (table_def m)
  intro y _
  rw [earned,mem_sep]
  rfl

theorem rows_ideal (m : ModelsZF M) (v : x ∈ M) : Ideal M (rows M x) := by
  have h := observed_ideal m m.empty v
  change Ideal M (sequences (localWorld M ∅ x) W₀) at h
  rw [empty_world m v] at h
  exact h

/-- For a fixed total assignment on the reals a *single* seat works
    throughout a cone. The simulated strategy is computed from x. -/
theorem assignment_cone (m : ModelsZF M) (d : DeterminedOD M W₀) (r : RowAssignment M F)
    (tot : ∀ x ∈ reals M, ∃ A, pair x A ∈ F) :
    ∃ i : Seat, Cone M (fun x => ∀ A, pair x A ∈ F →
      Wins (Fixed M x) W₀ A i ∧
      ∃ p : Stream, Computes x (playZ p) ∧ Succeeds (rows M x) A i p) := by
  have h := earned_def m r.1
  obtain ⟨i,p,a,w⟩ := coded_winner m (determined_empty m d _ (payoff_of_sub m h.1 sep_subset) h)
  refine ⟨i,_,a,?_⟩
  intro x b cp A k
  obtain ⟨q,v,rfl⟩ := as_play b
  have t := fixedZF m v
  have u := rows_ideal m v
  have g := rows_self m b
  have s := u.down g cp
  have l := u.enacted i s g
  have j : Succeeds (rows M (playZ q)) A i (enact i p q) := by
    intro y e f
    obtain ⟨z,c⟩ := external_run i p (sendPair q) (track (other i) y)
    have zq := record_base c
    have j := u.record s g e c
    have j' := u.sub j
    have r' := (criterion m b j').mpr
      ⟨(rows_ideal m (word.mp j').1).down (rows_self m j') zq,j⟩
    obtain ⟨B,z'⟩ := tot _ j'
    obtain rfl := r.2.2 _ b _ j' r' _ _ k z'
    have l' : playZ z ∈ earned M F ↔ playZ y ∈ A := by
      rw [earned,mem_sep,and_iff_right j']
      constructor
      · rintro ⟨_,_,t',x,h,e',a'⟩
        obtain rfl := r.2.2 _ b _ j' r' _ _ k t'
        obtain ⟨x,_,rfl⟩ := as_play h
        rw [← (primary m _ _).mp e',ordinary_run c f rfl] at a'
        exact a'
      intro p'
      have r₁ := ordinary_run c f rfl
      exact ⟨_,snd_in m.trans (m.trans _ r.1.1 k),z',_,
        r₁ ▸ (real_ideal m).down j' (ordinary_le z),(primary m _ _).mpr r₁,p'⟩
    exact (score _ _ _).mp (l'.symm.trans (w z j' c.1))
  exact ⟨⟨_,policy_mem t (word.mp l).1,
      fun y e => j y ((play_mem _).mpr (track_mem t t.omega_mem (other i) e))⟩,
    _,enact_rec i cp (Computes.refl b),j⟩

theorem bijective (m : ModelsZFC M) (l : V3Main.Small M K L) :
    ∃ E ∈ M, Approx.Surjects W₀ L E ∧ Collapse.One W₀ E := by
  have q : Collapse.Size M L Ω₀ := by
    refine ⟨m.1.omega_mem,l.listed,?_⟩
    intro β b e
    exact (e.adjust (fun _ i => i) l.omega).contra m.1 (Branches.omega_card m.1) b
  exact q.bijection m l.mem ⟨_,l.omega (natZ_in_omega 0)⟩

theorem prescribed (m : ModelsZFC M) (k : ν.toZFSet ∈ M) (o : Ω₀ ≤ ν)
    (g : DeterminedOD M ν.toZFSet) (a : z ∈ sequences M ν.toZFSet) :
    ∃ L, V3Main.Small M ν.toZFSet L ∧ AlphabetResults M L ∧ z ∈ sequences M L ∧
      ∃ E ∈ M, Approx.Surjects W₀ L E ∧ Collapse.One W₀ E ∧
      ∃ x ∈ reals M, ∃ y ∈ sequences M ν.toZFSet,
      (∀ (n : ℕ) t, pair (natZ (2*n)) t ∈ y ↔ pair (natZ n) t ∈ z) ∧
      (∀ (n : ℕ) t, pair (natZ (4*n+1)) t ∈ y ↔ pair (natZ n) t ∈ E) ∧
      (∀ (n : ℕ) t, pair (natZ (4*n+3)) t ∈ y ↔ pair (natZ n) t ∈ x) ∧
      Fixed M y = Fixed M (pair L x) ∧ Fixed M z ⊆ Fixed M y ∧
      rows M z ⊆ rows M y ∧ Good (Fixed M y) := by
  obtain ⟨L,h,w,j⟩ := containing m k (Ordinal.toZFSet_subset_toZFSet_iff.mpr o)
    (letters m k o g).1 a
  obtain ⟨E,b,t,u⟩ := bijective m h
  obtain ⟨s,v,d⟩ := j.2.2.1
  obtain ⟨x,r,y,i,c,f,l,q,r',p⟩ := extraction (P₀ := Good) m.1 k (isOrdinal_toZFSet _)
    h.mem h.sub h.omega b t w ⟨s,v,fun x i j => (d x i j).1⟩
  exact ⟨_,h,j,w,_,b,t,u,_,r,_,i,c,f,l,q,even_inclusion m.1 k (isOrdinal_toZFSet _) a i c,r',p⟩

/-- Both reducibility quantifiers in the closure clause may be
    restricted to ambient reals. Pairing the two digits at each position
    is the recursive binary join on Baire space. -/
theorem ideal_iff (m : ModelsZF M) :
    Ideal M I ↔ I ∈ M ∧ I ⊆ reals M ∧ I.Nonempty ∧
      (∀ x ∈ I, ∀ y ∈ reals M, Computes x y → y ∈ I) ∧
      (∀ p q : Stream, playZ p ∈ I → playZ q ∈ I → playZ (zipped p q) ∈ I) := by
  constructor
  · exact fun h => ⟨h.mem,h.sub,h.nonempty,fun _ i _ _ c => h.down i c,fun _ _ => h.zip⟩
  rintro ⟨i,s,n,d,j⟩
  refine (Ideal.iff_join m i s n ?_).mpr j
  intro x y a c
  have b := computed_mem m (m.trans _ i a) c
  have p : y ∈ reals M := by
    obtain ⟨_,p,_,rfl,_⟩ := c
    exact (play_mem _).mpr b
  exact d x a _ p c

end
end V3Reflection
