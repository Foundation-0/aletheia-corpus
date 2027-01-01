import V3Reflection.Book
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Search.Code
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

open UniversalDet.Stronger.Cone UniversalDet.Boundary UniversalDet.Boundary.Machine
open UniversalDet.Measure


theorem rounds_od (m : ModelsZF M) (i : Seat) : OD M (rounds i) :=
  HOD.od (rounds_mem (Parameters.hod_zf m) i)

theorem positions_od (m : ModelsZF M) : OD M (Positions M W₀) := by
  have h := Parameters.hod_zf m
  suffices e : Positions M W₀ = Positions (HOD M) W₀ from e.symm ▸ HOD.od (positions_in h h.omega_mem)
  ext z
  exact ⟨by intro a; obtain ⟨l,rfl⟩ := as_list a; exact position h h.omega_mem l,
    by intro a; obtain ⟨l,rfl⟩ := as_list a; exact position m m.omega_mem l⟩

def Act (w P B R p z : Z) :=
  ∀ i ∈ w, ∀ j ∈ w, pair i j ∈ R →
    ∃ l ∈ P, IsFunc j w l ∧ (∀ a ∈ l, a ∈ z) ∧
    ∃ u ∈ w, pair j u ∈ z ∧ ∃ n ∈ w, pair l n ∈ B ∧ pair n u ∈ p

def moveTable (M p : Z) := filterPairs (prod (Positions M W₀) W₀)
  (fun l u => ∃ n ∈ W₀, pair l n ∈ Book M ∧ pair n u ∈ p)

theorem policy_table (m : ModelsZF M) (p : Stream) : moveTable M (playZ p) = strategyZ (policy p) := by
  ext z
  constructor
  · intro h
    unfold moveTable filterPairs at h
    obtain ⟨_,l,u,rfl,n,i,b,c⟩ := mem_sep.mp h
    obtain ⟨l,h⟩ := (book_at m).mp b
    obtain ⟨rfl,rfl⟩ := pair_inj.mp h
    exact (strategyZ_at _ _ _).mpr ((at_nat _ _).mp c)
  intro h
  obtain ⟨l,rfl⟩ := mem_range.mp h
  exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨position m m.omega_mem l,(policy p l).property⟩,
    _,natZ_in_omega _,(book_pair m _).mpr rfl,(at_nat p _).mpr rfl⟩

theorem policy_mem (m : ModelsZF M) {p : Stream} (h : playZ p ∈ M) :
    strategyZ (policy p) ∈ M := by
  rw [← policy_table m]
  have a := positions_in m m.omega_mem
  have b := m.omega_mem
  have c := book_mem m
  unfold moveTable
  let P := fun (_ : Z) (v : Option (Option (Option (Fin 3))) → Z) =>
    ∃ n ∈ v (some (some (some 0))), pair (v (some none)) n ∈ v (some (some (some 1))) ∧
      pair n (v none) ∈ v (some (some (some 2)))
  have d : Expressible P := by unfold P; firstOrder
  obtain ⟨φ,t⟩ := d
  apply m.filter (m.product a b) _ ![W₀,Book M,playZ p] (by
    intro j;fin_cases j;exact b;exact c;exact h) φ
  intro x i y j z e
  apply t M m.trans (fun _ => False) _
  rintro (_|(_|(_|l)))
  · exact j
  · exact i
  · exact m.trans _ (m.product a b) e
  fin_cases l;exact b;exact c;exact h

theorem act (m : ModelsZF M) (i : Seat) (p z : Stream) :
    Act W₀ (Positions M W₀) (Book M) (rounds i) (playZ p) (playZ z) ↔
      Follows i (policy p) z := by
  rw [← acts_iff m m.omega_mem,← policy_table m]
  unfold Act Acts moveTable
  apply forall_congr'
  intro j
  apply forall_congr'
  intro l
  apply forall_congr'
  intro k
  apply forall_congr'
  intro h
  apply forall_congr'
  intro s
  apply exists_congr
  intro a
  apply and_congr_right
  intro b
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun _ => and_congr_right fun u => ?_))
  rw [pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨b,u⟩)]

theorem settled_iff (m : ModelsZF M) :
    Settled (reals M) A ↔ WinnerIn M W₀ A := by
  constructor
  · rintro ⟨i,p,h,a⟩
    have w : Wins M W₀ A i :=
      ⟨policy p,policy_mem m (word.mp h).1,fun z hz => a z ((play_mem _).mpr
        (track_mem m m.omega_mem (other i) hz))⟩
    cases i
    · exact .inl w
    exact .inr w
  intro h
  have d : ∃ i, Wins M W₀ A i := by
    rcases h with h|h
    · exact ⟨.first,h⟩
    exact ⟨.second,h⟩
  obtain ⟨i,σ,s,v⟩ := d
  obtain ⟨p,b,rfl⟩ := policy_exists m s
  have k := (play_mem _).mpr b
  exact ⟨i,p,k,fun z u t => v z (word.mp ((real_ideal m).outcome k u t)).1 t⟩

def Allowed (w P B R S I p z : Z) :=
  Act w P B R p z ∧ ∃ v ∈ I, Trace w w S z v

theorem allowed (m : ModelsZF M) (h : Ideal M I) (i : Seat) (p z : Stream) :
    Allowed W₀ (Positions M W₀) (Book M) (rounds i) (rounds (other i)) I (playZ p) (playZ z) ↔
      Follows i (policy p) z ∧ playZ (track (other i) z) ∈ I := by
  rw [Allowed,act m]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨v,b,t⟩
    obtain ⟨v,_,rfl⟩ := as_play (h.sub b)
    rwa [← (trace_iff _ _ _).mp t]
  exact fun b => ⟨_,b,(trace_iff _ _ _).mpr rfl⟩

def Success (w P B R S I p A : Z) (own : Bool) :=
  ∀ z ∈ I, Allowed w P B R S I p z → (if own then z ∈ A else z ∉ A)

def isFirst : Seat → Bool | .first => true | .second => false

theorem success (m : ModelsZF M) (h : Ideal M I) (i : Seat)
    {p : Stream} (a : playZ p ∈ I) :
    Success W₀ (Positions M W₀) (Book M) (rounds i) (rounds (other i)) I (playZ p) A (isFirst i) ↔
      Succeeds I A i p := by
  have e (z : Stream) : (if isFirst i then playZ z ∈ A else playZ z ∉ A) ↔
      Companion.Outcome i A (playZ z) := by cases i <;> rfl
  constructor
  · intro u z k b
    exact (e z).mp (u _ (h.outcome a k b) ((allowed m h i p z).mpr ⟨b,k⟩))
  intro u z k b
  obtain ⟨z,_,rfl⟩ := as_play (h.sub k)
  obtain ⟨d,l⟩ := (allowed m h i p z).mp b
  exact (e z).mpr (u _ l d)

def Decided (w P B R S I A : Z) :=
  (∃ p ∈ I, Success w P B R S I p A true) ∨ ∃ p ∈ I, Success w P B S R I p A false

theorem decided (m : ModelsZF M) (h : Ideal M I) :
    Decided W₀ (Positions M W₀) (Book M) (rounds .first) (rounds .second) I A ↔ Settled I A := by
  constructor
  · rintro (⟨p,a,b⟩ | ⟨p,a,b⟩)
    · obtain ⟨p,_,rfl⟩ := as_play (h.sub a)
      exact ⟨.first,_,a,(success m h .first a).mp b⟩
    obtain ⟨p,_,rfl⟩ := as_play (h.sub a)
    exact ⟨.second,_,a,(success m h .second a).mp b⟩
  rintro ⟨i,p,a,b⟩
  cases i
  · exact .inl ⟨_,a,(success m h .first a).mpr b⟩
  exact .inr ⟨_,a,(success m h .second a).mpr b⟩

theorem decided_code (w p b r s i a : ι) :
    Expressible (fun _ v => Decided (v w) (v p) (v b) (v r) (v s) (v i) (v a)) := by
  unfold Decided Success Allowed Act Trace
  simp only [ite_true,Bool.false_eq_true,ite_false]
  firstOrder

end
end V3Reflection
