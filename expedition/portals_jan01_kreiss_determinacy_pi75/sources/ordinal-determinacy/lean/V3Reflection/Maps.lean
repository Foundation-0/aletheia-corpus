import V3Reflection.Local
import V3Main.Club
import V3Main.Extract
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


def Taken (w B X F z u : Z) :=
  ∀ i ∈ w, ∀ b ∈ B, pair i b ∈ z → ∀ x ∈ X, pair i x ∈ u → pair b x ∈ F

theorem taken {d : Letter B → Letter X} (h : Decodes F d) (z : Play (Letter B))
    (u : Play (Letter X)) :
    Taken W₀ B X F (playZ z) (playZ u) ↔ d ∘ z = u := by
  constructor
  · intro g
    exact funext fun n => Subtype.ext ((h (z n) _ (u n).property).mp
      (g _ (natZ_in_omega _) _ (z n).property ((at_nat _ _).mpr rfl) _
        (u n).property ((at_nat _ _).mpr rfl)))
  rintro rfl i k b _ a x e r
  obtain ⟨n,rfl⟩ := omegaZ_cases k
  obtain rfl := (at_nat _ _).mp a
  obtain rfl := (at_nat _ _).mp r
  exact (h (z n) _ e).mpr rfl

theorem decoded_mem (m : ModelsZF M) (b : B ∈ M) (a : X ∈ M) {d : Letter B → Letter X}
    (f : F ∈ M) (h : Decodes F d) {z : Play (Letter B)} (i : playZ z ∈ M) :
    playZ (d ∘ z) ∈ M := by
  let P := fun (_ : Z) (v : Option (Fin 5) → Z) => ∃ j ∈ v (some 0), ∃ x ∈ v (some 1),
    v none = pair j x ∧ ∃ u ∈ v (some 2), pair j u ∈ v (some 3) ∧ pair u x ∈ v (some 4)
  have c : Expressible P := by unfold P;firstOrder
  let e := ![W₀,X,B,playZ z,F]
  have t : playZ (d ∘ z) = (prod W₀ X).sep fun p => P M (bindVar p e) := by
    ext p
    rw [mem_sep]
    constructor
    · intro j
      obtain ⟨n,rfl⟩ := mem_range.mp j
      exact ⟨pair_mem_prod.mpr ⟨natZ_in_omega _,(d (z n)).property⟩,_,natZ_in_omega n,
        _,(d (z n)).property,rfl,_,(z n).property,(at_nat _ _).mpr rfl,(h _ _ (d (z n)).property).mpr rfl⟩
    rintro ⟨_,j,q,x,g,k,u,l,w,r⟩
    change p = pair j x at k
    rw [k]
    obtain ⟨n,rfl⟩ := omegaZ_cases (show j ∈ W₀ from q)
    obtain rfl := (at_nat z n).mp w
    exact (at_nat _ _).mpr ((h _ _ g).mp r)
  rw [t]
  exact c.sep m (m.product m.omega_mem a) e (by
    intro j;fin_cases j;exact m.omega_mem;exact a;exact b;exact i;exact f)

def pull (M B X F A : Z) := (sequences M B).sep fun z =>
  ∃ u ∈ A, Taken W₀ B X F z u

theorem pull_def (m : ModelsZF M) (b : Def M (Params {L}) B) (a : Def M (Params {L}) X)
    (f : Def M (Params {L}) F) (k : Def M (Params {L}) A) :
    Def M (Params {L}) (pull M B X F A) := by
  let P := fun (_ : Z) (v : Option (Fin 6) → Z) =>
    v none ∈ v (some 0) ∧ ∃ u ∈ v (some 1), Taken (v (some 2)) (v (some 3)) (v (some 4))
      (v (some 5)) (v none) u
  have g : Expressible P := by unfold P Taken; firstOrder
  apply Def.subsets m (words_def m b) (show pull M B X F A ⊆ sequences M B from sep_subset)
    g ![sequences M B,A,W₀,B,X,F]
  · intro j;fin_cases j;exact words_def m b;exact k;exact omega_def m;exact b;exact a;exact f
  intro y _
  rw [pull,mem_sep]
  rfl

theorem pull_iff (m : ModelsZF M) (a : IsPayoff M X A) {d : Letter B → Letter X}
    (h : Decodes F d) {z : Play (Letter B)} (i : playZ z ∈ M) :
    playZ z ∈ pull M B X F A ↔ playZ (d ∘ z) ∈ A := by
  rw [pull,mem_sep,and_iff_right ((play_mem _).mpr i)]
  constructor
  · rintro ⟨u,g,p⟩
    obtain ⟨u,_,rfl⟩ := as_play (payoff_sub m a g)
    rwa [(taken h _ _).mp p]
  exact fun g => ⟨_,g,(taken h _ _).mpr rfl⟩

theorem wins_iff : WinnerIn M X A ↔ ∃ i, Wins M X A i := by
  constructor
  · rintro (h|h)
    · exact ⟨.first,h⟩
    exact ⟨.second,h⟩
  rintro ⟨i,h⟩
  cases i
  · exact .inl h
  exact .inr h

theorem decode_exists (f : IsFunc B X F) : ∃ d : Letter B → Letter X, Decodes F d := by
  have q (b : Letter B) : ∃ x : Letter X, pair b.val x.val ∈ F := by
    obtain ⟨x,k,h⟩ := (isFunc_iff.mp f).2.2 _ b.property
    exact ⟨⟨_,k⟩,h⟩
  refine ⟨fun b => (q b).choose,?_⟩
  intro b x _
  exact ⟨fun h => isFunc_unique f (q b).choose_spec h,
    fun h => h ▸ (q b).choose_spec⟩

theorem lift_exists (m : ModelsZF M) (b : B ∈ M) (o : OrdSet B) (a : X ∈ M)
    (f : F ∈ M) (u : Approx.Surjects B X F) {d : Letter B → Letter X} (h : Decodes F d) :
    ∃ s : Script X B, scriptZ s ∈ M ∧ ∀ n x, d (s n x) = x := by
  let Q := fun x y => pair y x ∈ F ∧ ∀ v ∈ y, pair v x ∉ F
  have q (x : Letter X) : ∃ y : Letter B, Q x.val y.val := by
    obtain ⟨y,i,g⟩ := u.2 _ x.property
    obtain ⟨t,⟨p,j⟩,l⟩ := ZFSet.mem_wf.has_min {z | z ∈ B ∧ pair z x.val ∈ F} ⟨_,i,g⟩
    exact ⟨⟨_,p⟩,j,fun v k z => l v ⟨(pair_mem_prod.mp (u.1.1 z)).1,z⟩ k⟩
  let s := fun (_ : ℕ) (x : Letter X) => (q x).choose
  refine ⟨s,?_,fun _ x => Subtype.ext ((h _ _ x.property).mp (q x).choose_spec.1)⟩
  apply script_internal m a b s F X f a
    (fun F _ _ x _ y => pair y x ∈ F ∧ ∀ v ∈ y, pair v x ∉ F)
    (by intros;firstOrder)
  intro n x y l
  have p := (q x).choose_spec
  constructor
  · intro k
    rcases (o _ (s n x).property).mem_trichotomous (o _ l) with j|j|j
    · exact (k.2 _ j p.1).elim
    · exact j
    exact (p.2 _ j k.1).elim
  rintro rfl
  exact p

theorem onto_games (m : ModelsZF M) (b : Def M (Params {L}) B) (o : OrdSet B)
    (a : Def M (Params {L}) X) (ne : X.Nonempty) (f : Def M (Params {L}) F)
    (u : Approx.Surjects B X F) (g : DeterminedFrom M L B) : DeterminedFrom M L X := by
  obtain ⟨d,h⟩ := decode_exists u.1
  obtain ⟨s,l,w⟩ := lift_exists m b.1 o a.1 f.1 u h
  intro A t k
  have p := pull_def m b a f k
  obtain ⟨i,σ,j,e⟩ := wins_iff.mp (g _ (payoff_of_sub m p.1 sep_subset) p)
  apply wins_iff.mpr
  refine ⟨i,simulate m a.1 ne b.1 j l d f.1 h w ?_⟩
  intro x z _ r v
  have d' := e z r v.1
  have u := pull_iff m t h r
  cases i
  · exact u.mp d'
  exact fun b => d' (u.mpr b)

theorem two_letters (m : ModelsZF M) (k : ν.toZFSet ∈ M) (u : Ω₀ ≤ ν)
    (h : DeterminedOD M ν.toZFSet) : DeterminedFrom M ∅ (prod ν.toZFSet ν.toZFSet) := by
  have g := fixedZF m m.empty
  have c := isOrdinal_toZFSet ν
  obtain ⟨F,i,b⟩ := Long.square_map g (Parameters.ord_mem m k c) u
  have a : Def M (Params {∅}) ν.toZFSet := parameter k (.inl c)
  have e := (Ordinal.toZFSet_subset_toZFSet_iff.mpr u) (natZ_in_omega 0)
  exact onto_games m a (fun _ j => c.mem j) (a.product a m) ⟨_,pair_mem_prod.mpr ⟨e,e⟩⟩
    (Parameters.definable m i) b (determined_empty m h)

theorem to_integers (m : ModelsZF M) (l : L ∈ M) (o : OrdSet L) (sub : W₀ ⊆ L)
    (h : DeterminedFrom M L L) : DeterminedFrom M L W₀ := by
  let R := fun x y => (x ∈ W₀ ∧ y = x) ∨ (x ∉ W₀ ∧ y = natZ 0)
  let F := filterPairs (prod L W₀) R
  have f : Def M (Params {L}) F := by
    have c : Expressible (fun (_ : Z) (v : Option (Option (Option Unit)) → Z) =>
        (v (some (some none)) ∈ v none ∧ v (some (some (some ()))) = v (some (some none))) ∨
        (v (some (some none)) ∉ v none ∧ v (some (some (some ()))) = v (some none))) := by firstOrder
    have z : Def M (Params {L}) (natZ 0) := parameter (natZ_mem m _) (.inl (isOrdinal_toZFSet _))
    exact Parameters.pairs m (own l) (omega_def m) (((Pred.of_code m c).fix (omega_def m)).fix z)
  apply onto_games m (own l) o (omega_def m) ⟨_,natZ_in_omega 0⟩ f _ h
  refine ⟨isFunc_iff.mpr ⟨sep_subset,?_,?_⟩,?_⟩
  · intro x y z a b
    rcases (pair_filterPairs.mp a).2 with a|a <;> rcases (pair_filterPairs.mp b).2 with b|b
    · exact a.2.trans b.2.symm
    · exact (b.1 a.1).elim
    · exact (a.1 b.1).elim
    exact a.2.trans b.2.symm
  · intro x i
    by_cases j : x ∈ W₀
    · exact ⟨x,j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,j⟩,.inl ⟨j,rfl⟩⟩⟩
    exact ⟨_,natZ_in_omega 0,pair_filterPairs.mpr
      ⟨pair_mem_prod.mpr ⟨i,natZ_in_omega _⟩,.inr ⟨j,rfl⟩⟩⟩
  exact fun x i => ⟨x,sub i,pair_filterPairs.mpr
    ⟨pair_mem_prod.mpr ⟨sub i,i⟩,.inl ⟨i,rfl⟩⟩⟩

end
end V3Reflection
