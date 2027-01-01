import V3Reflection.Direct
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

namespace Direct
open UniversalDet.Stronger.Cone UniversalDet.Boundary
variable {f g h : ℕ → ℕ}

open CanonicalContinuum.Arithmetic CanonicalContinuum.Collapse
variable {x y : Play (Letter K)} (s : W₀ ⊆ K)

def zeroStream : Stream := fun _ => digit 0
def ii (f : ℕ → ℕ) : Stream := digit ∘ f
def programs (M : Z) := lower M (playZ zeroStream)

theorem zero_in (m : ModelsZF M) : playZ zeroStream ∈ reals M :=
  (real_ideal m).constant 0

theorem recursive {y' : Z} (m : ModelsZF M) :
    y' ∈ programs M ↔ ∃ f : ℕ → ℕ, Computable f ∧ playZ (ii f) = y' := by
  rw [programs,lower_iff m (zero_in m)]
  constructor
  · rintro ⟨p,q,e,rfl,h⟩
    obtain rfl := playZ_injective e
    have c := TuringReducible.partrec_of_const (s := Part.some (Stronger.Cone.val (digit 0))) h
    refine ⟨fun i => Stronger.Cone.val (q i),c,congrArg playZ (funext fun i => Subtype.ext ?_)⟩
    exact val_spec _
  rintro ⟨f,d,rfl⟩
  refine ⟨zeroStream,ii f,rfl,rfl,?_⟩
  have e : oracle (ii f) = (f : ℕ →. ℕ) := by funext n; simp [oracle,ii]
  rw [e]
  exact Partrec.recursiveIn d

theorem programs_in (m : ModelsZF M) : programs M ∈ M := lower_mem m (zero_in m)

theorem abstracted (m : ModelsZF M) (d : ModelsZF D) : programs M = programs D :=
  lower_same m d (zero_in m) (zero_in d)

theorem thread (m : ModelsZF M) (c : Computable f) : playZ (ii f) ∈ M :=
  m.trans _ (programs_in m) ((recursive m).mpr ⟨_,c,rfl⟩)

theorem named (m : ModelsZF M) : playZ (letter s) ∈ M := by
  suffices h : playZ (letter s) = graphOn W₀ id from h.symm ▸ graph_mem (q := id) m m.omega_mem (by model)
  ext z
  rw [playZ,seqZ,mem_range,mem_graphOn]
  exact ⟨fun ⟨n,e⟩ => ⟨_,natZ_in_omega n,e.symm⟩,by
    rintro ⟨a,h,rfl⟩;obtain ⟨n,rfl⟩ := omegaZ_cases h;exact ⟨n,rfl⟩⟩

theorem woven (m : ModelsZF M) (k : K ∈ M) (a : playZ x ∈ M) (b : playZ y ∈ M) :
    playZ (alternate x y) ∈ M := by
  let P := fun (_ : Z) (v : Option (Fin 6) → Z) =>
    ∃ i ∈ v (some 0), ∃ j ∈ v (some 0), ∃ t ∈ v (some 1), v none = pair i t ∧
      ((pair j i ∈ v (some 2) ∧ pair j t ∈ v (some 4)) ∨
       (pair j i ∈ v (some 3) ∧ pair j t ∈ v (some 5)))
  let V := ![W₀,K,rounds Seat.first,rounds Seat.second,playZ x,playZ y]
  have h : Expressible P := by unfold P;firstOrder
  have d : InModel M V := by
    intro i;fin_cases i;exact m.omega_mem;exact k;exact rounds_mem m _;exact rounds_mem m _;exact a;exact b
  suffices e : playZ (alternate x y) = (prod W₀ K).sep fun z => P M (bindVar z V) by
    rw [e];exact h.sep m (m.product m.omega_mem k) V d
  ext z
  rw [mem_sep]
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := mem_range.mp h
    refine ⟨(play_isFunc (alternate x y)).1 h,_,natZ_in_omega n,_,natZ_in_omega (n/2),
      _,(alternate x y n).property,rfl,?_⟩
    rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with e|e
    · exact .inl ⟨(rounds_at .first _ _).mpr (congrArg natZ e.symm),
        (at_nat _ _).mpr (congrArg Subtype.val (by rw [← even x y (n/2),← e]))⟩
    exact .inr ⟨(rounds_at .second _ _).mpr (congrArg natZ e.symm),
      (at_nat _ _).mpr (congrArg Subtype.val (by rw [← odd x y (n/2),← e]))⟩
  rintro ⟨_,i,_,j,g,t,_,e,q⟩
  change z = pair i t at e
  obtain ⟨j,rfl⟩ := omegaZ_cases (show j ∈ W₀ from g)
  rcases q with ⟨v,h⟩|⟨v,h⟩
  · obtain rfl := (rounds_at .first _ _).mp v
    rw [e,at_nat,playerIndex,even]
    exact (at_nat _ _).mp h
  obtain rfl := (rounds_at .second _ _).mp v
  rw [e,at_nat,playerIndex,odd]
  exact (at_nat _ _).mp h

def eval (E A : Z) := graphOn W₀ fun i => ev E (ev A i)

theorem eval_fn (m : ModelsZF M) (u : E ∈ M) : Fn M (eval E) := by
  have w := m.omega_mem
  have z := m.empty
  unfold eval
  model

theorem value {x : Play (Letter K)} (n : ℕ) : ev (playZ x) (natZ n) = (x n).val :=
  ev_eq (isFunc_unique (play_isFunc x)) ((at_nat _ _).mpr rfl)

theorem evaluated (x : Play (Letter K)) (f : ℕ → ℕ) :
    eval (playZ x) (playZ (ii f)) = playZ (x ∘ f) := by
  ext z
  rw [eval,mem_graphOn]
  constructor
  · rintro ⟨i,a,rfl⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases a
    rw [value]
    change pair _ (ev (playZ x) (natZ (f n))) ∈ _
    rw [value]
    exact (at_nat _ _).mpr rfl
  intro h
  obtain ⟨n,rfl⟩ := mem_range.mp h
  refine ⟨_,natZ_in_omega n,?_⟩
  rw [value]
  change _ = pair _ (ev (playZ x) (natZ (f n)))
  rw [value];rfl

theorem internal_image (m : ModelsZF M) :
    words s x = im (programs M) (eval (playZ (enum s x))) := by
  ext z
  rw [word_eq,im_iff]
  constructor
  · rintro ⟨f,c,rfl⟩
    exact ⟨_,(recursive m).mpr ⟨f,c,rfl⟩,evaluated _ _⟩
  rintro ⟨u,i,rfl⟩
  obtain ⟨f,c,rfl⟩ := (recursive m).mp i
  exact ⟨f,c,(evaluated _ _).symm⟩

theorem enum_in (m : ModelsZF M) (k : K ∈ M) (a : playZ x ∈ M) :
    playZ (enum s x) ∈ M := woven m k a (named s m)

theorem words_in (m : ModelsZF M) (k : K ∈ M) (a : playZ x ∈ M) :
    words s x ∈ M := by
  rw [internal_image s m]
  exact im_mem m (programs_in m) (eval_fn m (enum_in s m k a))

theorem list_upper (m : ModelsZF M) (k : K ∈ M) (a : playZ x ∈ M) :
    Lists M W₀ (words s x) := by
  apply (list_lower m (zero_in m)).chain _ m m.omega_mem (programs_in m) (words_in s m k a)
  refine ⟨_,graph_mem (q := eval (playZ (enum s x))) m (programs_in m)
    (eval_fn m (enum_in s m k a)),?_,?_⟩
  · exact fun _ _ _ p q => (pair_graphOn.mp p).2.trans (pair_graphOn.mp q).2.symm
  rw [internal_image s m]
  intro z h
  obtain ⟨u,i,rfl⟩ := im_iff.mp h
  exact ⟨_,i,pair_graphOn.mpr ⟨i,rfl⟩⟩

theorem list_down (m : ModelsZF M) (k : K ∈ M) (a : playZ x ∈ M) :
    Lists M (words s x) W₀ := by
  have z := natZ_mem m 0
  have e := m.empty
  have f : Fn M (fun p => ev p (natZ 0)) := by model
  refine ⟨_,graph_mem (q := fun p => ev p (natZ 0)) m (words_in s m k a) f,?_,?_⟩
  · exact fun _ _ _ p q => (pair_graphOn.mp p).2.trans (pair_graphOn.mp q).2.symm
  intro t i
  obtain ⟨n,rfl⟩ := omegaZ_cases i
  have h := every_number s x n
  exact ⟨_,h,pair_graphOn.mpr ⟨h,(value (x := fun _ => letter s n) 0).symm⟩⟩

theorem countably_infinite (m : ModelsZFC M) (k : K ∈ M) (a : playZ x ∈ M) :
    EqualSize M W₀ (words s x) := by
  have u := words_in s m.1 k a
  have h : Size M (words s x) Ω₀ := by
    refine ⟨m.1.omega_mem,list_upper s m.1 k a,?_⟩
    intro β b c
    have v := Branches.omega_card m.1
    exact (c.chain (list_down s m.1 k a) m.1
      (m.1.trans _ v.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr b)) u v.1).contra m.1 v b
  exact h.bijection m u ⟨_,includes s x⟩

theorem in_fixed (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal) (a : playZ x ∈ M) :
    words s x ∈ Fixed M (playZ x) ∧ EqualSize (Fixed M (playZ x)) W₀ (words s x) ∧
    Interleaves (words s x) := by
  have t := fixedZFC m a
  have i := Parameters.ord_mem (T := {playZ x}) m k o
  have j := (graph_iff m a k o (play_isFunc x)).mpr (own a)
  exact ⟨words_in s t.1 i j,countably_infinite s t i j,interleaves s⟩
end Direct

end
end V3Reflection
