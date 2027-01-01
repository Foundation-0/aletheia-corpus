import V3Reflection.Family
import ExteriorHigh.Winner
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

open CanonicalContinuum.OwnMoves CanonicalContinuum.Obstruction

/-- Choose from an arbitrary external parameter-definable family using one
parametrically definable candidate. Membership of Y in HOD(x) is unnecessary. -/
theorem pick_def (m : ModelsZF M) (i : x ∈ M) (j : Y ∈ M)
    (h : y ∈ Y) (u : Def M (Params {x}) y) : ∃ z, Pick M x Y z := by
  obtain ⟨D,d,r⟩ := single_rule m u
  have k := m.pair _ i _ u.1
  have a := rank_def m (m.rankOrdinal k)
  have f := Parameters.pairs m a a d
  have g : x ∈ rankIn M ({x,y} : Z).rank := rankIn_iff.mpr
    ⟨i,rank_lt_of_mem (show x ∈ ({x,y} : Z) by simp)⟩
  have w : y ∈ rankIn M ({x,y} : Z).rank := rankIn_iff.mpr
    ⟨u.1,rank_lt_of_mem (show y ∈ ({x,y} : Z) by simp)⟩
  have e : ∃ F, OD M F ∧ Chooser M (pair x Y) F :=
    ⟨_,od_iff.mpr f,_,i,_,j,rfl,_,h,
      pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨g,w⟩,(r y u.1).mpr rfl⟩,
      fun _ z p => (r _ (m.trans _ j z)).mp (pair_filterPairs.mp p).2⟩
  obtain ⟨F,b,t⟩ := Referee.chosen_exists Chooser m e
  obtain ⟨_,_,_,_,q,_,p,c,_⟩ := t.1
  obtain ⟨rfl,rfl⟩ := pair_inj.mp q
  exact ⟨_,p,_,m.ordered i j,rfl,_,b,t,c⟩

/-- Uniform relativization to the proper class inside the represented world. -/
theorem relative {τ : Type} (φ : Form ι) (i : τ) (f : ι → τ) :
    Expressible (fun M v => Holds (M.sep (InH M (v i))) φ (v ∘ f)) := by
  induction φ generalizing τ with
  | eq a b => exact Expressible.eq (f a) (f b)
  | mem a b => exact Expressible.member (f a) (f b)
  | pred a =>
    exact Block.change (Expressible.eq (f a) (f a)).neg
      (fun _ _ => ⟨fun h => (h rfl).elim,fun h => False.elim h⟩)
  | neg _ ih => exact (ih i f).neg
  | conj _ _ ih jh => exact (ih i f).conj (jh i f)
  | @ex α ψ ih =>
    let g := fun j : Option α => Option.map f j
    have r : Expressible (fun M v => ∃ x ∈ M, InH M (v i) x ∧
        Holds (M.sep (InH M (v i))) ψ (bindVar x v ∘ g)) := by
      apply Expressible.bound
      apply Expressible.conj (inH_code (some i) none)
      apply Block.change (ih (some i) g)
      intro W v
      rw [show bindVar (v none) (v ∘ some) = v from funext fun j => by cases j <;> rfl]
      rfl
    apply Block.change r
    intro W v
    have eq (x) : bindVar x v ∘ g = bindVar x (v ∘ f) :=
      funext fun j => by cases j <;> rfl
    constructor
    · rintro ⟨x,h,u,w⟩
      exact ⟨x,mem_sep.mpr ⟨h,u⟩,eq x ▸ w⟩
    rintro ⟨x,h,u⟩
    exact ⟨x,(mem_sep.mp h).1,(mem_sep.mp h).2,(eq x).symm ▸ u⟩

def winsForm : Form (Fin 4) := Classical.choose ExteriorHigh.win_code

def Recognizes (M w o x A : Z) :=
  Holds (M.sep (InH M x)) winsForm ![w,o,w,A]

theorem recognizes_code (w o x a : ι) :
    Expressible (fun M v => Recognizes M (v w) (v o) (v x) (v a)) := by
  apply Block.change (relative winsForm x ![w,o,w,a])
  intro N v
  unfold Recognizes
  rw [show v ∘ ![w,o,w,a] = ![v w,v o,v w,v a] by funext j; fin_cases j <;> rfl]

theorem recognizes_iff (m : ModelsZF M) (i : x ∈ M) (h : A ∈ T₀) :
    Recognizes M W₀ (natZ 0) x A ↔ WinnerIn T₀ W₀ A := by
  have t := fixedZF m i
  have e : M.sep (InH M x) = T₀ := by
    ext y
    rw [mem_sep,inH m i]
    exact ⟨And.right,fun a => ⟨Parameters.sub a,a⟩⟩
  unfold Recognizes
  rw [e,← ExteriorHigh.win_iff t t.omega_mem]
  have a := Classical.choose_spec ExteriorHigh.win_code _ t.trans (fun _ => False)
    ![W₀,natZ 0,W₀,A] (by
      intro j; fin_cases j; exact t.omega_mem; exact natZ_mem t 0; exact t.omega_mem; exact h)
  exact a

def Eligible (M Y A : Z) :=
  (∀ u ∈ A, u ∈ Y) ∧ ∃ T ∈ M, Y ∈ T ∧ (∀ v ∈ T, v = Y) ∧ Parameters.Rep M T A

theorem eligible_code (y a : ι) : Expressible (fun M v => Eligible M (v y) (v a)) := by
  unfold Eligible
  apply Expressible.conj (by firstOrder)
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj (by firstOrder)
  apply Parameters.rep_code

theorem eligible_iff (m : ModelsZF M) (y : Y ∈ M) (a : A ∈ M) :
    Eligible M Y A ↔ A ∈ family M Y := by
  rw [family_iff]
  constructor
  · rintro ⟨s,T,_,j,q,k⟩
    have e : T = {Y} := by
      ext z
      rw [mem_singleton]
      exact ⟨q z,fun h => h.symm ▸ j⟩
    rw [e] at k
    exact ⟨fun _ => s _,Parameters.sound m a k⟩
  exact fun h => ⟨fun _ l => h.1 l,_,m.sing y,mem_singleton.mpr rfl,fun _ j =>
    mem_singleton.mp j,Parameters.complete m h.2⟩

def Fails (M R A : Z) :=
  Eligible M R A ∧ ∃ w ∈ M, Seed.Omega w ∧ ∃ o ∈ M, o = natZ 0 ∧ ∃ y ∈ M,
    HasRows M w y R ∧ ¬ Recognizes M w o y A

theorem fails_code (r a : ι) : Expressible (fun M v => Fails M (v r) (v a)) := by
  unfold Fails
  apply Expressible.conj (eligible_code _ _)
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bound
  apply Expressible.conj (Referee.number_code 0 _)
  apply Expressible.bound
  exact (hasRows_code _ _ _).conj (recognizes_code _ _ _ _).neg

theorem fails_iff (m : ModelsZF M) (i : x ∈ reals M) (a : A ∈ M) :
    Fails M (rows M x) A ↔ A ∈ family M (rows M x) ∧ ¬ WinnerIn T₀ W₀ A := by
  have v := (word.mp i).1
  have r := Parameters.sub (rows_mem m v)
  rw [Fails,eligible_iff m r a]
  apply and_congr_right
  intro g
  have d := family_sub m v (rows_mem m v) g
  constructor
  · rintro ⟨w,_,l,_,_,rfl,y,j,q,p⟩
    obtain rfl := Seed.omega_iff.mp l
    obtain ⟨k,e⟩ := (hasRows m j r).mp q
    have z := same m i k e
    rw [z] at d ⊢
    exact fun h => p ((recognizes_iff m j d).mpr h)
  exact fun h => ⟨_,m.omega_mem,Seed.omega_iff.mpr rfl,_,natZ_mem m 0,rfl,x,v,
    (hasRows m v r).mpr ⟨i,rfl⟩,fun b => h ((recognizes_iff m v d).mp b)⟩

end
end V3Reflection
