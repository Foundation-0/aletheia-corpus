import V3Reflection.Games
import Continuum.LabelChoice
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

theorem plain (h : OD M A) : Def M (Params {x}) A :=
  (od_iff.mp h).enlarge fun _ e => .inl e

theorem omega_def (m : ModelsZF M) : Def M (Params {x}) W₀ :=
  parameter m.omega_mem (.inl (isOrdinal_toZFSet _))

theorem words_def (m : ModelsZF M) (d : Def M (Params {x}) K) :
    Def M (Params {x}) (sequences M K) := by
  have w : Def M (Params {x}) W₀ := omega_def m
  have s : sequences M K ⊆ space M (prod W₀ K) := fun _ h =>
    in_space.mpr ⟨(word.mp h).2.1,(word.mp h).1⟩
  let e := fun (_ : Z) (v : Option (Fin 2) → Z) => IsFunc (v (some 0)) (v (some 1)) (v none)
  have q : Expressible e := by unfold e; firstOrder
  apply Def.subsets m ((w.product d m).power m) s q ![W₀,K]
  · intro j; fin_cases j; exact w;exact d
  exact fun z h => ⟨fun i => word.mpr ⟨h,i⟩,fun i => (word.mp i).2⟩

theorem reals_def (m : ModelsZF M) : Def M (Params {x}) (reals M) :=
  words_def m (omega_def m)

theorem unparam (m : ModelsZF M) (h : Def M (Params {∅}) A) : OD M A := by
  apply od_iff.mpr
  apply h.compose
  rintro _ a (b|d)
  · exact parameter a b
  obtain rfl := mem_singleton.mp d
  exact parameter m.empty (by simp)

def From (M x y : Z) := ∃ T ∈ M, x ∈ T ∧ (∀ v ∈ T, v = x) ∧ Parameters.Rep M T y

theorem from_code (x y : ι) : Expressible (fun M v => From M (v x) (v y)) := by
  unfold From
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj (by firstOrder)
  apply Parameters.rep_code

theorem from_iff (m : ModelsZF M) (i : x ∈ M) (j : y ∈ M) :
    From M x y ↔ Def M (Params {x}) y := by
  constructor
  · rintro ⟨T,_,a,b,c⟩
    have e : T = {x} := ZFSet.ext fun _ => (by
      rw [mem_singleton]; exact ⟨b _,fun h => h.symm ▸ a⟩)
    rw [e] at c
    exact Parameters.sound m j c
  exact fun d => ⟨_,m.sing i,mem_singleton.mpr rfl,fun _ h => mem_singleton.mp h,
    Parameters.complete m d⟩

def Only (M q F : Z) :=
  ∃ x ∈ M, ∃ Y ∈ M, q = pair x Y ∧ ∃ y ∈ Y, pair x y ∈ F ∧ ∀ z ∈ M, pair x z ∈ F → z = y

def First (M x Y y : Z) := y ∈ Y ∧ ∃ q ∈ M, q = pair x Y ∧
  ∃ F ∈ M, Referee.Chosen Only M q F ∧ pair x y ∈ F

theorem only_code (q f : ι) : Expressible (fun M v => Only M (v q) (v f)) := by
  unfold Only; firstOrder

theorem first_code (x y z : ι) : Expressible (fun M v => First M (v x) (v y) (v z)) := by
  unfold First
  apply Expressible.conj (by firstOrder)
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Expressible.bound
  exact (Referee.chosen_code Only (@only_code) _ _).conj (by firstOrder)

theorem first_exists (m : ModelsZF M) (i : x ∈ M) (j : Y ∈ M)
    (h : y ∈ Y) (u : Def M (Params {x}) y) : ∃ z, First M x Y z := by
  obtain ⟨D,d,r⟩ := single_rule m u
  have k := m.pair _ i _ u.1
  have a := rank_def m (m.rankOrdinal k)
  have f := Parameters.pairs m a a d
  have g : x ∈ rankIn M ({x,y} : Z).rank := rankIn_iff.mpr
    ⟨i,rank_lt_of_mem (show x ∈ ({x,y} : Z) by simp)⟩
  have w : y ∈ rankIn M ({x,y} : Z).rank := rankIn_iff.mpr
    ⟨u.1,rank_lt_of_mem (show y ∈ ({x,y} : Z) by simp)⟩
  have e : ∃ F, OD M F ∧ Only M (pair x Y) F :=
    ⟨_,od_iff.mpr f,_,i,_,j,rfl,_,h,
      pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨g,w⟩,(r y u.1).mpr rfl⟩,
      fun _ z p => (r _ z).mp (pair_filterPairs.mp p).2⟩
  obtain ⟨F,b,t⟩ := Referee.chosen_exists Only m e
  obtain ⟨_,_,_,_,q,_,p,c,_⟩ := t.1
  obtain ⟨rfl,rfl⟩ := pair_inj.mp q
  exact ⟨_,p,_,m.ordered i j,rfl,_,b,t,c⟩

theorem first_unique (m : ModelsZF M) (h : Y ∈ M) (p : First M x Y y) (q : First M x Y z) :
    y = z := by
  obtain ⟨a,_,_,rfl,_,i,c,b⟩ := p
  obtain ⟨d,_,_,rfl,_,j,e,f⟩ := q
  obtain rfl := Referee.chosen_unique Only m i j c e
  obtain ⟨_,_,_,_,g,_,_,_,r⟩ := c.1
  obtain ⟨rfl,rfl⟩ := pair_inj.mp g
  exact (r _ (m.trans _ h a) b).trans (r _ (m.trans _ h d) f).symm

theorem first_narrow (m : ModelsZF M) (i : x ∈ M) (j : A ∈ M)
    (s : A ⊆ Y) (p : First M x Y y) (a : y ∈ A) : First M x A y := by
  obtain ⟨_,_,_,rfl,F,l,⟨u,K,k,b,r,t,n,e⟩,g⟩ := p
  obtain ⟨_,_,_,v,h,_,_,_,d⟩ := u
  obtain ⟨rfl,rfl⟩ := pair_inj.mp h
  have z := d _ (m.trans _ j a) g
  have sub {G : Z} (c : Only M (pair x A) G) : Only M (pair x Y) G := by
    obtain ⟨_,_,_,_,h,_,q,f,r⟩ := c
    obtain ⟨rfl,rfl⟩ := pair_inj.mp h
    exact ⟨_,i,_,v,rfl,_,s q,f,r⟩
  refine ⟨a,_,m.ordered i j,rfl,_,l,⟨⟨_,i,_,j,rfl,_,a,g,fun _ w u =>
    (d _ w u).trans z.symm⟩,_,k,?_,_,t,n,?_⟩,g⟩
  · rintro L w ⟨_,q,_,f,r,c⟩
    exact b L w ⟨_,q,_,f,r,sub c⟩
  rintro _ w ⟨_,f,r,c⟩
  exact e _ w ⟨_,f,r,sub c⟩

end
end V3Reflection
