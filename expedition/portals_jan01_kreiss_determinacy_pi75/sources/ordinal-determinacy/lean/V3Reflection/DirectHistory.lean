import V3Reflection.DirectSet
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

open Classical
local notation "O" => natZ 0
local notation "E₂" => rounds Seat.first
local notation "O₂" => rounds Seat.second
variable {F₁ : Strategy (Letter K)} {z : Play (Letter K)}

def readAt (w K R S o p i a : Z) :=
  ∃ j ∈ w, (pair j i ∈ R ∧ (pair j a ∈ p ∨ (a = o ∧ ¬ ∃ b ∈ K, pair j b ∈ p))) ∨
    (pair j i ∈ S ∧ a = j)

def pad (l : List (Letter K)) (n : ℕ) := l.getD n (letter s 0)

theorem readAt_iff (l : List (Letter K)) (i : ℕ) (a : Z) :
    readAt W₀ K E₂ O₂ O (posZ l) (natZ i) a ↔ (enum s (pad s l) i).val = a := by
  have e (j) :
      (pair (natZ j) a ∈ posZ l ∨ (a = O ∧ ¬ ∃ b ∈ K, pair (natZ j) b ∈ posZ l)) ↔
        (pad s l j).val = a := by
    unfold pad
    rw [List.getD_eq_getElem?_getD,List.getD_getElem?,posZ_iff]
    by_cases h : j < l.length
    · have u : ∃ b ∈ K, pair (natZ j) b ∈ posZ l := ⟨_,l[j].property,posZ_at l j h⟩
      simp [h,u,eq_comm]
    have u : ¬ ∃ b ∈ K, pair (natZ j) b ∈ posZ l := by
      rintro ⟨b,_,q⟩
      exact h ((posZ_iff _ _ _).mp q).choose
    simp [h,u,letter,eq_comm]
  constructor
  · rintro ⟨j,b,h⟩
    obtain ⟨j,rfl⟩ := omegaZ_cases b
    rcases h with ⟨p,t⟩|⟨p,t⟩
    · obtain rfl := natZ_inj.mp ((rounds_at .first _ _).mp p)
      rw [enum,playerIndex,even]
      exact (e _).mp t
    obtain rfl := natZ_inj.mp ((rounds_at .second _ _).mp p)
    rw [enum,playerIndex,odd]
    exact t.symm
  intro h
  rcases Nat.even_or_odd i with ⟨n,h₁⟩|⟨n,h₁⟩
  · rw [← two_mul] at h₁
    subst i
    rw [enum,even] at h
    exact ⟨_,natZ_in_omega n,.inl ⟨(rounds_at .first n _).mpr rfl,(e n).mpr h⟩⟩
  subst i
  rw [enum,odd] at h
  exact ⟨_,natZ_in_omega n,.inr ⟨(rounds_at .second n _).mpr rfl,h.symm⟩⟩

theorem digits_of (l : Pos) : ∃ t : List ℕ, t.map digit = l := by
  refine ⟨l.map Stronger.Cone.val,?_⟩
  rw [List.map_map]
  have e : digit ∘ Stronger.Cone.val = id := funext fun i => Subtype.ext (val_spec i)
  rw [e,List.map_id]

def rewriteList (w K R S o p l t : Z) :=
  ∃ n ∈ w, IsFunc n w l ∧ IsFunc n K t ∧
    ∀ j ∈ n, ∀ i ∈ w, pair j i ∈ l →
      ∃ a ∈ K, pair j a ∈ t ∧ readAt w K R S o p i a

theorem rewrite_iff (p : List (Letter K)) (l : List ℕ) :
    rewriteList W₀ K E₂ O₂ O (posZ p) (posZ (l.map digit)) t ↔
      t = posZ (l.map (enum s (pad s p))) := by
  constructor
  · rintro ⟨n,b,h,k,u⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases b
    obtain ⟨q,a,f⟩ := posZ_onto h
    obtain rfl := posZ_injective f
    rw [List.length_map] at a
    obtain ⟨q,g,rfl⟩ := posZ_onto k
    refine congrArg posZ (List.ext_getElem (by simp [a,g]) ?_)
    intro i j r
    have c : i < l.length := by omega
    have v := posZ_at (l.map digit) i (by simpa using c)
    rw [List.getElem_map] at v
    obtain ⟨b,_,w,h⟩ := u _ (natZ_lt.mpr (by omega : i < n)) _ (natZ_in_omega l[i]) v
    obtain rfl := (readAt_iff s p _ _).mp h
    rw [List.getElem_map]
    exact Subtype.ext (isFunc_unique k (posZ_at _ _ j) w)
  rintro rfl
  have i := posZ_isFunc (l.map digit)
  have t := posZ_isFunc (l.map (enum s (pad s p)))
  rw [List.length_map] at i t
  refine ⟨_,natZ_in_omega l.length,i,t,?_⟩
  intro j h v _ b
  obtain ⟨j,z,rfl⟩ := natZ_cases h
  obtain ⟨_,rfl⟩ := (posZ_iff _ _ _).mp b
  rw [List.getElem_map]
  refine ⟨_,(enum s (pad s p) l[j]).property,?_,(readAt_iff s _ _ _).mpr rfl⟩
  exact (posZ_iff _ _ _).mpr ⟨by simpa using z,by rw [List.getElem_map]⟩

def answer (w K R S o P Q H F p a i : Z) :=
  (a = o ∧ ¬ ∃ l ∈ P, pair l i ∈ H) ∨
  ∃ l ∈ P, pair l i ∈ H ∧ ∃ t ∈ Q, rewriteList w K R S o p l t ∧ pair t a ∈ F

def call (F : Strategy (Letter K)) (p : List (Letter K)) (i : ℕ) : Letter K :=
  if h : ∃ l, d l = i then F (h.choose.map (enum s (pad s p))) else letter s 0

theorem call_at (F : Strategy (Letter K)) (p : List (Letter K)) (l : List ℕ) :
    call s F p (d l) = F (l.map (enum s (pad s p))) := by
  have h : ∃ t, d t = d l := ⟨_,rfl⟩
  rw [call,dite_eq_left h,d_injective h.choose_spec]

theorem answer_iff (m : ModelsZF M) (k : K ∈ M) (F : Strategy (Letter K))
    (p : List (Letter K)) (i : ℕ) (a : Z) :
    answer W₀ K E₂ O₂ O (Positions M W₀) (Positions M K) (Book M) (strategyZ F)
      (posZ p) a (natZ i) ↔ (call s F p i).val = a := by
  have b : (∃ l ∈ Positions M W₀, pair l (natZ i) ∈ Book M) ↔ ∃ l, d l = i := by
    constructor
    · rintro ⟨l,j,t⟩
      obtain ⟨l,rfl⟩ := as_list j
      obtain ⟨l,rfl⟩ := digits_of l
      exact ⟨l,natZ_inj.mp ((book_pair m _).mp t)⟩
    rintro ⟨l,rfl⟩
    exact ⟨_,position m m.omega_mem (l.map digit),(book_pair m _).mpr rfl⟩
  rw [answer,b]
  constructor
  · rintro (⟨rfl,v⟩|⟨l,j,t,u,_,g,h⟩)
    · rw [call,dite_eq_right v];rfl
    obtain ⟨l,rfl⟩ := as_list j
    obtain ⟨l,rfl⟩ := digits_of l
    obtain rfl := (rewrite_iff s p l).mp g
    rw [← show d l = i from natZ_inj.mp ((book_pair m _).mp t),call_at]
    exact (strategyZ_at F _ _).mp h
  intro h
  by_cases v : ∃ l, d l = i
  · obtain ⟨l,rfl⟩ := v
    rw [call_at] at h
    exact .inr ⟨_,position m m.omega_mem (l.map digit),(book_pair m _).mpr rfl,
      _,position m k _,(rewrite_iff s _ _).mpr rfl,(strategyZ_at F _ _).mpr h⟩
  rw [call,dite_eq_right v] at h
  exact .inl ⟨h.symm,v⟩
end Direct

end
end V3Reflection
