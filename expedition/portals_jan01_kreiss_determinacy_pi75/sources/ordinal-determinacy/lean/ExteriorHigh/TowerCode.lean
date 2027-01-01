import ExteriorHigh.Coherent
namespace UniversalDet.ExteriorHigh
noncomputable section
open ZFSet Search.Code Search.Code.Small Foundations Limit
variable {M W X A Y U V T H P R g : Z} {π : Z → Z}

open Descriptive Foundations.Tower Companion
variable {K L B I C F D O Q S Z' a b p q r i j k n o y z f x : Z} {χ μ : Ord} {ι : Type}
variable {μ' : List (Letter X) → Z}

def Chosen (M O X L x g : Z) :=
  ∀ i ∈ O, ∃ p ∈ M, IsFunc i X p ∧ (∀ z ∈ p, z ∈ x) ∧
    ∃ u ∈ M, pair p u ∈ L ∧ ∃ b ∈ u, pair i b ∈ g

def Satisfies (M O K C g : Z) :=
  ∃ y ∈ M, IsFunc O K y ∧ ∀ i ∈ O, ∃ b ∈ C, pair i b ∈ g ∧
    ∃ p ∈ b, IsFunc i K p ∧ ∀ z ∈ p, z ∈ y

def Founded (M O X K L x : Z) :=
  ∀ C ∈ M, ∀ g ∈ M, IsFunc O C g → Chosen M O X L x g → Satisfies M O K C g

def Represents (M O X K L A : Z) :=
  ∀ x ∈ M, IsFunc O X x → (Founded M O X K L x ↔ x ∈ A)

theorem represent_code : Expressible (fun M (v : Fin 5 → Z) =>
    Represents M (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  unfold Represents Founded Chosen Satisfies
  firstOrder

theorem cut_eq (x : Play (Letter X)) {i : ℕ} (f : IsFunc (natZ i) X p)
    (s : ∀ z ∈ p, z ∈ playZ x) : p = posZ (prefixAt x i) :=
  Match.agree f (Match.history x i) (isFunc_iff.mp (play_isFunc x)).2.1
    (fun _ h => s _ h) (history_sub x i)

theorem chosen_iff (m : ModelsZF M) (hx : X ∈ M) (hl : labels μ' ∈ M)
    (x : Play (Letter X)) (g : Play (Letter C)) :
    Chosen M omegaZ X (labels μ') (playZ x) (playZ g) ↔
      ∀ i, (g i).val ∈ μ' (prefixAt x i) := by
  constructor
  · intro a i
    obtain ⟨_,_,f,s,_,_,h,_,k,t⟩ := a _ (natZ_in_omega i)
    obtain rfl := cut_eq x f s
    obtain rfl := (label_at _).mp h
    obtain rfl := (at_nat _ _).mp t
    exact k
  intro h i hi
  obtain ⟨i,rfl⟩ := omegaZ_cases hi
  exact ⟨_,posZ_internal m hx _,Match.history x i,fun _ j => history_sub x i j,
    _,label_mem m hl _,(label_at _).mpr rfl,_,h i,(at_nat _ _).mpr rfl⟩

theorem satisfies_iff (g : Play (Letter C)) :
    Satisfies M omegaZ K C (playZ g) ↔
    ∃ v : Play (Letter K), playZ v ∈ M ∧ ∀ n, posZ (prefixAt v n) ∈ (g n).val := by
  constructor
  · rintro ⟨_,i,f,p⟩
    obtain ⟨v,rfl⟩ := isFunc_iff_play.mp f
    refine ⟨v,i,fun n => ?_⟩
    obtain ⟨_,_,b,_,h,t,s⟩ := p _ (natZ_in_omega n)
    obtain rfl := (at_nat _ _).mp b
    rwa [← cut_eq v t s]
  rintro ⟨v,i,h⟩
  refine ⟨_,i,play_isFunc _,?_⟩
  intro n l
  obtain ⟨n,rfl⟩ := omegaZ_cases l
  exact ⟨_,(g n).property,(at_nat _ _).mpr rfl,_,h n,Match.history v n,fun _ a => history_sub v n a⟩

theorem sequence_space (m : ModelsZF M) {g : ℕ → Z} (h : seqZ g ∈ M) :
    ∃ C ∈ M, ∀ i, g i ∈ C := by
  refine ⟨_,m.union _ (m.union _ h),fun i => ?_⟩
  exact mem_sUnion.mpr ⟨{natZ i,g i},mem_sUnion.mpr ⟨_,(seqZ_apply g i _).mpr rfl,
    by simp [pair]⟩,mem_pair.mpr (.inr rfl)⟩

theorem founded_iff (m : ModelsZF M) (hx : X ∈ M) (hl : labels μ' ∈ M)
    (x : Play (Letter X)) :
    Founded M omegaZ X K (labels μ') (playZ x) ↔
      WellFoundedTower M K (fun i => μ' (prefixAt x i)) := by
  constructor
  · intro h g hg s
    obtain ⟨C,i,t⟩ := sequence_space m hg
    let v : Play (Letter C) := fun n => ⟨_,t n⟩
    exact (satisfies_iff v).mp (h _ i _ hg (play_isFunc v) ((chosen_iff m hx hl x v).mpr s))
  intro h C _ g i f p
  obtain ⟨g,rfl⟩ := isFunc_iff_play.mp f
  exact (satisfies_iff g).mpr (h (fun n => (g n).val) i ((chosen_iff m hx hl x g).mp p))

theorem represents_iff (m : ModelsZF M) (hx : X ∈ M) (hl : labels μ' ∈ M) :
    Represents M omegaZ X K (labels μ') A ↔
    ∀ x : Play (Letter X), playZ x ∈ M →
      (WellFoundedTower M K (fun i => μ' (prefixAt x i)) ↔ playZ x ∈ A) := by
  constructor
  · exact fun h x i => (founded_iff m hx hl x).symm.trans (h _ i (play_isFunc x))
  intro h x i f
  obtain ⟨x,rfl⟩ := isFunc_iff_play.mp f
  exact (founded_iff m hx hl x).trans (h x i)

end
end UniversalDet.ExteriorHigh
