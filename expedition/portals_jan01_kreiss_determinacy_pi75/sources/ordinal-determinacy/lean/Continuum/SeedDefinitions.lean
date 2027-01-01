import Continuum.ListWorldZF
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}

def Params (T x : Z) := x.IsOrdinal ∨ x ∈ T

theorem stage_def (m : ModelsZF M) (a : Def M (Params T) B) (l : A₀ ∈ M) :
    Def M (Params T) (Construct.stage B ∅ α) := by
  have u := (Construct.stage_value m a.1 m.empty l).1
  apply Def.by_unique m u
    (Construct.layer_code (some (0 : Fin 3)) (some 1) (some 2) none) ![B,∅,A₀]
  · intro i; fin_cases i
    · exact a
    · exact parameter m.empty (.inl (by simp))
    exact parameter l (.inl (isOrdinal_toZFSet _))
  exact fun _ h => Construct.layer_iff m a.1 m.empty l h

theorem definable (m : ModelsZF M) (d : Def M π B)
    (h : Construct.Definable B ∅ X) (p : ∀ x ∈ B, Def M π x) : Def M π X := by
  obtain ⟨s,_,φ,v,t,u⟩ := h
  have f := (Definition.relativize (m.trans _ d.1) d.members φ).constants (fun i => p _ (t i))
  apply Class.capture m _ d.1 s
  apply (Pred.conj d.members f).change
  intro w _
  have k (x) (i : x ∈ B) : x ∈ X ↔ Holds B φ (bindVar x v) := by
    have r : (fun y : Z => y ∈ (∅ : Z)) = fun _ => False := by funext y; simp
    rw [u _ i,r]
    rfl
  exact ⟨fun i => (k _ i.1).mpr i.2,fun i => ⟨s i,(k _ (s i)).mp i⟩⟩

theorem by_stages (m : ModelsZF M) (b : Def M (Params T) B)
    (h : ∀ x ∈ B, Def M (Params T) x) (l : A₀ ∈ M)
    (i : x ∈ Construct.stage B ∅ α) : Def M (Params T) x := by
  induction α using WellFoundedLT.induction generalizing x with
  | ind α ih =>
    rcases Construct.mem_stage.mp i with v|⟨β,a,y⟩
    · exact h _ v
    have k := m.trans _ l (Ordinal.toZFSet_mem_toZFSet_iff.mpr a)
    exact definable m (stage_def m b k) y (fun _ j => ih β a k j)

theorem unordered_def (m : ModelsZF M) (x' : Def M π x) (y' : Def M π y) :
    Def M π ({x,y} : Z) := by
  have t : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    v none = v (some 0) ∨ v none = v (some 1)) := by firstOrder
  exact Def.by_members m (m.pair _ x'.1 _ y'.1) t ![x,y]
    (by intro i; fin_cases i; exact x'; exact y') (fun _ _ => mem_pair.symm)

def constants (X Y : Z) := insert (base X Y) (insert X (insert Y (X ∪ Y)))

theorem constants_mem (m : ModelsZF M) (x : X ∈ M) (y : Y ∈ M) : constants X Y ∈ M :=
  m.adjoin (base_mem m x y) (m.adjoin x (m.adjoin y (m.un x y)))

theorem seed_defs (m : ModelsZF M) (l : I ∈ M) (o : I.IsOrdinal) (a : X ∈ M)
    (u : Y ∈ M) (e : Y = lists V I X) (j : z ∈ base X Y) :
    Def M (Params (constants X Y)) z := by
  have small (i) (x : i ∈ I) : Def M (Params (constants X Y)) i :=
    parameter (m.trans _ l x) (.inl (o.mem x))
  have item (v) (x : v ∈ X) : Def M (Params (constants X Y)) v :=
    parameter (m.trans _ a x) (.inr (by simp [constants,x]))
  have f (p) (k : p ∈ Y) : IsFunc I X p := (lists_iff.mp (e ▸ k)).2
  rcases in_base.mp j with rfl|rfl|p|p|⟨p,k,b⟩|⟨p,k,y,b,t⟩|⟨p,k,y,b,t,g,h⟩
  · exact parameter a (.inr (by simp [constants]))
  · exact parameter u (.inr (by simp [constants]))
  · exact item _ p
  · exact parameter (m.trans _ u p) (.inr (by simp [constants,p]))
  · obtain ⟨i,r,x,q,rfl⟩ := mem_prod.mp ((f p k).1 b)
    exact pair_def m (small i r) (item x q)
  · obtain ⟨i,r,x,q,rfl⟩ := mem_prod.mp ((f p k).1 b)
    rcases mem_pair.mp t with rfl|rfl
    · simpa using unordered_def m (small i r) (small i r)
    exact unordered_def m (small i r) (item x q)
  obtain ⟨i,r,x,q,rfl⟩ := mem_prod.mp ((f p k).1 b)
  rcases mem_pair.mp g with rfl|rfl
  · obtain rfl := mem_singleton.mp h
    exact small _ r
  rcases mem_pair.mp h with rfl|rfl
  · exact small _ r
  exact item _ q

end
end CanonicalContinuum.Long
