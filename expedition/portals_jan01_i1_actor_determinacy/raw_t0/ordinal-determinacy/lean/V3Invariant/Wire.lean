import V3Invariant.RankZF
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

theorem Presentation.unique (p : Presentation K R X F) (q : Presentation K R Y G) : X = Y := by
  have h (x : Z) (a : x ∈ X) (y : Z) (b : y ∈ Y) (i : Z) (c : i ∈ K)
      (g : pair i x ∈ F) (f : pair i y ∈ G) : x = y := by
    induction x using ZFSet.inductionOn generalizing y i with
    | _ x ih =>
      ext z
      constructor
      · intro w
        have j := p.1 _ a _ w
        obtain ⟨l,u,v⟩ := p.2.1.2 _ j
        have t := entry q.2.1.1 u
        have r := value q.2.1.1 u
        rw [ih _ w j _ r _ u v t]
        exact (q.2.2 _ c _ u _ b _ r f t).mp ((p.2.2 _ c _ u _ a _ j g v).mpr w)
      intro w
      have j := q.1 _ b _ w
      obtain ⟨l,u,v⟩ := q.2.1.2 _ j
      have t := entry p.2.1.1 u
      have r := value p.2.1.1 u
      have s := (p.2.2 _ c _ u _ a _ r g t).mp ((q.2.2 _ c _ u _ b _ j f v).mpr w)
      rwa [← ih _ s r _ j _ u t v]
  ext z
  constructor
  · intro a
    obtain ⟨i,c,g⟩ := p.2.1.2 _ a
    have b := value q.2.1.1 c
    rwa [h _ a _ b _ c g (entry q.2.1.1 c)]
  intro b
  obtain ⟨i,c,g⟩ := q.2.1.2 _ b
  have a := value p.2.1.1 c
  rwa [← h _ a _ b _ c (entry p.2.1.1 c) g]

def Code3 (P : Z → Z → Z → Z → Prop) :=
  ∀ {ι : Type} (a k x : ι), Expressible (fun M v=>P M (v a) (v k) (v x))

def rkCode : Form (Fin 2) :=
  Classical.choose (Limit.Hierarchy.code_value (0 : Fin 2) 1)

def InRank (D S K X : Z) :=
  Parameters.Inside D S K ∧ Parameters.Inside D S X ∧
    Holds (Parameters.hereditary D S) rkCode ![K,X]

theorem inrank_code : Code3 InRank := by
  intro ι a k x
  unfold InRank
  apply Expressible.conj (Parameters.code _ _)
  apply Expressible.conj (Parameters.code _ _)
  apply pointwise (relative (@Parameters.code) rkCode a ![k,x])
  intro M v
  have t : v ∘ (![k,x] : Fin 2 → ι) = ![v k,v x] := by funext i; fin_cases i <;> rfl
  rw [t]
  rfl

theorem inrank_iff (m : ModelsZF D) (a : A ∈ D) (k : Λ ∈ D) :
    InRank D {A} Λ X ↔ X = rankIn (Fixed D A) κ := by
  have v := V3Reflection.fixedZF m a
  have i : Λ ∈ Fixed D A := Parameters.ord_mem m k (isOrdinal_toZFSet _)
  have z (x : X ∈ Fixed D A) :
      Holds (Fixed D A) rkCode ![Λ,X] ↔ X = rankIn (Fixed D A) κ :=
    (Classical.choose_spec (Limit.Hierarchy.code_value (0 : Fin 2) 1) _ v.trans (fun _=>False)
      ![Λ,X] (by intro n; fin_cases n; exact i; exact x)).trans (Limit.Hierarchy.value_iff v i x)
  unfold InRank
  rw [← Parameters.member m,← Parameters.member m]
  constructor
  · exact fun h=>(z h.2.1).mp h.2.2
  intro h
  have x : X ∈ Fixed D A := h.symm ▸ v.rank_mem i
  exact ⟨i,x,(z x).mpr h⟩

def Rank (D A K X : Z) :=
  ∃ S ∈ D, (A ∈ S ∧ ∀ z ∈ S, z = A) ∧ InRank D S K X

theorem rank_code : Code3 Rank := by
  intro ι a k x
  unfold Rank
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply inrank_code

theorem single (a : x ∈ S ∧ ∀ z ∈ S, z=x) : S = {x} :=
  ZFSet.ext fun _=>⟨fun t=>mem_singleton.mpr (a.2 _ t),fun t=>(mem_singleton.mp t).symm ▸ a.1⟩

theorem rank_iff (m : ModelsZF D) (a : A ∈ D) (k : Λ ∈ D) :
    Rank D A Λ X ↔ X = rankIn (Fixed D A) κ := by
  constructor
  · rintro ⟨_,_,r,h⟩
    obtain rfl := single r
    exact (inrank_iff m a k).mp h
  exact fun h=>⟨_,m.sing a,⟨mem_singleton.mpr rfl,fun _ t=>mem_singleton.mp t⟩,
    (inrank_iff m a k).mpr h⟩

def RelCode {P : Z → Z → Z → Z → Prop} (c : Code3 P) :=
  language.restrict (erase (Classical.choose (c (0 : Fin 3) 1 2)))

def CanonicalFact {P : Z → Z → Z → Z → Prop} (c : Code3 P) (M A K X : Z) :=
  Berkeley.Inside M A ∧ Berkeley.Inside M K ∧ Berkeley.Inside M X ∧
    Holds M (RelCode c) ![A,K,X]

theorem canonical_fact_code {P} (c : Code3 P) : Code3 (CanonicalFact c) := by
  intro ι a k x
  unfold CanonicalFact
  apply Expressible.conj (Berkeley.inside_code _)
  apply Expressible.conj (Berkeley.inside_code _)
  apply Expressible.conj (Berkeley.inside_code _)
  apply pointwise (pure_expr (RelCode c) ![a,k,x])
  intro M v
  have t : v ∘ (![a,k,x] : Fin 3 → ι) = ![v a,v k,v x] := by funext i; fin_cases i <;> rfl
  rw [t]

theorem canonical_fact {P} (c : Code3 P) (d : Situation M) :
    CanonicalFact c M A K X ↔ A ∈ J M ∧ K ∈ J M ∧ X ∈ J M ∧ P (J M) A K X := by
  unfold CanonicalFact
  rw [Berkeley.inside_iff d.m.1,Berkeley.inside_iff d.m.1,Berkeley.inside_iff d.m.1]
  refine and_congr_right fun a=>and_congr_right fun k=>and_congr_right fun x=>?_
  have h : InModel (J M) ![A,K,X] := by intro i; fin_cases i; exact a; exact k; exact x
  exact (Language.holds_restrict (describes d.m.1) _ _ (fun i=>Berkeley.sub M (h i))).trans
    ((erase_eq _ _ _ _).trans
      (Classical.choose_spec (c (0 : Fin 3) 1 2) _ d.inner.zf.trans (fun _=>False) _ h))

def ProjectFact {P : Z → Z → Z → Z → Prop} (c : Code3 P) (M E T K X : Z) :=
  ∃ A ∈ M, Shown M E T A ∧ CanonicalFact c M A K X

theorem project_fact_code {P} (c : Code3 P) (e t k x : ι) :
    Expressible (fun M v=>ProjectFact c M (v e) (v t) (v k) (v x)) := by
  unfold ProjectFact
  apply Expressible.bound
  apply Expressible.conj (shown_code _ _ _)
  apply canonical_fact_code

theorem project_fact {P} (c : Code3 P) (d : Situation M) (k : K ∈ J M) (a : projection M E T ∈ J M) :
    ProjectFact c M E T K X ↔ X ∈ J M ∧ P (J M) (projection M E T) K X := by
  constructor
  · rintro ⟨_,b,y,h⟩
    obtain rfl := y.eq d.m.1 b
    exact ((canonical_fact c d).mp h).2.2
  exact fun h=>⟨_,Berkeley.sub _ a,shown_projection,(canonical_fact c d).mpr ⟨a,k,h⟩⟩

end
end V3Invariant
