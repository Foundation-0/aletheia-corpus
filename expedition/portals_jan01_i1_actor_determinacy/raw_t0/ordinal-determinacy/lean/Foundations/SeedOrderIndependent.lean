import Foundations.SeedOrderReading

/-! Homogeneity of the below-κ collapse turns the ordinal values
obtained in different tower extensions into a single ground value. -/
namespace UniversalDet.Foundations.SeedOrder
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
variable {Γ Δ σ τ u v : Z}
open Blend
variable {β' ξ : Ord}
open Foundation
open OrderTest
open Search.Code.Collapse

def Local (M K U Γ X A a : Z) :=
  ∃ p, Tower.Least (conditions M U Γ) A p ∧ a = localScore M K U Γ X p

theorem local_unique (l : Local M K U Γ X A a) (r : Local M K U Γ X A b) : a = b := by
  obtain ⟨_,i,rfl⟩ := l
  obtain ⟨_,j,rfl⟩ := r
  rw [i.unique j]

theorem local_old (m : ModelsZF M) (k : K ∈ M) (u : U ∈ M)
    (r : Γ ∈ M) (x : X ∈ M) (o : X.IsOrdinal) (l : Local M K U Γ X A a) :
    a.IsOrdinal ∧ a ⊆ X := by
  obtain ⟨_,_,rfl⟩ := l
  exact ⟨score_ord (step_base m k (conditions_mem m u r)) x o,by unfold localScore score; exact sep_subset⟩

theorem local_transfer (m : ModelsZF M) (cnt : (M : Set Z).Countable)
    (k : κ.toZFSet ∈ M) (u : U ∈ M) (r : Γ ∈ M) (x : X ∈ M) (h : A ∈ M) (i : a ∈ M)
    (f : LevyGeneric M κ F) (g : LevyGeneric M κ G) :
    Local (extension M F) (rankIn M κ) U Γ X A a ↔
      Local (extension M G) (rankIn M κ) U Γ X A a := by
  let v := ![omegaZ,(∅ : Z),rankIn M κ,U,Γ,X,A,a]
  have l : InModel M v := by
    intro j; fin_cases j; exact m.omega_mem; exact m.empty; exact m.rank_mem k; exact u
    exact r; exact x; exact h; exact i
  obtain ⟨φ,e⟩ := reading_code
  have d := levy_order m k
  have t (H) (j : LevyGeneric M κ H) :
      Forcing.top M (levy κ) (reverse (levy κ)) ∅ φ v ↔
        Local (extension M H) (rankIn M κ) U Γ X A a := by
    have s := d.ground j
    exact (Forcing.top_iff d (Collapse.top _) (homogeneous m k) j (eval_extension M H) φ v l).trans
      ((e _ (d.zf j).trans (fun _ => False) v (fun i => s (l i))).trans
        (reading_iff (d.zf j) (extension_countable cnt H) (s (m.rank_mem k)) (s u) (s r) (s x)))
  exact (t _ f).symm.trans (t _ g)

theorem comparison (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (b : Basis M U Γ) (x : X ∈ M) (o : X.IsOrdinal)
    (l : Local (extension M g) (rankIn M κ) U Γ X A a) :
    ∃ H, LevyGeneric M κ H ∧ Local (extension M H) (rankIn M κ) U Γ X A a := by
  obtain ⟨H,t,d,e⟩ := compare_worlds w cnt unb b x o
  obtain ⟨p,i,rfl⟩ := l
  refine ⟨_,t,p,?_,e _⟩
  rw [← d]
  exact i

theorem independent (w : Founded M κ g) (v : Founded M κ H) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (t : Basis M U Γ) (x : X ∈ M) (o : X.IsOrdinal) (h : A ∈ M)
    (l : Local (extension M g) (rankIn M κ) U Γ X A a)
    (r : Local (extension M H) (rankIn M κ) U Γ X A b) : a = b := by
  have m := w.model.1
  have k := w.card.2.1.1
  have s := w.forcing.ground w.gen
  have u := t.levels.member
  have j := (countable_parts t.count).1
  have e := (local_old (w.forcing.zf w.gen) (s (m.rank_mem k)) (s u) (s j) (s x) o l).1
  have ai := Successor.old_ordinal w.forcing ((w.forcing.zf w.gen).rankOrdinal (by
    obtain ⟨_,i,y⟩ := l
    rw [y]
    exact score_mem (over_base w t) (extension_countable cnt g) (s x) i.1) : a.rank.toZFSet ∈ extension M g)
  rw [e.toZFSet_rank_eq] at ai
  obtain ⟨_,i,p⟩ := comparison w cnt unb t x o l
  obtain ⟨_,q,z⟩ := comparison v cnt unb t x o r
  exact local_unique ((local_transfer m cnt k u j x h ai i q).mp p) z

end
end UniversalDet.Foundations.SeedOrder
