import Goldberg.OrderBound

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

open Literature.Game Literature.CodesAD
variable {v₆ : Fin 6 → Z} {p₆ : Form (Option (Fin 6))} {E₀ : Z → Prop}

variable {uₙ vₙ : Fin n → Z} {Fₙ : Fin n → Text}

open SuslinSelect
variable {ψ : Form (Fin 2)} {ε : Bool}

open Companion Stronger.Cone Boundary.ChoiceGame Literature.Propagation
variable {r₀ : Seat} {σ : Strat}

variable {f g : Z → Z}
variable {E : Z}

def orderFence (U w o X I H : Z) :=
  o ∈ H ∧ Listing.OrdinalTest H ∧ chartBound U I H ∧
    ∃ Y ∈ U, productSet I I Y ∧ fullDomain U w o X Y

def fenced (U w o X I _z : Z) := ∃ H ∈ U, orderFence U w o X I H

theorem fenced_code : parameterCode fenced := by
  intro α w o x i z
  unfold fenced orderFence
  apply Expressible.bound
  apply Expressible.conj (Expressible.member _ _)
  apply Expressible.conj
  · unfold Listing.OrdinalTest; firstOrder
  apply Expressible.conj (chartBound_code _ _)
  apply Expressible.bound
  exact (productSet_code _ _ _).conj (fullDomain_code _ _ _ _)

theorem fenced_zf (m : ModelsZF D) (ad : AD D) (a : I ∈ D) (o : I.IsOrdinal)
    (p : RankedCover D I P) (z : Z) : fenced D omegaZ ∅ (Cantor D) I z := by
  obtain ⟨H,b,h⟩ := hart_exists m a
  exact ⟨_,b,empty_lt_hart m h,Listing.ordinal_iff.mpr h.1,chartBound_zf m a o h,
    _,m.product a a,productSet_iff.mpr rfl,full_square m ad a o p⟩

theorem Window.no_emb (d : Window D U) (ad : AD D) (a : I ∈ D) (b : H ∈ U)
    (e : orderFence U omegaZ ∅ (Cantor D) I H) : ¬Emb D H I := by
  intro h
  obtain ⟨z,l,r,_,_,u,v⟩ := e
  rw [productSet_iff.mp u] at v
  have o := Listing.ordinal_iff.mp l
  have m := d.model
  obtain ⟨F,t,g,c⟩ := Reduction.image_emb m (d.old b) a ⟨_,z⟩ h
  let R := (prod I I).sep fun s => ev F (right s) ∈ ev F (left s)
  have w : R ∈ D := by
    apply Rel.sep m (m.product a a)
    unfold left right
    model
  have j (x) (i : x ∈ I) (y) (k : y ∈ I) : pair x y ∈ R ↔ ev F y ∈ ev F x := by
    simp only [R,mem_sep,pair_mem_prod,i,k,left_pair,right_pair,true_and]
  have p : Proper D I R := proper_of_values o (fun _ i => value g i) j
  have s := d.chart_bound o r a (d.full ad w sep_subset v) p
  have q := chart_eq (order_of_proper m a w p) o ⟨_,t,fun _ i => value g i,c,j⟩
  exact mem_irrefl _ (q.symm ▸ s : H ∈ H)

theorem bounded_hart (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K)
    (a : I ∈ firstSup D K) (n : I.Nonempty) (h : Hart D I H) :
    H ∈ firstSup D K := by
  have m := lr.1.1
  have o := firstSup_ord m (Sample.dependent w lr) ad t
  have b := m.trans _ (firstSup_old m t.1) a
  obtain ⟨_,p⟩ := first_ranked w lr ad t _ a n
  obtain ⟨_,d,_,J,j,r⟩ := parameter_reflection w lr ad t fenced_code a
    (empty_real m) (fenced_zf m ad b (o.mem a) p _)
  have u := Listing.ordinal_iff.mp r.2.1
  have y := d.bound _ j u
  rcases h.1.mem_trichotomous u with g|g|g
  · exact o.mem_trans g y
  · exact g.symm ▸ y
  exact (d.no_emb ad b j r (h.2.2 _ g)).elim

end
end VerificationMaster.Goldberg
