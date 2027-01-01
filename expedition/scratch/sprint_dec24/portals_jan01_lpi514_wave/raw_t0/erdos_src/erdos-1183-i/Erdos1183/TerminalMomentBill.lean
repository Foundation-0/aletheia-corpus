import Erdos1183.TerminalAnchorPack

/-! A division-free test cost for observations after the exclusion
graph is pruned on the actual surviving starts. -/

namespace Erdos1183.Terminal.Run
open Finset
open scoped Classical
noncomputable section

variable {Ω β γ ι : Type*} [Fintype Ω] {μ : Law Ω} {B E : Set Ω}
variable {X Z : Ω → Finset ℕ} {G : ℤ → β} {W : ℤ → γ} {Y : ℕ → ι → Finset ℕ}
variable {v : RunRow} {A V : Finset ℕ} {D : Finset ℤ} {R : Finset ι}
variable {M q g w s r b p t c h k : ℕ} {z : ℝ}

def Pruned (μ : Law Ω) (B : Set Ω) (X : Ω → Finset ℕ) (G : ℤ → β)
    (D : Finset ℤ) (v : RunRow) (M q c r : ℕ) :=
  Costs μ B q c fun ω => ∀ J ⊆ success (X ω) M [v], ∀ x ∈ J,
    (J.filter fun y => ¬ Disjoint (offsetKeys G D y) (offsetKeys G D x)).card ≤ r

theorem Quote.sub (hf : Quote μ B X G W A s g w z) (he : E ⊆ B) :
    Quote μ E X G W A s g w z :=
  fun T ht => (μ.P_mono (A := {ω | ω ∈ E ∧ T ⊆ X ω})
    (B := {ω | ω ∈ B ∧ T ⊆ X ω}) (fun _ hx => ⟨he hx.1,hx.2⟩)).trans (hf _ ht)

theorem direct_pruned (hc : ∀ x, (contacts G D M x).card ≤ r) :
    Pruned μ B X G D v M q c r := by
  apply no_cost
  intro ω _ J hs x _
  refine (card_le_card ?_).trans (hc x)
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  exact mem_contacts.mpr ⟨(mem_success.mp (hs hy)).1,he⟩

theorem sampled_pruned
    (h₁ : Costs μ B q c (fun ω => Anchor.noCrowd G v M b (X ω)))
    (h₂ : Costs μ B q h (fun ω => Anchor.noPack G D v M k (X ω))) :
    Pruned μ B X G D v M q (c+h) (k*Anchor.degree v b) :=
  (h₁.both h₂).imply fun _ _ hs _ hu => hs.2.contacts hs.1 hu

theorem count_cost
    (hf : Quote μ B X G W A (q*s) (q*g) (q*w) (((2:ℝ)/2^t)^q))
    (hr : ∀ x y : ℕ, W x = W y → G x = G y)
    (hd : Pruned μ B X G D v M q c r)
    (he : ∀ ω ∈ B, ∀ j ∈ Z ω, ∃ u ∈ R, Realizes G W A s g w D Y X ω j u)
    (hz : ∀ ω ∈ B, Z ω ⊆ success (X ω) M [v] ∧ Z ω ⊆ V)
    (hp : 0 < p) (hb : 0 < b) (hc : 2*(q*r)*p ≤ b)
    (hv : 8*V.card*R.card*p ≤ b*2^t) :
    Costs μ B q (c+1) (fun ω => (Z ω).card*p ≤ b) := by
  unfold Pruned at hd
  have hn : 0 < (b:ℝ)/(2*p) := by positivity
  have hh : 2*((V.card:ℝ)*((R.card:ℝ)*(2/2^t))) ≤ (b:ℝ)/(2*p) := by
    rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [show (2*((V.card:ℝ)*((R.card:ℝ)*2)))*(2*p) = 8*V.card*R.card*p by ring]
    exact_mod_cast hv
  let F := fun ω => (Z ω).card*p ≤ b
  refine (hd.bind (G := F) ?_).imply (fun _ _ h => h.2)
  unfold Costs
  rw [Nat.cast_one]
  refine (hf.sub ?_).realized hr (by positivity)
    (Z := Z) (R := R) (Y := Y) (P := D) (r := r) ?_ ?_ hn hh ?_
  · exact fun _ h => h.1.1
  · exact fun _ h => he _ h.1.1
  · exact fun _ h => h.1.2 _ (hz _ h.1.1).1
  intro ω hω
  refine ⟨(hz _ hω.1.1).2,?_⟩
  have hl : b < (Z ω).card*p := lt_of_not_ge hω.2
  have h₁ : 2*((q*r:ℕ):ℝ)*p ≤ b := by exact_mod_cast hc
  have h₂ : (b:ℝ) < (Z ω).card*p := by exact_mod_cast hl
  rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  linarith only [h₁,h₂]

end
end Erdos1183.Terminal.Run
