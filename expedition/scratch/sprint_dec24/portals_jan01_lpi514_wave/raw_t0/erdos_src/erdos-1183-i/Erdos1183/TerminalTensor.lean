import Erdos1183.TerminalSharedQuote
import Erdos1183.TerminalNormal

/-! Tensor products of arbitrary finite-law estimates from joint
primitive prices. The observed supports may be chosen differently
for every outcome. -/

namespace Erdos1183.Terminal.Run
open Finset Law
open scoped Classical
noncomputable section

variable {Ω α β ι : Type} [Fintype Ω] [DecidableEq ι]
variable {μ : Law Ω} {B E : Set Ω} {c : ℝ}
variable {T : Finset ι} {K : ℕ → β} {sites : α → Finset ℕ} {fee : α → ℝ}
variable {X : Ω → Finset ℕ} {Y : ι → Ω → Finset ℕ} {p : ι → ℝ}

def Registered (μ : Law Ω) (E : Set Ω) (K : ℕ → β) (sites : α → Finset ℕ)
    (fee : α → ℝ) (T : Finset ι) (Y : ι → Ω → Finset ℕ) (c : ℝ) :=
  ∀ L : List α, L.Pairwise (fun a b => Apart K (sites a) (sites b)) →
    μ.P {ω | ω ∈ E ∧ ∀ a ∈ L, ∃ i ∈ T, sites a ⊆ Y i ω} ≤ c*(L.map fee).prod

omit [DecidableEq ι] in
theorem Simultaneous.start (hs : Simultaneous μ E X K sites fee)
    (ha : ∀ ω ∈ B, ∀ i ∈ T, Y i ω ⊆ X ω) (hb : B ⊆ E) :
    Registered μ B K sites fee T Y 1 := by
  intro L hl
  rw [one_mul]
  refine (μ.P_mono ?_).trans (hs L hl)
  rintro ω ⟨hω,hf⟩
  refine ⟨hb hω,?_⟩
  intro a h
  obtain ⟨i,hi,hx⟩ := hf a h
  exact hx.trans (ha ω hω i hi)

theorem Registered.drop {j : ι} (hs : Registered μ E K sites fee (insert j T) Y c) :
    Registered μ E K sites fee T Y c := by
  intro L hl
  refine (μ.P_mono ?_).trans (hs L hl)
  rintro ω ⟨hω,hf⟩
  refine ⟨hω,?_⟩
  intro a h
  obtain ⟨i,hi,hx⟩ := hf a h
  exact ⟨i,mem_insert_of_mem hi,hx⟩

theorem Registered.keep {j : ι} (hs : Registered μ E K sites fee (insert j T) Y c)
    (hc : 0 ≤ c) (hp : ∀ a, 0 ≤ fee a)
    (hd : ∀ ω ∈ E, ∀ i ∈ T, Apart K (Y j ω) (Y i ω)) (a : α) :
    Registered μ {ω | ω ∈ E ∧ sites a ⊆ Y j ω} K sites fee T Y (c*fee a) := by
  intro L hl
  by_cases hn : ∀ b ∈ L, Apart K (sites a) (sites b)
  · have hh := hs (a::L) (List.pairwise_cons.mpr ⟨hn,hl⟩)
    rw [List.map_cons,List.prod_cons,← mul_assoc] at hh
    refine (μ.P_mono ?_).trans hh
    rintro ω ⟨⟨hω,hy⟩,he⟩
    refine ⟨hω,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨j,mem_insert_self _ _,hy⟩
    obtain ⟨i,hi,hx⟩ := he b hb
    exact ⟨i,mem_insert_of_mem hi,hx⟩
  apply le_trans _ (show 0 ≤ c*fee a*(L.map fee).prod from mul_nonneg (mul_nonneg hc (hp a))
    (List.prod_nonneg (fun b hb => by obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb;exact hp z)))
  by_contra! he
  obtain ⟨ω,⟨hω,ha⟩,hv⟩ := μ.witness he
  apply hn
  intro b hb
  obtain ⟨i,hi,hx⟩ := hv b hb
  exact fun _ hy _ hz => hd ω hω i hi _ (ha hy) _ (hx hz)

theorem StableBill.sub (h : StableBill sites fee X E c) (hb : B ⊆ E) :
    StableBill sites fee X B c :=
  fun _ hs => h _ (hs.trans hb)

theorem Registered.run (hs : Registered μ E K sites fee T Y c)
    (hc : 0 ≤ c) (hp : ∀ a, 0 ≤ fee a)
    (hd : ∀ ω ∈ E, ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Apart K (Y i ω) (Y j ω))
    (hv : ∀ i ∈ T, StableBill sites fee (Y i) E (p i)) :
    μ.P E ≤ c*∏ i ∈ T, p i := by
  induction T using Finset.induction_on generalizing E c with
  | empty =>
    have hh := hs [] (.nil)
    simpa using hh
  | @insert j T hj ih =>
    have hd' := fun ω h i (hi : i ∈ T) k (hk : k ∈ T) =>
      hd ω h i (mem_insert_of_mem hi) k (mem_insert_of_mem hk)
    have hv' := fun i (hi : i ∈ T) => hv i (mem_insert_of_mem hi)
    have h₀ := ih hs.drop hc hd' hv'
    rw [prod_insert hj,mul_comm (p j),← mul_assoc]
    apply (hv j (mem_insert_self _ _)).apply h₀
    intro a
    have hsep := fun ω h i (hi : i ∈ T) =>
      hd ω h j (mem_insert_self _ _) i (mem_insert_of_mem hi) (fun e => hj (e.symm ▸ hi))
    rw [mul_right_comm]
    exact ih (hs.keep hc hp hsep a) (mul_nonneg hc (hp _))
      (fun ω h => hd' ω h.1) (fun i hi => (hv' i hi).sub (fun _ h => h.1))

omit [DecidableEq ι] in
theorem Simultaneous.tensor [Fintype ι] (hs : Simultaneous μ E X K sites fee)
    (ha : ∀ ω ∈ B, ∀ i, Y i ω ⊆ X ω) (hb : B ⊆ E) (hp : ∀ a, 0 ≤ fee a)
    (hd : ∀ ω ∈ B, ∀ i j, i ≠ j → Apart K (Y i ω) (Y j ω))
    (hv : ∀ i, StableBill sites fee (Y i) B (p i)) :
    μ.P B ≤ ∏ i, p i := by
  simpa using (hs.start (T := univ) (Y := Y) (fun ω h i _ => ha ω h i) hb).run
    zero_le_one hp (fun ω h i _ j _ => hd ω h i j) (fun i _ => hv i)

end
end Erdos1183.Terminal.Run
