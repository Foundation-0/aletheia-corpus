import Erdos1183.TerminalGiantExtent

/-! Sum the local angular estimate at fixed slot. An assignment
of witnesses to first coordinates may be completely arbitrary.
No independence of geometric and horizontal events is used. -/

namespace Erdos1183.Terminal.Giant
open Finset Run
open scoped Classical

theorem partition_price {δ κ : Type*} [DecidableEq δ] [DecidableEq κ]
    {R : Finset δ} {N Z K : ℕ} (f : δ → κ) (hn : (R.image f).card ≤ N)
    (hp : ∀ S ⊆ R, S.Nonempty → (∀ x ∈ S, ∀ y ∈ S, f x = f y) → S.card * Z ≤ K) :
    R.card * Z ≤ N*K := by
  rcases R.eq_empty_or_nonempty with he | he
  · rw [he,card_empty,zero_mul]
    exact Nat.zero_le _
  let B y := R.filter fun x => f x = y
  obtain ⟨y,_,hb,hc⟩ := large_branch R (R.image f) B he
    (fun x hx => ⟨_,mem_image_of_mem _ hx,mem_filter.mpr ⟨hx,rfl⟩⟩)
  have h₁ := hp (B y) (filter_subset _ _) hb (fun _ hx _ hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  exact (Nat.mul_le_mul_right Z hc).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul hn h₁)

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {J : Tree.Extension α} {wt : α → ℕ} {cw : β → ℕ} {σ : Scope}
variable {a B d Z : ℕ} {R : Finset ℕ} {e : ℕ → Ticket σ J wt cw}

theorem code_count (hb : Suitable σ wt β)
    (hn : R.Nonempty) (he : ∀ x ∈ R, ∀ y ∈ R, (e x).laneAt B = (e y).laneAt B) :
    (R.image (fun x => (e x).code B)).card ≤ σ.menus*σ.menus := by
  obtain ⟨x,hx⟩ := hn
  let V := clock α β
  let G := Tree.heavy (combined wt cw) σ.T
  let W := (e x).scope B
  let F := traces (seen V G σ) W
  have hf : F.card ≤ σ.menus := seen_cost hb.clock inter_subset_left ((e x).scope_bound hb B)
  have hsub : R.image (fun x => (e x).code B) ⊆ F ×ˢ F := by
    intro C hc
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
    have ha := (e y).aligned
    obtain ⟨H₁,h₁⟩ := ha.left.marked
    obtain ⟨H₂,h₂⟩ := ha.right.marked
    rw [Ticket.code,(e y).scope_eq (he _ hy _ hx)]
    refine mem_product.mpr ⟨mem_traces.mpr ⟨(e y).I,?_,rfl⟩,mem_traces.mpr ⟨(e y).R,?_,rfl⟩⟩
    · exact mem_filter.mpr ⟨mem_univ _,(e y).v,H₁,h₁⟩
    · exact mem_filter.mpr ⟨mem_univ _,(e y).v,H₂,h₂⟩
  exact (card_le_card hsub).trans (by rw [card_product]; exact Nat.mul_le_mul hf hf)

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key} {i : ι}

theorem local_area (hb : Suitable σ wt β) (hl : Local U d σ.q σ.E σ.N Z i)
    (hs : ∀ z ∈ R, ∃ e : Ticket σ J wt cw, e.first a = z ∧ Signal U d i z (e.second a)) :
    R.card * Z ≤ σ.area * σ.N := by
  rcases R.eq_empty_or_nonempty with he | ⟨r,hr⟩
  · rw [he,card_empty,zero_mul]
    exact Nat.zero_le _
  have : Nonempty (Ticket σ J wt cw) := ⟨(hs _ hr).choose⟩
  choose! e hf hh using hs
  have hdeg : (R.image fun z => (e z).degree).card ≤ Nat.log 2 σ.N + 1 := by
    rw [← card_range (Nat.log 2 σ.N + 1)]
    apply card_le_card
    exact image_subset_iff.mpr (fun x _ => mem_range.mpr (Nat.lt_succ_of_le (e x).degree_le))
  rw [Scope.area,Nat.mul_assoc]
  refine partition_price _ hdeg ?_
  intro A hA hn ha
  obtain ⟨x,hx⟩ := hn
  let B := 2^(e x).degree
  have hB : 0 < B := by unfold B; positivity
  have hN : B ≤ σ.N := (e x).narrow.1.trans (min_le_right _ _)
  have hna : ∀ z ∈ A, (e z).Narrow B := by
    intro z hz
    change (e z).Narrow (2^(e x).degree)
    rw [ha x hx z hz]
    exact (e z).narrow
  have hroute : (A.image fun z => (e z).laneAt B).card ≤ size σ.N σ.q B := by
    rw [← card_range (size σ.N σ.q B)]
    apply card_le_card
    exact image_subset_iff.mpr (fun z _ => mem_range.mpr (route_lt hB hb.len hb.ext))
  have hsum : size σ.N σ.q B * (σ.menus*σ.menus*(σ.pad*B)) ≤
      (2*σ.q+4)*(σ.menus*σ.menus*σ.pad)*σ.N := by
    have h := Nat.mul_le_mul_left (σ.menus*σ.menus*σ.pad) (size_cost σ.q hN)
    exact le_trans (le_of_eq (by ring)) (h.trans (le_of_eq (by ring)))
  refine le_trans (partition_price _ hroute ?_) hsum
  intro C hC hC' hlanes
  refine partition_price _ (code_count hb hC' hlanes) ?_
  intro F hF hF' hcodes
  obtain ⟨z,hz⟩ := hF'
  have hsub := hF.trans hC
  have hsub' := hsub.trans hA
  obtain ⟨hlo,hhi⟩ := (e z).major hb
  refine hl (e z).X (e z).W (σ.pad*B) (e z).pos hlo hhi
    ((hna z (hsub hz)).2.le.trans (σ.pad_le B)) F ?_ ?_
  · intro y hy w hw
    have h := (e y).extent hb hB (hna _ (hsub hy))
      (hlanes _ (hF hy) _ (hF hw)) (hcodes _ hy _ hw) a
    rwa [hf _ (hsub' hy),hf _ (hsub' hw)] at h
  · intro y hy
    refine ⟨(e y).second a,hh _ (hsub' hy),?_⟩
    have h := (e y).close hb a
    rwa [hf _ (hsub' hy),(e y).same_W hB (hna _ (hsub hy)) (hna _ (hsub hz))
      (hcodes _ hy _ hz)] at h

end Erdos1183.Terminal.Giant
