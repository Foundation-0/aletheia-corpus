import Erdos1183.WorldSuperPins
import Erdos1183.PlaneRich

/-! Split a selector at J. One factor queries old records, the other
factor queries exactly one new epoch at distinct physical keys. -/
namespace Erdos1183.World.Lid.Setup
open Finset Law Growth Growth.Time Word Near Near.Schedule Near.Remote Near.Remote.Plane
open scoped Classical
noncomputable section

variable {P : World} {S T L : Finset ℕ} {i j k l m n u A B D J x y : ℕ}
    {G Ω Ξ Y ι : Type*} [Fintype G] [DecidableEq G] (v : Setup P S L J n G)
variable (s : Finset G) (p : World.Pins ι Y)

theorem rectangle {α β : Type*} [Fintype α] [Fintype β] (μ : Law α)
    (ν : Law β) (A : Set α) (B : Set β) :
    (μ.step fun _ => ν).P {x | x.1 ∈ A ∧ x.2 ∈ B} = μ.P A * ν.P B := by
  rw [P_step μ (fun _ => ν) A (fun _ => B),mul_comm]
  have he : cut A (fun _ => ν.P B) = fun x => ν.P B * ind A x := by
    funext x
    by_cases hx : x ∈ A <;> simp [cut,hx]
  rw [he,E_mul]
  rfl

theorem key_inj (h : T ⊆ S) (hi : Set.InjOn P.baseName ↑T) :
    Function.Injective (fun x : T => keyAt P J (⟨x.val,h x.property⟩ : S)) := by
  intro x y he
  apply Subtype.ext
  apply hi x.property y.property
  have hs := P.phase.zero.mp (Phase.key_eq.mp he)
  exact Layout.w_eq.mpr ((Layout.w_eq.mp hs).mono le_rfl le_rfl (Nat.zero_le _))

private def allHistory {Γ : Type*} {Δ : Γ → Type*} [Fintype Γ] [DecidableEq Γ]
    [∀ g, DecidableEq (Δ g)] [∀ g, Fintype (Δ g)] (W : Type) [Fintype W] [DecidableEq W] :
    Fintype (Stack W Δ) := inferInstance

scoped instance historyFin : Fintype v.History :=
  allHistory (Δ := v.slab) (P.KeysAt S J 0)

def stored (r : v.First Ω) (a : Ω) : Law v.History :=
  @product (Sigma v.slab) (fun _ => P.KeysAt S J 0 → Bool) _ _
    (fun _ => inferInstanceAs (Fintype (P.KeysAt S J 0 → Bool))) (r.first a)

variable [Fintype Y] {μ : Law Y}

omit [Fintype G] [DecidableEq G] in
theorem name_at_fixed (v : Setup P S L J n G) (hu : J ≤ u) (ht : u < nextEpoch J) (x : ℕ) :
    P.phase.name u 0 x = P.phase.name J 0 x := by
  change (P.book.W P.top (exacted (epoch P.B u)) (P.atPos x),P.phase.extra 0 x) =
    (P.book.W P.top (exacted (epoch P.B J)) (P.atPos x),P.phase.extra 0 x)
  rw [v.batch.at_epoch hu ht,v.batch.fixed]

theorem reserve_floor (h : p.Reserved P S B J μ)
    (hu : B ≤ u) (ht : u < nextEpoch J) (hx : x ∈ S) :
    Zrate (epoch P.B u) ≤ (v.add s p).cost x u := by
  rcases lt_or_ge u J with hj|hj
  · simp only [add,ite_eq_right hj.not_ge]
    exact h.floor _ hu hj _ hx
  let w := keyAt P J (⟨x,hx⟩ : S)
  simp only [add,ite_eq_left hj,v.batch.at_epoch hj ht]
  rw [← v.plane.fresh_price s w]
  exact mul_le_of_le_one_left (Plane.cost_pos _).le
    (prod_le_one₀ (fun _ _ => (v.plane.free _).2.1) (fun _ _ => (v.plane.free _).2.2))

theorem reserve_rich (r : v.First Ω) (a : Ω) (h : p.Reserved P S B J μ)
    (u : ℕ) (hu : B ≤ u) (ht : u < nextEpoch J)
    (I : Finset ℕ) (hi : I ⊆ S) (hin : Set.InjOn (P.phase.name u 0) ↑I)
    (q : ℝ) (hq : 0 ≤ q) (hm : q ≤ Zrate (epoch P.B u)) :
    (μ.step (fun _ => v.stored r a)).E (fun y => ∏ x ∈ I,
      (1 - q / (v.add s p).cost x u * ind ((v.add s p).hit x u) y)) ≤
        Real.exp (-(q / 2) * I.card) := by
  rw [E_step]
  rcases lt_or_ge u J with hj|hj
  · simp only [add,ite_eq_right hj.not_ge,ind,cut,Set.mem_preimage,E_const]
    exact h.rich _ hu hj I hi hin _ hq hm
  let w := fun x : I => keyAt P J (⟨x.val,hi x.property⟩ : S)
  have hw : Function.Injective w := by
    intro x y he
    apply Subtype.ext
    apply hin x.property y.property
    rw [v.name_at_fixed hj ht,v.name_at_fixed hj ht]
    have hk := Phase.key_eq.mp he
    exact hk
  rw [v.batch.at_epoch hj ht] at hm
  have hp := r.rich a s univ w hw.injOn q hq hm
  rw [card_univ,Fintype.card_coe] at hp
  refine le_trans ?_ (μ.E_const _).le
  apply E_mono
  intro y
  refine le_trans ?_ hp
  apply E_mono
  intro z
  rw [← prod_coe_sort I]
  exact (prod_congr rfl fun x _ => by
    simp only [add,ite_eq_left hj,dite_eq_left (hi x.property),ind,cut,Set.mem_preimage,w]).le

theorem reserve (r : v.First Ω) (a : Ω) (h : p.Reserved P S B J μ) :
    (v.add s p).Reserved P S B (nextEpoch J)
      (μ.step (fun _ => v.stored r a)) := by
  refine ⟨?_,?_,v.reserve_rich s p r a h,
    fun _ hu ht _ hx => v.reserve_floor s p h hu ht hx⟩
  · intro x u
    by_cases hu : J ≤ u
    · simp only [add,ite_eq_left hu]
      exact Plane.cost_pos _
    simp only [add,ite_eq_right hu]
    exact h.pos x u
  intro I hi f hf hin
  let N := I.filter fun x => J ≤ f x
  let M := I.filter fun x => ¬ J ≤ f x
  have hn : N ⊆ I := filter_subset _ _
  have hm : M ⊆ I := filter_subset _ _
  let w := fun x : N => keyAt P J (⟨x.val,hi (hn x.property)⟩ : S)
  have hw : Function.Injective w := by
    intro x y he
    have htx := v.batch.at_epoch (mem_filter.mp x.property).2 (hf _ (hn x.property)).2
    have hty := v.batch.at_epoch (mem_filter.mp y.property).2 (hf _ (hn y.property)).2
    apply Subtype.ext
    apply hin (hn x.property) (hn y.property)
    apply Prod.ext
    · exact htx.trans hty.symm
    exact (v.name_at_fixed (mem_filter.mp x.property).2 (hf _ (hn x.property)).2 _).trans
      ((Phase.key_eq.mp he).trans
        (v.name_at_fixed (mem_filter.mp y.property).2 (hf _ (hn y.property)).2 _).symm)
  let A₀ := {y | ∀ x ∈ M, y ∈ p.hit x (f x)}
  let A₁ := {y | ∀ x : N, y ∈ v.plane.hit s (w x)}
  have hu : μ.P A₀ ≤ ∏ x ∈ M, 2*p.cost x (f x) :=
    h.precise M (Subset.trans hm hi) f
      (fun x hx => ⟨(hf _ (hm hx)).1,lt_of_not_ge (mem_filter.mp hx).2⟩) (hin.mono (coe_subset.mpr hm))
  have hv : (v.stored r a).P A₁ ≤ ∏ _ ∈ N, 2*Plane.cost J s := by
    have hv := r.request a s univ w hw.injOn
    simp only [A₁,mem_univ,forall_const,prod_const,card_univ,Fintype.card_coe] at hv ⊢
    exact hv
  have ht : {y | ∀ x ∈ I, y ∈ (v.add s p).hit x (f x)} ⊆
      {y : Y × v.History | y.1 ∈ A₀ ∧ y.2 ∈ A₁} := by
    intro y hy
    constructor
    · intro x hx
      have he := hy _ (hm hx)
      simpa only [add,ite_eq_right (mem_filter.mp hx).2,Set.mem_preimage] using he
    intro x
    have he := hy _ (hn x.property)
    simpa only [add,ite_eq_left (mem_filter.mp x.property).2,
      dite_eq_left (hi (hn x.property)),Set.mem_preimage,w] using he
  refine (P_mono _ ht).trans ?_
  rw [rectangle]
  refine (mul_le_mul hu hv (P_nn _ _) (prod_nonneg (fun x _ =>
    mul_nonneg (by norm_num) (h.pos _ _).le))).trans_eq ?_
  rw [mul_comm,← prod_filter_mul_prod_filter_not I (fun x => J ≤ f x)]
  exact congrArg₂ (· * ·) (prod_congr rfl fun x hx => by
    simp only [add,ite_eq_left (mem_filter.mp hx).2]) (prod_congr rfl fun x hx => by
      simp only [add,ite_eq_right (mem_filter.mp hx).2])

end
end Erdos1183.World.Lid.Setup
