module

public import AbcConjecture.Foundations.Tiling.Pencil

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.TileCover

variable {A B ι κ : Type}

structure Det (e : End A) (ψ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (ψ ω) = 1
  zero : ∀ ω x, x ≠ ψ ω → e.T ω x = 0
  wt : ∀ l x, e.wt l x = 0

def push (e : End B) (φ : B → A) : End A := { e with T := Function.extend φ e.T 0 }

private theorem tot_eq {e : End A} (h : ∀ l x, e.wt l x = 0) (x : ∀ l, e.X l) : e.tot x = e.w0 := by
  simp [End.tot, h]

open Classical in
private def selectionSites (e : End B) (e' : End A) (ψ : B → ∀ l, e.X l) (ψ' : B → ∀ l, e'.X l) :
    Sites ℚ e.X e'.X e.d e'.d where
  Z := (insert 0 (univ.image e.d ∪ univ.image e'.d) : Finset E2)
  place z := z
  p l := ⟨e.d l, by simp⟩
  p' l := ⟨e'.d l, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ β, (∀ l, e.d l = z → x l = ψ β l) ∧ ∀ l, e'.d l = z → x' l = ψ' β l then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun β => and_congr (forall₂_congr fun l hl => ?_)
      (forall₂_congr fun l hl => ?_)) rfl rfl
    · rw [h l (Subtype.ext hl)]
    · rw [h' l (Subtype.ext hl)]

theorem img_of_select {e : End B} {e' : End A} {φ : B → A} (hφ : Function.Injective φ) {ψ : B → ∀ l, e.X l}
    (he : Det e ψ) (ψ' : B → ∀ l, e'.X l) (hwt : ∀ l x, e'.wt l x = 0) (hone : ∀ β, e'.T (φ β) (ψ' β) = 1)
    (hsel : ∀ α x' β₀, e'.T α x' ≠ 0 → (∀ l, e'.d l = 0 → x' l = ψ' β₀ l) → ∃ β, α = φ β ∧ x' = ψ' β)
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (hlab : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.w0 ≤ e'.w0) : (push e φ).Img e' := by
  classical
  refine Relation.ReflTransGen.single ⟨hd, selectionSites e e' ψ ψ', fun α x => ?_, fun _ x x' _ _ => ?_⟩
  · have key : ∀ x', (∏ z, (selectionSites e e' ψ ψ').A z x x') * e'.T α x' ≠ 0 → ∃ β, α = φ β ∧ x' = ψ' β := by
      intro x' h
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
      have h₀ := prod_ne_zero_iff.1 h₁ ⟨0, mem_insert_self _ _⟩ (mem_univ _)
      obtain ⟨β₀, -, hβ₀⟩ := (ite_ne_right_iff.1 h₀).1
      exact hsel α x' β₀ h₂ hβ₀
    by_cases hα : ∃ β, φ β = α
    · obtain ⟨β, rfl⟩ := hα
      rw [Fintype.sum_eq_single (ψ' β) fun x' hx' => by
        by_contra h
        obtain ⟨β', h₁, h₂⟩ := key x' h
        exact hx' (hφ h₁ ▸ h₂)]
      change Function.extend φ e.T 0 (φ β) x = _
      rw [hφ.extend_apply, hone, mul_one]
      by_cases hx : x = ψ β
      · subst hx
        exact (he.one β).trans (prod_eq_one fun z _ => ite_eq_left ⟨β, fun l _ => rfl, fun _ _ => rfl⟩).symm
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
        refine (he.zero β x hx).trans
          (prod_eq_zero (mem_univ ((selectionSites e e' ψ ψ').p l)) (ite_eq_right ?_)).symm
        rintro ⟨β', h₁, h₂⟩
        exact hl ((h₁ l rfl).trans (hlab l β β' h₂).symm)
    · change Function.extend φ e.T 0 α x = _
      rw [Function.extend_apply' _ _ _ hα]
      refine (sum_eq_zero fun x' _ => ?_).symm
      by_contra h
      obtain ⟨β, h₁, -⟩ := key x' h
      exact hα ⟨β, h₁.symm⟩
  · rw [tot_eq (e := push e φ) he.wt, tot_eq hwt]
    exact hw

theorem push_id (e : End A) : push e id = e := by
  unfold push
  rw [Function.extend_id]

theorem Det.eq_of_ne {e : End A} {ψ} (h : Det e ψ) {ω x} (hx : e.T ω x ≠ 0) : x = ψ ω :=
  by_contra fun H => hx (h.zero ω x H)

theorem det_img {e e' : End A} {ψ ψ'} (he : Det e ψ) (he' : Det e' ψ')
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (hlab : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.w0 ≤ e'.w0) : e.Img e' := by
  have := img_of_select Function.injective_id he ψ' he'.wt he'.one
    (fun α _ _ h _ => ⟨α, rfl, he'.eq_of_ne h⟩) hd hlab hw
  rwa [push_id] at this

namespace Det
variable {e : End A} {ψ : A → ∀ l, e.X l} {e' : End B} {ψ' : B → ∀ l, e'.X l}

theorem plain (A : Type) [Fintype A] : Det (End.plain A) fun ω _ => ω where
  one _ := by classical exact ite_eq_left rfl
  zero _ _ h := by classical exact ite_eq_right fun H => h (funext fun _ => H)
  wt _ _ := rfl

theorem up (h : Det e ψ) (c : ℝ) : Det (e.up c) ψ := ⟨h.one, h.zero, h.wt⟩
theorem flip (h : Det e ψ) : Det e.flip ψ := ⟨h.one, h.zero, h.wt⟩
theorem scale (h : Det e ψ) (t : ℝ) : Det (e.scale t) ψ :=
  ⟨h.one, h.zero, fun l x => (congrArg (t * ·) (h.wt l x)).trans (mul_zero t)⟩
theorem comap (h : Det e ψ) (f : B → A) : Det (e.comap f) fun β => ψ (f β) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩

theorem mul (h : Det e ψ) (h' : Det e' ψ') :
    Det (e.mul e') fun ω => Sum.rec (ψ ω.1) (ψ' ω.2) where
  one ω := (congrArg₂ (· * ·) (h.one ω.1) (h'.one ω.2)).trans (mul_one 1)
  zero ω x hx := by
    by_contra H
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 H
    refine hx (funext ?_)
    rintro (l | l)
    exacts [congrFun (h.eq_of_ne h₁) l, congrFun (h'.eq_of_ne h₂) l]
  wt := by
    rintro (l | l) x
    exacts [h.wt l x, h'.wt l x]

theorem pi {P : Type} [Fintype P] {A : P → Type} {e : ∀ p, End (A p)} {ψ : ∀ p, A p → ∀ l, (e p).X l}
    (h : ∀ p, Det (e p) (ψ p)) : Det (End.pi e) fun ω l => ψ l.1 (ω l.1) l.2 where
  one ω := prod_eq_one fun p _ => (h p).one _
  zero ω x hx := by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
    exact prod_eq_zero (mem_univ l.1) ((h l.1).zero _ _ fun H => hl (congrFun H l.2))
  wt l x := (h l.1).wt l.2 x

end Det

private theorem blk_push (a : ι → End B) [Fintype ι] {φ : B → A} (hφ : Function.Injective φ) (i : ι) (β : B) :
    (End.blk fun i => push (a i) φ).T (i, φ β) = (End.blk a).T (i, β) := by
  funext z
  simp only [End.blk, push, hφ.extend_apply]

private theorem blk_push_zero (a : ι → End B) [Fintype ι] {φ : B → A} (i : ι) {α : A} (hα : α ∉ Set.range φ) :
    (End.blk fun i => push (a i) φ).T (i, α) = 0 := by
  funext z
  simp only [End.blk, push, Function.extend_apply' _ _ _ hα, WeightedPlacedTensor.active, Pi.zero_apply, ite_self, sum_const_zero]

theorem ex_pencil_push [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat) {φ : B → A}
    (hφ : Function.Injective φ) (s G : ℝ) (b : κ → End B) (a : ι → End B) (m : Matrix κ ι ℚ) :
    (pencil s b a m).ex F G = Real.exp (s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)) / G) *
      (pencil s (fun k => push (b k) φ) (fun i => push (a i) φ) m).ex F G := by
  classical
  have hT : (pencil s (fun k => push (b k) φ) (fun i => push (a i) φ) m).T = (pencil s b a m).T := by
    funext z
    simp only [pencil, WeightedPlacedTensor.up, link, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    refine sum_congr rfl fun k _ => (Fintype.sum_of_injective φ hφ _ _ (fun α hα => ?_) fun β => ?_).symm
    · refine sum_eq_zero fun i _ => mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
      exact congrFun (blk_push_zero b k hα) _
    · simp only [blk_push _ hφ]
      rfl
  have h : (pencil s (fun k => push (b k) φ) (fun i => push (a i) φ) m) =
      ((pencil s b a m).withTensor (pencil s (fun k => push (b k) φ) (fun i => push (a i) φ) m).T).up
        (-(s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)))) := by
    simp only [pencil, WeightedPlacedTensor.up, WeightedPlacedTensor.withTensor, link, End.blk, push]
    congr 1
    ring
  rw [h, hT, WeightedPlacedTensor.ex_up, ← mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, one_mul]
  rfl

end AbcFoundations.Tiling.TileCover
