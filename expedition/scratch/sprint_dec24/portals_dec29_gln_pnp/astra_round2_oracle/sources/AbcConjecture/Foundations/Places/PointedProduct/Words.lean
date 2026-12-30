module

public import AbcConjecture.Foundations.Places.PointedProduct.Independence

@[expose] public section

open Filter Topology
noncomputable section
namespace AbcFoundations
universe u
open PP PP.Sub

variable {R : Type} [CommRing R] {A B ι κ : Type} [Fintype ι] [Fintype κ]

private theorem FW.exists_rename' (f : A → B) (w : FW R A ι) :
    ∃ w' : FW R B ι, ∀ (M : PP.{u} R) (U : B → M.Sub Unit), w'.eval U = w.eval fun a => U (f a) := by
  induction w with
  | gen a => exact ⟨.gen (f a), fun _ _ => rfl⟩
  | bot ι => exact ⟨.bot ι, fun _ _ => rfl⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.inf w', fun M U => congrArg₂ (· ⊓ ·) (hw M U) (hw' M U)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.sup w', fun M U => congrArg₂ (· ⊔ ·) (hw M U) (hw' M U)⟩
  | map t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.map t, fun M U => congrArg (Sub.map t) (hw M U)⟩
  | comap t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.comap t, fun M U => congrArg (Sub.comap t) (hw M U)⟩

private theorem FW.exists_pi_const (w : FW R A ι) (κ : Type) [Fintype κ] : ∃ w' : FW R A (ι × κ),
    ∀ (M : PP.{u} R) (U : A → M.Sub Unit), w'.eval U = Sub.pi fun _ : κ => w.eval U := by
  have key : ∀ s : Finset κ, ∃ w' : FW R A (ι × κ), ∀ (M : PP.{u} R) (U : A → M.Sub Unit),
      w'.eval U = s.inf fun k => (w.eval U).comap (sel R fun i => (i, k)) := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact ⟨(FW.bot Unit).comap 0, fun _ _ => comap_zero _⟩
    | cons k s _ ih =>
      obtain ⟨w', hw'⟩ := ih
      exact ⟨(w.comap (sel R fun i => (i, k))).inf w', fun M U => by rw [Finset.inf_cons, ← hw']; rfl⟩
  simpa only [pi_eq] using key Finset.univ

private theorem FW.exists_tens' (w : FW R A ι) (w' : FW R A κ) : ∃ p : FW R A (ι × κ),
    ∀ (M : PP.{u} R) (U : A → M.Sub Unit), p.eval U = (w.eval U).tens (w'.eval U) := by
  classical
  obtain ⟨a, ha⟩ := FW.exists_pi_const.{u} w κ
  obtain ⟨b, hb⟩ := FW.exists_pi_const.{u} w' ι
  refine ⟨a.inf (b.comap fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0), fun M U => ?_⟩
  rw [tens, ← ha, ← hb]
  rfl

theorem FW.eventually_eval_mem {I : Type*} {l : Filter I} {M : I → PP.{u} R}
    {𝒱 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, PP.Closed (𝒱 i)) {U : ∀ i, A → (M i).Sub Unit}
    (h : ∀ a, ∀ᶠ i in l, U i a ∈ 𝒱 i Unit) (w : FW R A ι) : ∀ᶠ i in l, w.eval (U i) ∈ 𝒱 i ι := by
  induction w with
  | gen a => exact h a
  | bot ι => exact .of_forall fun i => (c i).bot ι
  | inf _ _ h h' => exact (h.and h').mono fun i hi => (c i).inf _ hi.1 _ hi.2
  | sup _ _ h h' => exact (h.and h').mono fun i hi => (c i).sup _ hi.1 _ hi.2
  | map t _ h => exact h.mono fun i hi => (c i).map t _ hi
  | comap t _ h => exact h.mono fun i hi => (c i).comap t _ hi

theorem FiniteLengthSystem.length_tensor_of_tendsto {I : Type*} {l : Filter I} [l.NeBot] {M : I → FiniteLengthSystem.{u} R} {N : FiniteLengthSystem.{u} R}
    {U : ∀ i, A → (M i).Sub Unit} {V : A → N.Sub Unit}
    (lim : ∀ {ι : Type} [Fintype ι] (w : FW R A ι), Tendsto (fun i => FiniteLengthSystem.lg (M := M i) (w.eval (U i))) l
      (𝓝 (FiniteLengthSystem.lg (M := N) (w.eval V))))
    {𝒱 𝒱' : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, PP.Closed (𝒱 i)) (c' : ∀ i, PP.Closed (𝒱' i))
    (h : ∀ i, (M i).Indep (𝒱 i) (𝒱' i)) {p p' : A → Prop} (hp : ∀ a, p a → ∀ᶠ i in l, U i a ∈ 𝒱 i Unit)
    (hp' : ∀ a, p' a → ∀ᶠ i in l, U i a ∈ 𝒱' i Unit) {S : N.Sub ι} {T : N.Sub κ}
    (hS : PP.Word (Set.range fun a : Subtype p => V a) ι S) (hT : PP.Word (Set.range fun a : Subtype p' => V a) κ T) :
    FiniteLengthSystem.lg (M := N) (S.tens T) = FiniteLengthSystem.lg S * FiniteLengthSystem.lg T := by
  obtain ⟨w, rfl⟩ := (PP.word_iff_eval _ _).1 hS
  obtain ⟨w', rfl⟩ := (PP.word_iff_eval _ _).1 hT
  obtain ⟨s, hs⟩ := FW.exists_rename'.{u} Subtype.val w
  obtain ⟨t, ht⟩ := FW.exists_rename'.{u} Subtype.val w'
  obtain ⟨q, hq⟩ := FW.exists_tens'.{u} s t
  rw [← hs, ← ht, ← hq]
  refine tendsto_nhds_unique (lim q) (((lim s).mul (lim t)).congr' ?_)
  filter_upwards [FW.eventually_eval_mem c (U := fun i (a : Subtype p) => U i a) (fun a => hp a a.2) w,
    FW.eventually_eval_mem c' (U := fun i (a : Subtype p') => U i a) (fun a => hp' a a.2) w'] with i hi hi'
  rw [hq, hs, ht, h i _ hi _ hi']

end AbcFoundations
