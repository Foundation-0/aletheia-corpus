module

public import Mathlib

@[expose] public section

open Finset
namespace AbcFoundations.Tiling.UniformWords

variable {X X' Z Z' G : Type*} [DecidableEq Z] [DecidableEq Z']

theorem card_image_congr {s : Finset X} {f : X → Z} {f' : X → Z'} (h : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ f' a = f' b) :
    #(s.image f) = #(s.image f') := by
  classical
  have h₁ : #((s.image fun a => (f a, f' a)).image Prod.fst) = #(s.image fun a => (f a, f' a)) := by
    refine card_image_of_injOn ?_
    simp only [coe_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    exact Prod.ext e ((h a ha b hb).1 e)
  have h₂ : #((s.image fun a => (f a, f' a)).image Prod.snd) = #(s.image fun a => (f a, f' a)) := by
    refine card_image_of_injOn ?_
    simp only [coe_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    exact Prod.ext ((h a ha b hb).2 e) e
  rw [image_image] at h₁ h₂
  exact h₁.trans h₂.symm

variable [Fintype X] [Group G] [MulAction G X]

def Invariant (G : Type*) [Group G] [MulAction G X] (L : X → Z) : Prop :=
  ∀ (g : G) ω ω', L (g • ω) = L (g • ω') ↔ L ω = L ω'

def fibre (L L' : X → Z) (z : Z) : Finset Z := image L {ω | L' ω = z}

theorem card_fibre_smul {L L' : X → Z} (hL : Invariant G L) (hL' : Invariant G L') (g : G) (ω : X) :
    #(fibre L L' (L' (g • ω))) = #(fibre L L' (L' ω)) := by
  classical
  have : ({η | L' η = L' (g • ω)} : Finset X) = image (g • ·) {η | L' η = L' ω} := by
    ext η
    obtain ⟨η, rfl⟩ := MulAction.surjective g η
    simp [hL' g]
  rw [fibre, this, image_image]
  exact card_image_congr fun a _ b _ => hL g a b

omit [Group G] [MulAction G X] in
theorem card_image_eq_sum {L L' : X → Z} (h : ∀ ω ω', L ω = L ω' → L' ω = L' ω') :
    #(univ.image L) = ∑ z ∈ univ.image L', #(fibre L L' z) := by
  rw [← card_biUnion]
  · congr 1
    ext z
    simp only [fibre, mem_image, mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨ω, e⟩ => ⟨_, ⟨ω, rfl⟩, ω, rfl, e⟩, fun ⟨_, _, ω, _, e⟩ => ⟨ω, e⟩⟩
  · intro z _ z' _ hne
    refine disjoint_left.2 fun y hy hy' => hne ?_
    simp only [fibre, mem_image, mem_filter, mem_univ, true_and] at hy hy'
    obtain ⟨ω, rfl, rfl⟩ := hy
    obtain ⟨ω', rfl, e⟩ := hy'
    exact h _ _ e.symm

omit [DecidableEq Z] in
theorem exists_index (s : Finset Z) : ∃ φ : Z → ℕ, Set.InjOn φ s ∧ ∀ z ∈ s, φ z < #s := by
  classical
  refine ⟨fun z => if hz : z ∈ s then s.equivFin ⟨z, hz⟩ else 0, fun z hz z' hz' e => ?_, fun z hz => by simp [hz]⟩
  simp only [mem_coe.1 hz, mem_coe.1 hz', dite_true] at e
  simpa using s.equivFin.injective (Fin.ext e)

variable [MulAction.IsPretransitive G X] [Nonempty X]

theorem exists_register {L L' : X → Z} (hL : Invariant G L) (hL' : Invariant G L')
    (h : ∀ ω ω', L ω = L ω' → L' ω = L' ω') :
    ∃ (n : ℕ) (f : X → Fin n), #(univ.image L) = n * #(univ.image L') ∧
      ∀ ω ω', L ω = L ω' ↔ L' ω = L' ω' ∧ f ω = f ω' := by
  obtain ⟨ω₀⟩ := ‹Nonempty X›
  have hn (ω : X) : #(fibre L L' (L' ω)) = #(fibre L L' (L' ω₀)) := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G ω₀ ω
    exact card_fibre_smul hL hL' g ω₀
  have hmem {ω ω' : X} (e : L' ω = L' ω') : L ω ∈ fibre L L' (L' ω') := mem_image_of_mem _ (by simpa using e)
  choose φ hφ hlt using fun z => exists_index (fibre L L' z)
  refine ⟨#(fibre L L' (L' ω₀)), fun ω => ⟨φ (L' ω) (L ω), hn ω ▸ hlt _ _ (hmem rfl)⟩, ?_, fun ω ω' => ?_⟩
  · rw [card_image_eq_sum h, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨ω, -, rfl⟩ := mem_image.1 hz
    exact hn ω
  · rw [Fin.mk.injEq]
    refine ⟨fun e => ⟨h _ _ e, by rw [h _ _ e, e]⟩, fun ⟨e', e⟩ => ?_⟩
    rw [e'] at e
    exact hφ _ (hmem e') (hmem rfl) e

theorem exists_frame {q : ℕ} (L : Fin (q + 1) → X → Z) (hL : ∀ m, Invariant G (L m))
    (h : ∀ (i : Fin q) ω ω', L i.castSucc ω = L i.castSucc ω' → L i.succ ω = L i.succ ω')
    (h0 : Function.Injective (L 0)) (hq : ∀ ω ω', L (Fin.last q) ω = L (Fin.last q) ω') :
    ∃ (n : Fin q → ℕ) (e : X ≃ ∀ i, Fin (n i)),
      (∀ i, #(univ.image (L i.castSucc)) = n i * #(univ.image (L i.succ))) ∧
      ∀ m ω ω', L m ω = L m ω' ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  classical
  choose n f hn hf using fun i : Fin q => exists_register (hL i.castSucc) (hL i.succ) (h i)
  have hle (i i' : Fin q) : i.castSucc ≤ i'.castSucc ↔ i' = i ∨ i.succ ≤ i'.castSucc := by
    simp only [Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega
  have hlast (i : Fin q) : ¬ Fin.last q ≤ i.castSucc := (Fin.castSucc_lt_last i).not_ge
  have hlab (ω ω' : X) (m) : L m ω = L m ω' ↔ ∀ i : Fin q, m ≤ i.castSucc → f i ω = f i ω' := by
    induction m using Fin.reverseInduction with
    | last => simp [hq ω ω', hlast]
    | cast i ih => simp only [hf, ih, hle, or_imp, forall_and, forall_eq, and_comm]
  have hcard (m) : #(univ.image (L m)) = ∏ i with m ≤ i.castSucc, n i := by
    induction m using Fin.reverseInduction with
    | last =>
      obtain ⟨ω₀⟩ := ‹Nonempty X›
      rw [filter_false_of_mem fun i _ => hlast i, prod_empty, funext fun ω => hq ω ω₀, image_const univ_nonempty,
        card_singleton]
    | cast i ih =>
      have : univ.filter (fun i' : Fin q => i.castSucc ≤ i'.castSucc) =
          insert i (univ.filter fun i' : Fin q => i.succ ≤ i'.castSucc) := by
        ext i'
        simp only [mem_filter, mem_univ, true_and, mem_insert, hle]
      rw [hn, ih, this, prod_insert (by simp)]
  have hbij : Function.Bijective fun ω i => f i ω := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun ω ω' e => h0 ((hlab ω ω' 0).2 fun i _ => congrFun e i), ?_⟩
    rw [← card_univ, ← card_image_of_injective univ h0, hcard]
    simp
  exact ⟨n, Equiv.ofBijective _ hbij, hn, fun m ω ω' => hlab ω ω' m⟩

end AbcFoundations.Tiling.UniformWords
