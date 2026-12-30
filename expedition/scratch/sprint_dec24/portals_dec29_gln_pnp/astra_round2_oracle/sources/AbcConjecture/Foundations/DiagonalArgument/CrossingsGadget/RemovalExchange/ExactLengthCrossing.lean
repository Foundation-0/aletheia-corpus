module

public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.FourWordCrossing
public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.RemovalExchange.IterationNets

@[expose] public section

namespace AbcFoundations.Diagonal.RemovalExchange
open Finset SortingNetworks Classical
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val] {D i x w s : ℕ} {p : UseSizes}

abbrev Tabs (x w : ℕ) := (c : Fin (x + 1)) → Fin 4 → (Fin w → F) → (Ln x w → F) → (Ln c w → F) →
  (Ln (x + 1 - c) w → F) → WeightRing

def hat (P : Tabs x w) (c : Fin (x + 1)) (X : Fin 4 → Ln x w → F) : WeightRing :=
  ∑ θ, ∑ f₀, ∑ f₁, ∑ t₀, ∑ t₁,
    P c 0 θ (X 0) f₀ t₀ * P c 1 θ (X 1) f₀ t₁ * P c 2 θ (X 2) f₁ t₁ * P c 3 θ (X 3) f₁ t₀

structure ExactLengthCrossingData (D i : ℕ) (p : UseSizes) (x w s : ℕ) where
  P : Tabs x w
  G : Bool → (Fin 4 → Ln x w → F) → WeightRing
  netP : ∀ {ι : Type} [Nonempty ι] (c : Fin (x + 1)) v {θ : (ι → F) → Fin w → F} {X : (ι → F) → Ln x w → F}
    {f : (ι → F) → Ln c w → F} {t : (ι → F) → Ln (x + 1 - c) w → F},
    (∀ k, Lit (θ · k)) → (∀ k, Lit (X · k)) → (∀ k, Lit (f · k)) → (∀ k, Lit (t · k)) →
    IsNormBoundedNet D i s fun z => P c v (θ z) (X z) (f z) (t z)
  netG : ∀ {ι : Type} b {X : (ι → F) → Fin 4 → Ln x w → F}, (∀ v k, Lit (X · v k)) → IsPlainNet s fun z => G b (X z)
  nrmG : ∀ b X, nrm D (G b X) ≤ 2 ^ (2 * s)
  tri : ∀ X, Tri D i p (X 0 = X 2 ∧ X 1 = X 3) fun st => st.elim (∑ c, hat P c X) (G · X)

lemma ExactLengthCrossingData.gnG (S : ExactLengthCrossingData D i p x w s) {ι : Type} (b) {X : (ι → F) → Fin 4 → Ln x w → F}
    (h : ∀ v k, Lit (X · v k)) : IsNormBoundedNet D i s fun z => S.G b (X z) :=
  ⟨S.netG b h, fun z => ⟨(S.tri (X z)).ep (some b), S.nrmG ..⟩⟩

lemma sum_supp {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → WeightRing)
    (h : ∀ y, H y ≠ 0 → ∀ q, (¬ ∃ a, e a = q) → y q = 0) : ∑ y, H y = ∑ y, H (Function.extend e y 0) := by
  rw [← pad_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases q : H y = 0
  · simp [q]
  · rw [ind_pos (h y q), one_mul]

lemma sum_four_eq_sum_extend {A A' B : Type} [Fintype A] [Fintype A'] [Fintype B] (e : A ↪ B) (e' : A' ↪ B)
    (H : (B → F) → (B → F) → (B → F) → (B → F) → WeightRing) (h : ∀ a b c d, H a b c d ≠ 0 →
      (∀ q, (¬ ∃ a, e a = q) → a q = 0 ∧ b q = 0) ∧ ∀ q, (¬ ∃ a, e' a = q) → c q = 0 ∧ d q = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, H a b c d = ∑ a, ∑ b, ∑ c, ∑ d, H (Function.extend e a 0) (Function.extend e b 0)
      (Function.extend e' c 0) (Function.extend e' d 0) := by
  have ex : ∀ {f : (B → F) → WeightRing}, ∑ y, f y ≠ 0 → ∃ y, f y ≠ 0 := fun h =>
    (exists_ne_zero_of_sum_ne_zero h).imp fun _ => And.right
  refine (sum_supp e _ fun a k q hq => ?_).trans (sum_congr rfl fun a _ => (sum_supp e _ fun b k q hq => ?_).trans
    (sum_congr rfl fun b _ => (sum_supp e' _ fun c k q hq => ?_).trans
    (sum_congr rfl fun c _ => sum_supp e' _ fun d k q hq => ((h _ _ _ _ k).2 q hq).2)))
  · obtain ⟨b, k⟩ := ex k; obtain ⟨c, k⟩ := ex k; obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).1 q hq).1
  · obtain ⟨c, k⟩ := ex k; obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).1 q hq).2
  · obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).2 q hq).1

lemma sum_fin4 {α : Type} [Fintype α] (H : α → α → α → α → WeightRing) :
    ∑ u : Fin 4 → α, H (u 0) (u 1) (u 2) (u 3) = ∑ a, ∑ b, ∑ c, ∑ d, H a b c d := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u 0, u 1, u 2, u 3), fun q => ![q.1, q.2.1, q.2.2.1, q.2.2.2],
    fun u => by ext j : 1; fin_cases j <;> rfl, fun _ => rfl⟩ _ _ fun _ => rfl

def lo (c : Fin (x + 1)) : Ln c w ↪ Ln (x + 1) w :=
  (Fin.castLEEmb c.2.le).prodMap (.refl _)
def hi (c : Fin (x + 1)) : Ln (x + 1 - c) w ↪ Ln (x + 1) w :=
  ⟨fun q => (⟨c + q.1, by omega⟩, q.2), fun q q' h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) h.2⟩
lemma mem_lo {c : Fin (x + 1)} {q : Ln (x + 1) w} (h : q.1.1 < c.1) : ∃ a, lo c a = q := ⟨(⟨q.1, h⟩, q.2), rfl⟩
lemma mem_hi {c : Fin (x + 1)} {q : Ln (x + 1) w} (h : ¬ q.1.1 < c.1) : ∃ a, hi c a = q :=
  ⟨(⟨q.1 - c, by omega⟩, q.2), Prod.ext (Fin.ext (Nat.add_sub_cancel' (not_lt.1 h))) rfl⟩

lemma lit_extend {α β ι : Type} [Nonempty ι] (e : α → β) {f : (ι → F) → α → F} (hf : ∀ k, Lit (f · k)) (b) :
    Lit fun z => Function.extend e (f z) 0 b := Lit.dite (fun _ => hf _) fun _ => .const _

theorem sq_of_quad (h : Quad D i p x w s) : Nonempty (ExactLengthCrossingData D i p x w s) := by
  obtain ⟨A, G, hA, hG, nA, nG, -, supp, tri⟩ := h
  let A' := fun c v θ X (f t : Ln (x + 1) w → F) => A c v (Sum.elim θ (Sum.elim X fun q => cond q.1 t f q.2))
  have s0 : ∀ c v θ X f t, A' c v θ X f t ≠ 0 → ∀ q, (¬ ∃ a, lo c a = q) → f q = 0 := fun c v θ X f t h q hq =>
    supp c v _ h false q (by simpa using mt mem_lo hq)
  have s1 : ∀ c v θ X f t, A' c v θ X f t ≠ 0 → ∀ q, (¬ ∃ a, hi c a = q) → t q = 0 := fun c v θ X f t h q hq =>
    supp c v _ h true q (by simpa using mt mem_hi hq)
  refine ⟨fun c v θ X f t => A' c v θ X (Function.extend (lo c) f 0) (Function.extend (hi c) t 0),
    fun b X => G b fun q => X q.1 q.2, fun c v _ _ _ _ h1 h2 h3 h4 => IsNormBoundedNet.comp ⟨hA c v, nA c v⟩ ?_,
    fun b _ h => (hG b).comp fun q => h q.1 q.2, fun b X => nG b _, fun X => ?_⟩
  · rintro (k | k | ⟨_ | _, k⟩)
    exacts [h1 k, h2 k, lit_extend _ h3 k, lit_extend _ h4 k]
  have := tri fun q => X q.1 q.2
  simp only [← funext_iff] at this
  convert this using 2 with st
  rcases st with _ | b
  swap; · rfl
  refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => ?_
  have e : ∀ u : Fin 4 → Ln (x + 1) w → F, ∏ v, A c v (Sum.elim θ (Sum.elim (X v) fun q => u (sdOf v q.1) q.2)) =
      A' c 0 θ (X 0) (u 0) (u 2) * A' c 1 θ (X 1) (u 0) (u 3) * A' c 2 θ (X 2) (u 1) (u 3) *
        A' c 3 θ (X 3) (u 1) (u 2) := fun u => by
    have k : ∀ v, (fun q : Bool × Ln (x + 1) w => u (sdOf v q.1) q.2) =
        fun q => cond q.1 (u (sdOf v true)) (u (sdOf v false)) q.2 := fun v => funext fun ⟨b, k⟩ => by cases b <;> rfl
    simp only [k, Fin.prod_univ_four]
    rfl
  simp only [e]
  rw [sum_fin4 fun a b c' d => A' c 0 θ (X 0) a c' * A' c 1 θ (X 1) a d * A' c 2 θ (X 2) b d * A' c 3 θ (X 3) b c',
    sum_four_eq_sum_extend (lo c) (hi c) _ fun a b c' d h => ?_]
  simp only [ne_eq, mul_eq_zero, not_or] at h
  exact ⟨fun q hq => ⟨s0 _ _ _ _ _ _ h.1.1.1 q hq, s0 _ _ _ _ _ _ h.2 q hq⟩,
    fun q hq => ⟨s1 _ _ _ _ _ _ h.2 q hq, s1 _ _ _ _ _ _ h.1.2 q hq⟩⟩

end
end AbcFoundations.Diagonal.RemovalExchange
