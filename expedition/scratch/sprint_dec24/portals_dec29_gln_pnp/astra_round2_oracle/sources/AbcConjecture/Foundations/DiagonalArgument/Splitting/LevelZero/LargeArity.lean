module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.LevelZero.CycleLayout
public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Rounds

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l T T' z D₀ mo km σ₁ nb₀ : ℕ} [hz : Fact (2 ≤ z)] {𝓜 : WordOperationMenu l} {Vi : Val} {Pl U C : Type} [Fintype Pl]
  [Fintype U] [Fintype C]

abbrev initialAmbient (h : HasFac 𝓜 Vi) (D₀ mo z : ℕ) [Fact (2 ≤ z)] (P : SplittingParameters) (p : UseSizes) (km σ₁ nb₀ : ℕ) {Lg : Type}
    [Fintype Lg] (f : (Lg → BitWord l) → WeightRing) : SplittingSetting :=
  ⟨menuAlphabet h D₀ mo, Lg, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, km, σ₁, nb₀, f⟩

def CopyCycleNode.op {A : Type} (ε : Bits T' × Bits l ≃+ Bits T) (arg : C → A → Bits T × (Pl ⊕ U)) (φ : C → (A → F) → WeightRing)
    (t₀ : A) : CopyCycleNode C A Pl U → Bool → (Option A → BitWord l) → WeightRing
  | .inl c, false => fun a => ind (a (some c.2) = a none)
  | .inl c, true => if c.2 = t₀ then fun a => ∏ q, φ c.1 fun r => a (some r) (q + (ε.symm (arg c.1 r).1).2) else 1
  | .inr _, _ => 1

lemma CopyCycleNode.prod_op {A : Type} [Fintype A] (ε : Bits T' × Bits l ≃+ Bits T) (arg : C → A → Bits T × (Pl ⊕ U))
    (φ : C → (A → F) → WeightRing) (t₀ : A) (a : CopyCycleNode C A Pl U × Bits T' → Option A → BitWord l) :
    ∏ v, ∏ b, CopyCycleNode.op ε arg φ t₀ v.1 b (a v) = ind (∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none) *
      ∏ g, ∏ c, ∏ q, φ c fun r => a (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2) := by
  rw [Fintype.prod_prod_type_right]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, CopyCycleNode.op, ite_apply, Pi.one_apply,
    prod_const_one, mul_one, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, prod_ind]
  rw [mul_comm]
  exact congrArg (· * _) (ind_congr ⟨fun h c t g => h g (c, t), fun h g c => h c.1 c.2 g⟩)

lemma card_arity_eq : card (@Ar Vi) = Vi.a + 3 := by simp [add_comm]

lemma state0 (h : HasFac 𝓜 Vi) (hm : 2 * 2 ^ l ≤ mo) (ha : Vi.a + 3 ≤ z) {P : SplittingParameters} {p : UseSizes}
    (hV : Vi.IsBoundedValues D₀ 0 P.i₀) (ε : Bits T' × Bits l ≃+ Bits T) (arg : C → @Ar Vi → Bits T × (Pl ⊕ U))
    (rel : C → @Fac Vi) {f : (Bits T → Pl → F) → WeightRing}
    (hf : ∀ x, f x = ∑ u : Bits T → U → F, ∏ g, ∏ c, @Fac.ev Vi (rel c) fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2)
    {σ : Equiv.Perm (CopyCycleNode C (@Ar Vi) Pl U)} {ρ : Equiv.Perm (@Ar Vi)} (s1 : ∀ p, CopyCycleNode.vr arg (σ p) = CopyCycleNode.vr arg p)
    (s2 : ∀ (β : Type) (w : _ → β), (∀ p, w p = w (σ p)) → ∀ p q, CopyCycleNode.vr arg q = CopyCycleNode.vr arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : _ → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') (Gd : (Empty → F) → Prop)
    {f' : (Pl × Bits T' → BitWord l) → WeightRing} (hf' : ∀ x, f' x = f fun g q => x (q, (ε.symm g).1) (ε.symm g).2) :
    IsSplittingState (initialAmbient h D₀ mo z P p km σ₁ nb₀ f') 0 (card (CopyCycleNode C (@Ar Vi) Pl U × Bits T') * (Vi.a + 6)) Gd (fun _ => f')
      fun _ (a : CopyCycleNode C (@Ar Vi) Pl U × Bits T' → Option (@Ar Vi) → BitWord l) =>
        ind ((∀ p g, a (p, g) none = a (σ p, g + (CopyCycleNode.off ε arg p - CopyCycleNode.off ε arg (σ p))) none) ∧
          ∀ p g r, a (p, g) (some r) = a (CopyCycleNode.rot ρ p, g) (some r)) := by
  have z2 := hz.out
  refine ⟨Bool, inferInstance, fun v i _ => CopyCycleNode.st v i, fun v b _ => CopyCycleNode.op ε arg (fun c => @Fac.ev Vi (rel c))
    (.inl 0) v.1 b, by simp [Ctx.sz]; omega, by simp [Ctx.sz]; omega,
    fun _ _ => (O.const _).mono (by simp [Ctx.sz]) zero_le, fun _ _ => (O.const _).mono (by simp [Ctx.sz]) zero_le,
    ?_, fun κ _ => ?_, fun κ o => CopyCycleNode.st_unique o, fun κ x => ?_⟩
  · rintro ⟨c | c, g⟩ (_ | _) _
    · exact MenuAt.eq h ..
    · simp only [CopyCycleNode.op]
      split_ifs
      exacts [MenuAt.fac h hV hm (rel c.1) some _, MenuAt.one]
    all_goals exact MenuAt.one
  · refine (sum_le_card_nsmul _ _ (card (Option (@Ar Vi)) + card Bool) fun v _ =>
      add_le_add (card_le_univ _) (card_le_univ _)).trans ?_
    rw [Fintype.card_option, card_arity_eq, Fintype.card_bool]
    exact le_rfl
  · dsimp only
    rw [hf', hf]
    simp only [← CopyCycleNode.prod_factors_assignment ε arg x (fun c => @Fac.ev Vi (rel c)) (.inl 0)]
    refine (CopyCycleNode.sum_cons ε arg x s1 s2 r2 fun a => ∏ g, ∏ c, ∏ q, @Fac.ev Vi (rel c) fun r =>
      a (.inl (c, .inl 0), g) (some r) (q + (ε.symm (arg c r).1).2)).trans (sum_congr rfl fun a _ => ?_)
    rw [prod_mul_distrib, prod_ind, CopyCycleNode.prod_op, ← mul_assoc, mul_right_comm, ind_mul, ind_mul]
    exact congrArg (· * _) (ind_congr ⟨fun k => ⟨⟨k.1, k.2⟩, k.3, k.4⟩, fun k => ⟨k.1.1, k.1.2, k.2.1, k.2.2⟩⟩)

lemma card_copyCycleNode_le {A : Type} [Fintype A] {y : ℕ} (hA : 3 ≤ card A) (hy : 1 ≤ y) (hP : card Pl ≤ y) (hU : card U ≤ y)
    (hC : card C ≤ y) : card (CopyCycleNode C A Pl U) ≤ 2 * card A * y := by
  have := Nat.mul_le_mul_right (card A) hC
  have := Nat.mul_le_mul_right y hA
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  nlinarith

theorem level0 (h : HasFac 𝓜 Vi) (hm : 2 * 2 ^ l ≤ mo) (ha : Vi.a + 3 ≤ z) {P : SplittingParameters} {p : UseSizes}
    (hV : Vi.IsBoundedValues D₀ 0 P.i₀) {D : Type} [Fintype D] (hD : 4 ≤ card D) (ε : Bits T' × Bits l ≃+ Bits T) {y : ℕ}
    (hy : 1 ≤ y) (hP : card Pl ≤ y) {f : (Bits T → Pl → F) → WeightRing} (hf : @HasCoverNet Vi _ _ y f) {B : ℕ}
    (hB : B = card D * (2 * ((Vi.a + 3) ^ 2 * y * 2 ^ T'))) :
    PS (initialAmbient h D₀ mo z P p km σ₁ nb₀ fun x : Pl × Bits T' → BitWord l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2)
      0 D 0 B (Vi.a + 3) (2 * (Vi.a + 3) * y) T' B (B ^ 2) := by
  obtain ⟨U, C, _, _, arg, rel, h1, h2, h3⟩ := hf
  obtain ⟨σ, s1, s2⟩ := cyc_fibre (CopyCycleNode.vr arg)
  obtain ⟨ρ, r2⟩ := cyc (@Ar Vi)
  obtain ⟨β, hβ⟩ : ∃ β : D → Bool, β.Surjective := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := D) (le_trans (by simp) hD)
    exact ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨α, hα⟩ : ∃ α, α = Vi.a + 3 := ⟨_, rfl⟩
  let en : Fin α ≃ @Ar Vi := (Fintype.equivFinOfCardEq (card_arity_eq.trans hα.symm)).symm
  have hY : card (CopyCycleNode C (@Ar Vi) Pl U) ≤ 2 * α * y := by
    simpa only [card_arity_eq, hα] using card_copyCycleNode_le (A := @Ar Vi) (card_arity_eq ▸ Nat.le_add_left ..) hy hP h1 h2
  have hX : card (CopyCycleNode C (@Ar Vi) Pl U × Bits T') * α ≤ 2 * (α ^ 2 * y * 2 ^ T') := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hY (by simp : _ ≤ 2 ^ T'))).trans_eq (by ring)
  have hS := state0 (km := km) (σ₁ := σ₁) (nb₀ := nb₀) (p := p) h hm ha hV ε arg rel h3 s1 s2 r2 (Good σ₁ nofun)
    fun _ => rfl
  rw [← hα] at hB ha ⊢
  generalize hN : card (CopyCycleNode C (@Ar Vi) Pl U × Bits T') = nX at hX hS
  have hB' : card D * (nX * α) ≤ B := hB ▸ Nat.mul_le_mul_left _ hX
  have hB4 : 4 * (nX * α) ≤ B := (Nat.mul_le_mul_right _ hD).trans hB'
  have hl : ∀ k, cond (β k) α 1 ≤ α := fun k => by cases β k; exacts [by simp; omega, le_rfl]
  let π : Bool → Equiv.Perm (CopyCycleNode C (@Ar Vi) Pl U × Bits T') := fun b => Equiv.prodShear (cond b (CopyCycleNode.rot ρ) σ) fun p =>
    Equiv.addRight (cond b 0 (CopyCycleNode.off ε arg p - CopyCycleNode.off ε arg (σ p)))
  let cell : Bool → Fin z → Option (@Ar Vi) := fun b j =>
    cond b (if e : j.1 < α then some (en ⟨j, e⟩) else none) none
  refine ⟨_, _, ⟨(.inr none, 0)⟩, fun k => π (β k), card D * (nX * α ^ 2), ?_, ⟨_, _, .refl _, hY, fun k =>
    mem_Cm.2 ⟨_, fun p => cond (β k) 0 (CopyCycleNode.off ε arg p - CopyCycleNode.off ε arg (σ p)), fun _ _ => rfl⟩⟩,
    ⟨Empty, Option (@Ar Vi), inferInstance, inferInstance, fun k _ => cell (β k), fun k _ _ => cond (β k) α 1, nofun,
      _, by simp, Ref.refl _, (hS.mono le_rfl ?_).congr fun ω a => ind_congr ?_, fun _ _ => IsShortObservable.const _,
      fun k _ _ => ?_, fun ω _ => ?_⟩, ?_⟩
  · rw [hN, Nat.cast_le]
    nlinarith [Nat.zero_le (nX * Vi.a)]
  · nlinarith [Nat.zero_le (nX * Vi.a)]
  · refine (hβ.forall (p := fun b => ∀ o (j : Fin z), j.1 < cond b α 1 →
      a o (cell b j) = a (π b o) (cell b j))).symm.trans (Bool.forall_bool.trans (and_congr ?_ ?_))
    · exact ⟨fun k p g => k (p, g) ⟨0, by omega⟩ one_pos, fun k o _ _ => k o.1 o.2⟩
    · refine ⟨fun k p g r => ?_, fun k o j hj => ?_⟩
      · simpa [cell, π] using k (p, g) ⟨en.symm r, (en.symm r).2.trans_le ha⟩ (en.symm r).2
      · simpa [cell, π, show j.1 < α from hj] using k o.1 o.2 (en ⟨j, hj⟩)
  · exact hl k
  · refine (sum_le_card_nsmul _ _ (nX * α ^ 2 : ℝ) fun k _ => (sum_le_card_nsmul _ _ (α ^ 2 : ℝ) fun o _ => ?_).trans
      (by rw [card_univ, hN, nsmul_eq_mul])).trans (by rw [card_univ, nsmul_eq_mul])
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (hl k)) 2
  · rw [hN]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 hB') 2)
    push_cast
    ring

end
end AbcFoundations.Diagonal.Splitting
