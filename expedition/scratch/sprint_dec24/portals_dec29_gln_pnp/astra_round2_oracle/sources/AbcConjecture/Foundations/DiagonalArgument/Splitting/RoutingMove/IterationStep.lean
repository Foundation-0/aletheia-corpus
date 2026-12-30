module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.RoutingMove.RouterUses

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace RoutingMove

section obs
variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : Ctx (Fin z) z} {R N ι H G Λ : Type} [Fintype ι] [Fintype H] [Fintype G]
  {c c' L β ld : ℕ} {𝓦 : WordAlphabet}

lemma isShortObservable_sum {ν : (R → F) → N} (h : IsShortObservable Γ c ν) (r : ι → R) (f : ι → N → F → ℕ) (hι : IsSmallType z c' ι)
    (hf : ∀ j n t, f j n t ≤ L) : IsShortObservable Γ (2 * c + 2 * (c' + L) + 410) fun ω => ∑ j, f j (ν ω) (ω (r j)) :=
  (h.sum' (fun j => some (r j)) f (hι.mono (Nat.le_add_right _ L)) le_rfl
    (fun n b => (sum_le_card_nsmul _ _ _ fun j _ => hf j n _).trans (zmul hι (exponent_le_pow L)))
    (base_pow_le_pow_of_le (c := 0) zero_le)).mono ((zmul (exponent_le_pow 2) le_rfl).trans (base_pow_le_pow_of_le (by omega))) le_rfl

lemma small_useBitIndex : IsSmallType z (card H + 4) (RouterUseIndexBit z H) :=
  (IsSmallType.prod (IsSmallType.prod IsSmallType.fin (IsSmallType.cst H)) (IsSmallType.cst (Bool ⊕ Unit))).mono (by simp; omega)

lemma routerLoad_le (h β ld : ℕ) (s : UseState) : routerLoad h β ld s ≤ ld + 1 + 2 * β * h := by
  cases s <;> simp [routerLoad]

variable {r : (R → F) → ℕ} (hr : IsShortObservable Γ c r) (bt : RouterUseIndexBit z H → R)
include hr

lemma isShortObservable_sum_width : IsShortObservable Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => ∑ i, wid β ld (r ω) (fun i => ω (bt i)) i :=
  isShortObservable_sum hr bt (fun i n t => if i.1.1 < n ∧ t = 1 then routerLoad (card H) β ld (st3 i.2) else 0) small_useBitIndex
    fun i n t => by split_ifs; exacts [routerLoad_le .., zero_le]

lemma isShortObservable_offset (i : RouterUseIndexBit z H) : IsShortObservable Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => off (wid β ld (r ω) fun i => ω (bt i)) i :=
  isShortObservable_sum hr bt (fun i' n t => if Fintype.equivFin _ i' < Fintype.equivFin _ i then
    (if i'.1.1 < n ∧ t = 1 then routerLoad (card H) β ld (st3 i'.2) else 0) else 0) small_useBitIndex
    fun i n t => by split_ifs; exacts [routerLoad_le .., zero_le, zero_le]

lemma isShortObservable_bad (i : Option (Fin z × H)) : IsShortObservable Γ (2 * c + 2 * card H + 2000) fun ω => bad (r ω) (fun i => ω (bt i)) i := by
  rcases i with _ | j
  · have h := (hr.cnt bt (fun i n t => ¬ i.1.1 < n ∧ t = 1) small_useBitIndex).map (· ≠ 0)
    exact (h.mono (by omega)).congr fun ω => by simp [bad]
  · exact ((hr.pair (IsShortObservable.pi fun t => IsShortObservable.read (bt (j, t)))).map fun s => j.1 < s.1 ∧ ¬ IsOneHot s.2).mono
      (by simp; omega)

lemma isShortObservable_routerUsesOpAtNode (fl : G → Equiv.Perm H) (A : H → RouterTable 𝓦.W H G β ld) (cu : H → Fin z × H → Bool × Fin β → Λ)
    (v : H) (i : RouterUseIndexBit z H ⊕ Option (Fin z × H)) : IsShortObservable Γ (3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000)
    fun ω => routerUsesOpAtNode fl A cu (r ω) (fun i => ω (bt i)) v i := by
  rcases i with i | i
  · exact (((hr.pair (IsShortObservable.read (bt i))).pair (isShortObservable_offset (β := β) (ld := ld) hr bt i)).map fun s =>
      packOp (z := z) (edge fl) (fun v w => A i.1.2 (st3 i.2) v fun l => w (l.map (cu v i.1) id))
        (i.1.1 < s.1.1 ∧ s.1.2 = 1) s.2 v).mono (by omega)
  · exact ((isShortObservable_bad hr bt i).map fun (s : Prop) (_ : Λ ⊕ (H × G) × Fin z → 𝓦.W) => (ind (¬ s) : WeightRing)).mono (by omega)
end obs

section labels
variable {R U X' H : Type} [Fintype R] [Fintype U] [Fintype X'] [Fintype H] {lab : R → Option (ℕ × Bool)}
  {σ i z : ℕ}

abbrev labelsAfterRoutingEpoch (lab : R → Option (ℕ × Bool)) (U : Type) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim lab fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma good_inl_of_good_labS {ω} (h : Good σ (labelsAfterRoutingEpoch lab U i) ω) : Good σ lab fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)

lemma good_flags {ω} (h : Good σ (labelsAfterRoutingEpoch lab U i) ω) (c : Bool) : nb (fun u : U => ω (.inr (u, .inl c)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl c)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, c))

lemma sum_heavy_le_of_good {ω} (h : Good σ (labelsAfterRoutingEpoch lab (X' × Fin z × H) i) ω) (r : X' → ℕ) :
    ∑ o, heavy (r o) (fun i : RouterUseIndexBit z H => ω (.inr ((o, i.1), i.2))) ≤ 2 * σ := by
  have k : ∀ o, heavy (r o) (fun i : RouterUseIndexBit z H => ω (.inr ((o, i.1), i.2))) ≤
      ∑ c : Bool, nb fun j : Fin z × H => ω (.inr ((o, j), .inl c)) = 1 := fun o =>
    (predicateCount_mono fun _ h => h.2).trans_eq (by simp only [predicateCount_eq_sum_ite]; exact Fintype.sum_prod_type_right _)
  refine (sum_le_sum fun o _ => k o).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ σ fun c _ => ?_).trans_eq (by simp)
  exact (predicateCount_prod fun u : X' × Fin z × H => ω (.inr (u, .inl c)) = 1).ge.trans (good_flags h c)

lemma cost_sum_sq_loads_le_light_add_heavy {β ld : ℕ} {ω} (h : Good σ (labelsAfterRoutingEpoch lab (X' × Fin z × H) i) ω) (r : X' → ℕ) (hr : ∀ o, r o ≤ z) :
    ∑ o, (∑ j, wid β ld (r o) (fun i : RouterUseIndexBit z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 8 * card H * (2 * β * card H) ^ 2 * (z * σ) := by
  have k := sum_heavy_le_of_good h r
  calc _ ≤ ∑ o, (2 * (r o * card H * (ld + 1)) ^ 2 + 4 * card H * (2 * β * card H) ^ 2 * z *
        heavy (r o) fun i : RouterUseIndexBit z H => ω (.inr ((o, i.1), i.2))) := sum_le_sum fun o _ => by
        refine ((Nat.pow_le_pow_left (load_le _) 2).trans add_sq_le).trans ?_
        have := (heavyActiveUseCount_le (r := r o) fun i : RouterUseIndexBit z H => ω (.inr ((o, i.1), i.2))).trans
          (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (hr o)))
        generalize heavy (r o) (fun i : RouterUseIndexBit z H => ω (.inr ((o, i.1), i.2))) = f at this ⊢
        rw [mul_add, mul_pow _ f]
        have := Nat.mul_le_mul_left (2 * (2 * β * card H) ^ 2 * f) this
        nlinarith
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ k).trans_eq (by ring)) _
end labels

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]

def Tests {W Λ : Type} {z β : ℕ} (cu : H → Fin z × H → Bool × Fin β → Λ) (r : ℕ) (x : H → Λ → W) : Prop :=
  ∀ u : Fin z × H, u.1 < r → ∀ v t, x v (cu v u (true, t)) = x (v + u.2) (cu (v + u.2) u (false, t))

theorem epoch (fl : G → Equiv.Perm H) (β ld c : ℕ) : ∃ c', c ≤ c' ∧ ∀ (𝒜 : SplittingSetting) (X X' R Λ : Type) [Fintype X]
    [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) (lab : R → Option (ℕ × Bool))
    (V : (R → F) → (𝒜.Lg → 𝒜.W) → WeightRing) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (r : X' → (R → F) → ℕ)
    (cu : H → Fin 𝒜.z × H → Bool × Fin β → Λ) (N N' : ℕ), 𝒜.IsAdmissibleSplittingSetting → 𝒜.k < 𝒜.km →
    HasRouterGadget 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → Ref 𝒜.P 𝒜.k 𝒜.f lab V → (∀ o, IsShortObservable 𝒜.Γ c (r o)) →
    (∀ o κ, c' * r o κ ≤ 𝒜.z) → card R ≤ 𝒜.nb → card X * 𝒜.Γ.sz c' ≤ 𝒜.nb →
    (∀ κ, Good 𝒜.σ₁ lab κ → ∑ o, (r o κ + 1) ≤ N') →
    IsSplittingState 𝒜 c N (Good 𝒜.σ₁ lab) V (fun κ a => ind (q κ a ∧ ∀ o, Tests cu (r o κ) fun v => a (ε (o, v)))) →
    ∃ (R' Λ' : Type) (_ : Fintype R') (_ : Fintype Λ') (lab' : R' → Option (ℕ × Bool))
      (V' : (R' → F) → (𝒜.Lg → 𝒜.W) → WeightRing) (ι : R → R') (μ : Λ → Λ') (M : X' → (R' → F) → ℕ)
      (cm : H → (H × G) × Fin 𝒜.z → Λ'), card R' ≤ card R + 3 * card X * 𝒜.z ∧ Ref 𝒜.P (𝒜.k + 1) 𝒜.f lab' V' ∧
      (∀ ω, Good 𝒜.σ₁ lab' ω → Good 𝒜.σ₁ lab fun i => ω (ι i)) ∧ (∀ o, IsShortObservable 𝒜.Γ c' (M o)) ∧
      (∀ o ω, M o ω ≤ c' * r o fun i => ω (ι i)) ∧
      (∀ ω, Good 𝒜.σ₁ lab' ω → ∑ o, M o ω ^ 2 ≤
        2 * ∑ o, ((r o fun i => ω (ι i)) * card H * (ld + 1)) ^ 2 + c' * (𝒜.z * 𝒜.σ₁)) ∧
      IsSplittingState (𝒜.next 1) c' (N + c' * N') (Good 𝒜.σ₁ lab') V' fun ω (a : X → Λ' → 𝒜.W) =>
        ind (q (fun i => ω (ι i)) (fun x l => a x (μ l)) ∧
          ∀ o, NetworkCondition (edgeEndpoint fl) (fun _ => M o ω) fun v s => a (ε (o, v)) (cm v s)) := by
  obtain ⟨L, hL⟩ : ∃ L, L = card H * (ld + 1 + 4 * β * card H) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = card H * (card H * card G * L + 4 * card H + 1) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = 3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = c + c₁ + 4 * card H + card (H × G) + 20 + L + n₁ +
    8 * card H * (2 * β * card H) ^ 2 := ⟨_, rfl⟩
  refine ⟨c', by omega, fun 𝒜 X X' R Λ _ _ _ _ ε lab V q r cu N N' ok hk hH hR hr hz h1 h2 hN h => ?_⟩
  choose A hA hA' using hH
  have hX : card X = card X' * card H := by rw [← Fintype.card_congr ε, Fintype.card_prod]
  have hU : card (X' × Fin 𝒜.z × H) = card X * 𝒜.z := by simp [hX]; ring
  have hz1 : 𝒜.z ≤ 𝒜.Γ.sz c' := ((pow_one _).ge.trans pow_le_size₂).trans (szl (by omega))
  obtain ⟨V', hR', s1⟩ := IsSplittingState.step (U := X' × Fin 𝒜.z × H) (B := Unit) ok hk hR q
    (fun κ a u => u.2.1 < r u.1 κ → ∀ v t, a (ε (u.1, v)) (cu v u.2 (true, t)) =
      a (ε (u.1, v + u.2.2)) (cu (v + u.2.2) u.2 (false, t)))
    (fun κ a u s => if u.2.1 < r u.1 κ then
      useWeight (𝓦 := (𝒜.next 1).toAlphabet) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (cu v u.2 t)) s else ind (s = none))
    (fun κ a u => code (u.2.1 < r u.1 κ)
      (useWeight (𝓦 := (𝒜.next 1).toAlphabet) fl (A u.2.2) fun v t => a (ε (u.1, v)) (cu v u.2 t)))
    (fun κ a u => by
      by_cases hu : u.2.1 < r u.1 κ
      · simp only [hu, ite_true, forall_const]
        exact ok.1 ▸ hA u.2.2 fun v t => a (ε (u.1, v)) (cu v u.2 t)
      · simpa only [hu, ite_false, false_imp_iff] using Tri.idle 𝒜.p)
    (fun κ a u s => by convert code_sum _ _ s) (fun κ a u b => code_zero _ _) h1
    ((Nat.mul_le_mul_left _ (szl (by omega))).trans h2) (hU ▸ (Nat.mul_le_mul_left _ hz1).trans h2)
    (h.congr fun κ a => by simp only [prod_ind, ind_mul, Tests, Prod.forall])
  let bt : X' → RouterUseIndexBit 𝒜.z H → R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) := fun o i => .inr ((o, i.1), i.2)
  let M : X' → (R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F) → ℕ := fun o ω =>
    ∑ i, wid β ld (r o fun i => ω (.inl i)) (fun i => ω (bt o i)) i
  have hM : ∀ o ω, M o ω ≤ c' * r o fun i => ω (.inl i) := fun o ω =>
    (load_le' _).trans (Nat.mul_le_mul_right _ (by omega))
  have oM : ∀ o, IsShortObservable 𝒜.Γ c₁ (M o) := fun o => (isShortObservable_sum_width ((hr o).comp Sum.inl) (bt o)).mono (by omega)
  have s2 := IsSplittingState.rw0 (𝒜 := 𝒜.next 1) (Q := Unit) (en := edgeEndpoint fl) (c₂ := 2 * card H + card (H × G) + 10)
    (U := (H × G) × Fin 𝒜.z) (C' := RouterUseIndexBit 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) (N' := n₁ * N')
    (Lk := fun ω a => ind (q (fun i => ω (.inl i)) a)) ((IsSmallType.prod (IsSmallType.cst _) IsSmallType.fin).mono (by omega))
    ((IsSmallType.sum small_useBitIndex (show IsSmallType 𝒜.z (1 + card H + 0 + 1) (Option (Fin 𝒜.z × H)) by
      rw [IsSmallType, Fintype.card_option]
      exact add_le_pow_add_succ (c := 1 + card H) (c' := 0) (IsSmallType.prod IsSmallType.fin (IsSmallType.cst H)) (pow_zero _).ge)).mono (by omega))
    (fun _ v o => ε (o, v)) (fun _ _ _ _ h => congrArg Prod.fst (ε.injective h)) id
    (fun _ o v s => (oM o).map fun m => (∃ c, edgeEndpoint fl s.1 c = v) ∧ s.2 < m)
    (fun _ o v i => hc₁ ▸ isShortObservable_routerUsesOpAtNode (𝓦 := (𝒜.next 1).toAlphabet) ((hr o).comp Sum.inl) (bt o) fl A cu v i)
    (fun _ o ω => go_routerUsesOpAtNode (𝓦 := (𝒜.next 1).toAlphabet) fl A hA' cu (fun i => ω (bt o i)) ((hM o ω).trans (hz ..)))
    (fun ω hω => by
      rw [Fintype.sum_unique, ← hL, ← hn₁, ← mul_sum]
      exact Nat.mul_le_mul_left _ (hN _ (good_inl_of_good_labS hω)))
    (s1.congr fun ω a => by simp only [Fintype.prod_unique, Fintype.prod_prod_type (α₁ := X')]; rfl)
  refine ⟨_, _, _, _, _, V', Sum.inl, Sum.inl, M, fun v s => .inr (((), v), s), ?_, hR', fun ω => good_inl_of_good_labS,
    fun o => (oM o).mono (by omega), hM, fun ω hω => ?_,
    (s2.mono ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)).congr fun ω a => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod _ (Bool ⊕ Unit), hU]; simp; ring_nf; rfl
  · exact (cost_sum_sq_loads_le_light_add_heavy hω _ fun o => (Nat.le_mul_of_pos_left _ (by omega)).trans (hz o _)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  · rw [Fintype.card_prod Unit, Fintype.card_unit]; omega
  · simp only [ind_mul, Unique.forall_iff, id]; rfl

end RoutingMove

end
end AbcFoundations.Diagonal.Splitting
