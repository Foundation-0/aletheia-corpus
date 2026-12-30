module

public import Mathlib
import AbcConjecture.Foundations.Preliminaries.Convex.Farkas.Cone

@[expose] public section

namespace AbcFoundations.Farkas

variable {A B : Type*}

noncomputable def comb (c : A → B →₀ ℤ) (n : A →₀ ℕ) : B →₀ ℤ := n.sum fun a k => k • c a

private noncomputable def gain (γ : A → ℝ) (n : A →₀ ℕ) : ℝ := n.sum fun a k => (k : ℝ) * γ a

private theorem comb_add (c : A → B →₀ ℤ) (n n' : A →₀ ℕ) : comb c (n + n') = comb c n + comb c n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

private theorem comb_single (c : A → B →₀ ℤ) (a : A) (k : ℕ) : comb c (Finsupp.single a k) = k • c a :=
  Finsupp.sum_single_index (zero_smul _ _)

private theorem gain_add (γ : A → ℝ) (n n' : A →₀ ℕ) : gain γ (n + n') = gain γ n + gain γ n' :=
  Finsupp.sum_add_index' (by simp) (by simp [add_mul])

private theorem gain_single (γ : A → ℝ) (a : A) (k : ℕ) : gain γ (Finsupp.single a k) = k * γ a :=
  Finsupp.sum_single_index (by simp)

private noncomputable def combHom (c : A → B →₀ ℤ) : (A →₀ ℕ) →+ (B →₀ ℤ) where
  toFun := comb c
  map_zero' := Finsupp.sum_zero_index
  map_add' := comb_add c

private noncomputable def gainHom (γ : A → ℝ) : (A →₀ ℕ) →+ ℝ where
  toFun := gain γ
  map_zero' := Finsupp.sum_zero_index
  map_add' := gain_add γ

private theorem comb_surjective {c : A → B →₀ ℤ} (pos : ∀ b, ∃ n, comb c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, comb c n = -Finsupp.single b 1) (v : B →₀ ℤ) : ∃ n, comb c n = v := by
  change v ∈ AddMonoidHom.mrange (combHom c)
  induction v using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add v w hv hw => exact add_mem hv hw
  | single b k =>
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (combHom c) from pos b) m
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (combHom c) from neg b) m

private theorem map_eq_sum (F : (B →₀ ℤ) →+ ℝ) (v : B →₀ ℤ) :
    F v = v.sum fun b k => (k : ℝ) * F (Finsupp.single b 1) := by
  conv_lhs => rw [← v.sum_single, map_finsuppSum]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [← zsmul_eq_mul, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

section Symmetry

variable {G : Type*} [Group G]

private noncomputable def move {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) : (X →₀ R) →+ (X →₀ R) :=
  Finsupp.mapDomain.addMonoidHom (g • ·)

private theorem move_single {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) (x : X) (r : R) :
    move g (Finsupp.single x r) = Finsupp.single (g • x) r :=
  Finsupp.mapDomain_single

private noncomputable def trace {X R : Type*} [MulAction G X] [AddCommMonoid R] (H : Subgroup G) [Fintype H] :
    (X →₀ R) →+ (X →₀ R) :=
  ∑ h : H, move (h : G)

private theorem trace_apply {X R : Type*} [MulAction G X] [AddCommMonoid R] (H : Subgroup G) [Fintype H]
    (v : X →₀ R) : trace H v = ∑ h : H, move (h : G) v :=
  AddMonoidHom.finsetSum_apply _ _ _

variable [MulAction G B]

private noncomputable def drift (B : Type*) [MulAction G B] (s : Set G) : AddSubgroup (B →₀ ℤ) :=
  AddSubgroup.closure {v | ∃ g ∈ s, ∃ b : B, v = Finsupp.single (g • b) 1 - Finsupp.single b 1}

private theorem drift_mono {s t : Set G} (hst : s ⊆ t) : drift B s ≤ drift B t :=
  AddSubgroup.closure_mono fun _ ⟨g, hg, h⟩ => ⟨g, hst hg, h⟩

private theorem trace_drift {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {v : B →₀ ℤ}
    (hv : v ∈ drift B s) : trace H v = 0 := by
  refine (AddSubgroup.closure_le (trace H).ker).2 ?_ hv
  rintro _ ⟨g, hg, b, rfl⟩
  have hshift : trace H (Finsupp.single (g • b) (1 : ℤ)) = trace H (Finsupp.single b 1) := by
    simp only [trace_apply, move_single]
    exact Fintype.sum_equiv (Equiv.mulRight (⟨g, hs hg⟩ : H)) _ _ fun h => by simp [mul_smul]
  simp [map_sub, hshift]

variable [MulAction G A]

private theorem move_row {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (g : G) (a : A) :
    move g (c a) = c (g • a) := by
  ext b
  obtain ⟨b, rfl⟩ := MulAction.surjective g b
  rw [hc]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

private theorem comb_move {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (g : G)
    (n : A →₀ ℕ) : comb c (move g n) = move g (comb c n) := by
  induction n using Finsupp.induction_linear with
  | zero => simp [comb]
  | add n n' hn hn' => simp only [map_add, comb_add, hn, hn']
  | single a k => rw [move_single, comb_single, comb_single, map_nsmul, move_row hc]

omit [MulAction G B] in
private theorem gain_move {γ : A → ℝ} (hγ : ∀ (g : G) a, γ (g • a) = γ a) (g : G) (n : A →₀ ℕ) :
    gain γ (move g n) = gain γ n := by
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add n n' hn hn' => simp only [map_add, gain_add, hn, hn']
  | single a k => rw [move_single, gain_single, gain_single, hγ]

private theorem gain_nonpos_of_mem_drift {c : A → B →₀ ℤ} {γ : A → ℝ}
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (cycle : ∀ n : A →₀ ℕ, comb c n = 0 → gain γ n ≤ 0)
    {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {n : A →₀ ℕ} (hn : comb c n ∈ drift B s) :
    gain γ n ≤ 0 := by
  have hcomb : comb c (trace H n) = 0 := by
    rw [← trace_drift hs hn, trace_apply, trace_apply]
    exact (map_sum (combHom c) _ _).trans (Finset.sum_congr rfl fun h _ => comb_move hc h n)
  have hgain : gain γ (trace H n) = Fintype.card H * gain γ n := by
    rw [trace_apply, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact (map_sum (gainHom γ) _ _).trans (Finset.sum_congr rfl fun h _ => gain_move hγ h n)
  have hcard : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  exact nonpos_of_mul_nonpos_right (hgain ▸ cycle _ hcomb) hcard

omit [MulAction G A] in
private noncomputable def consequences (G : Type*) [Group G] [MulAction G B] (c : A → B →₀ ℤ) (γ : A → ℝ) :
    AddSubmonoid ((B →₀ ℤ) × ℝ) where
  carrier := {x | ∃ (s : Finset G) (n : A →₀ ℕ), comb c n - x.1 ∈ drift B (s : Set G) ∧ gain γ n = x.2}
  zero_mem' := ⟨∅, 0, by simp [comb], by simp [gain]⟩
  add_mem' := by
    classical
    rintro x y ⟨s, n, hn, hn'⟩ ⟨t, m, hm, hm'⟩
    refine ⟨s ∪ t, n + m, ?_, by rw [gain_add, hn', hm', Prod.snd_add]⟩
    rw [comb_add, Prod.fst_add, add_sub_add_comm, Finset.coe_union]
    exact add_mem (drift_mono Set.subset_union_left hn) (drift_mono Set.subset_union_right hm)

omit [MulAction G A] in
private theorem comb_mem_consequences (c : A → B →₀ ℤ) (γ : A → ℝ) (n : A →₀ ℕ) :
    (comb c n, gain γ n) ∈ consequences G c γ :=
  ⟨∅, n, by simp, rfl⟩

omit [MulAction G A] in
private theorem drift_mem_consequences (c : A → B →₀ ℤ) (γ : A → ℝ) (g : G) (b : B) :
    (Finsupp.single b 1 - Finsupp.single (g • b) 1, (0 : ℝ)) ∈ consequences G c γ :=
  ⟨{g}, 0, AddSubgroup.subset_closure ⟨g, by simp, b, by simp [comb]⟩, by simp [gain]⟩

end Symmetry

theorem exists_invariant_solution {G : Type*} [Group G] [MulAction G A] [MulAction G B]
    (hG : ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)))
    (c : A → B →₀ ℤ) (γ : A → ℝ)
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (cycle : ∀ n : A →₀ ℕ, comb c n = 0 → (n.sum fun a k => (k : ℝ) * γ a) ≤ 0)
    (pos : ∀ b, ∃ n, comb c n = Finsupp.single b 1) (neg : ∀ b, ∃ n, comb c n = -Finsupp.single b 1) :
    ∃ f : B → ℝ, (∀ a, γ a ≤ (c a).sum fun b k => (k : ℝ) * f b) ∧ ∀ (g : G) b, f (g • b) = f b := by
  have hgain : NoGain (consequences G c γ) := by
    rintro t ⟨s, n, hn, rfl⟩
    have := hG s
    have := Fintype.ofFinite (Subgroup.closure (s : Set G))
    exact gain_nonpos_of_mem_drift hc hγ cycle Subgroup.subset_closure (by simpa using hn)
  have hall : ∀ v, ∃ t, (v, t) ∈ consequences G c γ := fun v => by
    obtain ⟨n, rfl⟩ := comb_surjective pos neg v
    exact ⟨_, comb_mem_consequences c γ n⟩
  obtain ⟨F, hF⟩ := hgain.exists_additive hall
  have hdrop : ∀ (g : G) b, F (Finsupp.single (g • b) 1) ≤ F (Finsupp.single b 1) := fun g b => by
    simpa using hF _ _ (drift_mem_consequences c γ g b)
  refine ⟨fun b => F (Finsupp.single b 1), fun a => ?_, fun g b => le_antisymm (hdrop g b) ?_⟩
  · rw [← map_eq_sum]
    simpa [comb_single, gain_single] using hF _ _ (comb_mem_consequences c γ (Finsupp.single a 1))
  · simpa using hdrop g⁻¹ (g • b)

end AbcFoundations.Farkas
