/-
The rank criterion. If subspaces `U₁,…,Uₘ` of linear forms satisfy
`dim (∑_{i ∈ S} Uᵢ) ≥ 2|S| - 1` for every nonempty `S`, then some `uᵢ ∈ Uᵢ` have
nonzero product in the squarefree algebra, and hence one sign vector has nonzero
projection on every `Uᵢ`.
-/
import Conjectures.SwitchingMainEigenvalues.Koszul
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Conjectures.SwitchingMainEigenvalues

open AlternatingMap Finset

variable {n m p : ℕ} (U : Fin m → Submodule ℝ (F n))

/-- The space of formal symbols: one block for each subspace. -/
abbrev Sym := (i : Fin m) → U i

/-- The linear forms attached to the symbols. -/
def forms : Sym U →ₗ[ℝ] F n := ∑ i, (U i).subtype ∘ₗ LinearMap.proj i

/-- Keep only the symbols of the blocks in `S`. -/
def keep (S : Finset (Fin m)) : Sym U →ₗ[ℝ] Sym U :=
  LinearMap.pi fun i => if i ∈ S then LinearMap.proj i else 0

lemma keep_apply (S : Finset (Fin m)) (w : Sym U) (i : Fin m) :
    keep U S w i = if i ∈ S then w i else 0 := by
  unfold keep
  rw [LinearMap.pi_apply]
  split_ifs <;> rfl

lemma keep_keep (S T : Finset (Fin m)) : keep U S ∘ₗ keep U T = keep U (S ∩ T) := by
  refine LinearMap.ext fun w => funext fun i => ?_
  rw [LinearMap.comp_apply, keep_apply, keep_apply, keep_apply]
  by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp [h1, h2]

/-- The forms of the blocks in `S`. -/
def formsOn (S : Finset (Fin m)) : Sym U →ₗ[ℝ] F n := forms U ∘ₗ keep U S

lemma formsOn_apply (S : Finset (Fin m)) (w : Sym U) :
    formsOn U S w = ∑ i ∈ S, (w i : F n) := by
  simp only [formsOn, forms, LinearMap.comp_apply, LinearMap.sum_apply, Submodule.subtype_apply,
    LinearMap.proj_apply, keep_apply, apply_ite Subtype.val, ZeroMemClass.coe_zero]
  rw [sum_ite_mem, univ_inter]

lemma formsOn_keep (S T : Finset (Fin m)) : formsOn U S ∘ₗ keep U T = formsOn U (S ∩ T) := by
  rw [formsOn, LinearMap.comp_assoc, keep_keep, formsOn]

lemma D_keep (S T : Finset (Fin m)) (ω : C (Sym U) n p) :
    (D (formsOn U S) ω).compLinearMap (keep U T)
      = D (formsOn U (S ∩ T)) (ω.compLinearMap (keep U T)) := by
  rw [D_comp, formsOn_keep]

/-- `ω` only involves the symbols of blocks in `S`. -/
def Supp (S : Finset (Fin m)) (ω : C (Sym U) n p) : Prop := ω.compLinearMap (keep U S) = ω

/-- Every term of `ω` uses a symbol from each block in `T`. -/
def Uses (T : Finset (Fin m)) (ω : C (Sym U) n p) : Prop :=
  ∀ j ∈ T, ω.compLinearMap (keep U (univ.erase j)) = 0

lemma inter_univ_erase (S : Finset (Fin m)) (j : Fin m) : S ∩ univ.erase j = S.erase j := by
  rw [inter_erase, inter_univ]

lemma comp_keep_keep (ω : C (Sym U) n p) (S T : Finset (Fin m)) :
    (ω.compLinearMap (keep U S)).compLinearMap (keep U T) = ω.compLinearMap (keep U (S ∩ T)) := by
  rw [← keep_keep]
  rfl

lemma Supp.mono {S S' : Finset (Fin m)} {ω : C (Sym U) n p} (h : Supp U S ω) (hS : S ⊆ S') :
    ω.compLinearMap (keep U S') = ω := by
  conv_lhs => rw [← h]
  rw [comp_keep_keep, inter_eq_left.2 hS, h]

lemma Supp.erase {S : Finset (Fin m)} {ω : C (Sym U) n p} (h : Supp U S ω) {j : Fin m}
    (hj : j ∉ S) : ω.compLinearMap (keep U (univ.erase j)) = ω := by
  conv_lhs => rw [← h]
  rw [comp_keep_keep, inter_univ_erase, erase_eq_of_notMem hj, h]

lemma Supp.restrict {S : Finset (Fin m)} {ω : C (Sym U) n p} (h : Supp U S ω) (j : Fin m) :
    Supp U (S.erase j) (ω.compLinearMap (keep U (univ.erase j))) := by
  unfold Supp
  conv_rhs => rw [← h]
  rw [comp_keep_keep, comp_keep_keep]
  congr 2
  ext k
  simp
  tauto

lemma Uses.restrict {T : Finset (Fin m)} {ω : C (Sym U) n p} (h : Uses U T ω) (j : Fin m) :
    Uses U T (ω.compLinearMap (keep U (univ.erase j))) := by
  intro k hk
  rw [comp_keep_keep, inter_comm, ← comp_keep_keep, h k hk]
  ext v
  simp

lemma Supp.D {S : Finset (Fin m)} {ω : C (Sym U) n p} (h : Supp U S ω) :
    Supp U S (D (formsOn U S) ω) := by
  unfold Supp at h ⊢
  rw [D_keep, inter_self, h]

lemma Uses.D {S T : Finset (Fin m)} {ω : C (Sym U) n p} (h : Uses U T ω) :
    Uses U T (D (formsOn U S) ω) := by
  intro k hk
  rw [D_keep, h k hk, D_zero]

/-- Boundaries inside the subcomplex `K_T(S)`, in exterior and coefficient degree `p`. -/
def KBdry (S T : Finset (Fin m)) : (p : ℕ) → C (Sym U) n p → Prop
  | 0, ω => ω = 0
  | p + 1, ω => ∃ η : C (Sym U) n p,
      Supp U S η ∧ Uses U T η ∧ Homog p η ∧ D (formsOn U S) η = ω

lemma iSup_le_range (S : Finset (Fin m)) :
    (⨆ i ∈ S, U i) ≤ LinearMap.range (formsOn U S) := by
  refine iSup₂_le fun i hi x hx => ⟨Pi.single i ⟨x, hx⟩, ?_⟩
  rw [formsOn_apply, sum_eq_single_of_mem i hi]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]

variable (hU : ∀ S : Finset (Fin m), S.Nonempty →
  2 * S.card ≤ Module.finrank ℝ (⨆ i ∈ S, U i : Submodule ℝ (F n)) + 1)

include hU

/-- The cohomology of `K_T(S)` vanishes in degree `|S| - 1` for proper subsets `T`. -/
lemma vanishing (T : Finset (Fin m)) : ∀ (S : Finset (Fin m)) (p : ℕ), T ⊆ S → T ≠ S →
    S.card = p + 1 → ∀ ω : C (Sym U) n p, Supp U S ω → Uses U T ω → Homog p ω →
      D (formsOn U S) ω = 0 → KBdry U S T p ω := by
  induction T using Finset.induction_on with
  | empty =>
    intro S p _ _ hS ω hω _ hq hD
    have hr : p + p < Module.finrank ℝ (LinearMap.range (formsOn U S)) := by
      have h1 := hU S (card_pos.1 (by omega))
      have h2 := Submodule.finrank_mono (iSup_le_range U S)
      omega
    have h := exact_of_lt_rank _ (Sym U) (formsOn U S) rfl p p hr ω hq hD
    cases p with
    | zero => exact h
    | succ p =>
      obtain ⟨η, hη, hηq⟩ := h
      refine ⟨η.compLinearMap (keep U S), ?_, fun j hj => absurd hj (notMem_empty j),
        fun v M hM => hηq _ M (by omega), ?_⟩
      · unfold Supp
        rw [comp_keep_keep, inter_self]
      · have h := D_keep U S S η
        rw [inter_self, hη, hω] at h
        exact h.symm
  | insert j T hj ih =>
    intro S p hsub hne hS ω hω huse hq hD
    have hjS : j ∈ S := hsub (mem_insert_self _ _)
    have hTS : T ⊆ S := (subset_insert _ _).trans hsub
    have hTne : T ≠ S := fun h => hj (h ▸ hjS)
    have hT' : T ⊆ S.erase j := fun k hk => mem_erase.2 ⟨fun h => hj (h ▸ hk), hTS hk⟩
    have hT'ne : T ≠ S.erase j := fun h => hne (by rw [h, insert_erase hjS])
    have h := ih S p hTS hTne hS ω hω (fun k hk => huse k (mem_insert_of_mem hk)) hq hD
    cases p with
    | zero => exact h
    | succ p =>
      obtain ⟨η, hηS, hηT, hηq, hηD⟩ := h
      have hcard : (S.erase j).card = p + 1 := by
        rw [card_erase_of_mem hjS]
        omega
      set η' := η.compLinearMap (keep U (univ.erase j)) with hη'
      have hD' : D (formsOn U (S.erase j)) η' = 0 := by
        rw [hη', ← inter_univ_erase, ← D_keep, hηD]
        exact huse j (mem_insert_self _ _)
      have h' := ih (S.erase j) p hT' hT'ne hcard η' (hηS.restrict U j) (hηT.restrict U j)
        (fun v M hM => hηq _ M hM) hD'
      cases p with
      | zero =>
        refine ⟨η, hηS, fun k hk => ?_, hηq, hηD⟩
        rcases mem_insert.1 hk with rfl | hk
        · exact h'
        · exact hηT k hk
      | succ p =>
        obtain ⟨θ, hθS, hθT, hθq, hθD⟩ := h'
        have hθS' : Supp U S θ := hθS.mono U (erase_subset _ _)
        refine ⟨η - D (formsOn U S) θ, ?_, ?_, ?_, ?_⟩
        · have e : (η - D (formsOn U S) θ).compLinearMap (keep U S) =
              η.compLinearMap (keep U S) - (D (formsOn U S) θ).compLinearMap (keep U S) := rfl
          unfold Supp
          rw [e, hηS, hθS'.D U]
        · intro k hk
          have e : (η - D (formsOn U S) θ).compLinearMap (keep U (univ.erase k)) =
              η.compLinearMap (keep U (univ.erase k)) -
                (D (formsOn U S) θ).compLinearMap (keep U (univ.erase k)) := rfl
          rw [e, sub_eq_zero]
          rcases mem_insert.1 hk with rfl | hk
          · rw [D_keep, inter_univ_erase, hθS.erase U (notMem_erase _ _), hθD]
          · rw [hηT k hk, hθT.D U k hk]
        · intro v M hM
          have hDθ := D_homog (formsOn U S) θ (p + 1) (fun v M hM => hθq v M (by omega))
          rw [sub_apply, Pi.sub_apply, hηq v M hM, hDθ v M hM, sub_zero]
        · rw [D_sub, D_D, sub_zero, hηD]

omit hU in
lemma mul_commute (u v : F n) : Commute (mul u : Module.End ℝ (A n)) (mul v) :=
  LinearMap.ext fun a => mul_comm' u v a

omit hU in
lemma pairwise_mul (u : Fin m → F n) (S : Finset (Fin m)) :
    (S : Set (Fin m)).Pairwise
      (Function.onFun Commute fun i => (mul (u i) : Module.End ℝ (A n))) :=
  fun i _ j _ _ => mul_commute (u i) (u j)

/-- Multiplication by the linear forms `u i`, `i ∈ S`. -/
noncomputable def prodMul (u : Fin m → F n) (S : Finset (Fin m)) : Module.End ℝ (A n) :=
  S.noncommProd (fun i => (mul (u i) : Module.End ℝ (A n))) (pairwise_mul u S)

omit hU in
lemma prodMul_insert (u : Fin m → F n) (S : Finset (Fin m)) (i : Fin m) (hi : i ∉ S)
    (a : A n) : prodMul u (insert i S) a = mul (u i) (prodMul u S a) := by
  unfold prodMul
  rw [noncommProd_insert_of_notMem _ _ _ _ hi]
  rfl

omit hU in
lemma prodMul_congr (u u' : Fin m → F n) (S : Finset (Fin m)) (h : ∀ i ∈ S, u i = u' i) :
    prodMul u S = prodMul u' S :=
  noncommProd_congr rfl (fun i hi => by rw [h i hi]) _

/-- The unit of the squarefree algebra. -/
def one (n : ℕ) : A n := Pi.single ∅ 1

omit hU in
/-- The span of the products of one form from each block in `S`. -/
def prods (S : Finset (Fin m)) : Submodule ℝ (A n) :=
  Submodule.span ℝ {a | ∃ u : Fin m → F n, (∀ i, u i ∈ U i) ∧ a = prodMul u S (one n)}

omit hU in
lemma mul_mem_prods {S : Finset (Fin m)} {i : Fin m} (hi : i ∉ S) {v : F n} (hv : v ∈ U i)
    {a : A n} (ha : a ∈ prods U S) : mul v a ∈ prods U (insert i S) := by
  suffices prods U S ≤ (prods U (insert i S)).comap (mul v) from this ha
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, hu, rfl⟩
  refine Submodule.subset_span ⟨Function.update u i v, fun k => ?_, ?_⟩
  · rcases eq_or_ne k i with rfl | hk
    · simpa using hv
    · simpa [hk] using hu k
  · rw [prodMul_insert _ _ _ hi, Function.update_self]
    rw [prodMul_congr (Function.update u i v) u S]
    intro k hk
    exact Function.update_of_ne (fun h => hi (by rwa [h] at hk)) _ _

/-- A nonzero class in `K_S(S)`, built one block at a time. -/
lemma chain (S : Finset (Fin m)) : ∀ p, S.card = p → ∃ ω : C (Sym U) n p,
    Supp U S ω ∧ Uses U S ω ∧ Homog p ω ∧ D (formsOn U S) ω = 0 ∧ ¬ KBdry U S S p ω ∧
      ∀ v, ω v ∈ prods U S := by
  induction S using Finset.induction_on with
  | empty =>
    intro p hp
    rw [card_empty] at hp
    subst hp
    refine ⟨constOfIsEmpty ℝ (Sym U) (Fin 0) (one n), ?_, fun j hj => absurd hj (notMem_empty j),
      ?_, ?_, ?_, ?_⟩
    · exact AlternatingMap.ext fun v => rfl
    · intro v M hM
      have : M ≠ ∅ := fun h => hM (by rw [h, card_empty])
      exact Pi.single_eq_of_ne this _
    · have : formsOn U ∅ = 0 := by
        refine LinearMap.ext fun w => ?_
        rw [formsOn_apply, sum_empty, LinearMap.zero_apply]
      ext v M
      simp [D_apply, this]
    · intro h
      have := congrFun (DFunLike.congr_fun (show constOfIsEmpty ℝ (Sym U) (Fin 0) (one n) = 0
        from h) (fun i => i.elim0)) ∅
      simp [one] at this
    · intro v
      refine Submodule.subset_span ⟨0, fun i => zero_mem _, ?_⟩
      rw [prodMul, noncommProd_empty]
      rfl
  | insert i S hi ih =>
    intro p hp
    rw [card_insert_of_notMem hi] at hp
    subst hp
    obtain ⟨ω, hS, hT, hq, hD, hnb, hspan⟩ := ih _ rfl
    set S' := insert i S with hS'
    have hSS' : S ⊆ S' := subset_insert _ _
    have hSe : S'.erase i = S := erase_insert hi
    have hωS' : Supp U S' ω := hS.mono U hSS'
    have hsplit : D (formsOn U S') ω = D (formsOn U {i}) ω := by
      have : ∀ v, D (formsOn U S') ω v = D (formsOn U {i}) ω v + D (formsOn U S) ω v := by
        intro v
        simp only [D_apply, ← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [formsOn_apply, formsOn_apply, formsOn_apply, hS', sum_insert hi, sum_singleton,
          map_add, LinearMap.add_apply, smul_add]
      ext v : 1
      rw [this, hD, zero_apply, add_zero]
    refine ⟨D (formsOn U S') ω, hωS'.D U, ?_, ?_, D_D _ _, ?_, ?_⟩
    · intro k hk
      rcases mem_insert.1 hk with rfl | hk
      · rw [D_keep, inter_univ_erase, hSe, hS.erase U hi, hD]
      · rw [D_keep, hT k hk, D_zero]
    · exact D_homog _ _ _ (fun v M hM => hq v M (by omega))
    · rintro ⟨η, hηS, hηT, hηq, hηD⟩
      set χ := ω - η with hχ
      have hχS : Supp U S' χ := by
        have e : χ.compLinearMap (keep U S') =
            ω.compLinearMap (keep U S') - η.compLinearMap (keep U S') := rfl
        unfold Supp
        rw [e, hωS', hηS]
      have hχT : Uses U S χ := by
        intro k hk
        have e : χ.compLinearMap (keep U (univ.erase k)) =
            ω.compLinearMap (keep U (univ.erase k)) -
              η.compLinearMap (keep U (univ.erase k)) := rfl
        rw [e, hT k hk, hηT k (hSS' hk), sub_zero]
      have hχq : Homog S.card χ := by
        intro v M hM
        rw [hχ, sub_apply, Pi.sub_apply, hq v M hM, hηq v M hM, sub_zero]
      have hχD : D (formsOn U S') χ = 0 := by
        rw [hχ, D_sub, hηD, sub_self]
      have hχi : χ.compLinearMap (keep U (univ.erase i)) = ω := by
        have e : χ.compLinearMap (keep U (univ.erase i)) =
            ω.compLinearMap (keep U (univ.erase i)) -
              η.compLinearMap (keep U (univ.erase i)) := rfl
        rw [e, hS.erase U hi, hηT i (mem_insert_self _ _), sub_zero]
      have hne : S ≠ S' := fun h => hi (h ▸ mem_insert_self _ _)
      have h := vanishing U hU S S' S.card hSS' hne (card_insert_of_notMem hi) χ hχS hχT hχq hχD
      clear_value χ
      generalize hc : S.card = c at *
      cases c with
      | zero =>
        refine hnb ?_
        change ω = 0
        rw [← hχi, show χ = 0 from h]
        rfl
      | succ c =>
        obtain ⟨θ, hθS, hθT, hθq, hθD⟩ := h
        refine hnb ⟨θ.compLinearMap (keep U (univ.erase i)), ?_, hθT.restrict U i,
          fun v M hM => hθq _ M hM, ?_⟩
        · exact hSe ▸ hθS.restrict U i
        · rw [← hSe, ← inter_univ_erase, ← D_keep, hθD, hχi]
    · intro v
      rw [hsplit, D_apply]
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      rw [formsOn_apply, sum_singleton]
      exact mul_mem_prods U hi (v k i).2 (hspan _)

/-- **Rank criterion, product form.** Some choice of one form from each block has
nonzero product in the squarefree algebra. -/
theorem exists_prod_ne_zero :
    ∃ u : Fin m → F n, (∀ i, u i ∈ U i) ∧ prodMul u univ (one n) ≠ 0 := by
  obtain ⟨ω, _, _, _, _, hnb, hspan⟩ := chain U hU univ _ rfl
  by_contra h
  push Not at h
  have hbot : prods U univ = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    exact h u hu
  have h0 : ω = 0 := by
    ext v : 1
    have := hspan v
    rw [hbot, Submodule.mem_bot] at this
    exact this
  apply hnb
  generalize (univ : Finset (Fin m)).card = c at *
  cases c with
  | zero => exact h0
  | succ c =>
    refine ⟨0, ?_, fun j _ => ?_, fun v M _ => rfl, ?_⟩
    · exact AlternatingMap.ext fun v => rfl
    · exact AlternatingMap.ext fun v => rfl
    · rw [D_zero, h0]

/-! ### From a nonzero product to a sign vector -/

omit hU

/-- The sign of a boolean. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

/-- The monomial of `M` at the sign vector `x`. -/
def chi (x : Fin n → Bool) (M : Finset (Fin n)) : ℝ := ∏ i ∈ M, sgn (x i)

lemma sum_chi (M : Finset (Fin n)) :
    ∑ x : Fin n → Bool, chi x M = if M = ∅ then (2 : ℝ) ^ n else 0 := by
  have h : ∀ x : Fin n → Bool, chi x M = ∏ i, (if i ∈ M then sgn (x i) else 1) := by
    intro x
    rw [prod_ite_mem, univ_inter, chi]
  simp only [h]
  rw [← Fintype.prod_sum (fun i (b : Bool) => if i ∈ M then sgn b else (1 : ℝ))]
  split_ifs with hM
  · subst hM
    norm_num
  · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hM
    exact prod_eq_zero (mem_univ i) (by simp [hi, sgn])

lemma sum_prod_chi (u : Fin m → F n) (S : Finset (Fin m)) :
    ∀ M : Finset (Fin n), S.card ≤ M.card →
      ∑ x : Fin n → Bool, (∏ i ∈ S, ∑ j, u i j * sgn (x j)) * chi x M
        = if M.card = S.card then (2 : ℝ) ^ n * prodMul u S (one n) M else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro M _
    simp only [prod_empty, one_mul, sum_chi, card_empty, card_eq_zero, prodMul,
      noncommProd_empty, Module.End.one_apply, one]
    split_ifs with h
    · subst h
      simp
    · rfl
  | insert i S hi ih =>
    intro M hM
    rw [card_insert_of_notMem hi] at hM ⊢
    set N : Fin n → Finset (Fin n) := fun j => if j ∈ M then M.erase j else insert j M with hN
    have hchi : ∀ (x : Fin n → Bool) j, sgn (x j) * chi x M = chi x (N j) := by
      intro x j
      simp only [hN, chi]
      split_ifs with h
      · rw [← mul_prod_erase M _ h, ← mul_assoc, sgn_mul_self, one_mul]
      · rw [prod_insert h]
    have expand : ∑ x : Fin n → Bool,
          (∏ k ∈ insert i S, ∑ j, u k j * sgn (x j)) * chi x M
        = ∑ j, u i j * ∑ x : Fin n → Bool, (∏ k ∈ S, ∑ j, u k j * sgn (x j)) * chi x (N j) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [prod_insert hi, sum_mul, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [← hchi]
      ring
    have hcard : ∀ j, S.card ≤ (N j).card ∧ ((N j).card = S.card ↔
        j ∈ M ∧ M.card = S.card + 1) := by
      intro j
      simp only [hN]
      split_ifs with h
      · have := card_erase_add_one h
        refine ⟨by omega, ⟨fun e => ⟨h, by omega⟩, fun e => by omega⟩⟩
      · rw [card_insert_of_notMem h]
        exact ⟨by omega, ⟨fun e => by omega, fun e => absurd e.1 h⟩⟩
    rw [expand, sum_congr rfl fun j _ => by rw [ih (N j) (hcard j).1]]
    split_ifs with h
    · rw [prodMul_insert _ _ _ hi, mul_apply, mul_sum]
      rw [← sum_subset (subset_univ M)]
      · refine sum_congr rfl fun j hj => ?_
        rw [ite_eq_left ((hcard j).2.2 ⟨hj, h⟩)]
        simp only [hN, ite_eq_left hj]
        ring
      · intro j _ hj
        rw [ite_eq_right (fun e => hj ((hcard j).2.1 e).1), mul_zero]
    · refine sum_eq_zero fun j _ => ?_
      rw [ite_eq_right (fun e => h ((hcard j).2.1 e).2), mul_zero]

omit U

/-- **Rank criterion.** Under `dim (∑_{i ∈ S} Uᵢ) ≥ 2|S| - 1`, one sign vector has
nonzero projection on every `Uᵢ`. -/
theorem exists_sign_hitting (U : Fin m → Submodule ℝ (F n))
    (hU : ∀ S : Finset (Fin m), S.Nonempty →
      2 * S.card ≤ Module.finrank ℝ (⨆ i ∈ S, U i : Submodule ℝ (F n)) + 1) :
    ∃ x : Fin n → Bool, ∀ i, ∃ u ∈ U i, ∑ j, u j * sgn (x j) ≠ 0 := by
  obtain ⟨u, hu, hne⟩ := exists_prod_ne_zero U hU
  obtain ⟨M, hM⟩ : ∃ M, prodMul u univ (one n) M ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hdeg : ∀ (S : Finset (Fin m)) (M : Finset (Fin n)), M.card ≠ S.card →
      prodMul u S (one n) M = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro M hM
      have : M ≠ ∅ := fun h => hM (by rw [h, card_empty, card_empty])
      simp [prodMul, one, this]
    | insert i S hi ih =>
      intro M hM
      rw [prodMul_insert _ _ _ hi, mul_apply]
      refine sum_eq_zero fun j hj => ?_
      rw [card_insert_of_notMem hi] at hM
      have := card_erase_add_one hj
      rw [ih _ (by omega), mul_zero]
  have hcard : M.card = (univ : Finset (Fin m)).card := by
    by_contra h
    exact hM (hdeg _ _ h)
  have hsum := sum_prod_chi u univ M hcard.ge
  rw [ite_eq_left hcard] at hsum
  obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero
    (hsum.trans_ne (mul_ne_zero (pow_ne_zero _ two_ne_zero) hM))
  refine ⟨x, fun i => ⟨u i, hu i, ?_⟩⟩
  exact prod_ne_zero_iff.1 (left_ne_zero_of_mul hx) i (mem_univ i)

end Conjectures.SwitchingMainEigenvalues
