module

public import AbcConjecture.Foundations.Places.Torsion
public import AbcConjecture.Foundations.Places.DegreeExistence.Preparation

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.InvariantDegree
open Arith

variable {A : Arith} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

section Act
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

omit [Fintype κ] in
theorem act_apply (t : Matrix κ ι R) (x : ι → W) (k : κ) : act W t x k = ∑ i, t k i • x i := rfl

omit [Fintype μ] in
theorem act_mul (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) : act W (s * t) x = act W s (act W t x) := by
  ext m
  simp only [act_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

omit [Fintype κ] in
theorem act_bijectionMatrix (e : ι ≃ κ) (x : ι → W) : act W (bijectionMatrix R e) x = x ∘ e.symm := by
  ext k
  rw [act_apply, Finset.sum_eq_single (e.symm k)]
  · simp [bijectionMatrix]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, e.symm_apply_apply])
    simp [bijectionMatrix, this]
  · simp

omit [Fintype κ] [Fintype κ'] in
theorem act_fromBlocks (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (x : ι ⊕ ι' → W) :
    act W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (act W t (x ∘ .inl)) (act W t' (x ∘ .inr)) := by
  ext (k | k) <;> simp [act_apply]

theorem act_fstProjMatrix (x : ι ⊕ κ → W) : act W (intCastMatrix₂ R (fstProjMatrix ι κ)) x = x ∘ .inl := by
  ext i
  rw [act_apply, Finset.sum_eq_single (.inl i)]
  · simp [fstProjMatrix]
  · intro j _ hj
    simp [fstProjMatrix, hj]
  · simp

omit [Fintype ι] in
theorem act_inrMatrix (x : κ → W) : act W (intCastMatrix₂ R (inrMatrix ι κ)) x = Sum.elim (fun _ => 0) x := by
  ext (i | k)
  · simp [act_apply, inrMatrix]
  · rw [act_apply, Finset.sum_eq_single k]
    · simp [inrMatrix]
    · intro j _ hj
      simp [inrMatrix, hj.symm]
    · simp
end Act

omit [Fintype ι] in
theorem sub_ext {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := Subtype.ext (Submodule.ext h)

theorem mem_map {t : Matrix κ ι ℚ} {S : A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, act A.M.W t x = y := Submodule.mem_map

theorem mem_perm {e : ι ≃ κ} {S : A.M.Sub ι} {y} : y ∈ (perm e S).1 ↔ y ∘ e ∈ S.1 := by
  rw [mem_map]
  refine ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [act_bijectionMatrix]
    convert hx using 1
    ext i; simp
  · rw [act_bijectionMatrix]
    ext k; simp

theorem mem_binaryDirectSum {S : A.M.Sub ι} {S' : A.M.Sub κ} {y} :
    y ∈ (subDirectSum S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl

theorem mem_flat {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) y ∈ S.1 := by
  rw [← act_inrMatrix (R := ℚ)]; rfl

theorem mem_sharp {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (sharp S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [mem_map]
  refine ⟨?_, fun ⟨z, h⟩ => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ .inr, ?_⟩
    rwa [act_fstProjMatrix, Sum.elim_comp_inl_inr]
  · rw [act_fstProjMatrix]; rfl

omit [Fintype κ] in
theorem mem_iInf [Finite κ] {S : κ → A.M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : A.M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem mem_tensorDirectSum_iff {U : ι → A.M.Sub Unit} {y} : y ∈ (HarderNarasimhan.directSumSub U).1 ↔ ∀ j, (fun _ => y j) ∈ (U j).1 := by
  rw [HarderNarasimhan.directSumSub, mem_iInf]
  refine forall_congr' fun j => ?_
  have : act A.M.W (fun (_ : Unit) i => open Classical in if i = j then (1 : ℚ) else 0) y = fun _ => y j := by
    funext u
    refine (act_apply _ y u).trans ?_
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  rw [← this]; rfl

theorem perm_refl (S : A.M.Sub ι) : perm (.refl ι) S = S := sub_ext fun _ => mem_perm

theorem perm_trans (e : ι ≃ κ) (f : κ ≃ μ) (S : A.M.Sub ι) : perm f (perm e S) = perm (e.trans f) S :=
  sub_ext fun _ => by simp only [mem_perm]; rfl

theorem perm_sumCongr (e : ι ≃ ι') (f : κ ≃ κ') (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    perm (e.sumCongr f) (subDirectSum S S') = subDirectSum (perm e S) (perm f S') :=
  sub_ext fun _ => by simp only [mem_perm, mem_binaryDirectSum]; rfl

theorem perm_sumComm (S : A.M.Sub ι) (S' : A.M.Sub κ) : perm (.sumComm ι κ) (subDirectSum S S') = subDirectSum S' S :=
  sub_ext fun _ => by simp only [mem_perm, mem_binaryDirectSum]; exact and_comm

theorem perm_sumAssoc (S : A.M.Sub ι) (S' : A.M.Sub κ) (S'' : A.M.Sub μ) :
    perm (.sumAssoc ι κ μ) (subDirectSum (subDirectSum S S') S'') = subDirectSum S (subDirectSum S' S'') :=
  sub_ext fun _ => by simp only [mem_perm, mem_binaryDirectSum]; exact and_assoc

theorem perm_emptySum [IsEmpty ι] (S : A.M.Sub ι) (S' : A.M.Sub κ) : perm (.emptySum ι κ) (subDirectSum S S') = S' :=
  sub_ext fun y => by
    simp only [mem_perm, mem_binaryDirectSum]
    refine and_iff_right_of_imp fun _ => ?_
    convert S.1.zero_mem using 1

theorem tensorDirectSum_unit₂ (U : A.M.Sub Unit) : HarderNarasimhan.directSumSub (fun _ : Unit => U) = U :=
  sub_ext fun y => by rw [mem_tensorDirectSum_iff]; exact ⟨fun h => h (), fun h _ => h⟩

theorem tensorDirectSum_elim (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    HarderNarasimhan.directSumSub (Sum.elim U U') = subDirectSum (HarderNarasimhan.directSumSub U) (HarderNarasimhan.directSumSub U') :=
  sub_ext fun y => by simp only [mem_tensorDirectSum_iff, mem_binaryDirectSum, Sum.forall]; rfl

theorem img_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : img (s * t) S = img s (img t S) := by
  have h : intCastMatrix₂ ℚ (s * t) = intCastMatrix₂ ℚ s * intCastMatrix₂ ℚ t := Matrix.map_mul (f := Int.castRingHom ℚ)
  refine sub_ext fun y => ?_
  simp only [mem_map, h, act_mul]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩⟩

theorem img_one [DecidableEq ι] (S : A.M.Sub ι) : img (1 : Matrix ι ι ℤ) S = S := by
  have h (x : ι → A.M.W) : act A.M.W (intCastMatrix₂ ℚ (1 : Matrix ι ι ℤ)) x = x := by
    ext i; simp [act_apply, Matrix.one_apply]
  exact sub_ext fun y => by simp only [mem_map, h, exists_eq_right]

theorem img_smul {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : img (q • t) S = img t S := by
  have h (x : ι → A.M.W) : act A.M.W (intCastMatrix₂ ℚ (q • t)) x = act A.M.W (intCastMatrix₂ ℚ t) ((q : ℚ) • x) := by
    ext k; simp [act_apply, smul_smul, mul_comm]
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine sub_ext fun y => ?_
  simp only [mem_map, h]
  refine ⟨fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem _ hx, e⟩, fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem (q : ℚ)⁻¹ hx, ?_⟩⟩
  rwa [smul_inv_smul₀ hq']

theorem img_submatrix (t : Matrix κ ι ℤ) (f : κ ≃ κ') (S : A.M.Sub ι) :
    img (t.submatrix f.symm id) S = perm f (img t S) := by
  refine sub_ext fun y => ?_
  rw [mem_perm, mem_map, mem_map]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  change act A.M.W (intCastMatrix₂ ℚ t) x ∘ f.symm = y ↔ _
  rw [Equiv.comp_symm_eq]

theorem img_fromBlocks (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    img (Matrix.fromBlocks t 0 0 t') (subDirectSum S S') = subDirectSum (img t S) (img t' S') := by
  have h : intCastMatrix₂ ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (intCastMatrix₂ ℚ t) 0 0 (intCastMatrix₂ ℚ t') := by
    simp [Matrix.fromBlocks_map]
  refine sub_ext fun y => ?_
  simp only [mem_map, mem_binaryDirectSum, h, act_fromBlocks]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨⟨_, h₁, rfl⟩, _, h₂, rfl⟩
  · rintro ⟨⟨x, hx, e⟩, x', hx', e'⟩
    refine ⟨Sum.elim x x', ⟨hx, hx'⟩, ?_⟩
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, e, e', Sum.elim_comp_inl_inr]

theorem sharp_interleave (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    sharp (perm (.sumSumSumComm ι κ ι' κ') (subDirectSum X Y)) = subDirectSum (sharp X) (sharp Y) := by
  refine sub_ext fun y => ?_
  simp only [mem_sharp, mem_perm, mem_binaryDirectSum]
  have e₁ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (y ∘ .inl) (z ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (y ∘ .inr) (z ∘ .inr) := by ext (i | i) <;> rfl
  simp only [e₁, e₂]
  exact ⟨fun ⟨z, h, h'⟩ => ⟨⟨_, h⟩, _, h'⟩, fun ⟨⟨z, h⟩, z', h'⟩ => ⟨Sum.elim z z', h, h'⟩⟩

theorem flat_interleave (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    flat (perm (.sumSumSumComm ι κ ι' κ') (subDirectSum X Y)) = subDirectSum (flat X) (flat Y) := by
  refine sub_ext fun y => ?_
  simp only [mem_flat, mem_perm, mem_binaryDirectSum]
  have e₁ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (fun _ => 0) (y ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (fun _ => 0) (y ∘ .inr) := by ext (i | i) <;> rfl
  rw [e₁, e₂]

theorem binaryDirectSum_eq_comap_inf_comap (S : A.M.Sub ι) (S' : A.M.Sub κ) : subDirectSum S S' =
    S.comap (intCastMatrix₂ ℚ (fstProjMatrix ι κ)) ⊓ S'.comap (intCastMatrix₂ ℚ (fstProjMatrix κ ι) * bijectionMatrix ℚ (.sumComm ι κ)) := by
  refine sub_ext fun y => ?_
  change _ ↔ act A.M.W _ y ∈ S.1 ∧ act A.M.W _ y ∈ S'.1
  rw [act_mul, act_bijectionMatrix, act_fstProjMatrix, act_fstProjMatrix]
  rfl

theorem app_directSum (φ : A.M.toPP.Hom A.M.toPP) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    φ.app (ι ⊕ κ) (subDirectSum S S') = subDirectSum (φ.app ι S) (φ.app κ S') := by
  rw [binaryDirectSum_eq_comap_inf_comap, binaryDirectSum_eq_comap_inf_comap, map_inf, φ.app_comap, φ.app_comap]

theorem tau_nonneg (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Word S) : 0 ≤ A.tau t S := by
  rw [tau_eq (eTotalTorsion_ne_top t h)]; exact ENNReal.toReal_nonneg

theorem tau_act (g : GG Name) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.tau t ((A.act.hom g).app ι S) = A.tau t S := by
  simp only [tau, tauAt_eq, tauAtE_act]

theorem tau_perm (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.tau (t.submatrix f.symm e.symm) (perm e S) = A.tau t S := by
  simp only [tau, tauAt_eq, tauAtE_perm]

theorem tau_fromBlocks_directSum (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) {S : A.M.Sub ι} {S' : A.M.Sub ι'} (h : A.Word S)
    (h' : A.Word S') : A.tau (Matrix.fromBlocks t 0 0 t') (subDirectSum S S') = A.tau t S + A.tau t' S' := by
  rw [tau_eq (eTotalTorsion_ne_top _ (word_osum_of_word h h')), tau_eq (eTotalTorsion_ne_top _ h), tau_eq (eTotalTorsion_ne_top _ h'),
    ← ENNReal.toReal_add (eTotalTorsion_ne_top _ h) (eTotalTorsion_ne_top _ h')]
  simp only [eTotalTorsion, tauAtE_fromBlocks_osum, mul_add, ENNReal.tsum_add]

theorem tau_mul_le (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Word S) :
    A.tau (s * t) S ≤ A.tau s (img t S) + A.tau t S := by
  have h' : A.Word (img t S) := word_map _ h
  rw [tau_eq (eTotalTorsion_ne_top _ h), tau_eq (eTotalTorsion_ne_top _ h), tau_eq (eTotalTorsion_ne_top _ h'),
    ← ENNReal.toReal_add (eTotalTorsion_ne_top _ h') (eTotalTorsion_ne_top _ h)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨eTotalTorsion_ne_top _ h', eTotalTorsion_ne_top _ h⟩) ?_
  simp only [eTotalTorsion, ← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact tauAtE_mul_le ℓ s t S

theorem length_img_of_injective₂ {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) (S : A.M.Sub ι) :
    FiniteLengthSystem.lg (img t S) = FiniteLengthSystem.lg S := by
  classical
  have le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
      FiniteLengthSystem.lg (img t S) ≤ FiniteLengthSystem.lg S := by
    rw [FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ ℚ t) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hdet : (t.conjTranspose * t).det ≠ 0 := fun h => by
    obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    rw [Matrix.conjTranspose_mul_self_mulVec_eq_zero] at h0
    exact hv (ht (h0.trans (Matrix.mulVec_zero t).symm))
  have hS : img ((t.conjTranspose * t).adjugate * t.conjTranspose) (img t S) = S := by
    rw [← img_mul, Matrix.mul_assoc, Matrix.adjugate_mul, img_smul hdet, img_one]
  have h := le ((t.conjTranspose * t).adjugate * t.conjTranspose) (img t S)
  rw [hS] at h
  exact (le t S).antisymm h

theorem tau_smul {q : ℕ} (hq : 1 ≤ q) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {S : A.M.Sub ι}
    (h : A.Word S) : A.tau ((q : ℤ) • t) S = A.tau t S + FiniteLengthSystem.lg S * Real.log q := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have h0 : 0 ≤ FiniteLengthSystem.lg S * Real.log q :=
    mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by exact_mod_cast hq))
  rw [tau_eq (eTotalTorsion_ne_top _ h), tau_eq (eTotalTorsion_ne_top _ h), torsionENNReal_smul hq', length_img_of_injective₂ ht,
    ENNReal.toReal_add (eTotalTorsion_ne_top _ h) ENNReal.ofReal_ne_top, Int.cast_natCast, Nat.abs_cast,
    ENNReal.toReal_ofReal h0]

end AbcFoundations.InvariantDegree
