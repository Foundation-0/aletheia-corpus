import AbcConjecture.NumberFields.HeightInequalities.Points.SheetAtPoint.Statements.Components
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SheetAtPointGeneric
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SheetAtPointEtale

noncomputable section
namespace AbcNumberFields.Extra.Points.ComponentAtPointOf
open MvPolynomial NumberField AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.V.Four.SheetAtPointParts
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcNumberFields.Relative (At)
open TrivSqZeroExt

private theorem fst_eval₂ {F κ : Type} [Field F] (y : κ → TrivSqZeroExt F F) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).fst = eval₂ (Int.castRingHom F) (fun k => (y k).fst) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp]

private theorem snd_eval₂ {F κ : Type} [Field F] [Fintype κ] (y : κ → TrivSqZeroExt F F) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).snd =
      ∑ k, (y k).snd * eval₂ (Int.castRingHom F) (fun k => (y k).fst) (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [eval₂_mul, eval₂_X, snd_mul, smul_eq_mul, op_smul_eq_mul, hp, fst_eval₂, pderiv_mul,
      pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp only [eval₂_add, eval₂_mul, eval₂_X, apply_ite (eval₂ _ _), eval₂_zero, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring

private theorem fst_evalRoot {F γ ι : Type} [Field F] (c : γ → TrivSqZeroExt F F) (t : ι → TrivSqZeroExt F F)
    (θ : TrivSqZeroExt F F) (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (evalRoot c t θ P).fst = evalRoot (fun k => (c k).fst) (fun k => (t k).fst) θ.fst P :=
  SheetAtPointGeneric.map_evalRoot (fstHom F F F).toRingHom c t θ P

private theorem sum_pderiv_add {κ : Type} (k : κ) (p q : Polynomial (MvPolynomial κ ℤ)) :
    ((p + q).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      (p.sum fun n b => Polynomial.monomial n (pderiv k b)) + q.sum fun n b => Polynomial.monomial n (pderiv k b) :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

private theorem sum_pderiv_monomial {κ : Type} (k : κ) (n : ℕ) (a : MvPolynomial κ ℤ) :
    ((Polynomial.monomial n a).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      Polynomial.monomial n (pderiv k a) :=
  Polynomial.sum_monomial_index _ _ (by simp)

private theorem snd_evalRoot {F γ ι : Type} [Field F] [Fintype γ] [Fintype ι] (c : γ → TrivSqZeroExt F F)
    (t : ι → TrivSqZeroExt F F) (θ : TrivSqZeroExt F F) (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (evalRoot c t θ P).snd = ∑ k, (Sum.elim c t k).snd * evalRoot (fun k => (c k).fst) (fun k => (t k).fst) θ.fst
      (P.sum fun n b => Polynomial.monomial n (pderiv k b)) +
      evalRoot (fun k => (c k).fst) (fun k => (t k).fst) θ.fst (Polynomial.derivative P) * θ.snd := by
  have hfst : (fun k => (Sum.elim c t k).fst) = Sum.elim (fun k => (c k).fst) (fun k => (t k).fst) := by
    funext k; cases k <;> rfl
  have hA : ∀ a, (evalAt c t a).fst = evalAt (fun k => (c k).fst) (fun k => (t k).fst) a := fun a => by
    rw [evalAt, coe_eval₂Hom, fst_eval₂, hfst]; rfl
  have hB : ∀ a, (evalAt c t a).snd =
      ∑ k, (Sum.elim c t k).snd * evalAt (fun k => (c k).fst) (fun k => (t k).fst) (pderiv k a) := fun a => by
    rw [evalAt, coe_eval₂Hom, snd_eval₂, hfst]; rfl
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalRoot, sum_pderiv_add, Polynomial.eval₂_add, snd_add, Polynomial.derivative_add] at *
    rw [hp, hq]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n a =>
    simp only [evalRoot, sum_pderiv_monomial, Polynomial.eval₂_monomial, snd_mul, fst_pow, snd_pow, smul_eq_mul,
      op_smul_eq_mul, hA, hB, Polynomial.derivative_monomial, map_mul, map_natCast, nsmul_eq_mul, Finset.sum_mul,
      Nat.pred_eq_sub_one]
    simp only [mul_assoc]
    ring

private theorem evalAt_algebraMap {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : evalAt (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [evalAt, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [evalAt, subst] at hp ⊢ <;> rw [hp]

private theorem snd_evalAt {F γ ι : Type} [Field F] [Fintype γ] [Fintype ι] (c : γ → F) (x u : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (evalAt (algebraMap F (TrivSqZeroExt F F) ∘ c) (fun m => inl (x m) + inr (u m)) P).snd =
      ∑ m, u m * aeval x (pderiv m (subst c P)) := by
  have h : (fun k => (Sum.elim (algebraMap F (TrivSqZeroExt F F) ∘ c) (fun m => inl (x m) + inr (u m)) k).fst) =
      Sum.elim c x := by
    funext k; cases k <;> simp [algebraMap_eq_inl]
  rw [evalAt, coe_eval₂Hom, snd_eval₂, h, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, algebraMap_eq_inl, snd_inl, zero_mul,
    Finset.sum_const_zero, zero_add, snd_add, snd_inr]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← SheetAtPointGeneric.subst_pderiv, ← evalAt_algebraMap]
  simp [evalAt]

private theorem aeval_pderiv_subst {F γ ι : Type} [Field F] (c : γ → F) (y : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ)
    (m : ι) : aeval y (pderiv m (subst c P)) = evalAt c y (pderiv (.inr m) P) := by
  rw [← SheetAtPointGeneric.subst_pderiv, ← evalAt_algebraMap]
  rfl

theorem slopesAtPointOf : SlopesAtPointOf := by
  intro hJ F _ _ σ _ _ r 𝓛 c₀ x V A γ _ 𝒮 c j ϑ hcj hAt hreg hcoord hyp i l
  classical
  set t : Fin 𝓛.s → F := fun i => x (.inl (𝓛.e i))
  set z : γ ⊕ Fin 𝓛.s → F := Sum.elim 0 (Pi.single i 1)
  obtain ⟨hW0, hW', hne⟩ := hreg
  set δ := -(∑ k, z k * evalRoot c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b))) /
    evalRoot c t ϑ (Polynomial.derivative 𝒮.W)
  set tD : Fin 𝓛.s → TrivSqZeroExt F F := fun k => inl (t k) + inr (Pi.single i 1 k)
  set θ : TrivSqZeroExt F F := inl ϑ + inr δ
  have e1 : (fun k => ((algebraMap F (TrivSqZeroExt F F) ∘ c) k).fst) = c := by
    funext k; simp [algebraMap_eq_inl]
  have e2 : (fun k => (tD k).fst) = t := by funext k; simp [tD]
  have e3 : θ.fst = ϑ := by simp [θ]
  have hfst : ∀ P, (evalRoot (algebraMap F _ ∘ c) tD θ P).fst = evalRoot c t ϑ P := fun P => by
    rw [fst_evalRoot, e1, e2, e3]
  have hsnd : ∀ P, (evalRoot (algebraMap F _ ∘ c) tD θ P).snd = 𝒮.slope c t ϑ z P := fun P => by
    have e4 : ∀ k, (Sum.elim (algebraMap F (TrivSqZeroExt F F) ∘ c) tD k).snd = z k := by
      rintro (k | k)
      · simp [algebraMap_eq_inl, z]
      · simp only [Sum.elim_inr, tD, z, snd_add, snd_inl, snd_inr, zero_add]
    rw [snd_evalRoot, e1, e2, e3]
    simp only [e4, Sheet.slope, θ, snd_add, snd_inl, snd_inr, zero_add, δ]
    ring
  have hB0 : evalRoot c t ϑ 𝒮.B ≠ 0 := fun h => hne l (by simp [Sheet.coord, h])
  have hA0 : evalRoot c t ϑ (𝒮.A l) ≠ 0 := fun h => hne l (by simp [Sheet.coord, h])
  have hW : evalRoot (algebraMap F _ ∘ c) tD θ 𝒮.W = 0 := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [hfst]; exact hW0
    · rw [hsnd]; simp only [Sheet.slope, snd_zero]; field_simp; ring
  have hBu : IsUnit (evalRoot (algebraMap F _ ∘ c) tD θ 𝒮.B) :=
    isUnit_iff_isUnit_fst.2 (by rw [hfst]; exact hB0.isUnit)
  obtain ⟨hsys, hfree⟩ := hyp _ tD θ hW hBu
  set Y : σ ⊕ Fin r → TrivSqZeroExt F F := fun m => evalRoot (algebraMap F _ ∘ c) tD θ (𝒮.A m) *
    Ring.inverse (evalRoot (algebraMap F _ ∘ c) tD θ 𝒮.B)
  have hYB : ∀ m, Y m * evalRoot (algebraMap F _ ∘ c) tD θ 𝒮.B = evalRoot (algebraMap F _ ∘ c) tD θ (𝒮.A m) :=
    fun m => Ring.inverse_mul_cancel_right _ _ hBu
  have hY1 : ∀ m, (Y m).fst = x m := fun m => by
    have h := congrArg TrivSqZeroExt.fst (hYB m)
    rw [fst_mul, hfst, hfst] at h
    rw [eq_div_of_mul_eq hB0 h, ← hcoord]
    rfl
  set u : σ ⊕ Fin r → F := fun m => (Y m).snd
  have hY2 : ∀ m, x m * 𝒮.slope c t ϑ z 𝒮.B + u m * evalRoot c t ϑ 𝒮.B = 𝒮.slope c t ϑ z (𝒮.A m) := fun m => by
    have h := congrArg TrivSqZeroExt.snd (hYB m)
    rw [snd_mul, smul_eq_mul, op_smul_eq_mul, hfst, hsnd, hsnd, hY1] at h
    exact h
  have hYeq : Y = fun m => inl (x m) + inr (u m) :=
    funext fun m => TrivSqZeroExt.ext (by simp [hY1]) (by simp [u])
  have hTu : ∀ i' ∉ Finset.univ.map (free 𝓛), ∑ m, u m * aeval x (pderiv m (subst c₀ (system 𝓛 i'))) = 0 := by
    intro i' hi'
    have h := (hsys i').resolve_right fun ⟨a, ha⟩ => hi' (ha ▸ Finset.mem_map_of_mem _ (Finset.mem_univ a))
    change evalAt _ Y _ = 0 at h
    rw [hYeq] at h
    have h2 : evalAt (algebraMap F (TrivSqZeroExt F F) ∘ c₀) (fun m => inl (x m) + inr (u m)) (system 𝓛 i') = 0 := by
      rw [← h]
      simp only [evalAt, coe_eval₂Hom, eval₂_rename, Sum.elim_comp_map, ← hcj]
      rfl
    rw [← snd_evalAt, h2, snd_zero]
  have hTA : ∀ i' ∉ Finset.univ.map (free 𝓛), ∑ m, A i m * aeval x (pderiv m (subst c₀ (system 𝓛 i'))) = 0 := by
    rintro (a | k) hi'
    · have ha : a ∉ Finset.univ.map 𝓛.e := fun h => hi' (by simpa [free] using h)
      rw [show system 𝓛 (.inl a) = rename (Sum.map id Sum.inl) (𝓛.R a) from rfl,
        SheetAtPointJoint.subst_rename_map, Fintype.sum_sum_type]
      have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst c₀ (𝓛.R a)) : MvPolynomial (σ ⊕ Fin r) F) = 0 :=
        fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
          obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
          exact Sum.inl_ne_inr hb
      simp only [h0, map_zero, mul_zero, Finset.sum_const_zero, add_zero, pderiv_rename Sum.inl_injective,
        aeval_rename, aeval_pderiv_subst]
      rw [← (hAt.tangent' i).2 a ha]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [show system 𝓛 (.inr k) = 𝓛.ρ k from rfl, aeval_pderiv_subst]
      rw [← (hAt.tangent' i).1 k]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hE := (hJ F σ r 𝓛 c₀ x V A hAt).2 (u - A i) (fun m hm => by
      obtain ⟨i', -, rfl⟩ := Finset.mem_map.1 hm
      have h := hfree i'
      change Y _ = tD i' at h
      simp only [Pi.sub_apply, u, h, tD, snd_add, snd_inl, snd_inr, zero_add]
      simp [free, hAt.dual', Pi.single_apply, eq_comm])
    (fun i' hi' => by simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hTu i' hi', hTA i' hi', sub_zero])
  have hul : u l = A i l := sub_eq_zero.1 (congrFun hE l)
  have hxl : x l = evalRoot c t ϑ (𝒮.A l) / evalRoot c t ϑ 𝒮.B := by rw [← hcoord]; rfl
  have h2 := hY2 l
  rw [← hul, hxl] at *
  simp only [Sheet.logSlope]
  field_simp at h2 ⊢
  linear_combination -h2

end AbcNumberFields.Extra.Points.ComponentAtPointOf
