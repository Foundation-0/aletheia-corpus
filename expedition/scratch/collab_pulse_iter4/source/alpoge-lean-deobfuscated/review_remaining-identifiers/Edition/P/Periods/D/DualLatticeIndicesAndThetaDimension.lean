/- Reading edition
Combines linear independence of lattice characters with dual lattice index identities to
bound the size of independent families of holomorphic functions satisfying prescribed
translations.
-/

import P.Periods.S.SymplecticProjectionsAndThetaZeroSets

namespace PeriodLatticeRealization

open Transcendence.K Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)} {Λ : AddSubgroup (V (Fin g))}

private theorem linearIndependent_symplectic_chars {ι : Type} (y : ι → V (Fin g))
    (hy : ∀ i j, y i - y j ∈ dualLattice2 Λ → i = j) :
    LinearIndependent ℂ fun i (l : Λ) => ex (2 * sym (y i) l.1) := by
  let χ : ι → Multiplicative Λ →* ℂ := fun i =>
    { toFun := fun l => ex (2 * sym (y i) l.toAdd.1)
      map_one' := by simp [sym, ex]
      map_mul' := fun l l' => by simp [PiIExponential.sym_add_right, mul_add, PiIExponential.ex_add] }
  suffices inj : Function.Injective χ from (linearIndependent_monoidHom (Multiplicative Λ) ℂ).comp χ inj
  refine fun i j e => hy i j fun l hl => exists_int_of_ex_two_mul (r := sym (y i - y j) l) ?_
  have e' : ex (2 * sym (y i) l) = ex (2 * sym (y j) l) := by
    simpa only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] using DFunLike.congr_fun e (.ofAdd ⟨l, hl⟩)
  have sum : ((2 * sym (y i - y j) l : ℝ) : ℂ) + 2 * sym (y j) l = 2 * sym (y i) l := by
    rw [sub_eq_add_neg, PiIExponential.sym_add_left, PiIExponential.sym_neg_left]
    push_cast
    ring
  exact mul_right_cancel₀ (PiIExponential.ex_ne_zero _) ((PiIExponential.ex_add _ _).symm.trans ((congrArg ex sum).trans (e'.trans (one_mul _).symm)))

private noncomputable def scaledLatticeHom (g δ : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) →+ V (Fin g) :=
  .mk' (fun l => (δ : ℝ)⁻¹ • localShiftPoint l) fun l l' => by rw [PiIExponential.latticePoint_add, smul_add]

private theorem index_nsmul_range_eq_pow (g δ : ℕ) :
    (nsmulAddMonoidHom (α := (Fin g → ℤ) × (Fin g → ℤ)) δ).range.index = δ ^ (2 * g) := by
  simp [AddSubgroup.index_range_nsmul, two_mul]

private theorem standard_lattice_le_symplectic_dual (le : Λ ≤ integerPointSubgroup g) : integerPointSubgroup g ≤ dualLattice2 Λ := by
  rintro _ ⟨l, rfl⟩ y hy
  obtain ⟨l', rfl⟩ := le hy
  exact ⟨_, PiIExponential.sym_latticePoint l l'⟩

private theorem dual_index_mul_comap_index (δ₀ : δ ≠ 0) (le : Λ ≤ integerPointSubgroup g) (exponent : ∀ l, δ • localShiftPoint l ∈ Λ) :
    (integerPointSubgroup g).relIndex (dualLattice2 Λ) * ((dualLattice2 Λ).comap (scaledLatticeHom g δ)).index = δ ^ (2 * g) := by
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have h₁ : dualLattice2 Λ ≤ (scaledLatticeHom g δ).range := fun y hy => by
    obtain ⟨l, hl⟩ := exists_int_pair_of_integral_symp (x := (δ : ℝ) • y) fun l => (hy _ (exponent l)).elim fun n e => ⟨-n, by
      rw [PiIExponential.sym_smul_right, ← PiIExponential.sym_smul_left, PiIExponential.sym_antisymm, Nat.cast_smul_eq_nsmul, e, Int.cast_neg]⟩
    exact ⟨l, ((eq_inv_smul_iff₀ δ₁).2 hl).symm⟩
  have h₂ : (integerPointSubgroup g).comap (scaledLatticeHom g δ) = (nsmulAddMonoidHom δ).range := by
    refine AddSubgroup.ext fun m => exists_congr fun l => ((eq_inv_smul_iff₀ δ₁).trans ?_)
    simp only [AddMonoidHom.mk'_apply, nsmulAddMonoidHom_apply, localShiftPoint, Prod.ext_iff, funext_iff, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
    norm_cast
  rw [← index_nsmul_range_eq_pow, ← h₂, ← AddSubgroup.relIndex_mul_index (AddSubgroup.comap_mono (standard_lattice_le_symplectic_dual le)),
    AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self h₁]

theorem card_le_of_independent_periodic_family (h : CellAssignment Ω) (hN : Even N) (N₀ : N ≠ 0) (q₀ : q ≠ 0) (δ₀ : δ ≠ 0) (le : Λ ≤ integerPointSubgroup g)
    (exponent : ∀ l, δ • localShiftPoint l ∈ Λ) {α : Type} [Fintype α] {F : α → V (Fin g) → ℂ} (holomorphic : ∀ i, IsHolomorphicAtIdentity Ω q (F i))
    (period : ∀ i, ∀ l ∈ Λ, translateWitt q ((N : ℝ) • l) (F i) = F i) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (q * N ^ 2) ^ g * (integerPointSubgroup g).relIndex (dualLattice2 Λ) := by
  classical
  have q₁ : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q₀
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have index := dual_index_mul_comap_index δ₀ le exponent
  set D := (dualLattice2 Λ).comap (scaledLatticeHom g δ)
  have D₀ : D.index ≠ 0 := right_ne_zero_of_mul (index ▸ pow_ne_zero _ δ₀)
  let := AddSubgroup.fintypeOfIndexNeZero D₀
  let y : _ ⧸ D → V (Fin g) := fun x => scaledLatticeHom g δ x.out
  let G : (_ ⧸ D) × α → V (Fin g) → ℂ := fun p => translateWitt q ((q * N : ℝ)⁻¹ • y p.1) (F p.2)
  have hTranslate : ∀ p, ∀ l ∈ Λ, translateWitt q ((N : ℝ) • l) (G p) = ex (2 * sym (y p.1) l) • G p := fun p l hl => by
    simp only [G]
    conv_rhs => rw [← period p.2 l hl]
    rw [translate_translate2, translate_translate2, smul_smul, ← PiIExponential.ex_add, add_comm ((N : ℝ) • l), PiIExponential.sym_antisymm ((N : ℝ) • l), PiIExponential.sym_smul_left,
      PiIExponential.sym_smul_right]
    congr 2
    push_cast
    field_simp
    ring
  have sec : ∀ p, IsWeightedAutomorphic (N * δ) Ω q (G p) := fun p => ⟨(holomorphic p.2).translateWitt h _, fun l => by
    rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ, hTranslate p _ (exponent l), ← Nat.cast_smul_eq_nsmul ℝ δ,
      show y p.1 = (δ : ℝ)⁻¹ • localShiftPoint p.1.out from rfl, PiIExponential.sym_smul_left, PiIExponential.sym_smul_right, inv_mul_cancel_left₀ δ₁,
      PiIExponential.sym_latticePoint, Complex.ofReal_intCast, ex_two_mul_int, one_smul]⟩
  have indep : LinearIndependent ℂ G := Fintype.linearIndependent_iff.2 fun c hc => by
    have χ := linearIndependent_symplectic_chars (Λ := Λ) y fun x x' e => by
      rw [← x.out_eq, ← x'.out_eq]
      exact (QuotientAddGroup.eq.2 (by rwa [AddSubgroup.mem_comap, neg_add_eq_sub, map_sub])).symm
    have zero : ∀ a x, ∑ i, c (x, i) * G (x, i) a = 0 := fun a => Fintype.linearIndependent_iff.1 χ _ (funext fun l => by
      have e := congrArg (ex (q * sym ((N : ℝ) • l.1) a) * ·) (congrFun hc (a + (N : ℝ) • l.1))
      have e' : ∀ p, ex (q * sym ((N : ℝ) • l.1) a) * G p (a + (N : ℝ) • l.1) = ex (2 * sym (y p.1) l) * G p a :=
        fun p => congrFun (hTranslate p l l.2) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm (ex _), e',
        Fintype.sum_prod_type, Pi.zero_apply, mul_zero] at e
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc, mul_comm (G _ a),
        Pi.zero_apply] using e)
    rintro ⟨x, i⟩
    refine Fintype.linearIndependent_iff.1 hi (fun i => c (x, i)) (funext fun a => ?_) i
    have e := zero (a - (q * N : ℝ)⁻¹ • y x) x
    simp only [G, translateWitt, sub_add_cancel, mul_left_comm (c _), ← Finset.mul_sum] at e
    simpa using (mul_eq_zero.1 e).resolve_left (PiIExponential.ex_ne_zero _)
  have count := IsWeightedAutomorphic.card_le_of_linearIndependent2 h (hN.mul_right δ) (mul_ne_zero N₀ δ₀) q₀ sec indep
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← AddSubgroup.index, Fintype.card_fin, mul_pow N, ← mul_assoc,
    mul_pow, ← pow_mul, ← index, ← mul_assoc, mul_comm D.index] at count
  exact Nat.le_of_mul_le_mul_right count D₀.bot_lt

theorem dual_relIndex_ne_zero_and_sq_le (δ₀ : δ ≠ 0) (le : Λ ≤ integerPointSubgroup g) (exponent : ∀ l, δ • localShiftPoint l ∈ Λ) :
    (integerPointSubgroup g).relIndex (dualLattice2 Λ) ≠ 0 ∧
      (integerPointSubgroup g).relIndex (dualLattice2 Λ) ^ 2 ≤ Λ.relIndex (dualLattice2 Λ) := by
  have h₁ := left_ne_zero_of_mul ((dual_index_mul_comap_index δ₀ le exponent).trans_ne (pow_ne_zero _ δ₀))
  have h₂ : Λ.relIndex (integerPointSubgroup g) ≠ 0 := by
    rw [integerPointSubgroup, ← AddSubgroup.index_comap]
    refine ne_zero_of_dvd_ne_zero ((index_nsmul_range_eq_pow g δ).trans_ne (pow_ne_zero _ δ₀)) (AddSubgroup.index_dvd_of_le ?_)
    rintro _ ⟨l, rfl⟩
    rw [AddSubgroup.mem_comap, nsmulAddMonoidHom_apply, map_nsmul]
    exact exponent l
  refine ⟨h₁, ?_⟩
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ le (standard_lattice_le_symplectic_dual le), sq]
  refine Nat.mul_le_mul_right _ ?_
  let := AddSubgroup.fintypeOfIndexNeZero h₁
  let := AddSubgroup.fintypeOfIndexNeZero h₂
  let L := integerPointSubgroup g
  have χ := linearIndependent_symplectic_chars (Λ := L) (fun x : dualLattice2 Λ ⧸ L.addSubgroupOf _ => x.out.1) fun x x' e => by
    rw [← x.out_eq, ← x'.out_eq]
    obtain ⟨l, hl⟩ := exists_int_pair_of_integral_symp fun l => (e _ ⟨l, rfl⟩).elim fun n e => ⟨-n, by
      rw [PiIExponential.sym_antisymm, Int.cast_neg, ← e]
      rfl⟩
    refine (QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)).symm
    exact ⟨l, by simpa [neg_add_eq_sub] using hl.symm⟩
  have indep : LinearIndependent ℂ fun (x : dualLattice2 Λ ⧸ L.addSubgroupOf _) (z : L ⧸ Λ.addSubgroupOf L) =>
      ex (2 * sym x.out.1 z.out.1) := by
    refine .of_comp (LinearMap.funLeft ℂ ℂ QuotientAddGroup.mk) ?_
    convert χ using 1
    funext x l
    obtain ⟨m, hm⟩ := QuotientAddGroup.mk_out_eq_add (Λ.addSubgroupOf L) l
    obtain ⟨n, hn⟩ := x.out.2 _ m.2
    refine PiIExponential.ex_eq_of_sub_even n ?_
    rw [hm, AddSubgroup.coe_add, PiIExponential.sym_add_right, show sym x.out.1 m.1.1 = n from hn]
    push_cast
    ring
  simpa only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, AddSubgroup.relIndex, AddSubgroup.index]
    using indep.fintype_card_le_finrank

end PeriodLatticeRealization
