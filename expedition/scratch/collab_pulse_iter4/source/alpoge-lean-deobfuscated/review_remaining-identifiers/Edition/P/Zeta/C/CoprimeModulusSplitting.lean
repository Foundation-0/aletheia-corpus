/- Reading edition
Shows nondegeneracy survives relabelling by an equivalence, computes coordinates of
integer lifts, proves the Chinese remainder map on ZMod (N·Q) is injective, and deduces
nondegeneracy of companion and reduced coordinates.
-/

module
public import P.Zeta.L.LocalSequenceCoverStructure

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.FibreGatherEstimates.CoprimeSplitting

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nondegenerate_comp_equiv3 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {X : SampleDomain → Γ} (hX : Uniform2 X) (e : Γ ≃ Δ) :
    Uniform2 fun o => e (X o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hX
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (X o) = c) = fun o => X o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

theorem repr_integerLift3 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} (x : ResidueVector D q)
    (j : D) : b.repr (ZeroEstimates.Field.lift2 b x) j = ((x j).val : ℤ) := by
  rw [ZeroEstimates.Field.lift2, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem coordReduce_integerLift3 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} (M : ℕ)
    (x : ResidueVector D q) : coordReduce b M (ZeroEstimates.Field.lift2 b x) = fun j => ((x j).val : ZMod M) := by
  funext j
  simp only [coordReduce, repr_integerLift3 b, Int.cast_natCast]

theorem zmod_mul_val_pair_injective {N Q : ℕ} [NeZero (N * Q)] (hCoprime11 : N.Coprime Q) :
    Function.Injective fun x : ZMod (N * Q) => (((x.val : ZMod Q)), ((x.val : ZMod N))) := by
  intro x y hxy
  simp only [Prod.mk.injEq] at hxy
  rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff] at hxy
  have h : x.val ≡ y.val [MOD N * Q] := (Nat.modEq_and_modEq_iff_modEq_mul hCoprime11).1 ⟨hxy.2, hxy.1⟩
  apply ZMod.val_injective
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

theorem nondegenerate_companion_reduce (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] {q' : ℕ} [NeZero q']
    (blockPoints : ι → SampleDomain → ResidueVector E.w.D q') (hU : Uniform2 fun o b => blockPoints b o) (r N : ℕ) [NeZero N]
    (hq : q' = N * E.P ^ r) (hN : N.Coprime E.P) :
    Uniform2 fun o => ((fun b => E.upper_companion r (blockPoints b) o), fun b => coordReduce (E.w.galoisConjugateBasis 1) N (E.w.galoisIntegerLift 1 (blockPoints b) o)) := by
  subst hq
  have hCoprime11 : N.Coprime (E.P ^ r) := Nat.Coprime.pow_right r hN
  let f : (ι → ResidueVector E.w.D (N * E.P ^ r)) → (ι → ResidueVector E.w.D (E.P ^ r)) × (ι → ResidueVector E.w.D N) :=
    fun x => (fun b j => ((x b j).val : ZMod (E.P ^ r)), fun b j => ((x b j).val : ZMod N))
  have hinj : Function.Injective f := by
    intro x y hxy
    simp only [f, Prod.mk.injEq] at hxy
    funext b j
    exact zmod_mul_val_pair_injective hCoprime11 (Prod.ext (congrFun (congrFun hxy.1 b) j) (congrFun (congrFun hxy.2 b) j))
  have hcard : Fintype.card (ι → ResidueVector E.w.D (N * E.P ^ r)) =
      Fintype.card ((ι → ResidueVector E.w.D (E.P ^ r)) × (ι → ResidueVector E.w.D N)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ]
    rw [← mul_pow, ← mul_pow, mul_comm (E.P ^ r) N]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)
  have h := nondegenerate_comp_equiv3 hU e
  convert h using 2 with o
  simp only [e, Equiv.ofBijective_apply, f, ZeroDensityData2.upper_companion, coordReduce_integerLift3]
