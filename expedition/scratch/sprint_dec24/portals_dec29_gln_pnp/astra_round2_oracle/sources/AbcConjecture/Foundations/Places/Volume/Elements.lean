module

public import AbcConjecture.Foundations.Places.Heights
public import AbcConjecture.Foundations.Places.Torsion
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic
import AbcConjecture.Foundations.HarderNarasimhan.DirectSum

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace IntegerMatrixVolume
open Arith PP.Sub Matrix
variable {ι ι' κ κ' μ : Type}

theorem cast_one [DecidableEq ι] : intCastMatrix₂ ℚ (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem cast_zero : intCastMatrix₂ ℚ (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem cast_mul [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intCastMatrix₂ ℚ (s * t) = intCastMatrix₂ ℚ s * intCastMatrix₂ ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

theorem cast_sub (s t : Matrix κ ι ℤ) : intCastMatrix₂ ℚ (s - t) = intCastMatrix₂ ℚ s - intCastMatrix₂ ℚ t := Matrix.map_sub _ Int.cast_sub _ _

theorem cast_smul (q : ℤ) (t : Matrix κ ι ℤ) : intCastMatrix₂ ℚ (q • t) = (q : ℚ) • intCastMatrix₂ ℚ t := by ext; simp

theorem cast_fromCols (t : Matrix κ ι ℤ) (t' : Matrix κ ι' ℤ) :
    intCastMatrix₂ ℚ (fromCols t t') = fromCols (intCastMatrix₂ ℚ t) (intCastMatrix₂ ℚ t') := Matrix.fromCols_map _ _ _

theorem cast_fromRows (t : Matrix κ ι ℤ) (t' : Matrix κ' ι ℤ) :
    intCastMatrix₂ ℚ (fromRows t t') = fromRows (intCastMatrix₂ ℚ t) (intCastMatrix₂ ℚ t') := Matrix.fromRows_map _ _ _

theorem cast_fromBlocks (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    intCastMatrix₂ ℚ (fromBlocks t 0 0 t') = fromBlocks (intCastMatrix₂ ℚ t) 0 0 (intCastMatrix₂ ℚ t') := by
  simp [intCastMatrix₂, Matrix.fromBlocks_map]

theorem cast_injective : Function.Injective (intCastMatrix₂ ℚ : Matrix κ ι ℤ → _) := Matrix.map_injective Int.cast_injective

variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem zero_lt_matrixDenom (t : Matrix κ ι ℚ) : 0 < matrixDenom t := Finset.prod_pos fun _ _ => Rat.den_pos _

theorem castMatrix_matrixNumer_eq_smul (t : Matrix κ ι ℚ) : intCastMatrix₂ ℚ (matrixNumer t) = (matrixDenom t : ℚ) • t := by
  ext k i
  obtain ⟨c, hc⟩ : (t k i).den ∣ matrixDenom t :=
    Finset.dvd_prod_of_mem (fun p : κ × ι => (t p.1 p.2).den) (Finset.mem_univ (k, i))
  have int : (matrixDenom t : ℚ) * t k i = ((c * (t k i).num : ℤ) : ℚ) := by
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [map_apply, matrixNumer, Matrix.smul_apply, smul_eq_mul, int, Rat.num_intCast]

theorem exists_den (t : Matrix κ ι ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ), q ≠ 0 ∧ intCastMatrix₂ ℚ u = (q : ℚ) • t :=
  ⟨matrixDenom t, matrixNumer t, by exact_mod_cast (zero_lt_matrixDenom t).ne', by exact_mod_cast castMatrix_matrixNumer_eq_smul t⟩

theorem exists_den₂ (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ) (u' : Matrix κ' ι' ℤ),
    q ≠ 0 ∧ intCastMatrix₂ ℚ u = (q : ℚ) • t ∧ intCastMatrix₂ ℚ u' = (q : ℚ) • t' := by
  obtain ⟨q, u, hq, h⟩ := exists_den t
  obtain ⟨q', u', hq', h'⟩ := exists_den t'
  refine ⟨q * q', q' • u, q • u', mul_ne_zero hq hq', ?_, ?_⟩
  · rw [cast_smul, h, smul_smul, Int.cast_mul, mul_comm]
  · rw [cast_smul, h', smul_smul, Int.cast_mul]

section Ring
variable {R : Type} [CommRing R] {M : PP.{0} R} {X : M.Sub ι} {t t' : Matrix κ ι R}

theorem act_congr (h : X ≤ comap (t - t') ⊥) {x} (hx : x ∈ X.1) : act M.W t x = act M.W t' x := by
  have := mem_bot.1 (mem_comap.1 (h hx))
  rwa [act_sub, sub_eq_zero] at this

theorem map_congr (h : X ≤ comap (t - t') ⊥) : X.map t = X.map t' :=
  ext_mem fun _ => exists_congr fun _ => and_congr_right fun hx => by rw [act_congr h hx]

theorem ker_congr (h : X ≤ comap (t - t') ⊥) : X ⊓ comap t ⊥ = X ⊓ comap t' ⊥ :=
  ext_mem fun _ => and_congr_right fun hx => mem_comap.trans (act_congr h hx ▸ mem_comap.symm)

theorem map_snd_ker [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    (X.oplus X' ⊓ comap (fromCols t t') ⊥).map (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) =
      X' ⊓ comap t' (X.map t) := ext_mem fun y => by
  simp only [mem_map, mem_inf, mem_oplus, mem_comap, mem_bot, act_fromCols, act_zero, act_one, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, e⟩, rfl⟩
    exact ⟨h', _, X.1.neg_mem h, by rw [map_neg, neg_eq_iff_add_eq_zero, e]⟩
  · rintro ⟨h', x, h, e⟩
    refine ⟨Sum.elim (-x) y, ⟨⟨X.1.neg_mem h, h'⟩, ?_⟩, rfl⟩
    change act M.W t (-x) + act M.W t' y = 0
    rw [map_neg, e, neg_add_cancel]

theorem ker_snd_ker [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    X.oplus X' ⊓ comap (fromCols t t') ⊥ ⊓ comap (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) ⊥ =
      (X ⊓ comap t ⊥).oplus ⊥ := ext_mem fun x => by
  simp only [mem_inf, mem_oplus, mem_comap, mem_bot, act_fromCols, act_zero, act_one, zero_add]
  refine and_congr_left fun e => ?_
  simp only [e, map_zero, add_zero, X'.1.zero_mem, and_true]

theorem ker_fromBlocks (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ' ι' R) :
    X.oplus X' ⊓ comap (fromBlocks t 0 0 t') ⊥ = (X ⊓ comap t ⊥).oplus (X' ⊓ comap t' ⊥) := ext_mem fun x => by
  simp only [mem_inf, mem_oplus, mem_comap, mem_bot, act_fromBlocks, act_zero, add_zero, zero_add,
    funext_iff (f := Sum.elim _ _), Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  exact and_and_and_comm.trans (and_congr (and_congr_right fun _ => funext_iff.symm)
    (and_congr_right fun _ => funext_iff.symm))
end Ring

variable {A : Arith} {S : A.M.Sub ι}

theorem img_eq {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : intCastMatrix₂ ℚ u = q • t)
    (S : A.M.Sub ι) : img u S = S.map t := by rw [img, h, map_smul_of_isUnit hq.isUnit]

theorem ker_eq {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : intCastMatrix₂ ℚ u = q • t)
    (S : A.M.Sub ι) : ker u S = S ⊓ comap t ⊥ := by rw [ker, h, comap_smul_of_isUnit hq.isUnit]

theorem img_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : img (s * t) S = img s (img t S) := by
  rw [img, cast_mul, ← PP.Sub.map_map]

theorem img_ker_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    img t (ker (s * t) S) = ker s (img t S) := by rw [ker, cast_mul, ← comap_comap, img, map_inf_comap]

theorem ker_ker_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ker t (ker (s * t) S) = ker t S := by
  rw [ker, ker, cast_mul, ← comap_comap, inf_assoc, ← comap_inf, inf_bot_eq]

omit [Fintype κ] in
theorem act_permMatrix (e : ι ≃ κ) (x : ι → A.M.W) : act A.M.W (bijectionMatrix ℚ e) x = fun k => x (e.symm k) :=
  act_pick e.symm _ (fun k => by simp [bijectionMatrix]) (fun k i h => by simp [bijectionMatrix, ← Equiv.eq_symm_apply, h]) x

theorem mem_perm {e : ι ≃ κ} {x : κ → A.M.W} : x ∈ (perm e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [act_permMatrix] using hz
  · exact fun h => ⟨_, h, by simp [act_permMatrix]⟩

theorem act_projLeft (x : ι ⊕ κ → A.M.W) : act A.M.W (intCastMatrix₂ ℚ (fstProjMatrix ι κ)) x = fun i => x (.inl i) :=
  act_pick Sum.inl _ (fun k => by simp [fstProjMatrix]) (fun k i h => by simp [fstProjMatrix, h]) x

omit [Fintype ι] in
theorem act_inclRight (x : κ → A.M.W) : act A.M.W (intCastMatrix₂ ℚ (inrMatrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  ext (i | k) <;> simp [act_apply, inrMatrix]

omit [Fintype ι] [Fintype κ] in
theorem eq_elim {W : Type} (x : ι ⊕ κ → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl

theorem ker_projLeft (X : A.M.Sub (ι ⊕ κ)) : ker (fstProjMatrix ι κ) X = subDirectSum ⊥ (flat X) := ext_mem fun x => by
  simp only [mem_inf, mem_comap, mem_oplus, mem_bot, act_projLeft, act_inclRight]
  rw [and_comm]
  refine and_congr_right fun h => ?_
  rw [← h, eq_elim]

theorem img_inclRight (X : A.M.Sub κ) : img (inrMatrix ι κ) X = subDirectSum ⊥ X := ext_mem fun y => by
  simp only [mem_map, mem_oplus, mem_bot, act_inclRight]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨e, h⟩
    exact ⟨_, h, by rw [← e, eq_elim]⟩

theorem img_perm (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    (perm e S).map (t.submatrix f.symm e.symm) = perm f (S.map t) := by
  refine Subtype.ext ?_
  simp only [coe_map, ← Submodule.map_comp]
  congr 1
  ext1 x
  simp [act_permMatrix, act_submatrix, Function.comp_def]

theorem ker_perm (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    perm e S ⊓ comap (t.submatrix f.symm e.symm) ⊥ = perm e (S ⊓ comap t ⊥) := ext_mem fun x => by
  simp only [mem_inf, mem_perm, mem_comap, mem_bot, act_submatrix, Equiv.symm_symm, funext_iff, Function.comp_def,
    Pi.zero_apply]
  exact and_congr_right fun _ => f.symm.forall_congr_right (q := fun k => act A.M.W t (fun i => x (e i)) k = 0)

theorem length_perm₃ (e : ι ≃ κ) (S : A.M.Sub ι) : FiniteLengthSystem.lg (perm e S) = FiniteLengthSystem.lg S := by
  have : S ⊓ comap (bijectionMatrix ℚ e) ⊥ = ⊥ := le_bot_iff.1 fun x hx => by
    have h := mem_bot.1 (mem_comap.1 hx.2)
    rw [act_permMatrix] at h
    exact funext fun i => by simpa using congrFun h (e i)
  rw [FiniteLengthSystem.length_eq_map_add_ker (bijectionMatrix ℚ e) S, this, FiniteLengthSystem.length_bot₂, add_zero]

variable (d : Degree A)

theorem deg_of_equiv (e : ι ≃ κ) (hS : A.Word S) {T : A.M.Sub κ} (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) :
    d.deg T = d.deg S := by
  rw [← d.reindex e S hS]
  exact congrArg _ (ext_mem fun x => (h x).trans mem_perm.symm)

theorem deg_of_isEmpty [IsEmpty ι] (S : A.M.Sub ι) : d.deg S = 0 := by
  have hS : A.Word S := eq_of_isEmpty ⊥ S ▸ word_bot
  have h := d.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (word_osum_of_word hS hS)
  rw [eq_of_isEmpty (perm _ _) S, d.oplus S S hS hS] at h
  linarith

theorem deg_pi (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.Word (S j)) →
    d.deg (pi S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι, (∀ j, A.Word (S j)) →
    d.deg (pi S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j)) ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine deg_of_equiv d ((Equiv.refl ι).prodCongr e) (word_pi fun j => hS (e j)) fun x => ?_
    rw [mem_pi, mem_pi]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (deg_of_isEmpty d _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.Word (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← d.oplus _ _ (hS none) (word_pi hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine deg_of_equiv d e (word_osum_of_word (hS none) (word_pi hS')) fun x => ?_
    rw [mem_pi, mem_oplus, mem_pi, Option.forall]
    rfl

theorem deg_tensorDirectSum_eq_sum {U : ι → A.M.Sub Unit} (h : ∀ j, A.Word (U j)) : d.deg (HarderNarasimhan.directSumSub U) = ∑ j, d.deg (U j) := by
  rw [← deg_pi d ι U h]
  refine deg_of_equiv d (Equiv.uniqueProd ι Unit) (word_pi h) fun x => ?_
  rw [HarderNarasimhan.mem_directSumSub, mem_pi]
  rfl

theorem deg_bot : d.deg (⊥ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊥ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ word_bot) (by
    simpa [FiniteLengthSystem.length_bot₂] using d.step ⊥ A.bot_mem_steps)
  have e : (⊥ : A.M.Sub ι) = HarderNarasimhan.directSumSub fun _ => ⊥ := ext_mem fun x => by
    simp only [HarderNarasimhan.mem_directSumSub, mem_bot, funext_iff, forall_const, Pi.zero_apply]
  rw [e, deg_tensorDirectSum_eq_sum d fun _ => word_bot, unit, Finset.sum_const_zero]

theorem deg_top : d.deg (⊤ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊤ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ word_top) (by
    simpa [FiniteLengthSystem.length_top_eq, A.mass] using d.step ⊤ A.top_mem_steps)
  have e : (⊤ : A.M.Sub ι) = HarderNarasimhan.directSumSub fun _ => ⊤ := ext_mem fun x => by
    simp only [HarderNarasimhan.mem_directSumSub, mem_top, implies_true]
  rw [e, deg_tensorDirectSum_eq_sum d fun _ => word_top, unit, Finset.sum_const_zero]

end IntegerMatrixVolume
end AbcFoundations
