import ZilberPink.Shimura.GaloisOrbits.Statements
import ZilberPink.Shimura.HermitianDomains.RationalSubspaceSpans
import ZilberPink.Shimura.Finiteness.Main
import ZilberPink.MumfordTateComplexity.RationalMatrixSpaces

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.GaloisOrbits.RationalSubspaceSize
open Matrix ShimuraZilberPink.L ShimuraZilberPink.LieLatticeDatum
open ShimuraZilberPink.SubvarietyGenericStructure (intCast_mulVec₂)
open MumfordTateComplexity (zq)
variable {n : ℕ} {U V W : RationalSubspace₃ n} {X Y : ℕ}

theorem pb (p : Polynomial ℕ) : ∃ c, ∀ x, p.eval x ≤ (x + 2) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun x => ?_⟩
    have := (ha x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have := (hb x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [Polynomial.eval_add, pow_succ, mul_add]
    omega
  | monomial k a =>
    refine ⟨a + k, fun x => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (by omega) k)

theorem mono (h : Spn U X) (l : X ≤ Y) : Spn U Y := le_trans h (Submodule.span_mono
  fun _ ⟨m, a, e, b⟩ => ⟨m, a, e, fun i => (b i).trans (Int.ofNat_le.2 l)⟩)
theorem sup (h : Spn U X) (k : Spn V X) : Spn (U ⊔ V) X :=
  sup_le (le_trans h (Submodule.span_mono fun _ m => ⟨Submodule.mem_sup_left m.1, m.2⟩))
    (le_trans k (Submodule.span_mono fun _ m => ⟨Submodule.mem_sup_right m.1, m.2⟩))
theorem ind (h : Spn U X) (k : ∀ a, cz a ∈ U → (∀ i, |a i| ≤ X) → cz a ∈ W) : U ≤ W :=
  le_trans h (Submodule.span_le.2 (by rintro _ ⟨m, a, rfl, b⟩; exact k a m b))
theorem bd {f g : Fin n → ℤ} {a b : ℕ} (hf : ∀ i, |f i| ≤ a) (hg : ∀ i, |g i| ≤ b) : |∑ i, f i * g i| ≤ (n * (a * b) : ℕ) := by
  have := MumfordTateComplexity.Z.sum_bd (f := f) (g := g) (a := a) (b := b) (fun i => by exact_mod_cast hf i) fun i => by exact_mod_cast hg i
  rw [Fintype.card_fin] at this
  exact_mod_cast this

def Cut (U : RationalSubspace₃ n) (X : ℕ) : Prop := ∃ S : Set (CoordVector n ℤ), (∀ s ∈ S, ∀ i, |s i| ≤ X) ∧ ∀ x, x ∈ U ↔ ∀ s ∈ S, x ⬝ᵥ cz s = 0
theorem ker (n : ℕ) : ∃ c, ∀ (W : RationalSubspace₃ n) X, Cut W X → Spn W ((X + 2) ^ c) := by
  obtain ⟨c, H⟩ := MumfordTateComplexity.Z.z1 (Fin n)
  refine ⟨c, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : SquareMatrix₁₁ n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (cz s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ MumfordTateComplexity.perp _ from fun _ => MumfordTateComplexity.Z.span_tr (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (zq z) (cz s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩
def dot (x : CoordVector n ℚ) : RationalSubspace₃ n := LinearMap.ker (dotProductBilin ℚ ℚ x)
theorem cut (n : ℕ) : ∃ c, ∀ (V : RationalSubspace₃ n) X, Spn V X → Cut V ((X + 2) ^ c) := by
  obtain ⟨c, H⟩ := ker n
  refine ⟨c, fun V X h => ?_⟩
  have m : ∀ w, w ∈ ⨅ x ∈ V, dot x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | cz a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (ind (W := dot w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (cz a ∈ ⨅ x ∈ V, dot x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (ind (W := dot x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))

variable {D : LieLatticeDatum}
theorem ad_intCast (a : CoordVector D.n ℤ) : ad D.L ℚ (cz a) = zq (ad D.L ℤ a) := by
  ext p q
  simp only [ad, cz, zq, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem mem_lieTransporter {U V : RationalSubspace₃ D.n} {z : CoordVector D.n ℚ} : z ∈ lieTransporter D U V ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z ∈ V := by
  simp only [lieTransporter, Submodule.mem_iInf]; rfl
theorem ad_bd (D : LieLatticeDatum) : ∃ C : ℕ, ∀ (a : CoordVector D.n ℤ) (X : ℕ), (∀ i, |a i| ≤ X) → ∀ i j, |ad D.L ℤ a i j| ≤ (D.n * (X * C) : ℕ) := by
  obtain ⟨C, h⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n × Fin D.n => (D.L.c p.1 p.2.1 p.2.2).natAbs
  refine ⟨C, fun a X b i j => ?_⟩
  rw [ad, Matrix.sum_apply]
  exact bd b fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h (l, i, j)))

theorem den (D : LieLatticeDatum) : ∃ C c : ℕ, ∀ U X y, Spn U X → D.Nor U y →
    ∃ N ≤ (D.n * (X * C) + 2) ^ c * (killingFormMatrix D.L ℤ).det.natAbs ^ 2, D.Den U N := by
  obtain ⟨C, hC⟩ := ad_bd D
  obtain ⟨c, H⟩ := MumfordTateComplexity.Z.z1 (Fin D.n)
  refine ⟨C, c, fun U X y h o => ?_⟩
  obtain ⟨N, ⟨N0, d⟩, b⟩ := (H (U.map (adL D.L ℚ)) (D.n * (X * C) : ℕ) (Nat.cast_nonneg _) (Submodule.map_le_iff_le_comap.2
    (ind h fun a m b => Submodule.subset_span ⟨⟨_, m, rfl⟩, _, ad_intCast a, fun i j => by exact_mod_cast hC a X b i j⟩))).2 (by
      rintro _ ⟨w, m, rfl⟩ k
      rw [SubvarietyGenericStructure.nondeg o m fun a q => (killingMatrix_eq_trace_ad_mul_ad _ _).trans (k _ ⟨a, q, rfl⟩), map_zero])
  have k0 : ((killingFormMatrix D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (killingMatrix_det_ne_zero (R := ℚ) D.mem)
  refine ⟨N * _, Nat.mul_le_mul_right _ (by exact_mod_cast b),
    mul_pos N0 (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 k0)) 2), fun a => ?_⟩
  obtain ⟨B, ⟨w, m, e⟩, k⟩ := d (ad D.L ℤ a)
  have e1 : cz (fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) = zq (killingFormMatrix D.L ℤ) *ᵥ w := funext fun i => by
    have := killingMatrix_eq_trace_ad_mul_ad (L := D.L) (cz (Pi.single i 1)) w
    rw [ad_intCast, ad_eq_adLinearMap w, e, MumfordTateComplexity.Z.trace_intMatrixToRat_mul, show cz (Pi.single i 1) = Pi.single i 1 from funext fun j => by
      simp [cz, Pi.single_apply], single_one_dotProduct] at this
    exact this.symm
  have e2 : cz (((killingFormMatrix D.L ℤ).det • (killingFormMatrix D.L ℤ).adjugate) *ᵥ fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) =
      ((killingFormMatrix D.L ℤ).det : ℚ) ^ 2 • w := by
    have := congrArg (Int.castRingHom ℚ).mapMatrix (smul_mul_assoc (killingFormMatrix D.L ℤ).det (killingFormMatrix D.L ℤ).adjugate (killingFormMatrix D.L ℤ))
    rw [adjugate_mul, map_mul, map_zsmul _ _ (_ • 1), map_zsmul _ _ 1, map_one] at this
    rw [intCast_mulVec₂, e1, mulVec_mulVec]
    refine (congrArg (· *ᵥ w) this).trans ?_
    simp only [smul_mulVec, one_mulVec, pow_two, mul_smul, Int.cast_smul_eq_zsmul]
  refine ⟨_, e2 ▸ U.smul_mem _ m, fun x q => ?_⟩
  have := k _ ⟨x, q, rfl⟩
  rw [← ad_intCast, ← e, ad_eq_adLinearMap, ← map_smul, ← map_sub, ← ad_eq_adLinearMap, ← ad_eq_adLinearMap, ← killingMatrix_eq_trace_ad_mul_ad] at this
  rw [e2, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm, mul_smul, ← smul_sub, smul_dotProduct,
    this, smul_zero]

open Polynomial in
theorem sm : RationalSubspaceSizeBound := fun D => by
  obtain ⟨a, ha⟩ := ker D.n
  obtain ⟨b, hb⟩ := cut D.n
  obtain ⟨e, he⟩ := ad_bd D
  obtain ⟨f, g, hd⟩ := den D
  obtain ⟨c, H⟩ := pb ((C D.n * (Polynomial.X * C f) + 2) ^ g * C ((killingFormMatrix D.L ℤ).det.natAbs ^ 2) + ((Polynomial.X + 2) ^ b + 2) ^ a +
    (C D.n * ((Polynomial.X + 2) ^ b * (C D.n * (Polynomial.X * C e))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H
  refine ⟨c, fun U X h => ⟨fun y o => (hd U X y h o).imp fun N k => ⟨by have := H X; omega, k.2⟩, fun V h' => ?_⟩⟩
  obtain ⟨S, s1, s2⟩ := hb U X h
  obtain ⟨T, t1, t2⟩ := hb V X h'
  refine ⟨mono (ha _ ((X + 2) ^ b) ⟨S ∪ T, fun s m => m.elim (s1 s) (t1 s), fun x => ?_⟩) (by have := H X; omega),
    mono (ha _ (D.n * ((X + 2) ^ b * (D.n * (X * e)))) ⟨Set.image2 (fun s a => s ᵥ* ad D.L ℤ a) T
      {a | cz a ∈ U ∧ ∀ i, |a i| ≤ X}, ?_, fun z => ?_⟩) (by have := H X; omega)⟩
  · rw [Submodule.mem_inf, s2, t2, Set.forall_mem_union]
  · rintro _ ⟨s, m, a, q, rfl⟩ i
    exact bd (t1 s m) fun l => he a X q.2 l i
  · have : ∀ s a, z ⬝ᵥ cz (s ᵥ* ad D.L ℤ a) = (ad D.L ℚ (cz a) *ᵥ z) ⬝ᵥ cz s := fun s a => by
      rw [← mulVec_transpose, intCast_mulVec₂, dotProduct_mulVec, ← mulVec_transpose, ad_intCast]
      rfl
    simp only [mem_lieTransporter, Set.forall_mem_image2, this]
    refine ⟨fun k s m a q => (t2 _).1 (k _ q.1) s m, fun k x q => ?_⟩
    rw [ad_alt]
    exact neg_mem (ind (W := V.comap (ad D.L ℚ z).mulVecLin) h (fun a p r => by
      rw [Submodule.mem_comap, mulVecLin_apply, ad_alt]; exact neg_mem ((t2 _).2 fun s m => k s m a ⟨p, r⟩)) q)

end ShimuraZilberPink.GaloisOrbits.RationalSubspaceSize
