import PCurvature.ZeroEstimate.Tangent.SchurLemma
import PCurvature.ZeroEstimate.Tangent.DividedDerivatives

namespace PCurvatureTheory.Zero
open Polynomial Filter Module IsLocalRing
open scoped PowerSeries
variable {F ι τ : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] [Fintype τ] {S : Sys F ι} {B : τ → Matrix ι ι F[X]}

structure IsTangent (S : Sys F ι) (B : τ → Matrix ι ι F[X]) (O : ValuationSubring F) (p k : ℕ) (t : MvPolynomial τ F → ResidueField O) : Prop where
  const : ∀ c ∈ O, t (.C c) = 0
  add : ∀ x ∈ order S B O p, ∀ y ∈ order S B O p, t (x + y) = t x + t y
  mul : ∀ x ∈ order S B O p, ∀ y ∈ order S B O p, t (x * y) = red O x.constantCoeff * t y + t x * red O y.constantCoeff
  high : ∀ x ∈ order S B O p, x ∈ MvPolynomial.idealOfVars τ F ^ k → t x = 0
  ne_zero : ∃ x ∈ order S B O p, t x ≠ 0

theorem moves_red (flat : S.Flat) (irred : S.Irred) (tame : S.Tame) (eff : Effective S B) (D : ℕ) :
    ∃ W, ∀ k, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ O : ValuationSubring F, CharP (ResidueField O) p → ∀ t, IsTangent S B O p k t →
      Moves (S.fund.map (termwise (red O))) ((family S B).fund.map (termwise t)) (D * p) (W * p) := by
  refine ⟨2 * D + (family S B).deg + 2, fun k => ?_⟩
  obtain ⟨n, m, frame⟩ := Tangent.large_frame tame B k D
  have effective := Tangent.large_effective irred eff (Q := S.q ^ n) (by rw [← constantCoeff_apply, map_pow]; exact (S.unit.pow n).ne_zero) m
  have primes {P : ValuationSubring F → Prop} := (Expo.large_iff (P := fun _ => P)).1
  filter_upwards [primes (frame.and effective), isOrder flat B, eventually_ge_atTop (2 * D + (family S B).deg + 2)]
    with p large ord hW hp O char t ht
  obtain ⟨frame, effective⟩ := large hp O char
  specialize ord hp O char
  obtain ⟨q, G, G', B₀, c, red, hB, G0, G1, kill, moves⟩ := Tangent.exists_red (k := k) ord hp (algebraMap O (order S B O p))
    (order S B O p).val.toRingHom Subtype.val_injective (by simp) (fun _ => rfl) (.mk' (t ·) fun x y => ht.add _ x.2 _ y.2)
    (fun c => ht.const c c.2) (fun x y => ht.mul _ x.2 _ y.2) fun x => ht.high _ x.2
  refine moves D _ le_rfl hW t (fun _ => rfl) fun f g hg hf ex => by_contra fun g0 => ?_
  obtain ⟨h, hh, ex⟩ := frame hp char red g0 hg hf ex
  obtain ⟨c0, scalar⟩ := effective (g := q ^ n) (A := G 1) red.q_eq
    (Matrix.ext fun a b => by simpa [higher, Matrix.one_apply, apply_ite derivative] using (red.G_eq 1 hp.one_le a b).symm) hB
    (by simp [red.q_eq]) c h hh (by rw [Tangent.cob, sub_eq_zero, ← G1, Polynomial.map_pow]; exact ex.first hp.one_le (by simp [red.zero]) G0)
  obtain ⟨x, hx, x0⟩ := ht.ne_zero
  refine x0 (kill c0 (Matrix.ext fun d => congr_fun (congr_fun ?_ d)) ⟨x, hx⟩)
  have unit : IsUnit (q.coeff 0) := .of_mul_eq_one ⟨_, ord.inv⟩ (Subtype.ext (by simpa [← red.q_eq] using mul_inv_cancel₀ S.unit.ne_zero))
  have q0 : residue O ((q ^ n).coeff 0) ≠ 0 := by rw [← constantCoeff_apply, map_pow]; exact ((unit.pow n).map _).ne_zero
  refine ((Tangent.exact_smul (q := q.map (residue O)) (G := fun i => (G i).map (Polynomial.map (residue O))) (k := (q ^ n).map (residue O))
    fun h => q0 (by rw [← coeff_map, h]; rfl)).1 ?_).scalar (c := (h d d).coeff 0 / residue O ((q ^ n).coeff 0))
  convert ex using 1
  · refine Matrix.ext fun a b => mul_left_cancel₀ (C_ne_zero.2 q0) ?_
    rw [scalar d]
    split_ifs with e
    · rw [e, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one, mul_left_comm, ← C_mul,
        mul_div_cancel₀ _ q0, mul_comm]
    · simp [e]
  · simp

end PCurvatureTheory.Zero
