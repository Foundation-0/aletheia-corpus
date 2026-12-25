import Conjectures.Green12Spectral.Decomp
import Conjectures.Green12Spectral.Hs

/-!
# The value of the quadratic form at the constant rung vector
-/

open Finset
open scoped BigOperators

namespace Green12Spectral

set_option linter.unusedSectionVars false

namespace Host

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (H : Host X Y)

/-- Gram matrix on rows. -/
noncomputable def Nac (a c : X) : ℝ := ∑ b, H.f b ^ 2 * (H.W a b - 1) * (H.W c b - 1)

theorem quad_Ss_rho_eq : quad H.Ss H.rho =
    ∑ a, ∑ c, H.e a ^ 2 * H.e c ^ 2 * H.Nac a c ^ 2 := by
  unfold quad
  have h1 : ∀ a b c d, H.rho (a, b) * H.Ss (a, b) (c, d) * H.rho (c, d) =
      (H.e a ^ 2 * H.e c ^ 2) * ((H.f b ^ 2 * H.W a b * (H.W c b - 1)) *
        (H.f d ^ 2 * H.W c d * (H.W a d - 1))) := by
    intro a b c d
    have e1 := H.r_sq (a, b)
    have e2 := H.r_sq (c, d)
    simp only [rho, Ss, gh] at *
    calc H.r (a, b) * H.e a * H.f b * (H.r (a, b) * H.r (c, d) * (H.e a * H.f d * (H.W a d - 1)) *
          (H.e c * H.f b * (H.W c b - 1))) * (H.r (c, d) * H.e c * H.f d)
        = (H.r (a, b) * H.r (a, b)) * (H.r (c, d) * H.r (c, d)) * (H.e a ^ 2 * H.e c ^ 2) *
          (H.f b ^ 2 * (H.W c b - 1)) * (H.f d ^ 2 * (H.W a d - 1)) := by ring
      _ = _ := by rw [e1, e2]; ring
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have h2 : ∀ a c, ∑ b, ∑ d, (H.e a ^ 2 * H.e c ^ 2) * ((H.f b ^ 2 * H.W a b * (H.W c b - 1)) *
        (H.f d ^ 2 * H.W c d * (H.W a d - 1))) = H.e a ^ 2 * H.e c ^ 2 * H.Nac a c ^ 2 := by
    intro a c
    have hb : ∑ b, H.f b ^ 2 * H.W a b * (H.W c b - 1) = H.Nac a c := by
      unfold Nac
      have : ∀ b, H.f b ^ 2 * H.W a b * (H.W c b - 1) =
          H.f b ^ 2 * (H.W a b - 1) * (H.W c b - 1) + H.f b ^ 2 * (H.W c b - 1) := fun b => by ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, H.G_row c, add_zero]
    have hd : ∑ d, H.f d ^ 2 * H.W c d * (H.W a d - 1) = H.Nac a c := by
      unfold Nac
      have : ∀ d, H.f d ^ 2 * H.W c d * (H.W a d - 1) =
          H.f d ^ 2 * (H.W a d - 1) * (H.W c d - 1) + H.f d ^ 2 * (H.W a d - 1) := fun d => by ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, H.G_row a, add_zero]
    calc _ = (H.e a ^ 2 * H.e c ^ 2) * ∑ b, ∑ d, ((H.f b ^ 2 * H.W a b * (H.W c b - 1)) *
        (H.f d ^ 2 * H.W c d * (H.W a d - 1))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun b _ => by rw [Finset.mul_sum])
      _ = _ := by rw [← Finset.sum_mul_sum, hb, hd]; ring
  have h3 : ∀ a, ∑ b, ∑ c, ∑ d, H.rho (a, b) * H.Ss (a, b) (c, d) * H.rho (c, d) =
      ∑ c, ∑ b, ∑ d, (H.e a ^ 2 * H.e c ^ 2) * ((H.f b ^ 2 * H.W a b * (H.W c b - 1)) *
        (H.f d ^ 2 * H.W c d * (H.W a d - 1))) := by
    intro a
    simp_rw [h1]
    rw [Finset.sum_comm]
  simp_rw [h3]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => h2 a c))

theorem Nac_sq_swap : ∑ a, ∑ c, H.e a ^ 2 * H.e c ^ 2 * H.Nac a c ^ 2 = H.xx := by
  have hL : ∀ a c, H.e a ^ 2 * H.e c ^ 2 * H.Nac a c ^ 2 =
      ∑ b, ∑ d, H.e a ^ 2 * H.e c ^ 2 * (H.f b ^ 2 * H.f d ^ 2) *
        ((H.W a b - 1) * (H.W c b - 1) * (H.W a d - 1) * (H.W c d - 1)) := by
    intro a c
    have hN : H.Nac a c ^ 2 = ∑ b, ∑ d, (H.f b ^ 2 * H.f d ^ 2) *
        ((H.W a b - 1) * (H.W c b - 1) * (H.W a d - 1) * (H.W c d - 1)) := by
      unfold Nac
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun d _ => by ring))
    rw [hN, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d _ => by ring)
  have hR : ∀ b d, (∑ a, H.gh a b * H.gh a d) ^ 2 =
      ∑ a, ∑ c, H.e a ^ 2 * H.e c ^ 2 * (H.f b ^ 2 * H.f d ^ 2) *
        ((H.W a b - 1) * (H.W c b - 1) * (H.W a d - 1) * (H.W c d - 1)) := by
    intro b d
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => ?_))
    unfold gh; ring
  unfold xx
  simp_rw [hL, hR]
  calc ∑ a, ∑ c, ∑ b, ∑ d, H.e a ^ 2 * H.e c ^ 2 * (H.f b ^ 2 * H.f d ^ 2) *
        ((H.W a b - 1) * (H.W c b - 1) * (H.W a d - 1) * (H.W c d - 1))
      = ∑ b, ∑ d, ∑ a, ∑ c, H.e a ^ 2 * H.e c ^ 2 * (H.f b ^ 2 * H.f d ^ 2) *
        ((H.W a b - 1) * (H.W c b - 1) * (H.W a d - 1) * (H.W c d - 1)) := by
        calc _ = ∑ a, ∑ b, ∑ c, ∑ d, H.e a ^ 2 * H.e c ^ 2 * (H.f b ^ 2 * H.f d ^ 2) *
            ((H.W a b - 1) * (H.W c b - 1) * (H.W a d - 1) * (H.W c d - 1)) :=
              Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
          _ = ∑ b, ∑ a, ∑ c, ∑ d, H.e a ^ 2 * H.e c ^ 2 * (H.f b ^ 2 * H.f d ^ 2) *
            ((H.W a b - 1) * (H.W c b - 1) * (H.W a d - 1) * (H.W c d - 1)) := Finset.sum_comm
          _ = ∑ b, ∑ a, ∑ d, ∑ c, H.e a ^ 2 * H.e c ^ 2 * (H.f b ^ 2 * H.f d ^ 2) *
            ((H.W a b - 1) * (H.W c b - 1) * (H.W a d - 1) * (H.W c d - 1)) :=
              Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
          _ = _ := Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
    _ = _ := by rfl

theorem ip_rho_rho : ip H.rho H.rho = 1 := by
  unfold ip
  rw [Fintype.sum_prod_type]
  have : ∀ a b, H.rho (a, b) * H.rho (a, b) = H.e a ^ 2 * (H.f b ^ 2 * H.W a b) := by
    intro a b
    have := H.r_sq (a, b)
    simp only [rho]
    calc _ = (H.r (a, b) * H.r (a, b)) * (H.e a ^ 2 * H.f b ^ 2) := by ring
      _ = _ := by rw [this]; ring
  simp_rw [this]
  have h2 : ∀ a, ∑ b, H.e a ^ 2 * (H.f b ^ 2 * H.W a b) = H.e a ^ 2 := by
    intro a; rw [← Finset.mul_sum, H.hrow a, mul_one]
  simp_rw [h2]
  exact H.he1

variable (S : SVDData H.gh)

theorem ip_J_rho (k : Y) (hk : 0 < S.sig k) : ip (H.Jk S k) H.rho = 0 := by
  unfold ip
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have : ∀ b a, H.Jk S k (a, b) * H.rho (a, b) = (H.f b * S.gv k b) * (H.e a ^ 2 * H.W a b) := by
    intro b a
    have := H.r_sq (a, b)
    simp only [Jk, rho]
    calc _ = (H.r (a, b) * H.r (a, b)) * (H.e a ^ 2 * (H.f b * S.gv k b)) := by ring
      _ = _ := by rw [this]; ring
  simp_rw [this]
  have h2 : ∀ b, ∑ a, (H.f b * S.gv k b) * (H.e a ^ 2 * H.W a b) = H.f b * S.gv k b := by
    intro b; rw [← Finset.mul_sum, H.hcol b, mul_one]
  simp_rw [h2]
  exact H.ff_orth S k hk

theorem ip_F_rho (k : Y) (hk : 0 < S.sig k) : ip (H.Fk S k) H.rho = 0 := by
  unfold ip
  rw [Fintype.sum_prod_type]
  have : ∀ a b, H.Fk S k (a, b) * H.rho (a, b) = (H.e a * S.fv k a) * (H.f b ^ 2 * H.W a b) := by
    intro a b
    have := H.r_sq (a, b)
    simp only [Fk, rho]
    calc _ = (H.r (a, b) * H.r (a, b)) * ((H.e a * S.fv k a) * H.f b ^ 2) := by ring
      _ = _ := by rw [this]; ring
  simp_rw [this]
  have h2 : ∀ a, ∑ b, (H.e a * S.fv k a) * (H.f b ^ 2 * H.W a b) = H.e a * S.fv k a := by
    intro a; rw [← Finset.mul_sum, H.hrow a, mul_one]
  simp_rw [h2]
  exact H.ef_orth S k hk

include S in
theorem quad_Tt_rho : quad H.Tt H.rho = 1 + H.xx := by
  rw [H.QT_decomp S H.rho, H.quad_Ss_rho_eq, H.Nac_sq_swap, H.ip_rho_rho]
  have h1 : ∀ k, S.sig k * (ip (H.Jk S k) H.rho * ip (H.Fk S k) H.rho) = 0 := by
    intro k
    by_cases hk : 0 < S.sig k
    · rw [H.ip_J_rho S k hk]; ring
    · have : S.sig k = 0 := le_antisymm (not_lt.mp hk) (S.sig_nonneg k)
      rw [this]; ring
  have h2 : ∀ k, S.sig k * (ip (H.Fk S k) H.rho * ip (H.Jk S k) H.rho) = 0 := by
    intro k
    by_cases hk : 0 < S.sig k
    · rw [H.ip_J_rho S k hk]; ring
    · have : S.sig k = 0 := le_antisymm (not_lt.mp hk) (S.sig_nonneg k)
      rw [this]; ring
  simp_rw [h1, h2]
  simp [add_comm]

end Host

end Green12Spectral
