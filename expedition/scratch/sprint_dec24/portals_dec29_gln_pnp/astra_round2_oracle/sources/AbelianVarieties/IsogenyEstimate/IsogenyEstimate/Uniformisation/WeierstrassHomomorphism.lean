import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Statements
import AbelianVarieties.IsogenyEstimate.Velu.RationalFunctionValues
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Lattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.UniformisationDescent

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U

noncomputable section

example (l : ℂ) (P : (Leg l).toAffine.Point) : ((Leg l).toAffine⁄ℂ).Point := P

theorem pointBaseChange_self (l : ℂ) (T : (Leg l).toAffine.Point) : IsogenyEstimate.V.bc l ℂ T = T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

section Psi

variable (l : ℂ) (L : PeriodPair)

theorem psi_sub (hadd : ∀ a b : ℂ, weierstrassParametrisation L (a2 l) (Leg l) (a + b) =
      weierstrassParametrisation L (a2 l) (Leg l) a + weierstrassParametrisation L (a2 l) (Leg l) b) (a b : ℂ) :
    weierstrassParametrisation L (a2 l) (Leg l) (a - b) = weierstrassParametrisation L (a2 l) (Leg l) a - weierstrassParametrisation L (a2 l) (Leg l) b := by
  have := hadd (a - b) b
  rw [sub_add_cancel] at this
  rw [this]; abel

theorem psi_some (hker : ∀ z : ℂ, weierstrassParametrisation L (a2 l) (Leg l) z = 0 ↔ z ∈ L.lattice) (z : ℂ)
    (hz : z ∉ L.lattice) :
    ∃ h : (Leg l).toAffine.Nonsingular (xL L (a2 l) z) (yL L z),
      weierstrassParametrisation L (a2 l) (Leg l) z = .some _ _ h := by
  have hne : weierstrassParametrisation L (a2 l) (Leg l) z ≠ 0 := fun h0 => hz ((hker z).mp h0)
  unfold weierstrassParametrisation at hne ⊢
  split_ifs at hne ⊢ with hc
  · exact ⟨hc.2, rfl⟩
  · exact absurd rfl hne

theorem xc_psiE_and_yc_psiE (hker : ∀ z : ℂ, weierstrassParametrisation L (a2 l) (Leg l) z = 0 ↔ z ∈ L.lattice) (z : ℂ)
    (hz : z ∉ L.lattice) : xc (weierstrassParametrisation L (a2 l) (Leg l) z) = xL L (a2 l) z ∧
      IsogenyEstimate.V.yc (weierstrassParametrisation L (a2 l) (Leg l) z) = yL L z := by
  obtain ⟨h, e⟩ := psi_some l L hker z hz
  rw [e]; exact ⟨rfl, rfl⟩

theorem derivWeierstrassP_half_period (w : ℂ) (hw : w ∈ L.lattice) : PeriodPair.derivWeierstrassP L (w / 2) = 0 := by
  have h1 := PeriodPair.derivWeierstrassP_sub_coe L (w / 2) ⟨w, hw⟩
  have h2 := PeriodPair.derivWeierstrassP_neg L (w / 2)
  have e : w / 2 - w = -(w / 2) := by ring
  simp only at h1
  rw [e, h2] at h1
  linear_combination -h1 / 2

theorem leg_two_torsion (x : ℂ) (h : (Leg l).toAffine.Nonsingular x 0) :
    x * (x - 1) * (x - l) = 0 ∧ 3 * x ^ 2 - 2 * (1 + l) * x + l ≠ 0 := by
  rw [nonsingular_iff'] at h
  obtain ⟨he, hn⟩ := h
  rw [equation_iff] at he
  simp only [Leg, a2] at he hn
  refine ⟨by linear_combination -he, ?_⟩
  rcases hn with hn | hn
  · intro h0; apply hn; linear_combination -h0
  · simp at hn

theorem l_ne (hadd : ∀ a b : ℂ, weierstrassParametrisation L (a2 l) (Leg l) (a + b) =
      weierstrassParametrisation L (a2 l) (Leg l) a + weierstrassParametrisation L (a2 l) (Leg l) b)
    (hker : ∀ z : ℂ, weierstrassParametrisation L (a2 l) (Leg l) z = 0 ↔ z ∈ L.lattice) : l ≠ 0 ∧ l ≠ 1 := by
  have half : ∀ a b : ℚ, (a.den = 1 → False) ∨ (b.den = 1 → False) →
      ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) ∉ L.lattice := by
    intro a b hab hm
    rw [PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at hm
    rcases hab with h | h
    · exact h hm.1
    · exact h hm.2
  have hden : ((1 : ℚ) / 2).den = 1 → False := by norm_num
  have hden' : ((-1 : ℚ) / 2).den = 1 → False := by norm_num
  have hden0 : ((0 : ℚ)).den = 1 := rfl
  set u1 : ℂ := ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂
  set u2 : ℂ := ((0 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂
  set u3 : ℂ := ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂
  have n1 : u1 ∉ L.lattice := half _ _ (Or.inl hden)
  have n2 : u2 ∉ L.lattice := half _ _ (Or.inr hden)
  have n3 : u3 ∉ L.lattice := half _ _ (Or.inl hden)
  have d12 : u1 - u2 ∉ L.lattice := by
    have := half (1 / 2) (-1 / 2) (Or.inl hden); intro hm; apply this; convert hm using 1
    simp only [u1, u2]; push_cast; ring
  have d13 : u1 - u3 ∉ L.lattice := by
    have := half 0 (-1 / 2) (Or.inr hden'); intro hm; apply this; convert hm using 1
    simp only [u1, u3]; push_cast; ring
  have d23 : u2 - u3 ∉ L.lattice := by
    have := half (-1 / 2) 0 (Or.inl hden'); intro hm; apply this; convert hm using 1
    simp only [u2, u3]; push_cast; ring
  have y0 : ∀ u : ℂ, u ∉ L.lattice → (∃ w ∈ L.lattice, u = w / 2) → yL L u = 0 := by
    rintro u - ⟨w, hw, rfl⟩
    simp [yL, derivWeierstrassP_half_period L w hw]
  have ex1 : ∃ w ∈ L.lattice, u1 = w / 2 := ⟨L.ω₁, L.ω₁_mem_lattice, by simp [u1]; ring⟩
  have ex2 : ∃ w ∈ L.lattice, u2 = w / 2 := ⟨L.ω₂, L.ω₂_mem_lattice, by simp [u2]; ring⟩
  have ex3 : ∃ w ∈ L.lattice, u3 = w / 2 :=
    ⟨L.ω₁ + L.ω₂, add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice, by simp [u3]; ring⟩
  have pt : ∀ u : ℂ, u ∉ L.lattice → (∃ w ∈ L.lattice, u = w / 2) →
      xL L (a2 l) u * (xL L (a2 l) u - 1) * (xL L (a2 l) u - l) = 0 ∧
      3 * xL L (a2 l) u ^ 2 - 2 * (1 + l) * xL L (a2 l) u + l ≠ 0 := by
    intro u hu hw
    obtain ⟨h, -⟩ := psi_some l L hker u hu
    rw [y0 u hu hw] at h
    exact leg_two_torsion l _ h
  have dist : ∀ u v : ℂ, u ∉ L.lattice → v ∉ L.lattice → u - v ∉ L.lattice →
      (∃ w ∈ L.lattice, u = w / 2) → (∃ w ∈ L.lattice, v = w / 2) →
      xL L (a2 l) u ≠ xL L (a2 l) v := by
    intro u v hu hv huv hwu hwv he
    apply huv
    rw [← hker, psi_sub l L hadd]
    obtain ⟨h1, e1⟩ := psi_some l L hker u hu
    obtain ⟨h2, e2⟩ := psi_some l L hker v hv
    rw [e1, e2, sub_eq_zero]
    simp only [y0 u hu hwu, y0 v hv hwv] at h1 h2 ⊢
    congr 1
  obtain ⟨p1, q1⟩ := pt u1 n1 ex1
  obtain ⟨p2, q2⟩ := pt u2 n2 ex2
  obtain ⟨p3, q3⟩ := pt u3 n3 ex3
  have r12 := dist u1 u2 n1 n2 d12 ex1 ex2
  have r13 := dist u1 u3 n1 n3 d13 ex1 ex3
  have r23 := dist u2 u3 n2 n3 d23 ex2 ex3
  generalize xL L (a2 l) u1 = x1 at *
  generalize xL L (a2 l) u2 = x2 at *
  generalize xL L (a2 l) u3 = x3 at *
  constructor
  · rintro rfl
    have c : ∀ x : ℂ, x * (x - 1) * (x - 0) = 0 → 3 * x ^ 2 - 2 * (1 + 0) * x + 0 ≠ 0 → x = 1 := by
      intro x hx hx'
      rcases mul_eq_zero.mp hx with hx | hx
      · rcases mul_eq_zero.mp hx with hx | hx
        · exact absurd (by rw [hx]; ring) hx'
        · linear_combination hx
      · exact absurd (by rw [sub_zero] at hx; rw [hx]; ring) hx'
    exact r12 ((c x1 p1 q1).trans (c x2 p2 q2).symm)
  · rintro rfl
    have c : ∀ x : ℂ, x * (x - 1) * (x - 1) = 0 → 3 * x ^ 2 - 2 * (1 + 1) * x + 1 ≠ 0 → x = 0 := by
      intro x hx hx'
      rcases mul_eq_zero.mp hx with hx | hx
      · rcases mul_eq_zero.mp hx with hx | hx
        · exact hx
        · exact absurd (by rw [sub_eq_zero.mp hx]; ring) hx'
      · exact absurd (by rw [sub_eq_zero.mp hx]; ring) hx'
    exact r12 ((c x1 p1 q1).trans (c x2 p2 q2).symm)

def psiHom (hadd : ∀ a b : ℂ, weierstrassParametrisation L (a2 l) (Leg l) (a + b) =
      weierstrassParametrisation L (a2 l) (Leg l) a + weierstrassParametrisation L (a2 l) (Leg l) b) : ℂ →+ (Leg l).toAffine.Point :=
  AddMonoidHom.mk' (weierstrassParametrisation L (a2 l) (Leg l)) hadd

variable (L' : PeriodPair)

theorem latticeImage_eq_map (hadd : ∀ a b : ℂ, weierstrassParametrisation L (a2 l) (Leg l) (a + b) =
      weierstrassParametrisation L (a2 l) (Leg l) a + weierstrassParametrisation L (a2 l) (Leg l) b) :
    latticeImageSubgroup L L' (a2 l) (Leg l) = L'.lattice.toAddSubgroup.map (psiHom l L hadd) := by
  unfold latticeImageSubgroup
  have : weierstrassParametrisation L (a2 l) (Leg l) '' (L'.lattice : Set ℂ) =
      ((L'.lattice.toAddSubgroup.map (psiHom l L hadd) : AddSubgroup _) : Set _) := by
    rw [AddSubgroup.coe_map]; rfl
  rw [this, AddSubgroup.closure_eq]

theorem mem_latticeImage_iff (hadd : ∀ a b : ℂ, weierstrassParametrisation L (a2 l) (Leg l) (a + b) =
      weierstrassParametrisation L (a2 l) (Leg l) a + weierstrassParametrisation L (a2 l) (Leg l) b) (T : (Leg l).toAffine.Point) :
    T ∈ latticeImageSubgroup L L' (a2 l) (Leg l) ↔ ∃ w ∈ L'.lattice, weierstrassParametrisation L (a2 l) (Leg l) w = T := by
  rw [latticeImage_eq_map l L L' hadd, AddSubgroup.mem_map]
  rfl

theorem exists_mul_mem (hLL : L.lattice ≤ L'.lattice) :
    ∃ d : ℕ, 0 < d ∧ ∀ w ∈ L'.lattice, (d : ℂ) * w ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hLL L.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (hLL L.ω₂_mem_lattice)
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, e]
  have h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ := by simp [M, hab]
  have h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ := by simp [M, hce]
  have hd := det_ne L L' M h0 h1
  have hm := mul_mem_of_dvd L L' M h0 h1 1 one_ne_zero M (fun i j => by simp)
  refine ⟨M.det.natAbs, Int.natAbs_pos.mpr hd, fun w hw => ?_⟩
  have := hm w hw
  rw [one_mul] at this
  rcases Int.natAbs_eq M.det with h | h
  · have e1 : ((M.det.natAbs : ℕ) : ℂ) = ((M.det : ℤ) : ℂ) := by
      rw [← Int.cast_natCast]; congr 1; omega
    rw [e1]; exact this
  · have e1 : ((M.det.natAbs : ℕ) : ℂ) = -((M.det : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, ← Int.cast_neg]; congr 1; omega
    rw [e1, neg_mul]; exact L.lattice.neg_mem this

theorem psi_eq_of_sub_mem (hadd : ∀ a b : ℂ, weierstrassParametrisation L (a2 l) (Leg l) (a + b) =
      weierstrassParametrisation L (a2 l) (Leg l) a + weierstrassParametrisation L (a2 l) (Leg l) b)
    (hker : ∀ z : ℂ, weierstrassParametrisation L (a2 l) (Leg l) z = 0 ↔ z ∈ L.lattice) (a b : ℂ) :
    weierstrassParametrisation L (a2 l) (Leg l) a = weierstrassParametrisation L (a2 l) (Leg l) b ↔ a - b ∈ L.lattice := by
  rw [← hker, psi_sub l L hadd, sub_eq_zero]

theorem finite_latticeImage (hadd : ∀ a b : ℂ, weierstrassParametrisation L (a2 l) (Leg l) (a + b) =
      weierstrassParametrisation L (a2 l) (Leg l) a + weierstrassParametrisation L (a2 l) (Leg l) b)
    (hker : ∀ z : ℂ, weierstrassParametrisation L (a2 l) (Leg l) z = 0 ↔ z ∈ L.lattice) (hLL : L.lattice ≤ L'.lattice) :
    Finite (latticeImageSubgroup L L' (a2 l) (Leg l)) := by
  obtain ⟨d, hd, hdm⟩ := exists_mul_mem L L' hLL
  have hsub : (latticeImageSubgroup L L' (a2 l) (Leg l) : Set _) ⊆
      (fun p : ℕ × ℕ => weierstrassParametrisation L (a2 l) (Leg l) ((p.1 : ℂ) * L'.ω₁ + (p.2 : ℂ) * L'.ω₂)) ''
        ((Finset.range d ×ˢ Finset.range d : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro T hT
    obtain ⟨w, hw, rfl⟩ := (mem_latticeImage_iff l L L' hadd T).mp hT
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    refine ⟨((m % d).toNat, (n % d).toNat), ?_, ?_⟩
    · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      have a1 := Int.emod_lt_of_pos m hd'
      have a2 := Int.emod_lt_of_pos n hd'
      have b1 := Int.emod_nonneg m (show (d : ℤ) ≠ 0 by omega)
      have b2 := Int.emod_nonneg n (show (d : ℤ) ≠ 0 by omega)
      constructor <;> omega
    · simp only
      rw [psi_eq_of_sub_mem l L hadd hker]
      have em : (((m % d).toNat : ℕ) : ℂ) = ((m % d : ℤ) : ℂ) := by
        rw [← Int.cast_natCast]; congr 1; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have en : (((n % d).toNat : ℕ) : ℂ) = ((n % d : ℤ) : ℂ) := by
        rw [← Int.cast_natCast]; congr 1; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      rw [em, en]
      have := hdm ((-(m / d) : ℤ) * L'.ω₁ + (-(n / d) : ℤ) * L'.ω₂)
        (PeriodPair.mem_lattice.mpr ⟨_, _, rfl⟩)
      convert this using 1
      have hm' : ((m % d : ℤ) : ℂ) = (m : ℂ) - (d : ℂ) * ((m / d : ℤ) : ℂ) := by
        rw [Int.emod_def]; push_cast; ring
      have hn' : ((n % d : ℤ) : ℂ) = (n : ℂ) - (d : ℂ) * ((n / d : ℤ) : ℂ) := by
        rw [Int.emod_def]; push_cast; ring
      rw [hm', hn']; push_cast; ring
  exact Set.finite_coe_iff.mpr (((Finset.range d ×ˢ Finset.range d).finite_toSet.image _).subset hsub)

open Classical in
def rep (T : (Leg l).toAffine.Point) : ℂ :=
  if h : ∃ w ∈ L'.lattice, weierstrassParametrisation L (a2 l) (Leg l) w = T then h.choose else 0

theorem rep_spec (hadd : ∀ a b : ℂ, weierstrassParametrisation L (a2 l) (Leg l) (a + b) =
      weierstrassParametrisation L (a2 l) (Leg l) a + weierstrassParametrisation L (a2 l) (Leg l) b) (T : (Leg l).toAffine.Point)
    (hT : T ∈ latticeImageSubgroup L L' (a2 l) (Leg l)) :
    rep l L L' T ∈ L'.lattice ∧ weierstrassParametrisation L (a2 l) (Leg l) (rep l L L' T) = T := by
  have h := (mem_latticeImage_iff l L L' hadd T).mp hT
  unfold rep
  rw [dif_pos h]
  exact h.choose_spec

theorem tsum_cosets (hadd : ∀ a b : ℂ, weierstrassParametrisation L (a2 l) (Leg l) (a + b) =
      weierstrassParametrisation L (a2 l) (Leg l) a + weierstrassParametrisation L (a2 l) (Leg l) b)
    (hker : ∀ z : ℂ, weierstrassParametrisation L (a2 l) (Leg l) z = 0 ↔ z ∈ L.lattice) (hLL : L.lattice ≤ L'.lattice)
    (hfin : (latticeImageSubgroup L L' (a2 l) (Leg l) : Set (Leg l).toAffine.Point).Finite)
    (F : ℂ → ℂ) (a : ℂ) (hF : HasSum (fun w : L'.lattice => F w) a) :
    a = ∑ T ∈ hfin.toFinset, ∑' u : L.lattice, F (rep l L L' T + u) := by
  classical
  have h1 := hF.tsum_fiberwise (fun w : L'.lattice => weierstrassParametrisation L (a2 l) (Leg l) w)
  have hG : ∀ T, (∑' b : (fun w : L'.lattice => weierstrassParametrisation L (a2 l) (Leg l) w) ⁻¹' {T}, F b) =
      if T ∈ latticeImageSubgroup L L' (a2 l) (Leg l) then ∑' u : L.lattice, F (rep l L L' T + u) else 0 := by
    intro T
    split_ifs with hT
    · obtain ⟨hw, hψ⟩ := rep_spec l L L' hadd T hT
      let e : L.lattice ≃ ((fun w : L'.lattice => weierstrassParametrisation L (a2 l) (Leg l) w) ⁻¹' {T}) :=
        { toFun := fun u => ⟨⟨rep l L L' T + u, L'.lattice.add_mem hw (hLL u.2)⟩, by
              simp only [Set.mem_preimage, Set.mem_singleton_iff]
              rw [hadd, hψ, (hker _).mpr u.2, add_zero]⟩
          invFun := fun b => ⟨(b : ℂ) - rep l L L' T, by
              rw [← psi_eq_of_sub_mem l L hadd hker, hψ]
              exact b.2⟩
          left_inv := fun u => by ext; simp
          right_inv := fun b => by ext; simp }
      rw [← e.tsum_eq]
      rfl
    · have : IsEmpty ((fun w : L'.lattice => weierstrassParametrisation L (a2 l) (Leg l) w) ⁻¹' {T}) :=
        ⟨fun b => hT ((mem_latticeImage_iff l L L' hadd T).mpr ⟨b.1.1, b.1.2, b.2⟩)⟩
      exact tsum_empty
  have h2 : HasSum (fun T => if T ∈ latticeImageSubgroup L L' (a2 l) (Leg l) then
      ∑' u : L.lattice, F (rep l L L' T + u) else 0) a := by
    have hfun : (fun T => if T ∈ latticeImageSubgroup L L' (a2 l) (Leg l) then
        ∑' u : L.lattice, F (rep l L L' T + u) else 0) =
        fun c => ∑' b : (fun w : L'.lattice => weierstrassParametrisation L (a2 l) (Leg l) w) ⁻¹' {c}, F b :=
      funext fun T => (hG T).symm
    rw [hfun]; exact h1
  have h3 : HasSum (fun T =>
      if T ∈ latticeImageSubgroup L L' (a2 l) (Leg l) then ∑' u : L.lattice, F (rep l L L' T + u) else 0)
      (∑ T ∈ hfin.toFinset, if T ∈ latticeImageSubgroup L L' (a2 l) (Leg l) then
        ∑' u : L.lattice, F (rep l L L' T + u) else 0) :=
    hasSum_sum_of_ne_finset_zero (fun T hT => by rw [if_neg]; simpa using hT)
  rw [h2.unique h3]
  apply Finset.sum_congr rfl
  intro T hT
  rw [if_pos (by simpa using hT)]

omit L' in
theorem wp_fiber (z w : ℂ) :
    ∑' u : L.lattice, (1 / (z - (w + u)) ^ 2 - 1 / (w + u) ^ 2) =
      PeriodPair.weierstrassP L (z - w) - PeriodPair.weierstrassP L w := by
  have h1 := L.hasSum_weierstrassP (z - w)
  have h2 := L.hasSum_weierstrassP (-w)
  have h3 := h1.sub h2
  rw [PeriodPair.weierstrassP_neg] at h3
  have hfun : (fun u : L.lattice => (1 / (z - (w + u)) ^ 2 - 1 / (w + u) ^ 2)) =
      fun b : L.lattice => 1 / (z - w - b) ^ 2 - 1 / (b : ℂ) ^ 2 - (1 / (-w - b) ^ 2 - 1 / (b : ℂ) ^ 2) := by
    funext u
    have e1 : z - (w + u) = z - w - u := by ring
    have e2 : (w + (u : ℂ)) ^ 2 = (-w - u) ^ 2 := by ring
    rw [e1, e2]
    ring
  rw [hfun]
  exact h3.tsum_eq

omit L' in
theorem tsum_eq_derivWeierstrassP_sub (z w : ℂ) :
    ∑' u : L.lattice, (-2 / (z - (w + u)) ^ 3) = PeriodPair.derivWeierstrassP L (z - w) := by
  have h1 := L.hasSum_derivWeierstrassP (z - w)
  have hfun : (fun u : L.lattice => (-2 / (z - (w + u)) ^ 3)) =
      fun b : L.lattice => -2 / (z - w - b) ^ 3 := by
    funext u; rw [sub_sub]
  rw [hfun]
  exact h1.tsum_eq

end Psi

end

end IsogenyEstimate.TranscendenceArgument.UniformisationDescent
