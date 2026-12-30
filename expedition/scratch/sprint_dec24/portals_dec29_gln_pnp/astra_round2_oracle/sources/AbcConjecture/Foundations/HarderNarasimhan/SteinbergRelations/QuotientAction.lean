module

public import AbcConjecture.Foundations.HarderNarasimhan.SteinbergRelations.QuotientEndomorphisms
public import AbcConjecture.Foundations.HarderNarasimhan.SteinbergRelations.RootGroup

@[expose] public section

noncomputable section
namespace AbcFoundations.JetTheory
open PP HarderNarasimhan Matrix
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {O : M.Sub Unit}

namespace IntGrading
variable (G : IntGrading M) (h : ∀ i, Stab (G.π i) O)

def quot : IntGrading (HarderNarasimhan.sq ⊤ O le_top) where
  π i := barEnd O ⟨G.π i, h i⟩
  idem i := by rw [← map_mul]; exact congrArg _ (Subtype.ext (G.idem i))
  orth i j hij := by rw [← map_mul, ← map_zero (barEnd O)]; exact congrArg _ (Subtype.ext (G.orth i j hij))
  total := by simp only [im_bar, ← res_iSup, G.total, res_top]
  sq := G.sq.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (FiniteLengthSystem.length_nonneg₃ _)) fun i =>
    mul_le_mul_of_nonneg_left (by rw [im_bar]; exact length_res_le _) (sq_nonneg _)

theorem quot_π (i : ℤ) : (G.quot h).π i = barEnd O ⟨G.π i, h i⟩ := rfl

theorem quot_ge (i : ℤ) : (G.quot h).ge i = res ⊤ O le_top Unit (G.ge i) := by
  simp only [ge, quot_π, im_bar, res_iSup]

theorem quot_lt (i : ℤ) : (G.quot h).lt i = res ⊤ O le_top Unit (G.lt i) := by
  simp only [lt, quot_π, im_bar, res_iSup]

theorem quot_fn (φ : ℤ → K) (hφ : Stab (G.fn φ) O) : barEnd O ⟨G.fn φ, hφ⟩ = (G.quot h).fn φ := by
  refine (G.quot h).ext_right fun i => ?_
  rw [fn_mul_π, quot_π, ← map_mul, ← map_smul]
  exact congrArg _ (Subtype.ext (G.fn_mul_π φ i))

theorem quot_bdd {n : ℕ} (h₁ : G.ge n ≤ O) (h₂ : G.lt (-n) ≤ O) : (G.quot h).Bdd n := by
  rintro i (hi | hi)
  · exact bar_eq_zero ((G.im_le_cell (s := Set.Iio _) hi).trans h₂)
  · exact bar_eq_zero ((G.im_le_cell (s := Set.Ici _) hi).trans h₁)
end IntGrading

namespace PreSL2Structure
variable {S : PreSL2Structure M} {T : M.Sub Unit}

theorem Stable.stab_u (h : S.Stable T) (α : K) : Stab (S.u α) T := S.rootGroup_one.stab h.1 (fun l => (h.2 l).1) α

theorem Stable.stab_v (h : S.Stable T) (β : K) : Stab (S.v β) T := S.rootGroup_neg_one.stab h.1 (fun l => (h.2 l).2) β

def quot (S : PreSL2Structure M) (h : S.Stable O) : PreSL2Structure (HarderNarasimhan.sq ⊤ O le_top) where
  toIntGrading := S.toIntGrading.quot h.1
  U l := barEnd O ⟨S.U l, (h.2 l).1⟩
  V l := barEnd O ⟨S.V l, (h.2 l).2⟩
  u α := barEnd O ⟨S.u α, h.stab_u α⟩
  v β := barEnd O ⟨S.v β, h.stab_v β⟩
  U_zero := (congrArg _ (Subtype.ext S.U_zero)).trans (map_one _)
  V_zero := (congrArg _ (Subtype.ext S.V_zero)).trans (map_one _)
  U_deg i l := by
    simp only [IntGrading.quot_π, ← map_mul]
    exact congrArg _ (Subtype.ext (S.U_deg i l))
  V_deg i l := by
    simp only [IntGrading.quot_π, ← map_mul]
    exact congrArg _ (Subtype.ext (S.V_deg i l))
  u_low α i l := by
    simp only [IntGrading.quot_π, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.u_low α i l))
  u_up α i j hij := by
    simp only [IntGrading.quot_π, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.u_up α i j hij))).trans (map_zero _)
  v_up β i l := by
    simp only [IntGrading.quot_π, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.v_up β i l))
  v_low β i j hij := by
    simp only [IntGrading.quot_π, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.v_low β i j hij))).trans (map_zero _)
  u_add α β := (congrArg _ (Subtype.ext (S.u_add α β))).trans (map_mul _ _ _)
  v_add α β := (congrArg _ (Subtype.ext (S.v_add α β))).trans (map_mul _ _ _)
  join i := by
    rw [IntGrading.quot_ge, IntGrading.quot_lt, mapEnd_bar, mapEnd_bar]
    exact congrArg _ (S.join i)

theorem Stable.quot (h : S.Stable O) (hT : S.Stable T) : (S.quot h).Stable (res ⊤ O le_top Unit T) :=
  ⟨fun i => Stab.bar (hT.1 i), fun l => ⟨Stab.bar (hT.2 l).1, Stab.bar (hT.2 l).2⟩⟩
end PreSL2Structure

namespace SL2Structure
variable (S : SL2Structure M) (h : S.Stable O) (hρ : ∀ g, Stab (S.ρ g).1 O)

def ρStab : SpecialLinearGroup (Fin 2) K →* stabAlg O :=
  ((Units.coeHom _).comp S.ρ).codRestrict (stabAlg O) hρ

def quot : SL2Structure (HarderNarasimhan.sq ⊤ O le_top) where
  toPreSL2Structure := S.toPreSL2Structure.quot h
  ρ := ((barEnd O).toRingHom.toMonoidHom.comp (S.ρStab hρ)).toHomUnits
  ρ_lower α := congrArg (barEnd O) (Subtype.ext (S.ρ_lower α))
  ρ_upper β := congrArg (barEnd O) (Subtype.ext (S.ρ_upper β))
  ρ_diag t := (congrArg (barEnd O) (Subtype.ext (S.ρ_diag t))).trans
    (S.toIntGrading.quot_fn h.1 _ (S.ρ_diag t ▸ hρ (diagonalSL2 t)))

theorem quot_flag_eq_restrict (s : OnePoint K) : (S.quot h hρ).wh s = inducedFiltration₂ ⊤ O le_top (S.wh s) := by
  refine Fil.ext (funext fun a => ?_)
  rw [wh, autFiltration_step, inducedFiltration₂, IsFil.fil_step, wh, autFiltration_step]
  exact (congrArg _ (S.toIntGrading.quot_ge h.1 _)).trans (mapEnd_bar (S.ρStab hρ (lineTransportMatrix s)) _)
end SL2Structure
end AbcFoundations.JetTheory
