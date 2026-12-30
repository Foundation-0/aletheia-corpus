module
public import AbcConjecture.Foundations.JetTheory.WindowJets.Shear
public import AbcConjecture.Foundations.JetTheory.ShiftOrder.Variables

@[expose] public section
noncomputable section
namespace AbcFoundations.WittJets.JetProj
open HCone JetTheory
variable {p : ℕ} [Fact p.Prime] {W : ResData p} [W.IsDense] {n : ℕ} {x y z : UniformVariablePoint W n}

private def tri (x y z : UniformVariablePoint W n) (A D Z : NameSampleSpace → ZMod (p ^ n)) : W.M.F := x A ⊞₂ (y D ⊞₂ z Z)

section Triple
variable (hx : IsNormalPoint x) (hy : IsNormalPoint y) (hz : Eqv z) {A D Z : NameSampleSpace → ZMod (p ^ n)} (h : ShiftOrder.Free A D Z) (hZ : Unif Z)
include hx hy hz h hZ

private theorem tri_eq_left : tri x y z A D Z = (x A ⊞₂ y D) ⊞₂ z Z :=
  (N_cancel_var h.indA (hx.inN A h.unifA) (hx.eqv.fix h.unifA) ((hy.eqv.fix h.unifD).mono (ShiftOrder.funOf_fst D Z))
    ((hz.fix hZ).mono (ShiftOrder.funOf_snd D Z))).2

private theorem tri_eq_mid : tri x y z A D Z = y D ⊞₂ (x A ⊞₂ z Z) := by
  rw [tri_eq_left hx hy hz h hZ, box_comm (x A)]
  exact (N_cancel_var h.indep_pair_shear (hy.inN D h.unifD) (hy.eqv.fix h.unifD)
    ((hx.eqv.fix h.unifA).mono (ShiftOrder.funOf_fst A Z)) ((hz.fix hZ).mono (ShiftOrder.funOf_snd A Z))).2.symm

private theorem tri_shift_left {κ : ZMod (p ^ n)} (s : WindowJets.Sh κ x y) :
    tri x y z (fun ω => A ω + κ * D ω) D Z = tri x y z A D Z := by
  rw [tri_eq_left hx hy hz h hZ, tri_eq_left hx hy hz (h.left fun c => κ * c.1) hZ, s A D h.unif]

omit [W.IsDense] hx hy hz in
private theorem tri_shift_mid {κ : ZMod (p ^ n)} (s : WindowJets.Sh κ y z) (A' : NameSampleSpace → ZMod (p ^ n)) :
    tri x y z A' (fun ω => D ω + κ * Z ω) Z = tri x y z A' D Z := by
  rw [tri, tri, s D Z (unif_pair_iff.2 ⟨h.unifD, hZ, h.indD⟩)]

private theorem tri_commutator {κ κ' : ZMod (p ^ n)} (s : WindowJets.Sh κ x y) (s' : WindowJets.Sh κ' y z) :
    tri x y z (fun ω => A ω + κ * κ' * Z ω) D Z = tri x y z A D Z := by
  have back := h.left fun c => κ * -1 * c.1
  have e : (fun ω => A ω + κ * κ' * Z ω) = fun ω => (A ω + κ * -1 * D ω) + κ * (D ω + κ' * Z ω) :=
    funext fun ω => by ring
  have free : ShiftOrder.Free (fun ω => A ω + κ * -1 * D ω) (fun ω => D ω + κ' * Z ω) Z := back.right fun c => κ' * c
  rw [← tri_shift_mid h hZ s', e, tri_shift_left hx hy hz free hZ s, tri_shift_mid h hZ s',
    tri_shift_left hx hy hz h hZ (s.mul (-1))]
end Triple

theorem sh_trans (hx : IsNormalPoint x) (hy : IsNormalPoint y) (hz : Eqv z) {κ κ' : ZMod (p ^ n)} (s : WindowJets.Sh κ x y)
    (s' : WindowJets.Sh κ' y z) : WindowJets.Sh (κ * κ') x z := fun A Z hAZ => by
  obtain ⟨hA, hZ, ind⟩ := unif_pair_iff.1 hAZ
  obtain ⟨D, h⟩ := ShiftOrder.exists_free hA ind
  have h' := h.left fun c => κ * κ' * c.2
  have comm := tri_commutator hx hy hz h hZ s s'
  rw [tri_eq_mid hx hy hz h hZ, tri_eq_mid hx hy hz h' hZ] at comm
  have cone := (cone_fix (X := W.M.F) (pair A Z)).1
  have fixZ := (hz.fix hZ).mono (ShiftOrder.funOf_snd A Z)
  have cancel := (N_cancel_var h.indep_pair_shear (hy.inN D h.unifD) (hy.eqv.fix h.unifD)
    (cone.box _ ((hx.eqv.fix h'.unifA).mono (ShiftOrder.funOf_comp (fun c => c.1 + κ * κ' * c.2) (pair A Z))) _ fixZ)
    (cone.box _ ((hx.eqv.fix hA).mono (ShiftOrder.funOf_fst A Z)) _ fixZ)).1
  rw [comm, dist_self] at cancel
  exact dist_eq_zero.1 cancel.symm

end AbcFoundations.WittJets.JetProj
