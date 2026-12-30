module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.LocalLength
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.Basic

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.Heights
open HCone ValLat

namespace Setup
variable {R : Regime} {S : Setup R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.SubobjectSeq}
variable {w w' Θ : S.X}

theorem Tm.Psi_nonpos (h : S.Tm T) (hz : S.data.Top (P₀ R) z) : S.Psi z T ≤ 0 := by
  have h₁ : S.bν (S.cl T) z ≤ S.D (S.cl T) := hz _
  have h₂ := h.D_cl_le
  rw [Psi]
  linarith

theorem Tight.sup_inf (hz : S.data.Top (P₀ R) z) (h : S.Tight z T) (h' : S.Tight z T') :
    S.Tight z (T ⊔ T') ∧ S.Tight z (T ⊓ T') ∧ S.iota T T' = 0 := by
  have h₁ := h.1.Psi_super h'.1 z
  have h₂ := (h.1.sup h'.1).Psi_nonpos hz
  have h₃ := (h.1.inf h'.1).Psi_nonpos hz
  have h₄ := h.1.iota_nonneg h'.1
  rw [h.2, h'.2] at h₁
  exact ⟨⟨h.1.sup h'.1, by linarith⟩, ⟨h.1.inf h'.1, by linarith⟩, by linarith⟩

theorem tight_congr (e : S.data.ν (P₀ R) w = S.data.ν (P₀ R) w') : S.Tight w T ↔ S.Tight w' T := by
  unfold Tight Psi bν
  rw [e]

theorem iota_le (hw : S.data.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ BoxCone.ip w Θ)
    (r : S.data.Ray (P₀ R) w Θ) (r' : S.data.Ray (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ) (h : S.Tight w' T)
    (h' : S.Tight w T') {c₀ c₁ : ℝ} (lo : S.cls T ≤ (S.emb Θ).step c₀)
    (hi' : (S.cls T ⊔ S.cls T') ⊓ (S.emb Θ).step c₁ ≤ S.cls T') :
    S.iota T T' ≤ (c₁ - c₀) * rel (S.cls T) (S.cls T') := by
  have up : ∀ {V : S.SubobjectSeq}, S.Tm V → S.Psi (w ⊞ Θ) V ≤ HCone.ip (Fil.ind (S.cls V)) (S.emb Θ) := fun {V} hV => by
    have h₁ : S.bν (S.cl V) (w ⊞ Θ) ≤ S.D (S.cl V) + BoxCone.ip (S.cl V) Θ :=
      hw.upper infinitePlace_admissible_and_depth_eq_one.1 infinitePlace_admissible_and_depth_eq_one.2 hD hi (S.cl V)
    have h₂ := hV.D_cl_le
    rw [Psi, ← hV.inner_class_eq_inner_ind_emb]
    linarith
  have low : ∀ {v : S.X} {V : S.SubobjectSeq}, S.data.Ray (P₀ R) v Θ → S.Tight v V →
      HCone.ip (Fil.ind (S.cls V)) (S.emb Θ) ≤ S.Psi (v ⊞ Θ) V := fun {v V} hr hV => by
    have h₁ : S.bν (S.cl V) v + BoxCone.ip (S.cl V) Θ ≤ S.bν (S.cl V) (v ⊞ Θ) := hr _
    have h₂ := hV.2
    rw [Psi] at h₂ ⊢
    rw [← hV.1.inner_class_eq_inner_ind_emb]
    linarith
  have h₁ := h.1.Psi_super h'.1 (w ⊞ Θ)
  have h₂ := up (h.1.sup h'.1)
  have h₃ := up (h.1.inf h'.1)
  have h₄ := low r' h
  have h₅ := low r h'
  have h₆ := Fil.inner_ind_sub_le_mul_val_sub le_sup_right hi'
  have h₇ := Fil.mul_val_sub_le_ip_ind_sub (inf_le_left (b := S.cls T')) lo
  rw [e] at h₄
  rw [cls_sup] at h₂
  rw [cls_inf] at h₃
  rw [← rel_eq_sup] at h₆
  rw [← rel] at h₇
  linarith

theorem depth_mul_rel_le (hw : S.data.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ BoxCone.ip w Θ)
    (r : S.data.Ray (P₀ R) w Θ) (r' : S.data.Ray (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ) (h : S.Tight w' T)
    (h' : S.Tight w T') {c₀ c₁ : ℝ} (lo : S.cls T ≤ (S.emb Θ).step c₀)
    (hi' : (S.cls T ⊔ S.cls T') ⊓ (S.emb Θ).step c₁ ≤ S.cls T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (LimitPlaceIndex.fin (u f)).IsAdmissiblePlace R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (LimitPlaceIndex.fin (u f)).Disj R (.fin (u f'))) :
    (∑ f, (LimitPlaceIndex.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.cls T) (S.cls T') ≤ ∑ f, S.len (u f) (g f) T T' := by
  have h₁ := iota_le hw hD hi r r' e h h' lo hi'
  have h₂ := h.1.sum_sub_len_le h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith

end Setup
end AbcFoundations.Heights
