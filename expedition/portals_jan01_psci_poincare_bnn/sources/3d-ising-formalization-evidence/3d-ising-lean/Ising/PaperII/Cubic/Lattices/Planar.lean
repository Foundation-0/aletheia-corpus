import Ising.PaperII.Cubic.Lattices.Normal

/-!
# The planar pressure is the `a = 0` part of the cubic pressure (stage AB)

`manuscript/cubic_ising_ams.tex`, the identification `Φ₃(0, b, c) = Φ₂(b, c)` used in the proofs
of Prop 18.3 and Theorem 18.4 (tex 3716-3724, 3769-3771).

The square lattice `ℤ²` is embedded in `ℤ³` as the plane `x₀ = 0` by `v ↦ (0, v)` (`Fin.cons 0`),
direction `i` of `ℤ²` becoming direction `i + 1` (`Fin.succ`), so that `b = t₁ = X 1` and
`c = t₂ = X 2` (convention G3). A connected multiplicity with `α₀ = 0` has no edge of
direction `0`, hence lies in one plane `x₀ = const`; its translation class and connected
coefficient are those of a planar class.

* `cubAB_Phi2_eq`: `Φ₃(0, t₁, t₂) = Φ₂(t₁, t₂)`, i.e. `killCompl (Fin.succEmb 2) Φ₃ = Φ₂`.
* `cubAB_coeff_Phi3_of_eq_zero`: for `α₀ = 0`, `[t^α] Φ₃ = [t^α] Φ₂(t₁, t₂)` with `Φ₂` renamed to
  the variables `X 1, X 2`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-- The embedding `v ↦ (0, v)` of `ℤ^d` in `ℤ^{d+1}` as the hyperplane `x₀ = 0`. -/
def cubAB_pl_embV {d : ℕ} (v : Fin d → ℤ) : Fin (d + 1) → ℤ := Fin.cons 0 v

/-- The bond `(v, i)` of `𝕃_d` becomes the bond `((0, v), i + 1)` of `𝕃_{d+1}`. -/
def cubAB_pl_embBond {d : ℕ} (b : cubAB_Bond d) : cubAB_Bond (d + 1) :=
  (cubAB_pl_embV b.1, b.2.succ)

/-- The multiplicity `ρ` of `𝕃_d` transported to the hyperplane `x₀ = 0` of `𝕃_{d+1}`. -/
def cubAB_pl_emb {d : ℕ} (ρ : cubAB_Bond d →₀ ℕ) : cubAB_Bond (d + 1) →₀ ℕ :=
  ρ.mapDomain cubAB_pl_embBond

/-- The embedding `v ↦ (0, v)` is injective. -/
theorem cubAB_pl_embV_injective (d : ℕ) : Function.Injective (@cubAB_pl_embV d) :=
  Fin.cons_right_injective (α := fun _ ↦ ℤ) 0

/-- The coordinate `0` of `(0, v)` is `0`. -/
theorem cubAB_pl_embV_zero {d : ℕ} (v : Fin d → ℤ) : cubAB_pl_embV v 0 = 0 := rfl

/-- The coordinate `i + 1` of `(0, v)` is `v_i`. -/
theorem cubAB_pl_embV_succ {d : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    cubAB_pl_embV v i.succ = v i := rfl

/-- `(0, v) + e_{i+1} = (0, v + e_i)`. -/
theorem cubAB_pl_embV_add_unit {d : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    cubAB_pl_embV v + cubAB_unit (d + 1) i.succ = cubAB_pl_embV (v + cubAB_unit d i) := by
  funext j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp [cubAB_pl_embV_zero, cubAB_unit_apply, (Fin.succ_ne_zero i).symm]
  · simp [cubAB_pl_embV_succ, cubAB_unit_apply]

/-- The edge of the embedded bond is the image of the edge under `v ↦ (0, v)`. -/
theorem cubAB_pl_edge_embBond {d : ℕ} (b : cubAB_Bond d) :
    cubAB_edge (cubAB_pl_embBond b) = Sym2.map cubAB_pl_embV (cubAB_edge b) := by
  simp only [cubAB_edge, cubAB_pl_embBond, Sym2.map_mk, cubAB_pl_embV_add_unit]

/-- The embedding of bonds is injective. -/
theorem cubAB_pl_embBond_injective (d : ℕ) : Function.Injective (@cubAB_pl_embBond d) := by
  rintro ⟨v, i⟩ ⟨w, j⟩ h
  simp only [cubAB_pl_embBond, Prod.mk.injEq, Fin.succ_inj] at h
  rw [cubAB_pl_embV_injective d h.1, h.2]

/-- The edge form of the embedded multiplicity is the image under `v ↦ (0, v)`. -/
theorem cubAB_pl_toEdge_emb {d : ℕ} (ρ : cubAB_Bond d →₀ ℕ) :
    cubAB_toEdge (cubAB_pl_emb ρ) = (cubAB_toEdge ρ).mapDomain (Sym2.map cubAB_pl_embV) := by
  rw [cubAB_toEdge, cubAB_toEdge, cubAB_pl_emb, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp]
  congr 1
  funext b
  exact cubAB_pl_edge_embBond b

/-- The connected coefficient is unchanged by the embedding: `λ(ι ρ) = λ(ρ)`. -/
theorem cubAB_pl_lam_emb {d : ℕ} (ρ : cubAB_Bond d →₀ ℕ) :
    cubAB_lam (cubAB_pl_emb ρ) = cubAB_lam ρ := by
  rw [cubAB_lam, cubAB_pl_toEdge_emb, cubAB_lam_mapDomain _ (cubAB_pl_embV_injective d),
    cubAB_lam]

/-- The directional degrees of the embedded multiplicity: `α(ι ρ) = (0, α(ρ))`. -/
theorem cubAB_pl_alpha_emb {d : ℕ} (ρ : cubAB_Bond d →₀ ℕ) :
    cubAB_alpha (cubAB_pl_emb ρ) = Finsupp.embDomain (Fin.succEmb d) (cubAB_alpha ρ) := by
  rw [Finsupp.embDomain_eq_mapDomain, Fin.coe_succEmb, cubAB_alpha, cubAB_alpha, cubAB_pl_emb,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-- The embedding preserves the total degree. -/
theorem cubAB_pl_degree_emb {d : ℕ} (ρ : cubAB_Bond d →₀ ℕ) :
    (cubAB_pl_emb ρ).degree = ρ.degree :=
  Finsupp.degree_mapDomain _ _

/-- The embedded multiplicity vanishes iff `ρ` does. -/
theorem cubAB_pl_emb_eq_zero_iff {d : ℕ} (ρ : cubAB_Bond d →₀ ℕ) :
    cubAB_pl_emb ρ = 0 ↔ ρ = 0 := by
  have h0 : cubAB_pl_emb (0 : cubAB_Bond d →₀ ℕ) = 0 := Finsupp.mapDomain_zero
  rw [← h0]
  exact (Finsupp.mapDomain_injective (cubAB_pl_embBond_injective d)).eq_iff

/-- The support vertices of the embedded multiplicity are the images `(0, v)`. -/
theorem cubAB_pl_verts_emb {d : ℕ} (ρ : cubAB_Bond d →₀ ℕ) :
    cubAB_verts (cubAB_pl_emb ρ) = (cubAB_verts ρ).image cubAB_pl_embV := by
  ext x
  simp only [cubAB_mem_verts, cubAB_pl_emb,
    Finsupp.mapDomain_support_of_injective (cubAB_pl_embBond_injective d), Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, hx⟩
    rcases hx with rfl | rfl
    · exact ⟨b.1, ⟨b, hb, Or.inl rfl⟩, rfl⟩
    · exact ⟨b.1 + cubAB_unit d b.2, ⟨b, hb, Or.inr rfl⟩, (cubAB_pl_embV_add_unit _ _).symm⟩
  · rintro ⟨y, ⟨b, hb, hy⟩, rfl⟩
    refine ⟨cubAB_pl_embBond b, ⟨b, hb, rfl⟩, ?_⟩
    rcases hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (cubAB_pl_embV_add_unit _ _).symm

/-- A support vertex of the embedded multiplicity has `x₀ = 0` and `x_{i+1} = v_i` for a support
vertex `v` of `ρ`. -/
theorem cubAB_pl_mem_verts_emb {d : ℕ} {ρ : cubAB_Bond d →₀ ℕ} {x : Fin (d + 1) → ℤ} :
    x ∈ cubAB_verts (cubAB_pl_emb ρ) ↔ ∃ v ∈ cubAB_verts ρ, cubAB_pl_embV v = x := by
  rw [cubAB_pl_verts_emb, Finset.mem_image]

/-- The minimal coordinate `0` of the embedded nonzero multiplicity in direction `0`. -/
theorem cubAB_pl_lo_emb_zero {d : ℕ} {ρ : cubAB_Bond d →₀ ℕ} (hρ : ρ ≠ 0) :
    cubAB_lo (cubAB_pl_emb ρ) 0 = 0 := by
  obtain ⟨v, hv⟩ := cubAB_verts_nonempty hρ
  refine cubAB_lo_eq_of (fun x hx ↦ ?_) ⟨cubAB_pl_embV v, cubAB_pl_mem_verts_emb.2 ⟨v, hv, rfl⟩,
    rfl⟩
  obtain ⟨w, -, rfl⟩ := cubAB_pl_mem_verts_emb.1 hx
  rfl

/-- The maximal coordinate `0` of the embedded nonzero multiplicity in direction `0`. -/
theorem cubAB_pl_hi_emb_zero {d : ℕ} {ρ : cubAB_Bond d →₀ ℕ} (hρ : ρ ≠ 0) :
    cubAB_hi (cubAB_pl_emb ρ) 0 = 0 := by
  obtain ⟨v, hv⟩ := cubAB_verts_nonempty hρ
  refine cubAB_hi_eq_of (fun x hx ↦ ?_) ⟨cubAB_pl_embV v, cubAB_pl_mem_verts_emb.2 ⟨v, hv, rfl⟩,
    rfl⟩
  obtain ⟨w, -, rfl⟩ := cubAB_pl_mem_verts_emb.1 hx
  rfl

/-- The minimal coordinate of the embedded nonzero multiplicity in direction `i + 1` is the
minimal coordinate of `ρ` in direction `i`. -/
theorem cubAB_pl_lo_emb_succ {d : ℕ} {ρ : cubAB_Bond d →₀ ℕ} (hρ : ρ ≠ 0) (i : Fin d) :
    cubAB_lo (cubAB_pl_emb ρ) i.succ = cubAB_lo ρ i := by
  obtain ⟨v, hv, he⟩ := cubAB_exists_lo hρ i
  refine cubAB_lo_eq_of (fun x hx ↦ ?_) ⟨cubAB_pl_embV v, cubAB_pl_mem_verts_emb.2 ⟨v, hv, rfl⟩,
    he⟩
  obtain ⟨w, hw, rfl⟩ := cubAB_pl_mem_verts_emb.1 hx
  exact cubAB_lo_le hw i

/-- The maximal coordinate of the embedded nonzero multiplicity in direction `i + 1` is the
maximal coordinate of `ρ` in direction `i`. -/
theorem cubAB_pl_hi_emb_succ {d : ℕ} {ρ : cubAB_Bond d →₀ ℕ} (hρ : ρ ≠ 0) (i : Fin d) :
    cubAB_hi (cubAB_pl_emb ρ) i.succ = cubAB_hi ρ i := by
  obtain ⟨v, hv, he⟩ := cubAB_exists_hi hρ i
  refine cubAB_hi_eq_of (fun x hx ↦ ?_) ⟨cubAB_pl_embV v, cubAB_pl_mem_verts_emb.2 ⟨v, hv, rfl⟩,
    he⟩
  obtain ⟨w, hw, rfl⟩ := cubAB_pl_mem_verts_emb.1 hx
  exact cubAB_le_hi hw i

/-- The total degree of `(0, β)` is that of `β`. -/
theorem cubAB_pl_degree_embDomain {d : ℕ} (β : Fin d →₀ ℕ) :
    (Finsupp.embDomain (Fin.succEmb d) β).degree = β.degree := by
  rw [Finsupp.embDomain_eq_mapDomain, Finsupp.degree_mapDomain]

/-- For nonzero `ρ`: the embedded multiplicity is a normal representative for `(0, β)` iff `ρ` is
a normal representative for `β`. -/
theorem cubAB_pl_emb_mem_normReps_iff {d : ℕ} {β : Fin d →₀ ℕ} {ρ : cubAB_Bond d →₀ ℕ}
    (hρ : ρ ≠ 0) :
    cubAB_pl_emb ρ ∈ cubAB_normReps (d + 1) (Finsupp.embDomain (Fin.succEmb d) β) ↔
      ρ ∈ cubAB_normReps d β := by
  have hρ' : cubAB_pl_emb ρ ≠ 0 := by rwa [Ne, cubAB_pl_emb_eq_zero_iff]
  rw [cubAB_mem_normReps, cubAB_mem_normReps, cubAB_support_subset_boxBonds_iff,
    cubAB_support_subset_boxBonds_iff, cubAB_verts_subset_box_iff hρ',
    cubAB_verts_subset_box_iff hρ, cubAB_pl_degree_embDomain, cubAB_pl_degree_emb,
    cubAB_pl_alpha_emb, Finsupp.embDomain_inj, cubAB_IsNormal, cubAB_IsNormal,
    Fin.forall_fin_succ, Fin.forall_fin_succ, cubAB_pl_lo_emb_zero hρ, cubAB_pl_hi_emb_zero hρ]
  simp only [cubAB_pl_lo_emb_succ hρ, cubAB_pl_hi_emb_succ hρ]
  constructor
  · rintro ⟨⟨-, h1⟩, h2, ⟨-, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨le_rfl, by positivity⟩, h1⟩, h2, ⟨trivial, h3⟩, h4⟩

/-- A normal multiplicity of `𝕃_{d+1}` with `λ(ρ') ≠ 0` and `α₀(ρ') = 0` lies in the hyperplane
`x₀ = 0` and uses no bond of direction `0`: it is the embedding of a multiplicity of `𝕃_d`. -/
theorem cubAB_pl_exists_emb {d : ℕ} {ρ' : cubAB_Bond (d + 1) →₀ ℕ} (hl : cubAB_lam ρ' ≠ 0)
    (hn : cubAB_IsNormal ρ') (ha : cubAB_alpha ρ' 0 = 0) :
    ∃ ρ : cubAB_Bond d →₀ ℕ, cubAB_pl_emb ρ = ρ' := by
  obtain ⟨-, hc, -⟩ := cubAB_conn_even_of_lam_ne_zero hl
  have hspan := cubAB_span_le_alpha hc 0
  rw [ha] at hspan
  have hhi : cubAB_hi ρ' 0 = 0 := by
    have := cubAB_span_eq ρ' 0
    rw [Nat.le_zero.1 hspan, hn 0] at this
    omega
  have hdir : ∀ b ∈ ρ'.support, b.2 ≠ 0 := by
    intro b hb hb0
    rw [cubAB_alpha_apply, Finset.sum_eq_zero_iff] at ha
    exact Finsupp.mem_support_iff.1 hb (ha b (Finset.mem_filter.2 ⟨hb, hb0⟩))
  have hsub : ↑ρ'.support ⊆ Set.range (@cubAB_pl_embBond d) := by
    intro b hb
    have hb' : b ∈ ρ'.support := hb
    have hv : b.1 ∈ cubAB_verts ρ' := cubAB_mem_verts.2 ⟨b, hb', Or.inl rfl⟩
    have hx0 : b.1 0 = 0 := le_antisymm (hhi ▸ cubAB_le_hi hv 0) (hn 0 ▸ cubAB_lo_le hv 0)
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 (hdir b hb')
    refine ⟨(Fin.tail b.1, j), Prod.ext ?_ hj⟩
    show Fin.cons 0 (Fin.tail b.1) = b.1
    rw [← hx0, Fin.cons_self_tail]
  exact ⟨_, Finsupp.mapDomain_comapDomain _ (cubAB_pl_embBond_injective d) ρ' hsub⟩

/-- The coefficient of `t^{(0, β)}` in `Φ_{d+1}` is the coefficient of `t^β` in `Φ_d`. -/
theorem cubAB_pl_coeff_Phi_succ {d : ℕ} (β : Fin d →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.embDomain (Fin.succEmb d) β) (cubAB_Phi (d + 1)) =
      MvPowerSeries.coeff β (cubAB_Phi d) := by
  rw [cubAB_coeff_Phi, cubAB_coeff_Phi]
  symm
  refine Finset.sum_bij_ne_zero (fun ρ _ _ ↦ cubAB_pl_emb ρ) (fun ρ hρ hl ↦ ?_)
    (fun ρ₁ _ _ ρ₂ _ _ h ↦ Finsupp.mapDomain_injective (cubAB_pl_embBond_injective d) h)
    (fun ρ' hρ' hl ↦ ?_) (fun ρ _ _ ↦ (cubAB_pl_lam_emb ρ).symm)
  · exact (cubAB_pl_emb_mem_normReps_iff (cubAB_conn_even_of_lam_ne_zero hl).1).2 hρ
  · have ha : cubAB_alpha ρ' 0 = 0 := by
      rw [cubAB_alpha_of_mem_normReps hρ']
      exact Finsupp.embDomain_of_notMem_range _ _ _ fun ⟨j, hj⟩ ↦ Fin.succ_ne_zero j hj
    obtain ⟨ρ, rfl⟩ := cubAB_pl_exists_emb hl (cubAB_isNormal_of_mem_normReps hρ') ha
    rw [cubAB_pl_lam_emb] at hl
    exact ⟨ρ, (cubAB_pl_emb_mem_normReps_iff (cubAB_conn_even_of_lam_ne_zero hl).1).1 hρ', hl,
      rfl⟩

/-- **`Φ₃(0, b, c) = Φ₂(b, c)`**: setting the first variable of `Φ₃` to `0` (and renaming
`t₂, t₃` to `t₁, t₂`) gives the planar formal pressure. -/
theorem cubAB_Phi2_eq : MvPowerSeries.killCompl (Fin.succEmb 2) cubAB_Phi3 = cubAB_Phi2 := by
  ext β
  rw [MvPowerSeries.coeff_killCompl]
  exact cubAB_pl_coeff_Phi_succ β

/-- The coefficients of `Φ₃` without the first variable are those of `Φ₂(b, c)`, `b = X 1`,
`c = X 2`. -/
theorem cubAB_coeff_Phi3_of_eq_zero (α : Fin 3 →₀ ℕ) (h : α 0 = 0) :
    MvPowerSeries.coeff α cubAB_Phi3 =
      MvPowerSeries.coeff α (MvPowerSeries.rename (Fin.succEmb 2) cubAB_Phi2) := by
  have hsub : ↑α.support ⊆ Set.range (Fin.succ : Fin 2 → Fin 3) := by
    intro j hj
    refine Fin.exists_succ_eq.2 fun h0 ↦ ?_
    rw [h0] at hj
    exact Finsupp.mem_support_iff.1 hj h
  have hα : Finsupp.embDomain (Fin.succEmb 2)
      (Finsupp.comapDomain Fin.succ α (Fin.succ_injective 2).injOn) = α := by
    rw [Finsupp.embDomain_eq_mapDomain, Fin.coe_succEmb]
    exact Finsupp.mapDomain_comapDomain _ (Fin.succ_injective 2) α hsub
  rw [← hα, MvPowerSeries.coeff_embDomain_rename, ← cubAB_Phi2_eq,
    MvPowerSeries.coeff_killCompl]

end

end Ising3D
