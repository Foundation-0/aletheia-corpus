import ExteriorHigh.Levels
namespace UniversalDet.ExteriorHigh
noncomputable section
open ZFSet Search.Code Search.Code.Small Foundations Limit
variable {M W X A Y U V T H P R g : Z} {π : Z → Z}

open Descriptive Foundations.Tower Companion
variable {K L B I C F D O Q S Z' a b p q r i j k n o y z f x : Z} {χ μ : Ord} {ι : Type}
variable {μ' : List (Letter X) → Z}

def Coherent (M O K X L : Z) :=
  ∀ i ∈ O, ∀ p ∈ M, IsFunc i X p → ∀ u ∈ M, pair p u ∈ L →
    ∀ j ∈ O, (j ∈ i ∨ j = i) → ∀ q ∈ M, IsFunc j X q → (∀ z ∈ q, z ∈ p) →
    ∀ v ∈ M, pair q v ∈ L → ∀ b ∈ M, (∀ t ∈ b, IsFunc j K t) →
      (b ∈ v ↔ ∃ d ∈ u, ∀ t ∈ M, t ∈ d ↔ IsFunc i K t ∧ ∃ s ∈ b, ∀ z ∈ s, z ∈ t)

set_option maxHeartbeats 1600000 in
theorem coherent_code : Expressible (fun M (v : Fin 4 → Z) =>
    Coherent M (v 0) (v 1) (v 2) (v 3)) := by
  unfold Coherent
  firstOrder

theorem proj_iff (m : ModelsZF M) (hk : K ∈ M) (hu : U ∈ M) (hb : B ∈ M) (i : ℕ) :
    restrictPre M K i B ∈ U ↔ ∃ d ∈ U,
      ∀ t ∈ M, t ∈ d ↔ IsFunc (natZ i) K t ∧ ∃ s ∈ B, ∀ z ∈ s, z ∈ t := by
  have e : ∀ t ∈ M, t ∈ restrictPre M K i B ↔
      IsFunc (natZ i) K t ∧ ∃ s ∈ B, ∀ z ∈ s, z ∈ t := by
    intro t _
    rw [restrictPre,mem_sep,tuple_iff m hk]
  constructor
  · exact fun g => ⟨_,g,e⟩
  rintro ⟨d,h,t⟩
  rwa [← Names.determine m (pre_mem m hk hb i) (m.trans _ hu h) e t]

theorem coherent_iff (m : ModelsZF M) (hx : X ∈ M) (hk : K ∈ M) (hl : labels μ' ∈ M) :
    Coherent M omegaZ K X (labels μ') ↔
    ∀ l : List (Letter X), ∀ k ≤ l.length, ∀ B ∈ M, B ⊆ tuples M K k →
      (B ∈ μ' (l.take k) ↔ restrictPre M K l.length B ∈ μ' l) := by
  constructor
  · intro c l k h B hb s
    have t := take_spec l h
    rw [proj_iff m hk (label_mem m hl l) hb]
    exact c _ (natZ_in_omega _) _ (posZ_internal m hx l) (posZ_isFunc l)
      _ (label_mem m hl _) ((label_at _).mpr rfl) _ (natZ_in_omega k)
      (h.lt_or_eq.imp natZ_lt.mpr natZ_inj.mpr) _ (posZ_internal m hx _) t.1 (fun _ i => t.2 i)
      _ (label_mem m hl _) ((label_at _).mpr rfl) _ hb (fun _ i => (tuple_iff m hk).mp (s i))
  intro h i hi p _ f u hu a j hj r q _ g w v _ b C hc t
  obtain ⟨i,rfl⟩ := omegaZ_cases hi
  obtain ⟨j,rfl⟩ := omegaZ_cases hj
  obtain ⟨l,rfl,rfl⟩ := posZ_onto f
  have s := r.elim (fun h => (natZ_lt.mp h).le) (fun h => (natZ_inj.mp h).le)
  have z := take_spec l s
  obtain rfl := Match.agree g z.1 (isFunc_iff.mp (posZ_isFunc l)).2.1 (fun _ i => w _ i) z.2
  obtain rfl := (label_at _).mp a
  obtain rfl := (label_at _).mp b
  rw [← proj_iff m hk hu hc]
  exact h l j s _ hc (fun _ hb => (tuple_iff m hk).mpr (t _ hb))

end
end UniversalDet.ExteriorHigh
