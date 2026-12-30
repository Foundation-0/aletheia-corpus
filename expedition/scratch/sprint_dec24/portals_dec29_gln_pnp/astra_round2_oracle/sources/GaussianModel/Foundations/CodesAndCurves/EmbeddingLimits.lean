import GaussianModel.Foundations.Limit.Extensions
import GaussianModel.Foundations.Limit.StrictConstants

noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology Lin.Sub
variable {𝒰 : Ultrafilter ℕ} {K : ℕ → Lin} [∀ n, World (K n)] {K' L' : Lin} [World K'] [World L'] (Λ' : ModelUltralimit 𝒰 K (fun _ => 1) K')

theorem exists_emb_limit {L : ℕ → Lin} [∀ n, World (L n)] {c : ℕ → ℝ} {k : ℝ} (Λ : ModelUltralimit 𝒰 L c L') (ψ : ∀ n, Emb (L n) (K n)) (k0 : 0 ≤ k)
    (h : ∀ n {ι : Type} [Finite ι] {X : (L n).Sub ι}, Bdl X → Bdl (ψ n X) ∧ ht (ψ n X) ≤ k * ht X) (lim : Tendsto (k * c ·) 𝒰 (𝓝 0)) :
    ∃ ψ' : Emb L' K', ∀ {ι : Type} [Finite ι] (Y : L'.Sub ι), Neutral (ψ' Y) ∧ ∀ {X}, Λ.To X Y → Λ'.To (fun n => ψ n (X n)) (ψ' Y) := by
  have ex (ι : Type) [Finite ι] (Y : L'.Sub ι) : ∃ Y', Neutral Y' ∧ ∀ {X}, Λ.To X Y → Λ'.To (fun n => ψ n (X n)) Y' := by
    obtain ⟨X, x⟩ := Λ.exists_to Y
    have low ε (e : ε > 0) : ∀ᶠ n in 𝒰, ∃ B, Bdl B ∧ dist B (ψ n (X n)) ≤ ε ∧ ht B / 1 ≤ 0 + ε := by
      obtain ⟨C, H⟩ := x.tame ε e
      filter_upwards [H, (lim.mul_const C).eventually_le_const (u := ε) (by simpa)] with n ⟨B, b, d, l⟩ small
      exact ⟨ψ n B, (h n b).1, by simpa, by linarith [(h n b).2, mul_le_mul_of_nonneg_left ((div_le_iff₀ (Λ.pos n)).1 l) k0]⟩
    obtain ⟨Y', y⟩ := Λ'.exists_lim fun ε e => ⟨_, low ε e⟩
    exact ⟨Y', neutral_iff_le.2 ((Λ'.ht_le_iff y).2 low), fun x' => y.congr_dist (by simpa using x'.dist_zero x)⟩
  choose f n t using ex
  have rep {ι : Type} [Finite ι] (Y : L'.Sub ι) := (Λ.exists_to Y).choose_spec
  refine ⟨⟨.mk' (f _) (fun X Y => ?_) (fun g X => ?_) fun g X => ?_, fun X => ?_⟩, fun Y => ⟨n _ Y, t _ Y⟩⟩
  · exact (t _ _ ((rep X).inf (rep Y))).unique (by simpa using (t _ _ (rep X)).inf (t _ _ (rep Y)))
  · exact (t _ _ ((rep X).map g)).unique (by simpa using (t _ _ (rep X)).map g)
  · exact (t _ _ ((rep X).comap g)).unique (by simpa using (t _ _ (rep X)).comap g)
  · exact tendsto_nhds_unique (t _ _ (rep X)).tendsto_rk (by simpa using (rep X).tendsto_rk)

theorem exists_ext_limit {L : Lin} [World L] (χ : ∀ n, Ext L (K n)) (keeps : ∀ n, (χ n).Keeps) :
    ∃ φ : Ext L K', φ.Keeps ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), Λ'.To (fun n => χ n X) (φ X) := by
  have ex (ι : Type) [Finite ι] (X : L.Sub ι) : ∃ Y, Λ'.To (fun n => χ n X) Y := Λ'.exists_lim fun ε e => by
    obtain ⟨B, b, d⟩ := (Degrees.dense (L := L)).exists_dist_lt X e
    exact ⟨ht B, .of_forall fun n => ⟨χ n B, (χ n).bdl_iff.2 b, by simpa [dist_comm] using d.le, by simp [(χ n).ht_eq b]⟩⟩
  choose φ t using ex
  choose d e using fun V => Λ'.exists_div (fun n => (χ n).div V) (C := ddeg |V|) (.of_forall fun n => by
    rw [abs, ← map_neg, ← Ext.div_sup, Ext.divisorDegree_div, div_one]; rfl)
  have bound {ι : Type} [Finite ι] {D w a m} {R' R : L.Sub ι} (a0 : 0 ≤ a) (h : Limit.Bound D w a R' R m) :
      Limit.Bound (fun i => d (D i)) w a (φ _ R') (φ _ R) m := fun Y b => by
    obtain ⟨X, x⟩ := Λ'.exists_best b
    exact le_of_tendsto_of_tendsto' ((x.tendsto_deg fun i => d (D i)).add (x.lim.tendsto_rk.const_mul w))
      ((((x.lim.tendsto_excess₂ (t _ R)).add ((t _ R').tendsto_excess₂ x.lim)).const_mul a).const_add m)
      fun n => by simpa [e] using keeps n a0 h _ (x.bdl n)
  have key {ι : Type} [Finite ι] {X : L.Sub ι} {C} : Bdl (φ _ X) ∧ ht (φ _ X) ≤ C ↔ Bdl X ∧ ht X ≤ C := by
    refine ⟨fun h => bdl_and_height_le_of_approximation fun ε e => ?_, fun h => (t _ X).ht_le (by simp [Ext.bdl_iff, Ext.ht_eq, h])⟩
    by_contra! n
    have := (ht_nonneg h.1).trans h.2
    have := bound (D := 0) (w := 0) (a := (C + ε) / ε) (m := -(C + ε)) (R' := X) (R := X) (by positivity) (fun Y b => by
      rw [← dist_eq_excess_add_excess, deg_zero]
      obtain l | l := le_total (dist Y X) ε
      · linarith [n Y b l, show 0 ≤ (C + ε) / ε * dist Y X by positivity]
      · linarith [ht_nonneg b, div_mul_cancel₀ (C + ε) e.ne', show (C + ε) / ε * ε ≤ (C + ε) / ε * dist Y X by gcongr]) _ h.1
    have z : d 0 = 0 := Λ'.div_ext (by simp [*])
    simp [z] at this; linarith [h.2]
  exact ⟨{
    toHom := .mk' (φ _) (fun X Y => (t ..).unique (by simpa using (t _ X).inf (t _ Y))) (fun f X => (t ..).unique (by simpa using (t _ X).map f))
      fun f X => (t ..).unique (by simpa using (t _ X).comap f)
    rk_eq X := tendsto_nhds_unique (t _ X).tendsto_rk (by simp)
    bdl_iff := ⟨fun h => (key.1 ⟨h, le_rfl⟩).1, fun h => (key.2 ⟨h, le_rfl⟩).1⟩
    ht_eq h := have k := key.2 ⟨h, le_rfl⟩; k.2.antisymm (key.1 ⟨k.1, le_rfl⟩).2
    div := ⟨⟨d, fun _ _ => Λ'.div_ext (by simp [e])⟩, fun _ _ => Λ'.div_ext (by simp [e])⟩
    div_sup _ _ := Λ'.div_ext (by simp [e, Ext.div_sup])
    divisorDegree_div V := tendsto_nhds_unique (Λ'.tendsto_divisorDegree _) (by simp [e, Ext.divisorDegree_div])
    vol_eq D X := tendsto_nhds_unique ((t _ X).tendsto_vol _) (by simp [e, Ext.vol_eq])
    map_perm g X := (t ..).unique (by simp only [Ext.map_perm]; exact Λ'.to_perm g (t _ X)) }, fun _ _ _ _ _ _ _ _ => bound, t _⟩

end GaussianFoundations.Probe
