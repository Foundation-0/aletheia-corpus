import GaussianModel.Foundations.CodesAndCurves.SymmetricFamilies
import GaussianModel.Foundations.CodesAndCurves.EmbeddingLimits
import GaussianModel.Foundations.Limit.Swaps

noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology Lin.Sub RiemannRochFamily
variable {Z : Flow} {b : Bounds Z} {F G H : Family Z} {k : ℝ}

structure Shadow (F G : Family Z) (P : Class G.L) (k : ℝ) where
  K : Lin
  [world : World K]
  φ : Ext F.L K
  ψ : Emb G.L K
  keeps : φ.Keeps
  swaps : (Neutral : Class F.L).HasSwaps → (Neutral : Class K).HasSwaps
  equivariant : Equivariant ψ
  ht_le {ι : Type} [Finite ι] {X : G.L.Sub ι} : Bdl X → Bdl (ψ X) ∧ ht (ψ X) ≤ k * ht X
  covers {ι : Type} [Finite ι] {X : F.L.Sub ι} : Neutral X → P.image ψ.toHom (φ X)
  twin : Twin ψ P G.A fun z => φ (F.A z)

attribute [instance] Shadow.world

namespace Shadow

def refl (F : Family Z) : Shadow F F Neutral 1 :=
  ⟨F.L, .id _, .id _, fun _ _ _ _ _ _ _ _ _ h => h, id, fun _ _ => rfl, by simp, fun h => ⟨_, h, rfl⟩, fun _ _ _ _ _ => rfl⟩

def neutral {P} (s : Shadow F G P k) (hF : Rich b Neutral F.A) (hG : Rich b P G.A) (r : Roomy P) (l : P ≤ Neutral) : Shadow F G Neutral k :=
  { s with
    covers h := (s.covers h).imp fun _ h => ⟨l h.1, h.2⟩
    twin := s.twin.neutral s.equivariant (fun h => neutral_iff_le.2 (by simpa [h.2] using s.ht_le h.1)) r hG (hF.map s.φ fun _ => s.covers) }

theorem limit {𝒰} {G : ℕ → Family Z} {ξ : ℕ → ℝ} (Λ : ModelUltralimit 𝒰 (fun n => (G n).L) (fun n => (ξ n).exp) H.L)
    (t : ∀ z, Λ.To (fun n => (G n).A (z * Z.real (ξ n))) (H.A z)) (s : ∀ n, Shadow F (G n) Neutral k) (sym : ∀ n, Symmetric Neutral (G n).A)
    (k0 : 0 ≤ k) (lim : Tendsto (fun n => k * (ξ n).exp) 𝒰 (𝓝 0)) : Nonempty (Shadow F H Λ.Strict 0) := by
  obtain ⟨K, _, ⟨Λ'⟩⟩ := HasLimits.out 𝒰 (fun n => (s n).K) (fun _ => 1) Λ.le_atTop fun _ => one_pos
  obtain ⟨φ, keeps, hφ⟩ := exists_ext_limit Λ' (fun n => (s n).φ) fun n => (s n).keeps
  obtain ⟨ψ, hψ⟩ := exists_emb_limit Λ' Λ (fun n => (s n).ψ) k0 (fun n => (s n).ht_le) lim
  refine ⟨K, φ, ψ, keeps, fun h => Λ'.hasSwaps_neutral fun n => (s n).swaps h, fun g Y => ?_, fun _ => ⟨(hψ _).1.1, by simp [(hψ _).1.2]⟩,
    fun {ι _ Y} h => ?_, fun m g z Y ⟨X, x, n⟩ => ?_⟩
  · obtain ⟨X, x⟩ := Λ.exists_to Y
    exact ((hψ _).2 (Λ.to_perm g x)).unique (by simpa only [(s _).equivariant _] using Λ'.to_perm g ((hψ _).2 x))
  · choose X n e using fun n => (s n).covers h
    obtain ⟨X', x⟩ := Λ.exists_lim (X := X) (.of_ht_le (C := 0) (.of_forall fun i => ⟨(n i).1, by simp [(n i).2]⟩))
    exact ⟨X', ⟨X, x, n⟩, (((hψ _).2 x).congr (.of_forall e)).unique (hφ Y)⟩
  · exact tendsto_nhds_unique (Symmetric.tendsto_rk Λ' (A := fun n z => (s n).φ (F.A z)) (fun z => hφ _) g z ((hψ _).2 x))
      ((Symmetric.tendsto_rk Λ (A := fun n z => (G n).A (z * Z.real (ξ n))) t g z x).congr fun i =>
        (sym i _ m g z _ (n i)).trans ((s i).twin m g z _ (n i)).symm)

theorem neutral_apply {P} (s : Shadow F G P 0) {ι : Type} [Finite ι] (X : G.L.Sub ι) : Neutral (s.ψ X) :=
  isBundle_induction ((closed_neutral _).preimage s.ψ.continuous) (fun X h => neutral_iff_le.2 (by simpa using s.ht_le h)) X

theorem extension (s : Shadow F G Neutral 0) (φ : Ext G.L H.L) (nat : φ.Natural) (e : ∀ z, φ (G.A z) = H.A z) :
    Nonempty (Shadow F H (Neutral.image φ.toHom) 0) := by
  obtain ⟨K, _, χ, ψ, keeps, swaps, ⟨eq, n⟩, comm⟩ := nat s.K s.ψ ⟨s.equivariant, s.neutral_apply⟩
  refine ⟨K, χ.comp s.φ, ψ, keeps.comp s.keeps, swaps ∘ s.swaps, eq, fun _ => ⟨(n _).1, by simp [(n _).2]⟩, fun h => ?_, ?_⟩
  · obtain ⟨X, p, e⟩ := s.covers h
    exact ⟨_, ⟨X, p, rfl⟩, (comm X).trans (χ.eq_iff.2 e)⟩
  · rintro m g z _ ⟨X, p, rfl⟩
    rw [comm, ← funext e]
    exact (rk_members_map χ.toEmb χ.map_perm ..).trans ((s.twin m g z X p).trans (rk_members_map φ.toEmb φ.map_perm ..).symm)

theorem derived (s : Shadow F G Neutral 0) (hF : Rich b Neutral F.A) (hG : Rich b Neutral G.A) (sym : Symmetric Neutral G.A) (d : G.Derived H) :
    Nonempty (Shadow F H Neutral 0) := by
  induction d with
  | refl => exact ⟨s⟩
  | limit G H ξ Λ d t ih =>
    exact (limit Λ t (fun n => (ih n).some) (fun n => sym.derived hG (d n)) le_rfl (by simp)).map fun s =>
      s.neutral hF (.limit Λ (fun n => hG.derived (d n)) (fun _ => rfl) t) (roomy_constants Λ.constants) Λ.strict_le
  | extension G H φ d c e ih =>
    exact (ih.some.extension φ c.natural e).map fun s => s.neutral hF (funext e ▸ (hG.derived d).map φ fun X n => ⟨X, n, rfl⟩)
      (roomy_neutral.image (ψ := φ.toEmb) φ.map_perm φ.neutral_iff.2) fun _ _ _ ⟨_, n, e⟩ => e ▸ φ.neutral_iff.2 n

theorem exists_solution [RiemannRoch] (h : Rich b Neutral F.A) (sym : Symmetric Neutral F.A) (inj : F.A.Injective) :
    ∃ (G : Family Z) (H : G.Solution), F.Derived G ∧ Nonempty (Shadow F H.toFamily H.Λ.Strict 0) := by
  obtain ⟨L, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => F.L) (fun n => Real.exp (-n)) Nat.hyperfilter_le_atTop fun _ => Real.exp_pos _
  obtain ⟨A, t, f⟩ := b.exists_limit Λ (A := fun n z => F.A (z * Z.real (-n))) (C := fun _ => b.height)
    (fun n => by simpa using h.translate (Z.real (-n))) tendsto_const_nhds
  let G : Family Z := ⟨L, A⟩
  have d : F.Derived G := .limit (fun _ => F) G _ Λ (fun _ => .refl) t
  obtain ⟨s⟩ := limit (H := G) (G := fun _ => F) Λ t (fun _ => refl F) (fun _ => sym) zero_le_one (by
    simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).mono_left Λ.le_atTop)
  have s := s.neutral h (.limit Λ (fun _ => h) (fun _ => rfl) t) (roomy_constants Λ.constants) Λ.strict_le
  have sym := sym.derived h d
  obtain ⟨H⟩ := RiemannRoch.out G (sym.linear (h.derived d) (h.injective f inj))
  exact ⟨G, H, d, limit H.Λ H.to_A (fun n => (s.derived h (h.derived d) sym (H.derived_term n)).some)
    (fun n => sym.derived (h.derived d) (H.derived_term n)) le_rfl (by simp)⟩

end Shadow
end GaussianFoundations.Probe
