import GaussianModel.Foundations.CodesAndCurves.Descent
import GaussianModel.Foundations.CodesAndCurves.Main
import GaussianModel.Foundations.Limit.Extensions

noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology Lin.Sub RiemannRochFamily
variable {Z : Flow} {L K : Lin} [World L] [World K] {P : Class L} {b b' : Bounds Z} {A : Z → L.Sub Unit} {A' : Z → K.Sub Unit} {ψ : Emb L K}
  {F G : Family Z}

theorem roomy_neutral : Roomy (Neutral : Class L) := ⟨by simp, fun ι _ _ => (World.exists_packing ι).imp fun _ h => ⟨h.1, h.2, h.2⟩⟩

theorem roomy_constants (C : Constants L) : Roomy C.toClass :=
  ⟨fun g _ => C.ample.perm g, fun ι _ _ => (C.ample.packing ι).imp fun _ h => ⟨h.1, C.neutral h.2, h.2⟩⟩

theorem Roomy.image (h : Roomy P) (hψ : Equivariant ψ) (n : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Neutral X → Neutral (ψ X)) :
    Roomy (P.image ψ.toHom) :=
  ⟨fun g _ ⟨X, p, e⟩ => ⟨_, h.perm g X p, e ▸ hψ g X⟩, fun ι _ _ => have ⟨Φ, a, b, c⟩ := h.packing ι; ⟨_, a.hom _, n b, Φ, c, rfl⟩⟩

theorem rk_members_map (ψ : Emb L K) (hψ : Equivariant ψ) {n} (g : Fin n → _) (z X) :
    rk (members (fun z => ψ (A z)) g z ⊓ ψ X) = rk (members A g z ⊓ X) := by
  rw [← ψ.rk_eq, ψ.map_inf, ψ.map_pi]; simp only [hψ _]

theorem Twin.neutral (t : Twin ψ P A A') (hψ : Equivariant ψ) (n : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Neutral X → Neutral (ψ X))
    (hP : Roomy P) (h : Rich b P A) (h' : Rich b' (P.image ψ.toHom) A') : Twin ψ Neutral A A' := by
  have back : Twin (.id K) (P.image ψ.toHom) A' fun z => ψ (A z) := by
    rintro m g z _ ⟨X, p, rfl⟩; exact (rk_members_map ψ hψ ..).trans (t m g z X p).symm
  exact fun m g z X nX => ((back.rk_le (fun _ _ => rfl) h' (hP.image hψ n) g z (n nX)).trans_eq (rk_members_map ψ hψ ..)).antisymm
    (t.rk_le hψ h hP g z nX)

def Symmetric (P : Class L) (A : Z → L.Sub Unit) : Prop :=
  ∀ (u : Z) (n : ℕ) (g : Fin n → Equiv.Perm Site) z X, P X → rk (members A g (z · * u) ⊓ X) = rk (members A g z ⊓ X)

namespace Symmetric

theorem neutral (s : Symmetric P A) (h : Rich b P A) (hP : Roomy P) : Symmetric Neutral A := fun u n g z X nX =>
  have k u z := Twin.rk_le (ψ := .id L) (A' := fun z => A (z * u)) (s u) (fun _ _ => rfl) h hP g z nX
  le_antisymm (by simpa [members] using k u⁻¹ (z · * u)) (k u z)

theorem map (s : Symmetric Neutral A) (h : Rich b Neutral A) (φ : Ext L K) : Symmetric Neutral fun z => φ (A z) := by
  refine neutral (P := Neutral.image φ.toHom) ?_ (h.map φ fun X n => ⟨X, n, rfl⟩) (roomy_neutral.image (ψ := φ.toEmb) φ.map_perm φ.neutral_iff.2)
  rintro u n g z _ ⟨X, p, rfl⟩
  simpa only [rk_members_map φ.toEmb φ.map_perm] using s u n g z X p

theorem of_hull (s : Symmetric Neutral A) (φ : Ext L K) (h : Rich b Neutral fun z => φ (A z))
    (hull : ∀ {R : L.Sub Unit} {a m : ℝ}, 0 ≤ a → (∀ X, Neutral X → rk X - a * exc X R ≤ m) → ∀ X, Neutral X → rk X - a * exc X (φ R) ≤ m) :
    Symmetric Neutral fun z => φ (A z) := by
  have t u : Twin (.id K) (Neutral.image φ.toHom) (fun z => φ (A z)) fun z => φ (A (z * u)) := by
    rintro n g z _ ⟨X, p, rfl⟩
    exact (rk_members_map φ.toEmb φ.map_perm ..).trans ((s u n g z X p).trans (rk_members_map φ.toEmb φ.map_perm ..).symm)
  have old : (Neutral.image φ.toHom).adjoin (fun p : Equiv.Perm Site × Z => perm p.1 (φ (A p.2))) ≤ Class.image φ.toHom ⊤ :=
    Class.adjoin_le.2 ⟨fun _ _ _ ⟨X, _, e⟩ => ⟨X, trivial, e⟩, fun p => ⟨_, trivial, φ.map_perm ..⟩⟩
  intro u n g z X nX
  suffices k : ∀ u z, rk (members (fun z => φ (A z)) g z ⊓ X) ≤ rk (members (fun z => φ (A (z * u))) g z ⊓ X) from
    le_antisymm (by simpa [members] using k u⁻¹ (z · * u)) (k u z)
  refine fun u z => (t u).rk_le_of_descent (fun _ _ => rfl) h (roomy_neutral.image (ψ := φ.toEmb) φ.map_perm φ.neutral_iff.2) roomy_neutral
    (fun _ _ _ ⟨_, n, e⟩ => e ▸ φ.neutral_iff.2 n) (fun E R nE q ρ r e => ?_) g z nX
  obtain ⟨R, -, rfl⟩ := old q
  let f (X : {X : L.Sub Unit // Neutral X}) := rk X.1 - ρ⁻¹ * exc X.1 R
  have bdd : BddAbove (.range f) := ⟨1, Set.forall_mem_range.2 fun X => (sub_le_self _ (by simp [r])).trans (rk_le_one _)⟩
  have : Nonempty {X : L.Sub Unit // Neutral X} := ⟨⊥, Neutral.bot⟩
  obtain ⟨⟨Y, nY⟩, best⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ X, f X) (lt_min r one_pos))
  have zero : 0 ≤ ⨆ X, f X := le_ciSup_of_le bdd ⟨⊥, Neutral.bot⟩ (by simp [f, exc])
  have up := hull (inv_nonneg.2 r.le) (fun X n => le_ciSup bdd ⟨X, n⟩) (E ⊔ φ Y) (Neutral.sup nE (φ.neutral_iff.2 nY))
  have sum := mul_le_mul_of_nonneg_left ((excess_sup_le₂ E (φ Y) (φ R)).trans (add_le_add e (φ.excess_hom_eq ..).le)) (inv_nonneg.2 r.le)
  rw [mul_add, sq, inv_mul_cancel_left₀ r.ne'] at sum
  change _ < rk Y - ρ⁻¹ * exc Y R at best
  have : exc Y R ≤ ρ * 2 := (inv_mul_le_iff₀ r).1 (by linarith [min_le_right ρ 1, rk_le_one Y])
  refine ⟨φ Y, ⟨Y, nY, rfl⟩, ?_⟩
  rw [φ.excess_hom_eq, exc, φ.rk_eq]; linarith [min_le_left ρ 1]

theorem tendsto_rk {𝒰 L c} [∀ n, World (L n)] (Λ : ModelUltralimit 𝒰 L c K) {A : ∀ n, Z → (L n).Sub Unit} (t : ∀ z, Λ.To (A · z) (A' z))
    {m} (g : Fin m → _) (z) {X X'} (x : Λ.To X X') : Tendsto (fun n => rk (members (A n) g z ⊓ X n)) 𝒰 (𝓝 (rk (members A' g z ⊓ X'))) :=
  ((Limit.To.pi fun k => Λ.to_perm (g k) (t (z k))).inf x).tendsto_rk

theorem derived (s : Symmetric Neutral F.A) (h : Rich b Neutral F.A) (d : F.Derived G) : Symmetric Neutral G.A := by
  induction d with
  | refl => exact s
  | limit G H ξ Λ d t ih =>
    refine neutral (P := Λ.Strict) (fun u m g z _ ⟨X, x, n⟩ => ?_) (Rich.limit Λ (fun n => h.derived (d n)) (fun _ => rfl) t)
      (roomy_constants Λ.constants)
    have k z := tendsto_rk Λ (A := fun n z => (G n).A (z * Z.real (ξ n))) t g z x
    exact tendsto_nhds_unique (k _) ((k z).congr fun i => (ih i _ m g z _ (n i)).trans ((ih i _ m g _ _ (n i)).trans (ih i u m g z _ (n i))).symm)
  | extension G H φ d _ e ih => exact funext e ▸ ih.map (h.derived d) φ

theorem dist_eq (s : Symmetric Neutral A) {C} (f : b.Fits C A) {Y} (n : Neutral Y) (z) : dist (A z) Y = dist (A 1) Y := by
  have := s z 1 1 1 (pi fun _ => Y) (Neutral.pi fun _ => n)
  suffices dist (members (n := 1) A 1 fun _ => 1 * z) (pi fun _ => Y) = dist (members (n := 1) A 1 1) (pi fun _ => Y) by simpa using this
  rw [dist_eq_two_mul_excess, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← this]; simp [f.rk_eq]

theorem le_ht (s : Symmetric Neutral A) (h : Rich b P A) {u} (ne : A u ≠ A 1) :
    ∃ a > 0, ∀ z X, Bdl X → dist X (A z) < a → a * Z.exp z ≤ ht X := by
  have e : 0 < dist (A u) (A 1) / 8 := div_pos (dist_pos.2 ne) (by norm_num)
  obtain ⟨c, c0, H⟩ := h.exists_congruences e
  obtain ⟨V, Y, -, H⟩ := H 1
  obtain ⟨V0, l, f, H⟩ := H 0
  have v : PosDiv (V 0) := ⟨V0, c0.trans_le l⟩
  obtain ⟨a, a0, l, l'⟩ := ((eventually_le_nhds e).and (eventually_le_nhds (half_pos (mul_pos v.pos e)))).exists_gt
  refine ⟨a, a0, fun z X hX d => not_lt.1 fun n => ?_⟩
  have w := v.smul (Z.exp_pos z)
  have far : dist (A u) (A 1) / 8 ≤ dist X (Y 0 z) - distAt (Z.exp z • V 0) X (Y 0 z) := by
    linarith [s.dist_eq h.1 (f.neutral z) z, s.dist_eq h.1 (f.neutral z) u, dist_triangle_right (A u) (A 1) (Y 0 z), (H z).2,
      dist_triangle_left (A z) (Y 0 z) X, distAt_triangle w X (A z) (Y 0 z), distAt_le_dist w X (A z)]
  have := (mul_le_mul_of_nonneg_left far w.pos.le).trans (distAt_liouville w.nonneg hX (f.bdl z))
  rw [(f.neutral z).2, map_smul, smul_eq_mul] at this
  linarith [mul_le_mul_of_nonneg_right l' (Z.exp_pos z).le]

theorem linear (s : Symmetric Neutral F.A) (h : Rich b Neutral F.A) (inj : F.A.Injective) : F.Linear :=
  h.linear (s.le_ht h (u := Z.real 1) (inj.ne fun e => by simpa using congrArg Z.pos e))

theorem exists_curve (s : Symmetric Neutral F.A) (h : Rich b Neutral F.A) (inj : F.A.Injective) (G : F.Solution) [Sheaves G.L] [Places G.L] :
    ∃ c : Curve G.L Z, c.C = G.Λ.constants ∧ c.A = G.A ∧ (b.Lipschitz → c.Lipschitz) :=
  (h.solution G).exists_curve (h.injective (h.solution G).1 inj) G.sections.some fun u n g z X c =>
    s.derived h G.derived u n g z X (G.Λ.constants.neutral c)

end Symmetric
end GaussianFoundations.Probe
