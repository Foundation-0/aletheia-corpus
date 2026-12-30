import PCurvature.Hull.Unit.World.First

noncomputable section
namespace PCurvatureTheory.Hull.AnyWorld
variable [AnyUnit]

section
open GaussianFoundations GaussianFoundations.TestsBoundedBy Equiv Finsupp Lin.Sub
variable {K β ι : Type} [Field K] [NumberField K] [Finite ι] {Γ : Rules} {L : Lin} [World L]
namespace Action
open GaussianFoundations.TestsBoundedBy.Action
variable (ρ : Action Γ L) (O : Operators K Γ) {a b : Γ.R} {I : Finset Site} {γ : Perm (Site → Bool)}

include ρ O in
theorem hasSwaps (P : Class L) (neutral : ∀ G : Graph L, Neutral G → P G) : P.HasSwaps := fun g R _ fix ι _ X ε p => by
  obtain ⟨Y, ⟨I, o⟩, d⟩ := ρ.dense.exists_dist_lt X (half_pos p)
  obtain ⟨h, ⟨u, m, e⟩, k⟩ := exists_swaps g (fun h => ∃ u : Auto L, u.1.1 ∈ ends (On Rᶜ) ∧ u.emb X = perm h X) ⟨1, one_mem _, by simp⟩
    (fun s t h a b ⟨u, m, e⟩ => ⟨ρ.auto (O.const_swap s t) (O.const_swap s t) (O.swap_swap s t) (O.swap_swap s t) * u,
      mul_mem ⟨_, ρ.isGraph _, On.mono (ρ.on_graph (O.const_swap s t).1) (by grind)⟩ m, by
        rw [Auto.emb_mul, e, perm_mul]; exact Auto.emb_eq _ ((ρ.isGraph _).sends.1 (ρ.swaps s t _)) (by simp)⟩) I
  obtain ⟨G, x, n⟩ := u.1.2
  refine ⟨u.equiv, G, u.emb X, neutral G n, x.of_ends m, fun _ => (x _).trans eq_comm, fun _ => u.mem_emb.symm, ?_⟩
  grw [e, dist_triangle_right _ _ (perm h Y), Emb.dist_eq, On.congr o fun s m => k s (.inl m), Emb.dist_eq]; linarith

def gate (h : IsGate ↑I γ) (h' : IsGate ↑I γ⁻¹) : Auto L :=
  ρ.auto (O.const_gate h) (O.const_gate h') (by simp [← O.gate_mul h h', O.gate_one]) (by simp [← O.gate_mul h' h, O.gate_one])

theorem exists_steps {c} (sum : HasSum (fun k => Γ.weight k * (1 - rk ((ρ.graph (Γ.test k)).comap .inl))) c) (lt : c < 1) :
    ∃ S : Steps L, S.Y = fun ξ t => ρ.fixed (O.e ξ t) := by
  have same a b (c t : ℝ) : rk (ρ.fixed (O.e (single a c) t)) ≤ rk (ρ.fixed (O.e (single b c) t)) := by
    have g : IsGate ↑({a, b} : Finset Site) (bits (swap a b)) := isGate_bits (swap_fix a b)
    simpa using rk_mono ((Action.gate ρ O g g).emb_le.2 (ρ.maps_fixed (O.move_e (ξ := single a c) (η := single b c) t ⟨_, swap_fix a b⟩ (by grind))))
  refine ⟨{
    Y ξ t := ρ.fixed (O.e ξ t)
    neutral ξ t := Neutral.comap (ρ.neutral (O.const_e ξ t))
    on ξ t := Class.comap _ (ρ.on_graph (O.const_e ξ t).1)
    anti ξ _ _ l := ρ.fixed_le (O.anti ξ l)
    inf ξ η s t x m := ρ.fixed_le (O.inf ξ η s t) (ρ.mem_fixed.2 (by simp [ρ.mem_fixed.1 m.1, ρ.mem_fixed.1 m.2]))
    zero p := le_bot_iff.1 fun x m => funext fun _ => (ρ.mem_fixed.1 m).symm.trans (by rw [O.zero p, map_zero]; rfl)
    sup ξ t := top_le_iff.1 fun x _ => mem_sup_iff_sub.2 ⟨_, ρ.op_mem (O.anti ξ le_rfl) (x ()), by simpa only [op_sub] using ρ.op_mem (O.sup ξ t) (x ())⟩
    smul ξ t _ p := (ρ.fixed_le (O.smul ξ t p).2).antisymm (ρ.fixed_le (O.smul ξ t p).1)
    same a b c t := (same a b c t).antisymm (same b a c t)
    fourth := ⟨O.site, ?_⟩
    ne := ?_ }, rfl⟩
  · obtain ⟨w, p, h⟩ := O.later
    have s := (summable_nat_add_iff 1).2 sum.summable
    simp only [h, ker_eq, summable_mul_left_iff (NNReal.coe_ne_zero.2 p.ne')] at s
    exact s.of_nonneg_of_le (fun _ => sub_nonneg.2 (rk_le_one _)) fun k => sub_le_sub_left (rk_mono (le_inf
      (ρ.fixed_le (by rw [← mul_assoc, O.anti _ le_rfl])) (ρ.fixed_le (by rw [O.comm (single _ _), ← mul_assoc, O.anti _ le_rfl])))) 1
  · obtain ⟨w, a, b, t, p, e⟩ := O.first
    have := le_hasSum sum 0 fun _ _ => mul_nonneg (by simp) (sub_nonneg.2 (rk_le_one _))
    exact ⟨a, b, t, p, fun h => lt.not_ge (by simpa [w, e, ker_eq, h] using this)⟩

end Action
end

section
open GaussianFoundations GaussianFoundations.TestsBoundedBy Equiv Finsupp Lin.Sub Statement
variable {K : Type} [Field K] [NumberField K] {Γ : Rules} {L : Lin} [World L] {I : Finset Site} {γ δ : Perm (Site → Bool)}
namespace Action
open GaussianFoundations.TestsBoundedBy.Action
variable (ρ : Action Γ L) (O : Operators K Γ)

theorem perm_swap_le {ι : Type} [Finite ι] (O : Operators K Γ) {X Y : L.Sub ι} {a b} (h : ∀ x ∈ X, (fun i => ρ.op (Γ.swap a b) (x i)) ∈ Y) :
    perm (swap a b) X ≤ Y :=
  let u := ρ.auto (O.const_swap a b) (O.const_swap a b) (O.swap_swap a b) (O.swap_swap a b)
  u.emb_eq ((ρ.isGraph _).sends.1 (ρ.swaps a b X)) (by simp) ▸ u.emb_le.2 h

theorem perm_fixed (g : Perm Site) (ξ : Site →₀ ℝ) (t) : perm g (ρ.fixed (O.e ξ t)) = ρ.fixed (O.e (ξ.equivMapDomain g) t) := by
  have le (g : Perm Site) (ξ : Site →₀ ℝ) : perm g (ρ.fixed (O.e ξ t)) ≤ ρ.fixed (O.e (ξ.equivMapDomain g) t) := by
    obtain ⟨h, l, e⟩ := exists_swaps g (fun h => perm h (ρ.fixed (O.e ξ t)) ≤ ρ.fixed (O.e (ξ.equivMapDomain h) t))
      (by rw [perm_one, Perm.one_def, equivMapDomain_refl]) (fun a b h _ _ l => by
        rw [perm_mul, Perm.mul_def, equivMapDomain_trans]
        exact ((perm _).mono l).trans (Action.perm_swap_le ρ O (ρ.maps_fixed (O.swap_e ..)))) ξ.support
    rwa [On.congr (X := ρ.fixed _) (Class.comap _ (ρ.on_graph (O.const_e ξ t).1)) fun s m => e s (.inl m), equivMapDomain_eq_mapDomain,
      mapDomain_congr fun s m => e s (.inl m), ← equivMapDomain_eq_mapDomain] at l
  exact eq_of_le_of_rk_le (le g ξ) (by simpa [← equivMapDomain_trans] using rk_mono (le g.symm (ξ.equivMapDomain g)))

theorem perm_graph (g : Perm Site) (h : IsGate ↑I γ) (copy : ∀ x, δ x ∘ g = γ (x ∘ g)) : perm g (ρ.graph (O.gate γ)) = ρ.graph (O.gate δ) := by
  obtain ⟨k, l, e⟩ := exists_swaps g (fun k => perm k (ρ.graph (O.gate γ)) ≤ ρ.graph (O.gate (bits k * γ * (bits k)⁻¹))) (by simp) (fun a b k _ _ l => by
    rw [perm_mul]
    refine ((perm _).mono l).trans (Action.perm_swap_le ρ O fun x m => ?_)
    rw [ρ.isGraph] at m ⊢
    have := O.swap_gate (I := I.image k) (γ := bits k * γ * (bits k)⁻¹) a b (by simpa using isGate_conj_bits h k)
    rw [← m, show bits (swap a b * k) * γ * (bits (swap a b * k))⁻¹ = bits (swap a b) * (bits k * γ * (bits k)⁻¹) * (bits (swap a b))⁻¹ from rfl]
    simpa using congr(ρ.op $this (x (.inl ()))).symm) I
  have e s (m : s ∈ I) := e s (.inl m)
  have : bits k * γ * (bits k)⁻¹ = δ := by
    ext x s
    obtain ⟨s, rfl⟩ := g.surjective s
    refine Eq.trans (?_ : γ (x ∘ k) (k.symm (g s)) = _) (congrFun (copy x) s).symm
    by_cases m : s ∈ I
    · rw [← e s m, symm_apply_apply]; exact h.reads _ _ (fun b m => congrArg x (e b m)) s m
    · rw [h.writes _ s m, h.writes _ _ fun i => m (by have := e _ i; simp at this; rwa [this])]; simp
  rw [this, On.congr (ρ.on_graph (O.const_gate h).1) e] at l
  exact eq_of_le_of_rk_le l (by simp [(ρ.isGraph _).rk_eq])

end Action
end

section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Fields GaussianFoundations.Motives.Fields.NumberFieldEmbedding Equiv Finsupp Lin.Sub Statement TestsBoundedBy
variable {L : Lin} [World L] {C : ℝ}

def Raw.ofAction {K : Type} [Field K] [NumberField K] {Γ : Rules} (ρ : Action Γ L) (O : Operators K Γ) (S : Steps L)
    (e : S.Y = fun ξ t => ρ.fixed (O.e ξ t)) : Raw L where
  toSteps := S
  gate γ := ρ.op (O.gate γ)
  gate_one := by simp [O.gate_one]
  gate_mul h h' := by simp [O.gate_mul h h']
  graph γ := ρ.graph (O.gate γ)
  isGraph _ := ρ.isGraph _
  const_graph h := ⟨ρ.on_graph (O.const_gate h).1, ρ.neutral (O.const_gate h)⟩
  perm_graph := Action.perm_graph ρ O
  perm_Y := by rw [e]; exact Action.perm_fixed ρ O
  graph_gate_sends_self t h k := by rw [e]; exact (ρ.isGraph _).sends.2 (ρ.maps_fixed (O.gate_e t h k))
  move_Y {I _} _ t h := by rw [e]; exact (ρ.isGraph _).sends.2 (ρ.maps_fixed (O.move_e t ⟨I, h⟩ (by simp)))

end

section
open Maass Maass.First GaussianFoundations GaussianFoundations.TestsBoundedBy Equiv Filter Finsupp
open GaussianFoundations.Motives.Split (End Size DivHom size_iff exists_ofEnd)
variable {K : Type} [Field K] [NumberField K] {L : Lin} [Ranked L] [Complete L] [Degrees L]

structure Extra (W : FirstWorld K L) where
  gen : Finset Site → AddMonoid.End L.M → Prop
  mono {I J a} : I ⊆ J → gen I a → gen J a
  comm {I J a b} : Disjoint I J → gen I a → gen J b → Commute a b
  old {I J a b} : Disjoint I J → gen I a → W.Gen J b → Commute a b
  mor {I a} : gen I a → ∃ D, IsMorphism a D
  conj {I a} (σ : finitary) : gen I a → ∃ b, gen (I.image σ.1) b ∧ SemiconjBy (W.θ σ).1 a b

namespace Extra
variable {W : FirstWorld K L} (X : Extra W)

def germ : Germ L where
  gen I := {a | W.Gen I a ∨ X.gen I a}
  mono _ _ l _ := Or.imp (W.germ.mono l ·) (X.mono l)
  comm d := by rintro (a | a) (b | b); exacts [W.gen_comm d a b, (X.old d.symm b a).symm, X.old d a b, X.comm d a b]
  mor h := h.elim W.germ.mor X.mor
  θ := W.germ.θ
  θ_mem h := Subring.closure_mono (fun _ => Or.inl) (W.germ.θ_mem h)
  conj σ h := h.elim (fun h => (W.germ.conj σ h).imp fun _ => .imp_left .inl) fun h => (X.conj σ h).imp fun _ => .imp_left .inr

theorem exists_operators : ∃ (t w : _) (_ : Operators K (X.germ.rules t w)) (A : Approx (X.germ.rules t w)), A.Good ∧ Err A.L 0 ∧ ∑' k, A.fine k < 1 := by
  obtain ⟨a, b, t, p, ne⟩ := exists_apart_charges W
  obtain ⟨m, sum⟩ := (integrable_iff (W.linear.1.add_neg (single a 1))).1 (W.integrable_q a)
  obtain ⟨c, q, lt⟩ := exists_pos_mul_lt ((rk_nonneg _).lt_of_ne' (mt rk_eq_zero.1 ne)) m
  lift c to NNReal using q.le
  have gen (ξ : Site →₀ ℝ) t : W.proj ξ t ∈ X.germ.gen ξ.support := .inl (FirstWorld.Gen.proj t (by simp))
  let e ξ t : X.germ.ring := ⟨_, X.germ.gen_mem (gen ξ t)⟩
  obtain ⟨g, hg⟩ : ∃ g : _ → X.germ.ring, ∀ {I : Finset Site} {γ}, IsGate ↑I γ → (g γ).1 = W.gate γ := by
    classical
    exact ⟨fun γ => if h : W.gate γ ∈ X.germ.ring then ⟨_, h⟩ else 0, fun h => by simp [X.germ.gen_mem (Or.inl (FirstWorld.Gen.gate h))]⟩
  obtain ⟨A, err, mor, ker⟩ := X.germ.exists_approx
    (fun | 0 => 1 - e (single a 1 + -single b 1) t | k + 1 => 1 - e (single a 1) (-√√k) * e (-single a 1) (-√√k)) fun | 0 => 1 | _ + 1 => c
  have fix {ξ t x} (m : x ∈ W.q ξ t) : W.proj ξ t (x ()) = x () := (W.proj_eq ξ t).2 ⟨m, by simp⟩
  have l₀ : A.fine 0 ≤ 1 - rk (W.q (single a 1 + -single b 1) t) :=
    (one_mul _).trans_le (sub_le_sub_left (ker (1 - e _ t) _ fun x m => sub_eq_zero.2 (fix m).symm) 1)
  have l (k : ℕ) : A.fine (k + 1) ≤ c * (rk (⊤ : L.Sub Unit) - rk (W.q (single a 1) (-√√k) ⊓ W.q (-single a 1) (-√√k))) :=
    mul_le_mul_of_nonneg_left (sub_le_sub (by simp) (ker _ _ fun x m => sub_eq_zero.2 ((congrArg _ (fix m.2)).trans (fix m.1)).symm)) c.2
  have s := (sum.mul_left (c : ℝ)).summable.of_nonneg_of_le (fun _ => A.fine_nonneg _) l
  refine ⟨_, _, ?_, A, ⟨mor, (summable_nat_add_iff 1).1 s⟩, err, by rw [tsum_eq_zero_add' s]; linarith [hasSum_le l s.hasSum (sum.mul_left _)]⟩
  have one : IsGate ↑(∅ : Finset Site) (1 : Perm (Site → Bool)) := ⟨by simp, by simp⟩
  exact {
    div := W.div, div_nonneg := W.div_nonneg, degree_div := W.divisorDegree_div, div_inf := W.div_inf, site := a, gate := g, e
    mat := (W.mat a).codRestrict X.germ.ring fun x => X.germ.gen_mem (Or.inl (FirstWorld.Gen.mat x (Finset.mem_singleton_self a)))
    on_mat x := Subring.subset_closure (Or.inl (FirstWorld.Gen.mat x (Finset.mem_singleton_self a)))
    mat_congr h := Subtype.ext (W.mat_congr a h)
    mor_mat := W.mat_morphism a
    const_swap s t := ⟨X.germ.θ_mem (swap_fix s t), mor_zero.2 (X.germ.θ _).1.2⟩
    swap_swap s t := Subtype.ext (congrArg (·.1.1) (map_mul_eq_one X.germ.θ (a := ⟨swap s t, _, swap_fix s t⟩) (b := ⟨swap s t, _, swap_fix s t⟩)
      (Subtype.ext (swap_mul_self s t))))
    gate_one := Subtype.ext ((hg one).trans W.gate_one)
    gate_mul h h' := Subtype.ext ((hg (isGate_mul h h')).trans ((W.gate_mul h h').trans congr($(hg h) * $(hg h')).symm))
    const_gate h := ⟨Subring.subset_closure (.inl (hg h ▸ FirstWorld.Gen.gate h)), show Mor _ _ from hg h ▸ W.gate_morphism h⟩
    const_e ξ t := ⟨Subring.subset_closure (gen ξ t), mor_zero.2 (W.proj_ends ξ t)⟩
    comm ξ η s t := Subtype.ext (W.mul_proj t (W.proj_ends ξ s).choose_spec.1 (W.proj_q _ _ · _) (W.proj_q _ _ · _))
    anti ξ s t l := Subtype.ext (W.proj_mul _ _ fun u => (W.q ξ).antitone l (W.proj_mem ξ t u))
    inf ξ η s t := Subtype.ext (W.proj_mul _ _ fun u => W.linear.1 ξ η ▸ Flag.inf_le_add (W.q ξ) (W.q η) le_rfl
      ⟨W.proj_mem ξ s _, W.proj_q ξ η t s _ (W.proj_mem η t u)⟩)
    zero {t} p := Subtype.ext (AddMonoidHom.ext fun u => show W.proj 0 t u = 0 by
      simpa [W.linear.1.zero, Flag.zero_apply, p.not_ge, funext_iff] using W.proj_mem 0 t u)
    sup ξ t := Subtype.ext (W.proj_mul _ _ fun u => (W.q (-ξ)).above_le _ ((W.proj_eq ξ t (u := u)).1 rfl).2)
    smul ξ t c p := have k : W.q (c • ξ) t = W.q ξ (t / c) := by rw [W.linear.2 c p.le, Flag.smul_apply _ p]
      ⟨Subtype.ext (W.proj_mul _ _ fun u => k.ge (W.proj_mem _ _ u)), Subtype.ext (W.proj_mul _ _ fun u => k.le (W.proj_mem _ _ u))⟩
    gate_e t h k := Subtype.ext (W.proj_mul _ _ fun u => by rw [Subring.coe_mul, hg h]; exact W.gate_q t h k _ (W.proj_mem _ t u))
    move_e {σ ξ η} t h k := Subtype.ext (W.proj_mul _ _ fun u => by
      rw [Subring.coe_mul, hg (isGate_bits h.choose_spec)]
      exact W.move_q t (inv_mem h).choose_spec (fun _ => rfl) (by simp [← k]) _ (W.proj_mem ξ t u))
    swap_e a b ξ t := Subtype.ext (W.proj_mul _ _ fun u => W.index_q _ t (swap_fix a b) _
      (W.move_q (γ := bits (swap a b)) t (swap_fix a b) (fun _ => rfl) (fun _ => rfl) _ (W.proj_mem ξ t u)))
    swap_gate {I γ} a b h := Subtype.ext <| by
      have k := isGate_conj_bits h (swap a b); rw [← Finset.coe_image, map_inv] at k
      have s : IsGate ↑({a, b} : Finset Site) (bits (swap a b)) := isGate_bits (swap_fix a b)
      show SemiconjBy (W.index (swap a b) * W.gate (bits (swap a b))) (g γ).1 (g _).1
      rw [hg h, hg k]
      exact .mul_left (W.gate_index' k ⟨_, swap_fix a b⟩).symm (by rw [SemiconjBy, ← W.gate_mul' s h, ← W.gate_mul' k s]; simp)
    first := ⟨rfl, a, b, t, p, rfl⟩
    later := ⟨c, q, fun _ => ⟨rfl, rfl⟩⟩ }

theorem exists_world : ∃ (L' : Lin) (_ : World L') (d : DivHom L L') (ρ : X.germ.ring →+* End L'),
    ((Neutral : Class L').HasSwaps ∧ ∃ (B : GaussianFoundations.Statement.BitPermutationGraphs L') (C : ℝ), ∀ ξ, HasKurtosisBound C (B.q ξ)) ∧
      (∀ I a, a.1 ∈ X.germ.gen I → On I (ρ a).graph) ∧ (∀ a D, IsMorphism a.1 D → Size (ρ a) (d.div D)) ∧
        ∀ s t a b, SemiconjBy (W.θ ⟨swap s t, _, swap_fix s t⟩).1 a.1 b.1 → perm (swap s t) (ρ a).graph = (ρ b).graph := by
  obtain ⟨_, _, O, A, good, err, lt⟩ := X.exists_operators
  obtain ⟨L', w, ρ, c, sum, le⟩ := TestsBoundedBy.exists_tensorDegreeStructure_hasSum_le A good err O.hasUnits
  obtain ⟨S, k⟩ := Action.exists_steps ρ O sum (le.trans_lt lt)
  obtain ⟨f, e⟩ := exists_ofEnd ρ.op ρ.isGraph
  refine ⟨L', w, ⟨ρ.div, ρ.div_inf, ρ.divisorDegree_div⟩, f, ⟨Action.hasSwaps ρ O _ fun _ => id, (Raw.ofAction ρ O S k).exists_bits⟩,
    fun I a m => e a ▸ ρ.on_graph (Subring.subset_closure m), fun a D m => size_iff.2 (e a ▸ ⟨ρ.bdl_graph a, (ρ.deg_graph m).ge⟩), fun s t a b h => ?_⟩
  let u := ρ.auto (O.const_swap s t) (O.const_swap s t) (O.swap_swap s t) (O.swap_swap s t)
  rw [← u.emb_eq ((ρ.isGraph _).sends.1 (ρ.swaps s t _)) (by simp)]
  refine u.emb_eq (fun x m => ?_) (by simp)
  rw [e, ρ.isGraph] at m ⊢; rw [← m]
  exact congr($(show ρ.op (Rules.swap _ s t) * ρ.op a = ρ.op b * ρ.op _ from by
    rw [← ρ.op.map_mul, ← ρ.op.map_mul]; exact congrArg ρ.op (Subtype.ext h)) _).symm

end Extra
end

end PCurvatureTheory.Hull.AnyWorld
