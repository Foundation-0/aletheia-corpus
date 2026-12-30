import PCurvature.Hull.Unit.World.Matrices

noncomputable section
namespace PCurvatureTheory.Hull.AnyWorld
variable [AnyUnit]

section
open GaussianFoundations Equiv MeasureTheory Filter

structure FirstWorld (K : Type) [Field K] [NumberField K] (L : Lin) [Ranked L] [Degrees L] extends PrimeDivisors L (Spot K) where
  mat : Site → Large K →+* AddMonoid.End L.M
  mat_congr (s) {a b : Large K} : (∀ᶠ n in atTop, a.1 n = b.1 n) → mat s a = mat s b
  mat_morphism (s) {a : Large K} {D} : SizeLe a.1 D → IsMorphism (mat s a) (Finsupp.linearCombination ℝ div D)
  mat_mat {s t} (a b) : s ≠ t → Commute (mat s a) (mat t b)
  index : Perm Site → AddMonoid.End L.M
  index_one : index 1 = 1
  index_mul {I : Finset Site} {σ τ : Perm Site} : (∀ s ∉ I, σ s = s) → (∀ s ∉ I, τ s = s) → index (σ * τ) = index σ * index τ
  index_morphism {I : Finset Site} {σ : Perm Site} : (∀ s ∉ I, σ s = s) → IsMorphism (index σ) 0
  index_mat {I : Finset Site} {σ : Perm Site} (s a) : (∀ s ∉ I, σ s = s) → index σ * mat s a = mat (σ s) a * index σ
  gate : Perm (Site → Bool) → AddMonoid.End L.M
  gate_one : gate 1 = 1
  gate_mul {I : Finset Site} {γ δ} : IsGate ↑I γ → IsGate ↑I δ → gate (γ * δ) = gate γ * gate δ
  gate_morphism {I : Finset Site} {γ} : IsGate ↑I γ → IsMorphism (gate γ) 0
  gate_mat {I : Finset Site} {γ} (s a) : IsGate ↑I γ → Commute (gate γ) (mat s a)
  gate_index {I : Finset Site} {γ} {σ : Perm Site} : IsGate ↑I γ → (∀ s ∉ I, σ s = s) → Commute (gate γ) (index σ)
  q : (Site →₀ ℝ) → GaussianFoundations.Flag (L.Sub Unit)
  neutral_q (ξ t) : Bdl (q ξ t) ∧ ht (q ξ t) = 0
  pair_q : ∃ c > (0 : ℝ), ∀ ξ η, (q ξ).pair (q η) = c * ξ.sum fun s x => x * η s
  integrable_q (s) : Integrable (fun x => x ^ 4) (q (.single s 1)).law
  mat_q (s a ξ t) : ∀ x ∈ q ξ t, (fun i => mat s a (x i)) ∈ q ξ t
  index_q {I : Finset Site} {σ : Perm Site} (ξ t) : (∀ s ∉ I, σ s = s) → ∀ x ∈ q ξ t, (fun i => index σ (x i)) ∈ q ξ t
  gate_q {I : Finset Site} {γ} {ξ : Site →₀ ℝ} (t) : IsGate ↑I γ → (∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) →
    ∀ x ∈ q ξ t, (fun i => gate γ (x i)) ∈ q ξ t
  move_q {I : Finset Site} {σ : Perm Site} {γ : Perm (Site → Bool)} {ξ η : Site →₀ ℝ} (t) : (∀ s ∉ I, σ s = s) → (∀ x, γ x = x ∘ σ) →
    (∀ s, η s = ξ (σ s)) → ∀ x ∈ q ξ t, (fun i => gate γ (x i)) ∈ q η t

end

section
open GaussianFoundations Equiv

theorem exists_size {K : Type} [Field K] [NumberField K] (a : Large K) : ∃ D, SizeLe a.1 D :=
  a.2.imp fun _ h v _ l => .of_forall fun n i j => (h v n i j).trans (by gcongr)

namespace FirstWorld
open TestsBoundedBy Lin.Sub
variable {K : Type} [Field K] [NumberField K] {L : Lin} [Ranked L] [Complete L] [Degrees L] (W : FirstWorld K L) (ξ η : Site →₀ ℝ) (s t : ℝ)

theorem linear : Flag.Additive W.q ∧ ∀ c ≥ (0 : ℝ), ∀ ξ, W.q (c • ξ) = c • W.q ξ :=
  let ⟨c, _, h⟩ := W.pair_q
  Flag.linear_of_pair (c • Finsupp.linearCombination ℝ Finsupp.lapply) fun _ _ => by simp [h, Finsupp.linearCombination_apply]

theorem compl : IsCompl (W.q ξ t) ((W.q (-ξ)).above (-t)) := Flag.isCompl_above (W.linear.1.add_neg ξ) t

theorem exists_proj : ∃ e ∈ ends (Neutral : Class L), ∀ u v, e u = v ↔ (fun _ => v) ∈ W.q ξ t ∧ (fun _ => u - v) ∈ (W.q (-ξ)).above (-t) := by
  have c := W.compl ξ t
  have a : Neutral (W.q ξ t) := W.neutral_q ξ t
  have b : Neutral ((W.q (-ξ)).above (-t)) := Flag.In.above (P := fun X => Neutral X) (W.neutral_q _) (closed_neutral _) _
  generalize W.q ξ t = A, (W.q (-ξ)).above (-t) = B at *
  have ex (u : L.M) : ∃ v, (fun _ => v) ∈ A ∧ (fun _ => u - v) ∈ B :=
    let ⟨x, h⟩ := mem_sup_iff_sub.1 (c.sup_eq_top.ge (mem_top (x := fun _ => u))); ⟨x (), h⟩
  choose f h using ex
  have e u v : f u = v ↔ (fun _ => v) ∈ A ∧ (fun _ => u - v) ∈ B := ⟨(· ▸ h u), fun k =>
    sub_eq_zero.1 (congrFun (c.inf_eq_bot.le ⟨fun_sub_mem (h u).1 k.1, by simpa using fun_sub_mem k.2 (h u).2⟩) ())⟩
  exact ⟨AddMonoidHom.mk' f fun u v => (e ..).2 ⟨add_mem (h u).1 (h v).1, add_sub_add_comm u v _ _ ▸ add_mem (h u).2 (h v).2⟩,
    ⟨A.comap .snd ⊓ B.comap (.fst - .snd), fun x => Iff.trans (by simp [Pi.sub_def]) (e ..).symm, by in_class⟩, e⟩

def proj : AddMonoid.End L.M := (W.exists_proj ξ t).choose

theorem proj_ends : W.proj ξ t ∈ ends Neutral := (W.exists_proj ξ t).choose_spec.1

theorem proj_eq {u v} : W.proj ξ t u = v ↔ (fun _ => v) ∈ W.q ξ t ∧ (fun _ => u - v) ∈ (W.q (-ξ)).above (-t) := (W.exists_proj ξ t).choose_spec.2 ..

theorem proj_mem (u) : (fun _ => W.proj ξ t u) ∈ W.q ξ t := ((W.proj_eq ξ t).1 rfl).1

theorem proj_mul {a : AddMonoid.End L.M} (h : ∀ u, (fun _ => a u) ∈ W.q ξ t) : W.proj ξ t * a = a :=
  AddMonoidHom.ext fun u => (W.proj_eq ξ t).2 ⟨h u, (sub_self (a u)).symm ▸ zero_mem _⟩

theorem proj_q : ∀ x ∈ W.q η s, (fun i => W.proj ξ t (x i)) ∈ W.q η s := fun x m => by
  obtain ⟨v, a, b⟩ := mem_sup_iff_sub.1 ((Flag.split_of_pair (W.linear.1.add_neg ξ)
    (by simp [Flag.pair_comm _ (W.q η), W.linear.1.pair_neg]) t s).le m)
  convert (mem_inf.1 a).1 using 2; exact (W.proj_eq ξ t).2 ⟨a.2, b.2⟩

variable {ξ η} in
theorem mul_proj {a G} (g : IsGraph G a) (h : ∀ t, ∀ x ∈ W.q ξ t, (fun i => a (x i)) ∈ W.q η t)
    (h' : ∀ t, ∀ x ∈ W.q (-ξ) t, (fun i => a (x i)) ∈ W.q (-η) t) : a * W.proj ξ t = W.proj η t * a := by
  have : Sends G ((W.q (-ξ)).above (-t)) ((W.q (-η)).above (-t)) := le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.inf_nhds (tendsto_comapSub _ (Flag.tendsto_above ..))) (tendsto_comapSub _ (Flag.tendsto_above ..)) fun t => g.sends.2 (h' t)
  refine AddMonoidHom.ext fun u => ((W.proj_eq η t (u := a u) (v := a (W.proj ξ t u))).2 ⟨h t _ (W.proj_mem ξ t u), ?_⟩).symm
  simpa using g.sends.1 this _ ((W.proj_eq ξ t (u := u)).1 rfl).2

inductive Gen (I : Finset Site) : AddMonoid.End L.M → Prop
  | mat {s : Site} (a) : s ∈ I → Gen I (W.mat s a)
  | index {σ : Perm Site} : (∀ s ∉ I, σ s = s) → Gen I (W.index σ)
  | gate {γ} : IsGate ↑I γ → Gen I (W.gate γ)
  | proj {ξ : Site →₀ ℝ} (t : ℝ) : (∀ s ∉ I, ξ s = 0) → Gen I (W.proj ξ t)

variable {I J : Finset Site} {σ : Perm Site} {γ δ : Perm (Site → Bool)} {a b : AddMonoid.End L.M}

theorem gate_mul' (h : IsGate ↑I γ) (h' : IsGate ↑J δ) : W.gate (γ * δ) = W.gate γ * W.gate δ :=
  W.gate_mul (I := I ∪ J) (isGate_mono h (by simp)) (isGate_mono h' (by simp))

theorem index_mul' {τ} : σ ∈ finitary → τ ∈ finitary → W.index (σ * τ) = W.index σ * W.index τ :=
  fun ⟨I, a⟩ ⟨J, b⟩ => W.index_mul (I := I ∪ J) (by grind) (by grind)

theorem gate_index' (h : IsGate ↑I γ) : σ ∈ finitary → Commute (W.gate γ) (W.index σ) :=
  fun ⟨J, a⟩ => W.gate_index (I := I ∪ J) (isGate_mono h (by simp)) (by grind)

theorem index_proj : σ ∈ finitary → Commute (W.index σ) (W.proj ξ t) :=
  fun ⟨_, h⟩ => W.mul_proj t (W.index_morphism h).choose_spec.1 (W.index_q _ · h) (W.index_q _ · h)

theorem gen_proj (d : Disjoint I J) (h : W.Gen I a) (z : ∀ s ∉ J, ξ s = 0) : Commute a (W.proj ξ t) := by
  have z s (m : s ∈ I) := z s (Finset.disjoint_left.1 d m)
  cases h with
  | mat a => exact let ⟨_, h⟩ := exists_size a; W.mul_proj t (W.mat_morphism _ h).choose_spec.1 (W.mat_q _ _ _) (W.mat_q _ _ _)
  | index h => exact W.index_proj ξ t ⟨_, h⟩
  | gate h => exact W.mul_proj t (W.gate_morphism h).choose_spec.1 (W.gate_q · h (by simp +contextual [z])) (W.gate_q · h (by simp +contextual [z]))
  | proj => exact W.mul_proj t (W.proj_ends ..).choose_spec.1 (W.proj_q _ _ · _) (W.proj_q _ _ · _)

theorem gen_comm (d : Disjoint I J) (h : W.Gen I a) (h' : W.Gen J b) : Commute a b := by
  have l := Finset.disjoint_left.1 d; have r := Finset.disjoint_right.1 d
  exact match h, h' with
  | h, .proj t z => W.gen_proj _ t d h z
  | .proj t z, h => (W.gen_proj _ t d.symm h z).symm
  | .mat _ i, .mat _ j => W.mat_mat _ _ fun e => l i (e ▸ j)
  | .mat a i, .index h => ((W.index_mat _ a h).trans (by rw [h _ (l i)])).symm
  | .index h, .mat a j => (W.index_mat _ a h).trans (by rw [h _ (r j)])
  | .mat a _, .gate h => (W.gate_mat _ a h).symm
  | .gate h, .mat a _ => W.gate_mat _ a h
  | .index i, .gate h => (W.gate_index' h ⟨_, i⟩).symm
  | .gate h, .index j => W.gate_index' h ⟨_, j⟩
  | .gate i, .gate j => by rw [commute_iff_eq, ← W.gate_mul' i j, mul_comm_of_isGate_of_disjoint i j (by simpa), W.gate_mul' j i]
  | .index i, .index j => by
    rw [commute_iff_eq, ← W.index_mul' ⟨_, i⟩ ⟨_, j⟩, (Perm.Disjoint.commute fun s => by grind).eq, W.index_mul' ⟨_, j⟩ ⟨_, i⟩]

def θ : finitary →* ends (Neutral : Class L) where
  toFun σ := ⟨W.index σ * W.gate (bits σ.1), let ⟨_, h⟩ := σ.2
    mul_mem (mor_zero.1 (W.index_morphism h)) (mor_zero.1 (W.gate_morphism (isGate_bits h)))⟩
  map_one' := Subtype.ext (by simp [W.index_one, W.gate_one])
  map_mul' σ τ := Subtype.ext <| by
    obtain ⟨⟨I, a⟩, J, b⟩ := And.intro σ.2 τ.2
    simp only [Subgroup.coe_mul, map_mul, W.index_mul' σ.2 τ.2, W.gate_mul' (isGate_bits a) (isGate_bits b)]
    exact (W.gate_index' (isGate_bits a) τ.2).symm.mul_mul_mul_comm ..

def germ : Germ L where
  gen I := {a | W.Gen I a}
  mono _ _ l _
  | .mat a h => .mat a (l h)
  | .index h => .index fun s m => h s (mt (@l s) m)
  | .gate h => .gate (isGate_mono h l)
  | .proj t h => .proj t fun s m => h s (mt (@l s) m)
  comm := W.gen_comm
  mor
  | .mat a _ => let ⟨_, h⟩ := exists_size a; ⟨_, W.mat_morphism _ h⟩
  | .index h => ⟨_, W.index_morphism h⟩
  | .gate h => ⟨_, W.gate_morphism h⟩
  | .proj .. => ⟨_, mor_zero.2 (W.proj_ends ..)⟩
  θ := W.θ.toHomUnits
  θ_mem h := mul_mem (Subring.subset_closure (Gen.index h)) (Subring.subset_closure (Gen.gate (isGate_bits h)))
  conj {I a} σ h := by
    obtain ⟨J, f⟩ := σ.2
    have g : IsGate ↑J (bits σ.1) := isGate_bits f
    have out {s} (m : s ∉ I.image σ.1) : σ.1.symm s ∉ I := fun h => m (Finset.mem_image.2 ⟨_, h, by simp⟩)
    show ∃ b, W.Gen _ b ∧ SemiconjBy (W.index σ * W.gate (bits σ.1)) a b
    cases h with
    | mat a h => exact ⟨_, .mat a (Finset.mem_image_of_mem _ h), .mul_left (W.index_mat _ a f) (W.gate_mat _ a g)⟩
    | @index τ h =>
      have k s (m : s ∉ I.image σ.1) : (σ.1 * τ * σ.1⁻¹) s = s := by simp [h _ (out m)]
      exact ⟨_, .index k, .mul_left (by rw [SemiconjBy, ← W.index_mul' σ.2 ⟨_, h⟩, ← W.index_mul' ⟨_, k⟩ σ.2]; simp) (W.gate_index' g ⟨_, h⟩)⟩
    | gate h =>
      have k := isGate_conj_bits h σ.1; rw [← Finset.coe_image] at k
      exact ⟨_, .gate k, .mul_left (W.gate_index' k σ.2).symm (by rw [SemiconjBy, ← W.gate_mul' g h, ← W.gate_mul' k g]; simp)⟩
    | @proj ξ t h =>
      exact ⟨_, .proj (ξ := ξ.equivMapDomain σ.1) t fun s m => h _ (out m), .mul_left (W.index_proj _ t σ.2) <|
        W.mul_proj t (W.gate_morphism g).choose_spec.1 (W.move_q · σ⁻¹.2.choose_spec (fun _ => rfl) fun _ => rfl)
          (W.move_q · σ⁻¹.2.choose_spec (fun _ => rfl) fun _ => rfl)⟩

end FirstWorld
end

section
open GaussianFoundations GaussianFoundations.TestsBoundedBy Equiv Filter Finsupp
open scoped Nat
variable {K : Type} [Field K] [NumberField K] {Γ : Rules}

variable (K Γ) in
structure Operators where
  div : Spot K → Γ.𝒟.group
  div_nonneg (p) : 0 ≤ div p
  degree_div (p) : Γ.𝒟.degree (div p) = 1
  div_inf {p q} : p ≠ q → div p ⊓ div q = 0
  site : Site
  mat : Large K →+* Γ.R
  on_mat (a) : Γ.on {site} (mat a)
  mat_congr {a b : Large K} : (∀ᶠ n in atTop, a.1 n = b.1 n) → mat a = mat b
  mor_mat {a : Large K} {D} : SizeLe a.1 D → Γ.mor (mat a) (linearCombination ℝ div D)
  const_swap (s t) : Γ.Const {s, t} (Γ.swap s t)
  swap_swap (s t) : Γ.swap s t * Γ.swap s t = 1
  gate : Perm (Site → Bool) → Γ.R
  gate_one : gate 1 = 1
  gate_mul {I : Finset Site} {γ δ} : IsGate ↑I γ → IsGate ↑I δ → gate (γ * δ) = gate γ * gate δ
  const_gate {I : Finset Site} {γ} : IsGate ↑I γ → Γ.Const I (gate γ)
  e : (Site →₀ ℝ) → ℝ → Γ.R
  const_e (ξ t) : Γ.Const ξ.support (e ξ t)
  comm (ξ η s t) : e ξ s * e η t = e η t * e ξ s
  anti (ξ) {s t} : s ≤ t → e ξ s * e ξ t = e ξ t
  inf (ξ η s t) : e (ξ + η) (s + t) * (e ξ s * e η t) = e ξ s * e η t
  zero {t} : 0 < t → e 0 t = 0
  sup (ξ t) : e (-ξ) (-t) * (1 - e ξ t) = 1 - e ξ t
  smul (ξ t) {c : ℝ} : 0 < c → e (c • ξ) t * e ξ (t / c) = e ξ (t / c) ∧ e ξ (t / c) * e (c • ξ) t = e (c • ξ) t
  gate_e {I : Finset Site} {γ} {ξ : Site →₀ ℝ} (t) : IsGate ↑I γ → (∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) → e ξ t * (gate γ * e ξ t) = gate γ * e ξ t
  move_e {σ : Perm Site} {ξ η : Site →₀ ℝ} (t) : σ ∈ finitary → (∀ s, η (σ s) = ξ s) → e η t * (gate (bits σ) * e ξ t) = gate (bits σ) * e ξ t
  swap_e (a b) (ξ : Site →₀ ℝ) (t) : e (ξ.equivMapDomain (swap a b)) t * (Γ.swap a b * e ξ t) = Γ.swap a b * e ξ t
  swap_gate {I : Finset Site} {γ} (a b) : IsGate ↑I γ → Γ.swap a b * gate γ = gate (bits (swap a b) * γ * (bits (swap a b))⁻¹) * Γ.swap a b
  first : Γ.weight 0 = 1 ∧ ∃ a b, ∃ t > 0, Γ.test 0 = 1 - e (single a 1 + -single b 1) t
  later : ∃ c > 0, ∀ k : ℕ, Γ.weight (k + 1) = c ∧ Γ.test (k + 1) = 1 - e (single site 1) (-√√k) * e (-single site 1) (-√√k)

theorem Operators.hasUnits (O : Operators K Γ) : Γ.HasUnits := fun ι _ _ _ => by
  have ex (n : ℕ) : ∃ E : ι → ι → Matrix (Fin (AnyUnit.N n)) (Fin (AnyUnit.N n)) K, (∀ i j x y, E i j x y = 0 ∨ E i j x y = 1) ∧
      (Fintype.card ι ∣ AnyUnit.N n → ∑ i, E i i = 1 ∧ ∀ i j k l, E i j * E k l = if j = k then E i l else 0) := by
    by_cases l : Fintype.card ι ∣ AnyUnit.N n; swap; exact ⟨0, by simp [l]⟩
    obtain ⟨m, h⟩ := l
    have e : ι × Fin m ≃ Fin (AnyUnit.N n) := Fintype.equivOfCardEq (by simp [h])
    obtain ⟨f, h⟩ : ∃ f : Matrix ι ι K →+* Matrix (Fin (AnyUnit.N n)) (Fin (AnyUnit.N n)) K,
        ∀ a x y, f a x y = if (e.symm x).2 = (e.symm y).2 then a (e.symm x).1 (e.symm y).1 else 0 :=
      ⟨(Matrix.reindexAlgEquiv K K e).toRingHom.comp ((Matrix.blockDiagonalRingHom ι (Fin m) K).comp (Pi.constRingHom _ _)), fun _ _ _ => rfl⟩
    refine ⟨fun i j => f (.single i j 1), fun i j x y => by simp only [h, Matrix.single_apply]; split_ifs <;> simp,
      fun _ => ⟨by rw [← map_sum, Matrix.sum_single_one, map_one], fun i j k l => ?_⟩⟩
    rw [← map_mul]; split <;> simp [*]
  choose E z h using ex
  let F i j : Large K := ⟨(E · i j), .of_zero_one (z · i j)⟩
  refine ⟨fun i j => O.mat (F i j), fun i j => ?_, ?_, fun i j k l => ?_⟩
  · simpa using O.mor_mat (a := F i j) (D := 0) fun v c (l : 0 < c) => .of_forall fun n x y =>
      le_trans (by obtain h | h := z n i j x y <;> simp [F, h]) (Real.one_le_exp (by positivity))
  · rw [← map_sum, ← O.mat.map_one]; exact O.mat_congr ((AnyUnit.dvd (Fintype.card_pos (α := ι))).mono fun n m => by simpa using (h n m).1)
  · rw [← map_mul, ← O.mat.map_zero, ← apply_ite]
    exact O.mat_congr ((AnyUnit.dvd (Fintype.card_pos (α := ι))).mono fun n m => ((h n m).2 i j k l).trans (by split <;> rfl))

variable {L : Lin} [Ranked L] [Complete L] [Degrees L] (W : FirstWorld K L)

theorem exists_apart_charges : ∃ a b, ∃ t > 0, W.q (single a 1 + -single b 1) t ≠ ⊥ := by
  by_contra! h
  have le a b : W.q (single a 1 + -single b 1) ≤ 0 := Flag.le_def.2 fun t => by
    rw [Flag.zero_apply]; split_ifs with l; exacts [le_top, (h a b t (not_le.1 l)).le]
  obtain ⟨a, b, ne⟩ := exists_pair_ne Site
  have z := (le a b).antisymm (by grw [← W.linear.1.add_neg (single a 1 + -single b 1), neg_add_rev, neg_neg, le b a, add_zero])
  obtain ⟨c, p, e⟩ := W.pair_q
  specialize e (single a 1) (single a 1 + -single b 1)
  rw [z, Flag.pair_zero_right, sum_single_index (zero_mul _), Finsupp.add_apply, Finsupp.neg_apply] at e; simp [ne, p.ne] at e

end

end PCurvatureTheory.Hull.AnyWorld
