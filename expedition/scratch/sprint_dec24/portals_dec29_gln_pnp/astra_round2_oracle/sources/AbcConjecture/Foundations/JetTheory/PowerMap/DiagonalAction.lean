module

public import AbcConjecture.Foundations.JetTheory.Bands.FinitaryGroup

@[expose] public section

noncomputable section
namespace AbcFoundations.JetTheory.PowerMap
variable {p : ℕ} [Fact p.Prime] {L : Type} {ι ι' : ℕ ↪ ℕ}

theorem vec_ext {V : Type} [AddCommGroup V] [Module (ZMod p) V] {f g : Vec p →ₗ[ZMod p] V}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g := Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

theorem extendForm_basis_of_notMem (φ : Form p) {n : ℕ} (h : n ∉ Set.range ι) : upF ι φ (e p n) = 0 := by
  have : Finsupp.lcomapDomain (M := ZMod p) (R := ZMod p) ι ι.injective (e p n) = 0 := by
    ext m
    exact Finsupp.single_eq_of_ne fun e => h ⟨m, e⟩
  rw [upF, LinearMap.comp_apply, this, map_zero]

theorem extendForm_extendVec_of_disjoint (h : Disjoint (Set.range ι) (Set.range ι')) (φ : Form p) (v : Vec p) :
    upF ι φ (upV ι' v) = 0 :=
  LinearMap.congr_fun (f := upF ι φ ∘ₗ upV ι') (g := 0) (vec_ext fun n => by
    rw [LinearMap.comp_apply, up_e]
    exact extendForm_basis_of_notMem φ (Set.disjoint_right.1 h ⟨n, rfl⟩)) v

theorem up_ne_zero {v : Vec p} (h : v ≠ 0) : upV ι v ≠ 0 := fun e => h (up_injective ι (e.trans (map_zero _).symm))

theorem fix_up {g : FinitaryGL p} (h : ∀ n, g.1 (e p (ι n)) = e p (ι n)) (v : Vec p) : g.1 (upV ι v) = upV ι v :=
  LinearMap.congr_fun (f := g.1.toLinearMap ∘ₗ upV ι) (g := upV ι) (vec_ext fun n => by simpa using h n) v

def IsDiag (t : L → ℕ ↪ ℕ) (s : Finset L) (δ : FinitaryGL p →* FinitaryGL p) : Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (upV (t l) v) = upV (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n

abbrev Apart (t : L → ℕ ↪ ℕ) : Prop := Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))

theorem exists_diag {t : L → ℕ ↪ ℕ} (ht : Apart t) (s : Finset L) : ∃ δ : FinitaryGL p →* FinitaryGL p, IsDiag t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g => ⟨by simp, fun _ _ => rfl⟩⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ⟩ := ih
    have ne : ∀ l ∈ s, a ≠ l := fun l hl e => ha (e ▸ hl)
    have new : ∀ g v, (δ g).1 (upV (t a) v) = upV (t a) v := fun g => fix_up fun n =>
      (hδ g).2 _ fun l hl => Set.disjoint_left.1 (ht (ne l hl)) ⟨n, rfl⟩
    have old : ∀ g, ∀ l ∈ s, ∀ v, (reidx p (t a) g).1 (upV (t l) v) = upV (t l) v := fun g l hl => fix_up fun n =>
      reidx_e _ g (Set.disjoint_right.1 (ht (ne l hl)) ⟨n, rfl⟩)
    have comm : ∀ g h, Commute (reidx p (t a) g) (δ h) := fun g h =>
      Subtype.ext (LinearEquiv.toLinearMap_injective (vec_ext fun n => by
        change (reidx p (t a) g).1 ((δ h).1 _) = (δ h).1 ((reidx p (t a) g).1 _)
        by_cases h₁ : n ∈ Set.range (t a)
        · obtain ⟨m, rfl⟩ := h₁
          rw [← up_e, new, reidx_up, new]
        by_cases h₂ : ∃ l ∈ s, n ∈ Set.range (t l)
        · obtain ⟨l, hl, m, rfl⟩ := h₂
          rw [← up_e, (hδ h).1 l hl, old g l hl, old g l hl, (hδ h).1 l hl]
        · have := (hδ h).2 n (by simpa using h₂)
          rw [this, reidx_e _ g h₁, this]))
    refine ⟨MonoidHom.mk' (fun g => reidx p (t a) g * δ g) fun g h => ?_, fun g => ⟨fun l hl v => ?_, fun n hn => ?_⟩⟩
    · rw [map_mul, map_mul, (comm h g).mul_mul_mul_comm]
    · change (reidx p (t a) g).1 ((δ g).1 _) = _
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [new, reidx_up]
      · rw [(hδ g).1 l hl, old g l hl]
    · change (reidx p (t a) g).1 ((δ g).1 _) = _
      rw [(hδ g).2 n fun l hl => hn l (Finset.mem_insert_of_mem hl), reidx_e _ g (hn a (Finset.mem_insert_self a s))]

theorem IsDiag.coact [Fintype L] {t : L → ℕ ↪ ℕ} (ht : Apart t) {δ : FinitaryGL p →* FinitaryGL p} (h : IsDiag t Finset.univ δ)
    (g : FinitaryGL p) (l : L) (φ : Form p) : coact (δ g) (upF (t l) φ) = upF (t l) (coact g φ) := vec_ext fun n => by
  have inv : ∀ v, (δ g).1.symm v = (δ g⁻¹).1 v := fun v => by rw [map_inv]; rfl
  change upF (t l) φ ((δ g).1.symm _) = _
  rw [inv]
  by_cases h₁ : ∃ l', n ∈ Set.range (t l')
  · obtain ⟨l', m, rfl⟩ := h₁
    rw [← up_e, (h g⁻¹).1 l' (Finset.mem_univ _)]
    rcases eq_or_ne l l' with rfl | ne
    · rw [extendForm_extendVec, extendForm_extendVec]; rfl
    · rw [extendForm_extendVec_of_disjoint (ht ne), extendForm_extendVec_of_disjoint (ht ne)]
  · rw [(h g⁻¹).2 n fun l' _ h' => h₁ ⟨l', h'⟩, extendForm_basis_of_notMem _ fun h' => h₁ ⟨l, h'⟩,
      extendForm_basis_of_notMem _ fun h' => h₁ ⟨l, h'⟩]

end AbcFoundations.JetTheory.PowerMap
