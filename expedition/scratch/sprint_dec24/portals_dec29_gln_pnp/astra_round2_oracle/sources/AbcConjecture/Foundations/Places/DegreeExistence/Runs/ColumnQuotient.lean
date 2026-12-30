module

public import AbcConjecture.Foundations.HadamardValuedLattices

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace DegreeRuns
universe u

section Act
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ : Type}

theorem act_apply [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : act W t x k = ∑ i, t k i • x i := rfl

theorem act_mul [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    act W (s * t) x = act W s (act W t x) := by
  funext m
  simp only [act_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem act_one [Fintype ι] [DecidableEq ι] (x : ι → W) : act W (1 : Matrix ι ι R) x = x := by
  funext i
  simp [act_apply, Matrix.one_apply]

theorem act_add [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : act W (s + t) x = act W s x + act W t x := by
  funext k
  simp [act_apply, add_smul, Finset.sum_add_distrib]

theorem act_zero [Fintype ι] (x : ι → W) : act W (0 : Matrix κ ι R) x = 0 := by
  funext k
  simp [act_apply]

end Act

def columnMatrix₂ {R ι : Type} (v : ι → R) : Matrix ι Unit R := fun i _ => v i

theorem mul_columnMatrix {R ι κ : Type} [CommRing R] [Fintype ι] (t : Matrix κ ι R) (v : ι → R) :
    t * columnMatrix₂ v = columnMatrix₂ (t.mulVec v) := rfl

section Sub
variable {R : Type} [CommRing R] {M : PP.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem sub_ext {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem mem_sup {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x :=
  Submodule.mem_sup
theorem mem_comap {t : Matrix κ ι R} {B : M.Sub κ} {x : ι → M.W} :
    x ∈ (B.comap t).1 ↔ act M.W t x ∈ B.1 := Iff.rfl
theorem mem_pow {U : M.Sub Unit} {x : ι → M.W} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ => x i) ∈ U.1 := by
  simp only [PP.Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

theorem top_pow : (⊤ : M.Sub Unit).pow ι = ⊤ := top_le_iff.1 fun _ _ => mem_pow.2 fun _ => trivial

theorem map_map (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) := by
  refine sub_ext fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, act_mul s t x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (act_mul s t x).symm⟩

theorem map_one [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := by
  refine sub_ext fun z => ⟨?_, fun hz => ⟨z, hz, act_one z⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [act_one]

theorem comap_one [DecidableEq ι] (A : M.Sub ι) : A.comap (1 : Matrix ι ι R) = A :=
  sub_ext fun z => by rw [mem_comap, act_one]

theorem comap_top (t : Matrix κ ι R) : (⊤ : M.Sub κ).comap t = ⊤ := top_le_iff.1 fun _ _ => trivial

theorem act_mem_pow {U : M.Sub Unit} (t : Matrix κ ι R) {x : ι → M.W} (hx : x ∈ (U.pow ι).1) :
    act M.W t x ∈ (U.pow κ).1 := by
  refine mem_pow.2 fun k => ?_
  have : (fun _ : Unit => act M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext _
    simp [act_apply]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (mem_pow.1 hx i)

theorem mem_pow_unit {U : M.Sub Unit} {x : Unit → M.W} : x ∈ (U.pow Unit).1 ↔ x ∈ U.1 :=
  mem_pow.trans ⟨fun h => h (), fun h _ => h⟩

theorem col_mem_pow {U : M.Sub Unit} (v : ι → R) {x : Unit → M.W} (hx : x ∈ U.1) :
    act M.W (columnMatrix₂ v) x ∈ (U.pow ι).1 := act_mem_pow _ (mem_pow_unit.2 hx)

end Sub

structure Split {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : Matrix κ ι R) (r : Matrix ι κ R) (c : ι → R) (d : Matrix Unit ι R) : Prop where
  sect : s * r = 1
  kills : s * columnMatrix₂ c = 0
  whole : r * s + columnMatrix₂ c * d = 1

namespace Split
variable {R : Type} [CommRing R] {M : PP.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem cast {R' : Type} [CommRing R'] (f : R →+* R') (h : Split s r c d) :
    Split (s.map f) (r.map f) (fun i => f (c i)) (d.map f) where
  sect := by rw [← Matrix.map_mul, h.sect, Matrix.map_one _ f.map_zero f.map_one]
  kills := by
    have : columnMatrix₂ (fun i => f (c i)) = (columnMatrix₂ c).map f := rfl
    rw [this, ← Matrix.map_mul, h.kills, Matrix.map_zero _ f.map_zero]
  whole := by
    have : columnMatrix₂ (fun i => f (c i)) = (columnMatrix₂ c).map f := rfl
    rw [this, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ f.map_add, h.whole,
      Matrix.map_one _ f.map_zero f.map_one]

theorem act_sect (h : Split s r c d) (y : κ → M.W) : act M.W s (act M.W r y) = y := by
  rw [← act_mul, h.sect, act_one]

theorem act_kills (h : Split s r c d) (z : Unit → M.W) : act M.W s (act M.W (columnMatrix₂ c) z) = 0 := by
  rw [← act_mul, h.kills, act_zero]

theorem eq_col (h : Split s r c d) {x : ι → M.W} (hx : act M.W s x = 0) :
    act M.W (columnMatrix₂ c) (act M.W d x) = x := by
  have := act_add (r * s) (columnMatrix₂ c * d) x
  rw [h.whole, act_one, act_mul, act_mul, hx, map_zero, zero_add] at this
  exact this.symm

variable (U : M.Sub Unit)

theorem map_comap (h : Split s r c d) {Y : M.Sub κ} (hY : Y ≤ U.pow κ) : (U.pow ι ⊓ Y.comap s).map s = Y := by
  refine sub_ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx.2
  · refine ⟨act M.W r y, ⟨act_mem_pow r (hY hy), ?_⟩, h.act_sect y⟩
    exact mem_comap.2 ((h.act_sect y).symm ▸ hy)

theorem comap_sup_col (h : Split s r c d) (B : M.Sub κ) (u : κ → R) :
    U.pow ι ⊓ (B ⊔ U.col u).comap s = (U.pow ι ⊓ B.comap s) ⊔ U.col (r.mulVec u) := by
  have hs : ∀ z, act M.W s (act M.W (columnMatrix₂ (r.mulVec u)) z) = act M.W (columnMatrix₂ u) z := fun z => by
    rw [← mul_columnMatrix, act_mul, h.act_sect]
  refine sub_ext fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, hx'⟩
    obtain ⟨b, hb, _, ⟨z, hz, rfl⟩, hsum⟩ := mem_sup.1 (mem_comap.1 hx')
    refine mem_sup.2 ⟨x - act M.W (columnMatrix₂ (r.mulVec u)) z, ⟨?_, ?_⟩, _, ⟨z, hz, rfl⟩, sub_add_cancel _ _⟩
    · exact Submodule.sub_mem _ hx (col_mem_pow _ hz)
    · change act M.W s _ ∈ B.1
      rw [map_sub, hs, ← hsum]
      exact (add_sub_cancel_right b _).symm ▸ hb
  · obtain ⟨y, ⟨hy, hy'⟩, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_sup.1 hx
    refine ⟨Submodule.add_mem _ hy (col_mem_pow _ hz), ?_⟩
    change act M.W s _ ∈ (B ⊔ U.col u).1
    rw [map_add]
    exact mem_sup.2 ⟨_, hy', _, ⟨z, hz, (hs z).symm⟩, rfl⟩

theorem comap_map (h : Split s r c d) {Z : M.Sub ι} (hZ : Z ≤ U.pow ι) :
    U.pow ι ⊓ (Z.map s).comap s = Z ⊔ U.col c := by
  refine sub_ext fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, z, hz, hsz⟩
    have hker : act M.W s (x - z) = 0 := by rw [map_sub, hsz, sub_self]
    have hd : act M.W d (x - z) ∈ U.1 := mem_pow_unit.1 (act_mem_pow d (Submodule.sub_mem _ hx (hZ hz)))
    exact mem_sup.2 ⟨z, hz, x - z, ⟨_, hd, h.eq_col hker⟩, add_sub_cancel _ _⟩
  · obtain ⟨z, hz, _, ⟨w, hw, rfl⟩, rfl⟩ := mem_sup.1 hx
    refine ⟨Submodule.add_mem _ (hZ hz) (col_mem_pow _ hw), z, hz, ?_⟩
    have := h.act_kills (M := M) w
    rw [map_add]
    exact (add_zero _).symm.trans (congrArg _ this.symm)

end Split

section Rel
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem rel_sup (M : PreLen.{u} R) (A B : M.toPP.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  have := M.rel_map (1 : Matrix ι ι R) A B
  rwa [map_one, comap_one] at this

theorem Split.rel_comap (h : Split s r c d) (M : PreLen.{u} R) (U : M.toPP.Sub Unit) {Y : M.toPP.Sub κ}
    (hY : Y ≤ U.pow κ) (B : M.toPP.Sub κ) :
    M.rel (U.pow ι ⊓ Y.comap s) (U.pow ι ⊓ B.comap s) = M.rel Y B := by
  have h1 := M.rel_map s (U.pow ι ⊓ Y.comap s) B
  rw [h.map_comap U hY, rel_sup] at h1
  rw [h1, ← M.rel_inf, ← M.rel_inf _ (B.comap s), ← inf_inf_distrib_left, inf_assoc]

theorem Split.length_comap₃ (h : Split s r c d) (M : FiniteLengthSystem.{u} R) (hc : Fintype.card ι = Fintype.card κ + 1)
    (T : M.Sub κ) : FiniteLengthSystem.lg (M := M) (T.comap s) = FiniteLengthSystem.lg T + M.mass := by
  have key : ∀ T : M.Sub κ, FiniteLengthSystem.lg (M := M) (T.comap s) =
      FiniteLengthSystem.lg T + FiniteLengthSystem.lg (M := M) (PP.Sub.comap s (⊥ : M.Sub κ)) := fun T => by
    have hmap := h.map_comap (⊤ : M.Sub Unit) (Y := T) (le_top.trans top_pow.ge)
    rw [top_pow, top_inf_eq] at hmap
    have hker : T.comap s ⊓ PP.Sub.comap s ⊥ = PP.Sub.comap s ⊥ :=
      inf_eq_right.2 fun x hx => (bot_le : ⊥ ≤ T) hx
    rw [FiniteLengthSystem.length_eq_map_add_ker s (T.comap s), hmap, hker]
  have htop := key ⊤
  rw [comap_top, FiniteLengthSystem.length_top_eq, FiniteLengthSystem.length_top_eq, hc] at htop
  rw [key T]
  push_cast at htop
  linarith

end Rel

end DegreeRuns
end AbcFoundations
