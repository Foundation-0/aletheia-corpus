import Conjectures.QuadraticTriplicate.Change

/-!
# A two-dimensional change space: pairs of split orbits in a coset
-/

set_option linter.unusedSectionVars false

namespace Conjectures.QuadraticTriplicate

open Finset

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

/-- A basis `z₁, z₂` of a two-dimensional change space together with dual functionals. -/
structure Plane (F : V → W) (J : V →+ V) where
  Z : Submodule (ZMod 2) W
  mem : ∀ x, Rdiff F J x ∈ Z
  z₁ : W
  z₂ : W
  φ₁ : W →+ ZMod 2
  φ₂ : W →+ ZMod 2
  mem_iff : ∀ c, c ∈ Z ↔ c = 0 ∨ c = z₁ ∨ c = z₂ ∨ c = z₁ + z₂
  h11 : φ₁ z₁ = 1
  h12 : φ₁ z₂ = 0
  h21 : φ₂ z₁ = 0
  h22 : φ₂ z₂ = 1

namespace Plane

variable {F : V → W} {J : V →+ V} (P : Plane F J)

lemma z₁_ne : P.z₁ ≠ 0 := fun h => by
  have := P.h11; rw [h, _root_.map_zero] at this; exact zero_ne_one this

lemma z₂_ne : P.z₂ ≠ 0 := fun h => by
  have := P.h22; rw [h, _root_.map_zero] at this; exact zero_ne_one this

lemma z₁_ne_z₂ : P.z₁ ≠ P.z₂ := fun h => by
  have := P.h11; rw [h, P.h12] at this; exact zero_ne_one this

lemma z₃_ne : P.z₁ + P.z₂ ≠ 0 := fun h => P.z₁_ne_z₂ (add_eq_zero_iff_eq'.1 h)

lemma z₃_ne_z₁ : P.z₁ + P.z₂ ≠ P.z₁ := fun h => P.z₂_ne (by
  have := congrArg (P.z₁ + ·) h
  simpa [← add_assoc, add_self] using this)

lemma z₃_ne_z₂ : P.z₁ + P.z₂ ≠ P.z₂ := fun h => P.z₁_ne (by
  have := congrArg (· + P.z₂) h
  simpa [add_assoc, add_self] using this)

/-- The three nonzero elements of the change space. -/
def nz : Finset W := {P.z₁, P.z₂, P.z₁ + P.z₂}

lemma mem_nz (c : W) : c ∈ P.nz ↔ c = P.z₁ ∨ c = P.z₂ ∨ c = P.z₁ + P.z₂ := by simp [nz]

lemma mem_nz_iff (c : W) : c ∈ P.nz ↔ c ∈ P.Z ∧ c ≠ 0 := by
  rw [P.mem_nz, P.mem_iff]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), P.z₁_ne⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), P.z₂_ne⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), P.z₃_ne⟩
  · rintro ⟨h | h, h0⟩
    · exact absurd h h0
    · exact h

lemma sum_nz (f : W → ℕ) : ∑ c ∈ P.nz, f c = f P.z₁ + f P.z₂ + f (P.z₁ + P.z₂) := by
  unfold nz
  rw [sum_insert, sum_pair, add_assoc]
  · exact (P.z₃_ne_z₂).symm
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨P.z₁_ne_z₂, (P.z₃_ne_z₁).symm⟩

lemma eq_zero_of {c : W} (hc : c ∈ P.Z) (h1 : P.φ₁ c = 0) (h2 : P.φ₂ c = 0) : c = 0 := by
  rcases (P.mem_iff c).1 hc with rfl | rfl | rfl | rfl
  · rfl
  · rw [P.h11] at h1; exact absurd h1 one_ne_zero
  · rw [P.h22] at h2; exact absurd h2 one_ne_zero
  · rw [_root_.map_add, P.h11, P.h12, add_zero] at h1; exact absurd h1 one_ne_zero

/-- The first coordinate of the difference map. -/
def g₁ (x : V) : ZMod 2 := P.φ₁ (Rdiff F J x)

/-- The second coordinate of the difference map. -/
def g₂ (x : V) : ZMod 2 := P.φ₂ (Rdiff F J x)

/-- The first coordinate as a form over `F4`. -/
def h₁ (x : V) : F4 := formOf J P.g₁ x

/-- The second coordinate as a form over `F4`. -/
def h₂ (x : V) : F4 := formOf J P.g₂ x

/-- The points whose orbit is not contained in one fibre class. -/
def sp : Finset V := univ.filter fun x => P.h₁ x ≠ 0 ∨ P.h₂ x ≠ 0

lemma mem_sp (x : V) : x ∈ P.sp ↔ P.h₁ x ≠ 0 ∨ P.h₂ x ≠ 0 := by simp [sp]

lemma rdiff_zero_iff (x : V) : Rdiff F J x = 0 ↔ P.g₁ x = 0 ∧ P.g₂ x = 0 := by
  constructor
  · intro h; simp [g₁, g₂, h]
  · rintro ⟨a, b⟩; exact P.eq_zero_of (P.mem x) a b

lemma form_eq_zero (x : V) :
    P.h₁ x = 0 ∧ P.h₂ x = 0 ↔ Rdiff F J x = 0 ∧ Rdiff F J (J x) = 0 := by
  have h : ∀ (g : V → ZMod 2), formOf J g x = 0 ↔ g (J x) = 0 ∧ g x = 0 := by
    intro g
    constructor
    · intro e; exact ⟨congrArg F4.re e, congrArg F4.im e⟩
    · rintro ⟨a, b⟩; simp only [formOf, a, b]; rfl
  rw [h₁, h₂, h, h, P.rdiff_zero_iff, P.rdiff_zero_iff]
  tauto

/-- A point outside `sp` has a constant orbit. -/
lemma orbit_const (hJ : Rot J) {x : V} (hx : x ∉ P.sp) :
    F x = F (J x) ∧ F (J x) = F (J (J x)) := by
  rw [P.mem_sp, not_or, not_not, not_not, P.form_eq_zero] at hx
  obtain ⟨a, b⟩ := hx
  simp only [Rdiff, hJ.cube] at a b
  rw [add_eq_zero_iff_eq'] at a b
  exact ⟨(a.trans b).symm, a⟩

/-- A point with a constant orbit is outside `sp`. -/
lemma notMem_sp (hJ : Rot J) {x : V} (a : F x = F (J x)) (b : F (J x) = F (J (J x))) :
    x ∉ P.sp := by
  rw [P.mem_sp, not_or, not_not, not_not, P.form_eq_zero]
  simp only [Rdiff, hJ.cube]
  rw [add_eq_zero_iff_eq', add_eq_zero_iff_eq']
  exact ⟨b, (a.trans b).symm⟩

/-- Cosets with two values that contain a split orbit. -/
noncomputable def E : Finset (W ⧸ P.Z) :=
  univ.filter fun d => (Td F P.Z d).card = 2 ∧ ∃ x ∈ Pd F P.Z d, x ∈ P.sp

/-- A pair of points representing the two split orbits of a coset. -/
structure IsPair (d : W ⧸ P.Z) (x y : V) : Prop where
  xne : x ≠ 0
  yne : y ≠ 0
  coset : Submodule.Quotient.mk (F x) = d
  coset' : Submodule.Quotient.mk (F y) = d
  jx : F (J x) = F y
  jjx : F (J (J x)) = F y
  jy : F (J y) = F x
  jjy : F (J (J y)) = F x
  ne : F x ≠ F y

lemma exists_pair {m : ℕ} (hF : Triplicate F m) (hJ : Rot J) {d : W ⧸ P.Z} (hd : d ∈ P.E) :
    ∃ x y, P.IsPair d x y := by
  obtain ⟨h2, x₀, hx₀, hsp⟩ := (mem_filter.1 hd).2
  obtain ⟨t₁, t₂, -, ht⟩ := card_eq_two.1 h2
  have m0 := hx₀
  have m1 := hF.rot_mem_Pd hJ P.Z P.mem m0
  have m2 := hF.rot_mem_Pd hJ P.Z P.mem m1
  have val : ∀ z ∈ Pd F P.Z d, F z = t₁ ∨ F z = t₂ := by
    intro z hz
    have := (hF.mem_pts.1 hz).2
    rw [ht] at this; simpa using this
  -- choose the point of the orbit whose value is the less frequent one
  have key : ∃ x ∈ Pd F P.Z d, F (J x) = F (J (J x)) ∧ F x ≠ F (J x) := by
    have nc : ¬ (F x₀ = F (J x₀) ∧ F (J x₀) = F (J (J x₀))) := fun h =>
      P.notMem_sp hJ h.1 h.2 hsp
    by_cases e12 : F (J x₀) = F (J (J x₀))
    · exact ⟨x₀, m0, e12, fun e => nc ⟨e, e12⟩⟩
    by_cases e20 : F (J (J x₀)) = F x₀
    · refine ⟨J x₀, m1, ?_, ?_⟩
      · rw [hJ.cube]; exact e20
      · exact e12
    have e01 : F x₀ = F (J x₀) := by
      rcases val _ m0 with a | a <;> rcases val _ m1 with b | b <;>
        rcases val _ m2 with c | c <;> simp_all
    refine ⟨J (J x₀), m2, ?_, ?_⟩
    · rw [hJ.cube]; exact e01
    · rw [hJ.cube]; exact e20
  obtain ⟨x, hx, hjj, hne⟩ := key
  have xm := hF.mem_pts.1 hx
  have m1 := hF.rot_mem_Pd hJ P.Z P.mem hx
  have m2 := hF.rot_mem_Pd hJ P.Z P.mem m1
  have j0 := (hF.mem_pts.1 m1).1
  have tmem : F (J x) ∈ T F := hF.map_mem_T j0
  have hcard := hF.card_fiber tmem
  have hJJ : J x ≠ J (J x) := fun e => hJ.ne_self j0 e.symm
  obtain ⟨y, hy, hyn⟩ : ∃ y ∈ (univ.erase (0 : V)).filter (fun z => F z = F (J x)),
      y ∉ ({J x, J (J x)} : Finset V) := by
    refine exists_mem_notMem_of_card_lt_card ?_
    rw [hcard, card_pair hJJ]; norm_num
  rw [mem_filter, mem_erase] at hy
  obtain ⟨⟨y0, -⟩, hyv⟩ := hy
  rw [mem_insert, mem_singleton, not_or] at hyn
  have fib : ∀ z, z ≠ 0 → F z = F (J x) → z = J x ∨ z = J (J x) ∨ z = y := by
    intro z z0 hz
    by_contra hc
    rw [not_or, not_or] at hc
    have sub : ({J x, J (J x), y, z} : Finset V)
        ⊆ (univ.erase (0 : V)).filter (fun z => F z = F (J x)) := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rw [mem_filter, mem_erase]
      rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨⟨j0, mem_univ _⟩, rfl⟩
      · exact ⟨⟨(hF.mem_pts.1 m2).1, mem_univ _⟩, hjj.symm⟩
      · exact ⟨⟨y0, mem_univ _⟩, hyv⟩
      · exact ⟨⟨z0, mem_univ _⟩, hz⟩
    have := card_le_card sub
    rw [hcard, card_insert_of_notMem, card_insert_of_notMem, card_pair] at this
    · omega
    · exact Ne.symm hc.2.2
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm hyn.2, Ne.symm hc.2.1⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hJJ, Ne.symm hyn.1, Ne.symm hc.1⟩
  have hyc : Submodule.Quotient.mk (F y) = d := by
    rw [hyv]; exact ((mem_Td F P.Z d _).1 (hF.mem_pts.1 m1).2).2
  have ypd : y ∈ Pd F P.Z d :=
    hF.mem_pts.2 ⟨y0, (mem_Td F P.Z d _).2 ⟨hF.map_mem_T y0, hyc⟩⟩
  have hxy : x ≠ y := fun e => hne ((congrArg F e).trans hyv)
  have hyJx : y ≠ J x := hyn.1
  have other : ∀ z ∈ Pd F P.Z d, F z = F x ∨ F z = F (J x) := by
    intro z hz
    rcases val _ hz with a | a <;> rcases val _ hx with b | b <;>
      rcases val _ m1 with c | c <;> simp_all
  have hJy : ∀ z ∈ Pd F P.Z d, z ≠ J x → z ≠ J (J x) → z ≠ y → F z = F x := by
    intro z hz a b c
    rcases other z hz with h | h
    · exact h
    rcases fib z (hF.mem_pts.1 hz).1 h with e | e | e
    exacts [absurd e a, absurd e b, absurd e c]
  have n1 : J y ≠ J x := fun e => hxy (hJ.injective e).symm
  have n2 : J y ≠ J (J x) := fun e => hyJx (hJ.injective e)
  have n3 : J y ≠ y := hJ.ne_self y0
  have n4 : J (J y) ≠ J x := fun e => by
    have := congrArg J (congrArg J e)
    rw [hJ.cube, hJ.cube] at this
    exact hyn.2 (by rw [← this, hJ.cube])
  have n5 : J (J y) ≠ J (J x) := fun e => hxy (hJ.injective (hJ.injective e)).symm
  have n6 : J (J y) ≠ y := fun e => by
    have := congrArg J e
    rw [hJ.cube] at this
    exact n3 this.symm
  have p1 := hF.rot_mem_Pd hJ P.Z P.mem ypd
  have p2 := hF.rot_mem_Pd hJ P.Z P.mem p1
  refine ⟨x, y, ⟨xm.1, y0, ((mem_Td F P.Z d _).1 xm.2).2, hyc, hyv.symm, ?_, hJy _ p1 n1 n2 n3,
    hJy _ p2 n4 n5 n6, ?_⟩⟩
  · rw [← hjj, hyv]
  · rw [hyv]; exact hne

namespace IsPair

variable {P} {d : W ⧸ P.Z} {x y : V} (p : P.IsPair d x y)
include p

lemma zmem : F x + F y ∈ P.Z := by
  rw [← mk_eq_mk_iff, p.coset, p.coset']

lemma zne : F x + F y ≠ 0 := fun h => p.ne (add_eq_zero_iff_eq'.1 h)

lemma rx : Rdiff F J x = 0 := by rw [Rdiff, p.jx, p.jjx, add_self]

lemma ry : Rdiff F J y = 0 := by rw [Rdiff, p.jy, p.jjy, add_self]

lemma rjx (hJ : Rot J) : Rdiff F J (J x) = F x + F y := by
  rw [Rdiff, hJ.cube, p.jjx, add_comm]

lemma rjy (hJ : Rot J) : Rdiff F J (J y) = F x + F y := by
  rw [Rdiff, hJ.cube, p.jjy]

lemma h₁x (hJ : Rot J) : P.h₁ x = ⟨P.φ₁ (F x + F y), 0⟩ := by
  simp only [h₁, formOf, g₁, p.rjx hJ, p.rx, _root_.map_zero]

lemma h₂x (hJ : Rot J) : P.h₂ x = ⟨P.φ₂ (F x + F y), 0⟩ := by
  simp only [h₂, formOf, g₂, p.rjx hJ, p.rx, _root_.map_zero]

lemma h₁y (hJ : Rot J) : P.h₁ y = P.h₁ x := by
  rw [p.h₁x hJ]; simp only [h₁, formOf, g₁, p.rjy hJ, p.ry, _root_.map_zero]

lemma h₂y (hJ : Rot J) : P.h₂ y = P.h₂ x := by
  rw [p.h₂x hJ]; simp only [h₂, formOf, g₂, p.rjy hJ, p.ry, _root_.map_zero]

lemma nonzero (hJ : Rot J) : P.h₁ x ≠ 0 ∨ P.h₂ x ≠ 0 := by
  by_contra h
  rw [not_or, not_not, not_not, p.h₁x hJ, p.h₂x hJ] at h
  exact p.zne (P.eq_zero_of p.zmem (congrArg F4.re h.1) (congrArg F4.re h.2))

/-- The three orbit translates all have the same difference of values. -/
lemma diff :
    F (J x) + F (J y) = F x + F y ∧ F (J (J x)) + F (J (J y)) = F x + F y := by
  rw [p.jx, p.jy, p.jjx, p.jjy, add_comm]; exact ⟨rfl, rfl⟩

/-- The points `x + J y` and `x + J (J y)` are split. -/
lemma split {m : ℕ} (hF : Triplicate F m) (hJ : Rot J) :
    x + J y ∈ P.sp ∧ x + J (J y) ∈ P.sp := by
  have not_line : y ≠ x ∧ y ≠ J x ∧ y ≠ J (J x) := by
    refine ⟨fun e => p.ne (by rw [e]), fun e => ?_, fun e => ?_⟩
    · have h1 : F (J y) = F y := (congrArg (fun z => F (J z)) e).trans p.jjx
      exact p.ne (p.jy.symm.trans h1)
    · have h1 : F (J (J y)) = F y :=
        (congrArg (fun z => F (J (J z))) e).trans (by rw [hJ.cube (J x)]; exact p.jx)
      exact p.ne (p.jjy.symm.trans h1)
  -- equal values with an unsplit difference lie on one orbit
  have line : ∀ b : V, b ≠ x → F x = F b → x + b ∉ P.sp → b = J x ∨ b = J (J x) := by
    intro b hb hv hns
    set w := x + b with hw
    have w0 : w ≠ 0 := fun e => hb (add_eq_zero_iff_eq'.1 e).symm
    obtain ⟨c1, c2⟩ := P.orbit_const hJ hns
    have hs : J w + J (J w) = w := by
      rw [hJ.sq w, ← add_assoc, add_comm (J w) w, add_add_self_right]
    have hpol : polar F w (x + J w) = 0 := by
      have e1 : F (J w + w) = F (J (J w)) := by
        congr 1
        rw [hJ.sq w, add_comm]
      have e2 : F (x + w) = F x := by
        rw [hw, ← add_assoc, add_self, zero_add, hv]
      have a1 : polar F w x = F w := by
        rw [polar_comm]; unfold polar
        rw [e2]
        rw [add_self, zero_add]
      have a2 : polar F w (J w) = F w := by
        rw [polar_comm]; unfold polar
        rw [e1, ← c2, add_self, zero_add]
      rw [hF.polar_add_right, a1, a2, add_self]
    rcases hF.apn w0 hpol with h | h
    · rw [add_eq_zero_iff_eq'] at h
      left
      have hbx : b = x + w := by rw [hw, ← add_assoc, add_self, zero_add]
      rw [hbx, h, hJ.sq w, add_comm]
    · have hx' : x = w + J w := by
        calc x = x + J w + J w := (add_add_self_right _ _).symm
          _ = w + J w := by rw [h]
      have hx'' : x = J (J w) := by rw [hx', hJ.sq w]
      have hbx : b = x + w := by rw [hw, ← add_assoc, add_self, zero_add]
      have hb' : b = J w := by
        rw [hbx]
        nth_rewrite 1 [hx']
        rw [add_comm w, add_add_self_right]
      right
      rw [hb', hx'', hJ.cube]
  have notsp : ∀ b : V, b ≠ x → F x = F b → b ≠ J x → b ≠ J (J x) → x + b ∈ P.sp := by
    intro b h1 h2 h3 h4
    by_contra hc
    rcases line b h1 h2 hc with h | h
    exacts [h3 h, h4 h]
  obtain ⟨n0, n1, n2⟩ := not_line
  have inj := hJ.injective
  have cube := hJ.cube
  constructor
  · refine notsp (J y) (fun e => ?_) p.jy.symm (fun e => n0 (inj e)) (fun e => n1 (inj e))
    apply n2
    have := congrArg J (congrArg J e)
    rwa [cube] at this
  · refine notsp (J (J y)) (fun e => ?_) p.jjy.symm (fun e => ?_) (fun e => n0 (inj (inj e)))
    · apply n1
      have := congrArg J e
      rwa [cube] at this
    · exact n2 (by
        have h := congrArg J (congrArg J (inj e))
        rwa [cube] at h)

end IsPair

/-- Two pairs of inputs with the same sum and the same difference of values agree. -/
lemma apn_pair {m : ℕ} (hF : Triplicate F m) {a b w : V} (hw : w ≠ 0)
    (h : F a + F (a + w) = F b + F (b + w)) : b = a ∨ b = a + w := by
  have e : ∀ c, F c + F (c + w) = F w + polar F w c := by
    intro c
    rw [hF.map_add c w, polar_comm F c w]
    have : F c + (F c + F w + polar F w c) = (F c + F c) + (F w + polar F w c) := by abel
    rw [this, add_self, zero_add]
  rw [e, e, add_right_inj] at h
  have : polar F w (a + b) = 0 := by
    rw [hF.polar_add_right, h, add_self]
  rcases hF.apn hw this with h' | h'
  · exact Or.inl (add_eq_zero_iff_eq'.1 h').symm
  · right; rw [← h', ← add_assoc, add_self, zero_add]

/-- A pair is determined, up to the action of `J`, by its sum and difference of values. -/
lemma pair_inj {m : ℕ} (hF : Triplicate F m) (hJ : Rot J) {d d' : W ⧸ P.Z} {x y x' y' : V}
    (p : P.IsPair d x y) (p' : P.IsPair d' x' y') (k : ℕ)
    (hu : x + y = J^[k] (x' + y')) (hz : F x + F y = F x' + F y') : d = d' := by
  have hmap : ∀ a b : V, J^[k] (a + b) = J^[k] a + J^[k] b := by
    intro a b
    exact iterate_map_add J k a b
  have hdiff : ∀ n, F (J^[n] x') + F (J^[n] y') = F x' + F y' := by
    have h3 : ∀ n, F (J^[n] x') + F (J^[n] y') = F x' + F y' ∧
        F (J (J^[n] x')) + F (J (J^[n] y')) = F x' + F y' ∧
        F (J (J (J^[n] x'))) + F (J (J (J^[n] y'))) = F x' + F y' := by
      intro n
      induction n with
      | zero =>
        exact ⟨rfl, p'.diff.1, p'.diff.2⟩
      | succ n ih =>
        simp only [Function.iterate_succ_apply']
        exact ⟨ih.2.1, ih.2.2, by simp only [hJ.cube]; exact ih.1⟩
    exact fun n => (h3 n).1
  have hcoset : ∀ n, Submodule.Quotient.mk (F (J^[n] x')) = d' ∧
      Submodule.Quotient.mk (F (J^[n] y')) = d' := by
    intro n
    induction n with
    | zero => exact ⟨p'.coset, p'.coset'⟩
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      rw [hF.mk_F_rot hJ P.Z P.mem, hF.mk_F_rot hJ P.Z P.mem]
      exact ih
  have u0 : x + y ≠ 0 := fun h => p.ne (by rw [add_eq_zero_iff_eq'.1 h])
  have hy : x + (x + y) = y := by rw [← add_assoc, add_self, zero_add]
  have hy' : J^[k] x' + (x + y) = J^[k] y' := by
    rw [hu, hmap, ← add_assoc, add_self, zero_add]
  have h : F x + F (x + (x + y)) = F (J^[k] x') + F (J^[k] x' + (x + y)) := by
    rw [hy, hy', hdiff, hz]
  rcases apn_pair hF u0 h with e | e
  · rw [← p.coset, ← e]; exact (hcoset k).1
  · rw [hy] at e
    rw [← p.coset', ← e]; exact (hcoset k).1

/-- The number of split points is controlled by the image parameters. -/
lemma two_card_sp {m : ℕ} (hF : Triplicate F m) (hJ : Rot J) :
    2 * P.sp.card
      = ∑ d : W ⧸ P.Z, 2 * ((Pd F P.Z d).filter fun x => x ∈ P.sp).card := by
  rw [← Finset.mul_sum]
  congr 1
  have h0 : (0 : V) ∉ P.sp := by
    refine P.notMem_sp hJ ?_ ?_ <;> simp
  have h1 : P.sp.card = ∑ x : V, if x ∈ P.sp then 1 else 0 := by
    rw [← Finset.card_filter, filter_univ_mem]
  rw [h1, hF.sum_cosets P.Z _ (ite_eq_right h0)]
  exact Finset.sum_congr rfl fun d _ => (Finset.card_filter _ _).symm

lemma sum_Ic_nz {m : ℕ} (hF : Triplicate F m) :
    ∑ c ∈ P.nz, Ic F c
      = ∑ d : W ⧸ P.Z, (Td F P.Z d).card * ((Td F P.Z d).card - 1) := by
  rw [hF.sum_Ic P.Z P.nz (fun c hc => ((P.mem_nz_iff c).1 hc).1) (fun t t' => t ≠ t')]
  · refine Finset.sum_congr rfl fun d _ => ?_
    have : ((Td F P.Z d ×ˢ Td F P.Z d).filter fun p => p.1 ≠ p.2) = (Td F P.Z d).offDiag := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_offDiag, and_assoc]
    rw [this, offDiag_card, Nat.mul_sub_one]
  · intro t t' h
    rw [P.mem_nz_iff]
    refine ⟨fun a e => a.2 (by rw [e, add_self]), fun a => ⟨h, fun e => a ?_⟩⟩
    exact add_eq_zero_iff_eq'.1 e

lemma coset_sp_le {m : ℕ} (hF : Triplicate F m) (hJ : Rot J) (d : W ⧸ P.Z) :
    2 * ((Pd F P.Z d).filter fun x => x ∈ P.sp).card
      ≤ 3 * ((Td F P.Z d).card * ((Td F P.Z d).card - 1)) + if d ∈ P.E then 6 else 0 := by
  set r := (Td F P.Z d).card with hr
  have hle : ((Pd F P.Z d).filter fun x => x ∈ P.sp).card ≤ 3 * r := by
    rw [hr, ← hF.card_Pd]; exact card_filter_le _ _
  rcases lt_or_ge r 2 with h | h
  · have : ((Pd F P.Z d).filter fun x => x ∈ P.sp) = ∅ := by
      rw [filter_eq_empty_iff]
      intro x hx
      have m1 := hF.rot_mem_Pd hJ P.Z P.mem hx
      have m2 := hF.rot_mem_Pd hJ P.Z P.mem m1
      have uniq := card_le_one.1 (show (Td F P.Z d).card ≤ 1 by omega)
      have a := (hF.mem_pts.1 hx).2
      have b := (hF.mem_pts.1 m1).2
      have c := (hF.mem_pts.1 m2).2
      exact P.notMem_sp hJ (uniq _ a _ b) (uniq _ b _ c)
    rw [this]; simp
  rcases h.lt_or_eq with h | h
  · have h1 : 2 ≤ r - 1 := by omega
    have : r * 2 ≤ r * (r - 1) := Nat.mul_le_mul_left r h1
    omega
  · rw [← h]
    by_cases hd : d ∈ P.E
    · rw [ite_eq_left hd]; omega
    · have : ((Pd F P.Z d).filter fun x => x ∈ P.sp) = ∅ := by
        rw [filter_eq_empty_iff]
        intro x hx hs
        exact hd (mem_filter.2 ⟨mem_univ _, by rw [← hr, ← h], x, hx, hs⟩)
      rw [this]; simp

lemma sum_bound {m : ℕ} (hF : Triplicate F m) :
    ∑ d : W ⧸ P.Z, (3 * ((Td F P.Z d).card * ((Td F P.Z d).card - 1))
        + if d ∈ P.E then 6 else 0)
      = 3 * ∑ c ∈ P.nz, Ic F c + 6 * P.E.card := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← P.sum_Ic_nz hF, Finset.sum_ite_mem,
    univ_inter, Finset.sum_const, smul_eq_mul, mul_comm P.E.card]

/-- The basic inequality between split points, image parameters and exceptional cosets. -/
lemma two_sp_le {m : ℕ} (hF : Triplicate F m) (hJ : Rot J) :
    2 * P.sp.card ≤ 3 * ∑ c ∈ P.nz, Ic F c + 6 * P.E.card := by
  rw [P.two_card_sp hF hJ, ← P.sum_bound hF]
  exact Finset.sum_le_sum fun d _ => P.coset_sp_le hF hJ d

lemma eight_sum_Ic_le {m : ℕ} (hF : Triplicate F m) :
    8 * ∑ c ∈ P.nz, Ic F c ≤ 3 * 4 ^ m := by
  rw [P.sum_nz]
  have a := hF.eight_Ic_le P.z₁_ne
  have b := hF.eight_Ic_le P.z₂_ne
  have c := hF.eight_Ic_le P.z₃_ne
  omega

end Plane

end Conjectures.QuadraticTriplicate
