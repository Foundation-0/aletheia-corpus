import Mathlib

namespace PCurvatureTheory.Stepanov
open Module Submodule

variable {R P : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CommRing P] [Algebra R P]

section
variable {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

theorem rank_nullity {V : Submodule R A} (hV : V.FG) (g : V →ₗ[R] B) :
    finrank R (LinearMap.range g) + finrank R ((LinearMap.ker g).map V.subtype) = finrank R V := by
  have := Module.Finite.iff_fg.2 hV
  rw [finrank_map_subtype_eq, ← g.quotKerEquivRange.finrank_eq, finrank_quotient_add_finrank]

theorem rank_mod {V : Submodule R A} (hV : V.FG) (J : Submodule R A) :
    finrank R (V.map J.mkQ) + finrank R ↥(V ⊓ J) = finrank R V := by
  have := rank_nullity hV (J.mkQ ∘ₗ V.subtype)
  rwa [LinearMap.range_comp, range_subtype, LinearMap.ker_comp, ker_mkQ, map_comap_subtype] at this

theorem rank_le {V N : Submodule R A} (hV : V.FG) (h : N ≤ V) : finrank R N ≤ finrank R V :=
  have := Module.Finite.iff_fg.2 hV
  finrank_mono h

theorem rank_lt {V N : Submodule R A} (hV : V.FG) (h : N ≤ V) {a : A} (ha : a ∈ V) (hc : ∀ c : R, c • a ∈ N → c = 0) :
    finrank R N < finrank R V := by
  have e := rank_mod hV N
  rw [inf_eq_right.2 h] at e
  have := Module.Finite.iff_fg.2 (hV.map N.mkQ)
  have : finrank R (V.map N.mkQ) ≠ 0 := fun h0 => by
    obtain ⟨c, h1, h2⟩ := Module.finrank_eq_zero_iff.1 h0 ⟨_, a, ha, rfl⟩
    exact h1 (hc c ((Quotient.mk_eq_zero N).1 (congrArg Subtype.val h2)))
  omega

theorem exists_jets (D : A →+ A) (hD : ∀ c : R, ∃ c' : R, ∀ f, D (c • f) = c' • f + c • D f) {V : Submodule R A} (hV : V.FG)
    (hs : Set.MapsTo D V V) (J : Submodule R A) (M : ℕ) :
    ∃ N ≤ V, finrank R V ≤ finrank R N + M * finrank R (V.map J.mkQ) ∧ ∀ f ∈ N, ∀ i < M, D^[i] f ∈ J := by
  have lin (M : ℕ) : ∀ (c : R) f, (∀ i < M, D^[i] f ∈ J) → J.mkQ (D^[M] (c • f)) = c • J.mkQ (D^[M] f) := by
    induction M with
    | zero => simp
    | succ M ih =>
      intro c f hf
      obtain ⟨c', hc⟩ := hD c
      have : J.mkQ (D^[M] f) = 0 := (Quotient.mk_eq_zero J).2 (hf M (by omega))
      rw [Function.iterate_succ_apply, hc, iterate_map_add, map_add, ih c' f fun i hi => hf i (by omega),
        ih c (D f) fun i hi => hf (i + 1) (by omega), this, smul_zero, zero_add]
      rfl
  induction M with
  | zero => exact ⟨V, le_rfl, by simp, by simp⟩
  | succ M ih =>
    obtain ⟨N, hN, hr, hJ⟩ := ih
    let g : N →ₗ[R] A ⧸ J := ⟨⟨fun f => J.mkQ (D^[M] f), fun a b => by simp [iterate_map_add]⟩, fun c f => lin M c f (hJ f f.2)⟩
    refine ⟨(LinearMap.ker g).map N.subtype, (map_subtype_le _ _).trans hN, ?_, ?_⟩
    · have := rank_nullity (hV.of_le hN) g
      have := rank_le (N := LinearMap.range g) (hV.map J.mkQ) (by rintro _ ⟨f, rfl⟩; exact ⟨_, hs.iterate M (hN f.2), rfl⟩)
      linarith
    · rintro _ ⟨f, hf, rfl⟩ i hi
      obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
      · exact hJ f f.2 i hi
      · exact (Quotient.mk_eq_zero J).1 hf

end

variable (R) in
def stable (D : P →+ P) (hD : ∀ a b, D (a * b) = a * D b + D a * b) (hR : ∀ c, ∃ c', D (algebraMap R P c) = algebraMap R P c') :
    Submonoid (Submodule R P) where
  carrier := {V | V.FG ∧ Set.MapsTo D V V}
  one_mem' := ⟨one_eq_span (R := R) (A := P) ▸ fg_span_singleton _, fun a ha => by
    obtain ⟨c, rfl⟩ := mem_one.1 ha
    exact mem_one.2 ((hR c).imp fun _ => Eq.symm)⟩
  mul_mem' {U V} hU hV := ⟨hU.1.mul hV.1, fun a ha => Submodule.mul_induction_on (C := fun a => D a ∈ U * V) ha
    (fun a ha b hb => hD a b ▸ add_mem (mul_mem_mul ha (hV.2 hb)) (mul_mem_mul (hU.2 ha) hb))
    fun a b ha hb => map_add D a b ▸ add_mem ha hb⟩

omit [IsDomain R] [IsNoetherianRing R] in
theorem span_mem_stable {D : P →+ P} {hD hR} {s : Set P} (hs : s.Finite) (h : ∀ a ∈ s, D a ∈ span R s) :
    span R s ∈ stable R D hD hR := by
  refine ⟨fg_span hs, fun a ha => ?_⟩
  change D a ∈ span R s
  induction ha using span_induction with
  | mem a ha => exact h a ha
  | zero => simp
  | add a b _ _ ha hb => exact map_add D a b ▸ add_mem ha hb
  | smul c a ha ih =>
    obtain ⟨c', hc⟩ := hR c
    rw [Algebra.smul_def, hD, hc, ← Algebra.smul_def, ← Algebra.smul_def]
    exact add_mem (smul_mem _ _ ih) (smul_mem _ _ ha)

theorem exists_auxiliary {D : P →+ P} {hD hR} {I : Ideal P} (hI : I.IsPrime) {w π : P} (hw : w ∉ I) {U : Submodule R P}
    (hW : span R {1, w} ∈ stable R D hD hR) (hU : U ∈ stable R D hD hR) (hπ : π ∈ U)
    (ht : ∀ c : R, c • π ∈ I ⊔ .span {w} → c = 0) (s : ℕ) :
    ∃ b : ℕ, ∃ f ∈ span R {1, w} ^ b * U, f ∉ I ∧ ∀ i < b + s, D^[i] f ∈ I ⊔ .span {w} ⊔ .span {π} := by
  let V (b : ℕ) := span R {1, w} ^ b * U
  have hV (b) : V b ∈ stable R D hD hR := mul_mem (pow_mem hW b) hU
  let m := LinearMap.mulLeft R w
  have succ (b) : V (b + 1) = V b ⊔ (V b).map m := by
    have : V (b + 1) = span R {1, w} * V b := by simp only [V, pow_succ', mul_assoc]
    rw [this, span_insert, Submodule.sup_mul, ← one_eq_span, one_mul]
    congr 1
    ext a
    exact mem_span_singleton_mul
  let I₀ := I.restrictScalars R
  let I₁ := (I ⊔ .span {w}).restrictScalars R
  let I₂ := (I ⊔ .span {w} ⊔ .span {π}).restrictScalars R
  have h01 : I₀ ≤ I₁ := fun _ h => Ideal.mem_sup_left h
  have h12 : I₁ ≤ I₂ := fun _ h => Ideal.mem_sup_left h
  have hm (a) : m a ∈ I₁ := Ideal.mem_sup_right (Ideal.mem_span_singleton.2 ⟨a, rfl⟩)
  have image (J) (hJ : I₁ ≤ J) (b) : (V b).map J.mkQ = U.map J.mkQ := by
    induction b with
    | zero => simp [V]
    | succ b ih =>
      rw [succ, Submodule.map_sup, ih, sup_eq_left]
      rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩
      exact ⟨0, zero_mem _, ((Quotient.mk_eq_zero J).2 (hJ (hm a))).symm⟩
  have drop : finrank R (U.map I₂.mkQ) < finrank R (U.map I₁.mkQ) := by
    have := rank_lt (hU.1.of_le inf_le_left) (inf_le_inf_left U h12) (a := π)
      ⟨hπ, Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)⟩ fun c hc => ht c hc.2
    linarith [rank_mod hU.1 I₁, rank_mod hU.1 I₂]
  have grow (b) : b * finrank R (U.map I₁.mkQ) ≤ finrank R ((V b).map I₀.mkQ) := by
    induction b with
    | zero => simp
    | succ b ih =>
      have fg : (V (b + 1) ⊓ I₁).FG := (hV _).1.of_le inf_le_left
      have e1 := rank_mod (hV (b + 1)).1 I₁
      have e2 := rank_mod fg I₀
      rw [image _ le_rfl] at e1
      rw [inf_assoc, inf_eq_right.2 h01] at e2
      let m' := I₀.mapQ I₀ m fun a ha => I.mul_mem_left w ha
      have inj : Function.Injective m' := (injective_iff_map_eq_zero _).2 (by
        rintro ⟨a⟩ ha
        exact (Quotient.mk_eq_zero I₀).2 ((hI.mem_or_mem ((Quotient.mk_eq_zero I₀).1 ha)).resolve_left hw))
      have e3 := (equivMapOfInjective m' inj ((V b).map I₀.mkQ)).finrank_eq
      have := rank_le (N := ((V b).map I₀.mkQ).map m') (fg.map I₀.mkQ) (by
        rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨m a, ⟨succ b ▸ mem_sup_right ⟨a, ha, rfl⟩, hm a⟩, rfl⟩)
      linarith [rank_mod (hV (b + 1)).1 I₀]
  obtain ⟨b, hb⟩ := exists_gt (s * finrank R (U.map I₂.mkQ))
  obtain ⟨N, hN, hr, hJ⟩ := exists_jets D (fun c => (hR c).imp fun c' hc f => by simp [Algebra.smul_def, hD, hc, add_comm])
    (hV b).1 (hV b).2 I₂ (b + s)
  rw [image _ h12] at hr
  have : ¬ N ≤ I₀ := fun h => by
    have := rank_le ((hV b).1.of_le inf_le_left) (le_inf hN h)
    linarith [rank_mod (hV b).1 I₀, grow b, Nat.mul_le_mul_left b (Nat.add_one_le_iff.2 drop)]
  obtain ⟨f, hf, h⟩ := SetLike.not_le_iff_exists.1 this
  exact ⟨b, f, hN hf, h, hJ f hf⟩

end PCurvatureTheory.Stepanov
