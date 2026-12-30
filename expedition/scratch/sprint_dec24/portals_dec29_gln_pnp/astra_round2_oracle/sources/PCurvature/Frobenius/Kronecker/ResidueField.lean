import PCurvature.Frobenius.Kronecker.Automorphisms
import PCurvature.Frobenius.Overconvergent.Main

noncomputable section
namespace PCurvatureTheory.Frob.Kron
open Polynomial PadicInt
open scoped PowerSeries

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {x : ℂ_[p]} {y y' : AlgebraicClosure (ZMod p)}

variable (p) in
abbrev Res := AlgebraicClosure (IsLocalRing.ResidueField 𝓞_ℂ_[p])

def res : 𝓞_ℂ_[p] →+* Res p := (algebraMap _ _).comp (IsLocalRing.residue _)

theorem res_eq_zero {x : 𝓞_ℂ_[p]} : res x = 0 ↔ ‖x.1‖ < 1 := by
  rw [res, RingHom.comp_apply, map_eq_zero, IsLocalRing.residue_eq_zero_iff, PadicComplex.norm_eq_norm]
  exact (Valuation.mem_maximalIdeal_iff _ _).trans Valued.toNormedField.norm_lt_one_iff.symm

def emb : AlgebraicClosure (ZMod p) →+* Res p :=
  have : CharP (Res p) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast res p).symm.trans (res_eq_zero.2 norm_p_lt))
  letI := ZMod.algebra (Res p) p
  (IsAlgClosed.lift (R := ZMod p)).toRingHom

variable (p) in
def graph : Subring (ℂ_[p] × AlgebraicClosure (ZMod p)) :=
  (𝓞_ℂ_[p].subtype.prod res).range.comap ((RingHom.id _).prodMap emb)

theorem mem_graph : (x, y) ∈ graph p ↔ ∃ a : 𝓞_ℂ_[p], a = x ∧ res a = emb y := exists_congr fun _ => Prod.ext_iff

theorem graph_unique (h : (x, y) ∈ graph p) (h' : (x, y') ∈ graph p) : y = y' := by
  obtain ⟨a, rfl, e⟩ := mem_graph.1 h
  obtain ⟨b, c, e'⟩ := mem_graph.1 h'
  exact emb.injective (by rw [← e, ← e', Subtype.ext c])

theorem graph_zero (h : ‖x‖ < 1) : (x, 0) ∈ graph p :=
  mem_graph.2 ⟨⟨x, mem_integers.2 h.le⟩, rfl, (res_eq_zero.2 h).trans (map_zero _).symm⟩

theorem graph_norm (h : (x, y) ∈ graph p) (n : y ≠ 0) : ‖x‖ = 1 := by
  obtain ⟨a, rfl, e⟩ := mem_graph.1 h
  exact (mem_integers.1 a.2).eq_of_not_lt (by rwa [← res_eq_zero, e, map_eq_zero])

theorem graph_inv (h : (x, y) ∈ graph p) (n : y ≠ 0) : (x⁻¹, y⁻¹) ∈ graph p := by
  have u := graph_norm h n
  obtain ⟨a, rfl, e⟩ := mem_graph.1 h
  refine mem_graph.2 ⟨⟨a.1⁻¹, mem_integers.2 (by rw [norm_inv, u, inv_one])⟩, rfl, ?_⟩
  rw [map_inv₀, ← e]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, ← map_one res]
  exact congrArg _ (Subtype.ext (inv_mul_cancel₀ (norm_ne_zero_iff.1 (u.trans_ne one_ne_zero))))

theorem graph_int (c : ℤ_[p]) : (algebraMap _ _ c, algebraMap _ _ (toZMod c)) ∈ graph p := by
  have : ‖c - (toZMod c).val‖ < 1 := mem_nonunits.1 (by rw [ZMod.natCast_val]; exact toZMod_spec c)
  convert add_mem (graph_zero ((norm_algebraMap_int _).trans_lt this)) (natCast_mem _ (toZMod c).val) using 1
  refine Prod.ext ?_ ?_
  · simp [-ZMod.natCast_val]
  · rw [Prod.snd_add, Prod.snd_natCast, ← map_natCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))), ZMod.natCast_zmod_val, zero_add]

theorem graph_aeval (h : (x, y) ∈ graph p) (P : ℤ_[p][X]) : (aeval x P, aeval y (P.map toZMod)) ∈ graph p := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa using add_mem hP hQ
  | monomial n c => simpa using mul_mem (graph_int c) (pow_mem h n)

theorem graph_inside (h : (x, y) ∈ graph p) {q : ℤ_[p][X]} (n : aeval y (q.map toZMod) ≠ 0) : Inside q x :=
  ⟨let ⟨a, e, _⟩ := mem_graph.1 h; e ▸ mem_integers.1 a.2, graph_norm (graph_aeval h q) n⟩

theorem graph_value (h : (x, y) ∈ graph p) {q : ℤ_[p][X]} (I : Inside q x) {f : ℤ_[p]⟦X⟧} (hf : Overconvergent q f) {k : ℕ} {G : (ZMod p)[X]}
    (e : ((q.map toZMod : (ZMod p)[X]) : (ZMod p)⟦X⟧) ^ k * f.map toZMod = G) :
    (value q x f, (aeval y (q.map toZMod ^ k))⁻¹ * aeval y G) ∈ graph p := by
  obtain ⟨G, rfl⟩ := map_surjective _ (ZMod.ringHom_surjective (toZMod (p := p))) G
  have z : ((q ^ k : ℤ_[p][X]) * f - G).map toZMod = 0 := by simpa [sub_eq_zero] using e
  have c (n) : (p : ℤ_[p]) ∣ ((q ^ k : ℤ_[p][X]) * f - G).coeff n := by
    rw [← Ideal.mem_span_singleton, ← maximalIdeal_eq_span_p, ← ker_toZMod, RingHom.mem_ker, ← PowerSeries.coeff_map, z, map_zero]
  choose c hc using c
  have s := I.value_spec (j := 1) (P := q ^ k) (G := G) hf ⟨.mk c, PowerSeries.ext fun n => by
    rw [hc, pow_one, ← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]⟩
  have u : ‖aeval x (q ^ k)‖ = 1 := by simp [I.norm]
  have n : aeval y ((q ^ k).map toZMod) ≠ 0 := fun n => by
    obtain ⟨a, e, r⟩ := mem_graph.1 (graph_aeval h (q ^ k))
    exact (e ▸ res_eq_zero.1 (by rw [r, n, map_zero]) : ‖aeval x (q ^ k)‖ < 1).ne u
  have := mul_mem (graph_inv (graph_aeval h _) n) (add_mem (graph_zero (s.trans_lt (by simpa using norm_p_lt))) (graph_aeval h G))
  rwa [Prod.mk_add_mk, Prod.mk_mul_mk, sub_add_cancel, inv_mul_cancel_left₀ (norm_ne_zero_iff.1 (u.trans_ne one_ne_zero)), zero_add,
    Polynomial.map_pow] at this

theorem exists_root {P : 𝓞_ℂ_[p][X]} (m : P.Monic) (h : (P.map res).IsRoot (emb y)) :
    ∃ x, (P.map 𝓞_ℂ_[p].subtype).IsRoot x ∧ (x, y) ∈ graph p := by
  have s : P.Splits := .of_splits_map_of_injective (i := 𝓞_ℂ_[p].subtype) Subtype.val_injective (IsAlgClosed.splits _) fun a ha =>
    IsIntegrallyClosed.isIntegral_iff.1 ⟨P, m, (eval_map _ _).symm.trans (isRoot_of_mem_roots ha)⟩
  rw [← mem_roots (m.map _).ne_zero, s.roots_map_of_ne_zero (m.map _).ne_zero] at h
  obtain ⟨a, r, e⟩ := Multiset.mem_map.1 h
  exact ⟨a, (isRoot_of_mem_roots r).map, mem_graph.2 ⟨a, rfl, e⟩⟩

theorem exists_lift {Q : ℕ} (l : 1 < Q) (h : y ^ Q = y) : ∃ x, x ^ Q = x ∧ (x, y) ∈ graph p := by
  simpa [sub_eq_zero] using exists_root (y := y) (P := X ^ Q - X) (monic_X_pow_sub (by simpa using l)) (by simp [← map_pow, h])

theorem exists_eigenvalue {A : Matrix ι ι ℂ_[p]} {B : Matrix ι ι (AlgebraicClosure (ZMod p))} (h : ∀ i j, (A i j, B i j) ∈ graph p)
    (r : B.charpoly.IsRoot y) : ∃ x ∈ spectrum ℂ_[p] A, (x, y) ∈ graph p := by
  choose M a b using fun i j => mem_graph.1 (h i j)
  have a : (Matrix.of M).map 𝓞_ℂ_[p].subtype = A := Matrix.ext a
  have b : (Matrix.of M).map res = B.map emb := Matrix.ext b
  simpa only [← Matrix.charpoly_map, a, Matrix.mem_spectrum_iff_isRoot_charpoly] using
    exists_root (y := y) (Matrix.of M).charpoly_monic (by rw [← Matrix.charpoly_map, b, Matrix.charpoly_map]; exact r.map)

end PCurvatureTheory.Frob.Kron
