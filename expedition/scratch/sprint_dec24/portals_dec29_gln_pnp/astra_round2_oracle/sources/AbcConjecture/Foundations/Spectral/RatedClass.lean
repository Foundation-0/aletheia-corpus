module

public import AbcConjecture.Foundations.Spectral.WireImages
public import AbcConjecture.Foundations.Spectral.Gauge
public import AbcConjecture.Foundations.Spectral.Routing
public import AbcConjecture.Foundations.Spectral.Plane
import AbcConjecture.Foundations.Spectral.RatedClass.Approximation

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

namespace Spectral
open Diagonal SpectralArray

private theorem le_val_lines {P : Type} (F : PFun P) {κ : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (y : End κ → P) {l : ℝ} (hy : ∀ i j, F.d (y (i, true, j)) (y (i, false, j)) = l) :
    2 * κ * (l * Real.log (Fintype.card Q)) ≤ F.val (at' (lines κ Q) y) := by
  have h : IsIntegerRestriction (wireSystem (E := Fin 2 × Fin κ) (fun w b => ((w.1, !b, w.2) : End κ)) fun _ => Q) (lines κ Q) :=
    IsIntegerRestriction.sub' (fun e z => z (e.1, e.2.2)) fun z => by simp [wireSystem, lines]
  refine le_trans (le_of_eq ?_) (F.res h.res y)
  simp [F.wireSystem, hy]

theorem not_planeMod (h : ¬ NoRingIdentity) : ¬ PlaneMod cubicOnset := by
  rintro ⟨F, hF⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 100 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = 12000 := ⟨_, rfl⟩
  have hκ' : (κ : ℝ) = 100 := by exact_mod_cast hκ
  have hβ' : (β : ℝ) = 12000 := by exact_mod_cast hβ
  obtain ⟨Λ, _, _, pos, hm, hpos, hlen, hdiam, hco⟩ := exists_coarsening κ
  have hnt : Nontrivial Λ := by
    refine ⟨hm (0, true, ⟨0, by omega⟩), hm (0, false, ⟨0, by omega⟩), fun e => ?_⟩
    have := hlen 0 ⟨0, by omega⟩
    rw [e, dist_self, hκ'] at this
    norm_num at this
  let G := F.toPFun.comap pos
  have hG : ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q => by rw [PFun.comap_d, F.eucl]
  set c : ℝ := 4 * κ + 8 + G.g (id : Λ → Λ) * Real.log #(univ : Finset Λ).offDiag with hc
  obtain ⟨u, ⟨L, J, hJ0, hJ, hshort, hL⟩, hu, huc⟩ := ((exists_block h (δ := 1 / 100) (by norm_num) 1100).and
    ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10 * c⌉₊))).exists
  replace huc : 10 * c ≤ u := Nat.ceil_le.1 huc
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  obtain ⟨H, hH1, hH⟩ := lanes_wire_image_bound hJ0 L hshort
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have hle := RatedClass.tLe_lines (β := β) hpos (by omega) hco hu hJ0 hJ hH1 hH hL (by rw [hκ', hβ']; linarith)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Λ
  have hval := PFun.Mod.le' (F := G) (PFun.Mod.comap hF pos) (integral_gauge.pw β)
    (tensorPow_ne_zero (gauge_ne_zero ⟨(p, q), by simp [hpq]⟩) β) hle id
  have hS := le_val_lines G (Q := Fin (2 ^ u)) hm fun i j => (hG _ _).trans (hlen i j)
  have hT := G.gauge_le (E := (univ : Finset Λ).offDiag) (len := fun e => dist (pos e.1) (pos e.2)) u.cast_nonneg
    (L := 4 * κ + 8) (by positivity)
    fun e he => ⟨dist_pos.2 (hpos.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hG _ _).le⟩
  rw [G.push', G.pow, Function.id_comp] at hval
  rw [add_assoc, ← hc] at hT
  have hcard : Real.log (Fintype.card (Fin (2 ^ u))) = u * Real.log 2 := by simp
  rw [hcard, hκ'] at hS
  rw [hβ'] at hval
  nlinarith

theorem not_nonTree_cubicOnset (h : ¬ NoRingIdentity) : ¬ NonTree cubicOnset := fun h' => not_planeMod h h'.plane

theorem ratedCrossingExpansion_of (h : ¬ NoRingIdentity) : RatedCrossingExpansion := ratedCrossingExpansion_of_tree (not_nonTree_cubicOnset h)

theorem ratedCayleyRouting_of (h : ¬ NoRingIdentity) : RatedCayleyRouting := ratedCayleyRouting_of_tree (not_nonTree_cubicOnset h)

end Spectral

end AbcFoundations
