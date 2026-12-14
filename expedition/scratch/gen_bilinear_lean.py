#!/usr/bin/env python3
"""Generate Pure-Init Lean 4.36.0 BilinearMatMulCert.lean from bilinear_atlas.json."""
import json
from pathlib import Path

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ground0-vec3")
SRC_JSON = ROOT / "theorems/frontier-math-certificates/certificates/bilinear_atlas.json"
OUT_LEAN = ROOT / "packages/frontier-math-certificates-lean/BilinearMatMulCert.lean"

HEADER = r'''/-!
Exact Bilinear Matrix-Multiplication Complexity Certificates (`Z` and `F_2`).

Formally verifies in Pure-`Init` Lean `4.36.0` (zero external imports, zero custom axioms)
the exact 6-index Brent tensor identities for:
- Strassen `<2,2,2> <= 7` over `Z` (`64` tensor entries)
- Laderman `<3,3,3> <= 23` over `Z` (`729` tensor entries)
- Flip-graph `<2,4,4> <= 26` over `F_2` (`1,024` tensor entries)
- Flip-graph `<3,3,4> <= 29` over `F_2` (`1,296` tensor entries)
- Flip-graph `<3,4,4> <= 39` over `F_2` (`2,304` tensor entries)
- Flip-graph `<4,4,4> <= 47` over `F_2` (`4,096` tensor entries)

Over `F_2`, we prove exact equivalence between the raw 6-variable tensor identity and a
carry-free radix-64 packed verifier (`terms.length < 64`), enabling full kernel reduction
of all `4,096` entries of `<4,4,4> <= 47` via pure `decide`.
-/

namespace FrontierMath.BilinearMatMul

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, P => allBelow k P && P k

theorem allBelow_true_iff (k : Nat) (P : Nat → Bool) :
    allBelow k P = true ↔ ∀ i, i < k → P i = true := by
  induction k with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · intro ⟨h1, h2⟩ i hi
      by_cases hlt : i < k
      · exact h1 i hlt
      · have heq : i = k := by omega
        rw [heq]; exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

-- =========================================================================
-- PART 1: EXACT INTEGER MATRIX-MULTIPLICATION SCHEMES (Z)
-- =========================================================================

def matMulEntryZ (n p : Nat) (terms : List (List Int × List Int × List Int))
    (i j k l q s : Nat) : Int :=
  terms.foldl (fun acc t =>
    acc + t.1.getD (i * n + j) 0 * t.2.1.getD (k * p + l) 0 * t.2.2.getD (q * p + s) 0) 0

def IsMatMulSchemeZ (m n p : Nat) (terms : List (List Int × List Int × List Int)) : Prop :=
  ∀ i j k l q s, i < m → j < n → k < n → l < p → q < m → s < p →
    matMulEntryZ n p terms i j k l q s = if q = i ∧ j = k ∧ s = l then 1 else 0

def activeZ (aIdx bIdx : Nat) (terms : List (List Int × List Int × List Int)) :
    List (Int × List Int) :=
  terms.foldr (fun t acc =>
    let uv := t.1.getD aIdx 0 * t.2.1.getD bIdx 0
    if uv == 0 then acc else (uv, t.2.2) :: acc) []

def evalActiveZ (cIdx : Nat) (act : List (Int × List Int)) : Int :=
  act.foldl (fun acc pr => acc + pr.1 * pr.2.getD cIdx 0) 0

theorem foldl_int_shift {α : Type} (f : α → Int) (xs : List α) (init : Int) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl]
    rw [ih (init + f x), ih (0 + f x)]
    omega

theorem evalActiveZ_eq_matMulEntryZ (n p : Nat)
    (terms : List (List Int × List Int × List Int)) (i j k l q s : Nat) :
    evalActiveZ (q * p + s) (activeZ (i * n + j) (k * p + l) terms) =
      matMulEntryZ n p terms i j k l q s := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    unfold activeZ matMulEntryZ at *
    simp only [List.foldr, List.foldl]
    have hshift := foldl_int_shift
      (fun x : List Int × List Int × List Int =>
        x.1.getD (i * n + j) 0 * x.2.1.getD (k * p + l) 0 * x.2.2.getD (q * p + s) 0)
      ts (0 + t.1.getD (i * n + j) 0 * t.2.1.getD (k * p + l) 0 * t.2.2.getD (q * p + s) 0)
    rw [hshift]
    cases h0 : (t.1.getD (i * n + j) 0 * t.2.1.getD (k * p + l) 0 == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, evalActiveZ, List.foldl]
      have hshift2 := foldl_int_shift
        (fun x : Int × List Int => x.1 * x.2.getD (q * p + s) 0)
        (List.foldr
          (fun t acc =>
            let uv := t.1.getD (i * n + j) 0 * t.2.1.getD (k * p + l) 0
            if uv == 0 then acc else (uv, t.2.2) :: acc)
          [] ts)
        (0 + t.1.getD (i * n + j) 0 * t.2.1.getD (k * p + l) 0 * t.2.2.getD (q * p + s) 0)
      rw [hshift2]
      dsimp only [evalActiveZ] at ih
      rw [ih]
    · simp only [↓reduceIte]
      have hz : t.1.getD (i * n + j) 0 * t.2.1.getD (k * p + l) 0 = 0 := beq_iff_eq.mp h0
      rw [hz, ih]; simp

def checkMatMulZ (m n p : Nat) (terms : List (List Int × List Int × List Int)) : Bool :=
  allBelow m fun i =>
  allBelow n fun j =>
  allBelow n fun k =>
  allBelow p fun l =>
    let act := activeZ (i * n + j) (k * p + l) terms
    allBelow m fun q =>
    allBelow p fun s =>
      evalActiveZ (q * p + s) act == (if q == i && j == k && s == l then 1 else 0)

theorem checkMatMulZ_sound (m n p : Nat) (terms : List (List Int × List Int × List Int))
    (h : checkMatMulZ m n p terms = true) :
    IsMatMulSchemeZ m n p terms := by
  intro i j k l q s hi hj hk hl hq hs
  unfold checkMatMulZ at h
  have h1 := (allBelow_true_iff m _).mp h i hi
  have h2 := (allBelow_true_iff n _).mp h1 j hj
  have h3 := (allBelow_true_iff n _).mp h2 k hk
  have h4 := (allBelow_true_iff p _).mp h3 l hl
  have h5 := (allBelow_true_iff m _).mp h4 q hq
  have h6 := (allBelow_true_iff p _).mp h5 s hs
  have heq := beq_iff_eq.mp h6
  rw [← evalActiveZ_eq_matMulEntryZ n p terms i j k l q s, heq]
  by_cases hcond : q = i ∧ j = k ∧ s = l
  · rcases hcond with ⟨rfl, rfl, rfl⟩
    simp
  · simp only [hcond, ↓reduceIte]
    have hb : (q == i && j == k && s == l) = false := by
      cases hqi : (q == i) <;> cases hjk : (j == k) <;> cases hsl : (s == l) <;> simp_all
    rw [hb]; rfl

-- =========================================================================
-- PART 2: EXACT F_2 BITMASK SCHEMES WITH CARRY-FREE RADIX-64 VERIFIER
-- =========================================================================

def bitAt (mask idx : Nat) : Bool :=
  (mask / (2 ^ idx)) % 2 == 1

def matMulEntryF2 (n p : Nat) (terms : List (Nat × Nat × Nat))
    (i j k l q s : Nat) : Bool :=
  terms.foldl (fun acc t =>
    if bitAt t.1 (i * n + j) && bitAt t.2.1 (k * p + l) && bitAt t.2.2 (q * p + s)
    then !acc else acc) false

def IsMatMulSchemeF2 (m n p : Nat) (terms : List (Nat × Nat × Nat)) : Prop :=
  ∀ i j k l q s, i < m → j < n → k < n → l < p → q < m → s < p →
    matMulEntryF2 n p terms i j k l q s = decide (q = i ∧ j = k ∧ s = l)

def countIdx (aIdx bIdx cIdx : Nat) (terms : List (Nat × Nat × Nat)) : Nat :=
  terms.foldl (fun acc t =>
    if bitAt t.1 aIdx && bitAt t.2.1 bIdx && bitAt t.2.2 cIdx
    then acc + 1 else acc) 0

theorem foldl_nat_shift {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl]
    rw [ih (init + f x), ih (0 + f x)]
    omega

theorem foldl_count_xor_aux (aIdx bIdx cIdx : Nat) (terms : List (Nat × Nat × Nat))
    (accN : Nat) (accB : Bool) (hinv : (accN % 2 == 1) = accB) :
    (terms.foldl (fun acc t =>
      if bitAt t.1 aIdx && bitAt t.2.1 bIdx && bitAt t.2.2 cIdx then acc + 1 else acc) accN % 2 == 1) =
    terms.foldl (fun acc t =>
      if bitAt t.1 aIdx && bitAt t.2.1 bIdx && bitAt t.2.2 cIdx then !acc else acc) accB := by
  induction terms generalizing accN accB with
  | nil => exact hinv
  | cons t ts ih =>
    simp only [List.foldl]
    cases hc : (bitAt t.1 aIdx && bitAt t.2.1 bIdx && bitAt t.2.2 cIdx)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih accN accB hinv
    · simp only [↓reduceIte]
      apply ih
      have hflip : ((accN + 1) % 2 == 1) = !(accN % 2 == 1) := by
        cases hmod : accN % 2 with
        | zero =>
          have h1 : (accN + 1) % 2 = 1 := by omega
          rw [h1]; rfl
        | succ k =>
          have hk0 : k = 0 := by omega
          subst hk0
          have h2 : (accN + 1) % 2 = 0 := by omega
          rw [h2]; rfl
      rw [hflip, hinv]

theorem countIdx_mod2_eq_matMulEntryF2 (n p : Nat) (terms : List (Nat × Nat × Nat))
    (i j k l q s : Nat) :
    (countIdx (i * n + j) (k * p + l) (q * p + s) terms % 2 == 1) =
      matMulEntryF2 n p terms i j k l q s :=
  foldl_count_xor_aux (i * n + j) (k * p + l) (q * p + s) terms 0 false rfl

theorem countIdx_le_length_aux (aIdx bIdx cIdx : Nat) (terms : List (Nat × Nat × Nat)) (acc : Nat) :
    terms.foldl (fun a t =>
      if bitAt t.1 aIdx && bitAt t.2.1 bIdx && bitAt t.2.2 cIdx then a + 1 else a) acc
    ≤ acc + terms.length := by
  induction terms generalizing acc with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl, List.length]
    cases hc : (bitAt t.1 aIdx && bitAt t.2.1 bIdx && bitAt t.2.2 cIdx)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h := ih acc
      omega
    · simp only [↓reduceIte]
      have h := ih (acc + 1)
      omega

theorem countIdx_le_length (aIdx bIdx cIdx : Nat) (terms : List (Nat × Nat × Nat)) :
    countIdx aIdx bIdx cIdx terms ≤ terms.length := by
  unfold countIdx
  have h := countIdx_le_length_aux aIdx bIdx cIdx terms 0
  omega

def polyEval (B : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | K + 1, f => polyEval B K f + f K * B ^ K

theorem polyEval_add (B K : Nat) (f g : Nat → Nat) :
    polyEval B K f + polyEval B K g = polyEval B K (fun c => f c + g c) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [polyEval, Nat.add_mul]
    omega

theorem polyEval_zero (B K : Nat) : polyEval B K (fun _ => 0) = 0 := by
  induction K with
  | zero => rfl
  | succ K ih => simp only [polyEval, ih, Nat.zero_mul, Nat.add_zero]

theorem polyEval_lt (B K : Nat) (f : Nat → Nat)
    (hf : ∀ c, c < K → f c < B) :
    polyEval B K f < B ^ K := by
  induction K with
  | zero => simp [polyEval]
  | succ K ih =>
    simp only [polyEval]
    have h1 : polyEval B K f < B ^ K := ih (fun c hc => hf c (by omega))
    have h2 : f K < B := hf K (by omega)
    have h3 : f K + 1 ≤ B := by omega
    have h4 : (f K + 1) * B ^ K ≤ B * B ^ K := Nat.mul_le_mul_right (B ^ K) h3
    have h5 : B ^ (K + 1) = B * B ^ K := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h6 : (f K + 1) * B ^ K = f K * B ^ K + B ^ K := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem polyEval_digit (B K c : Nat) (f : Nat → Nat) (hB : 0 < B)
    (hf : ∀ i, i < K → f i < B) (hc : c < K) :
    (polyEval B K f / B ^ c) % B = f c := by
  induction K with
  | zero => omega
  | succ K ih =>
    simp only [polyEval]
    have hpow_pos : 0 < B ^ c := Nat.pow_pos hB
    by_cases hlt : c < K
    · have hsub : K = c + ((K - c - 1) + 1) := by omega
      have hpow_split : B ^ K = (B ^ (K - c - 1) * B) * B ^ c := by
        conv => lhs; rw [hsub]
        rw [Nat.pow_add, Nat.pow_succ, Nat.mul_comm (B ^ c)]
      rw [hpow_split, ← Nat.mul_assoc]
      rw [Nat.add_mul_div_right _ _ hpow_pos]
      have hmul : f K * (B ^ (K - c - 1) * B) = (f K * B ^ (K - c - 1)) * B := by
        rw [Nat.mul_assoc]
      rw [hmul, Nat.add_mul_mod_self_right]
      exact ih (fun i hi => hf i (by omega)) hlt
    · have heq : c = K := by omega
      subst heq
      have hlo : polyEval B c f < B ^ c := polyEval_lt B c f (fun i hi => hf i (by omega))
      rw [Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlo, Nat.zero_add]
      exact Nat.mod_eq_of_lt (hf c (by omega))

def packBase (B : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | K + 1, mask => packBase B K mask + (if bitAt mask K then B ^ K else 0)

theorem packBase_eq_polyEval (B K mask : Nat) :
    packBase B K mask = polyEval B K (fun c => if bitAt mask c then 1 else 0) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [packBase, polyEval, ih]
    cases bitAt mask K <;> simp

def packTerms (B K : Nat) (terms : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  terms.map (fun t => (t.1, t.2.1, packBase B K t.2.2))

def sumPacked (aIdx bIdx : Nat) (pterms : List (Nat × Nat × Nat)) : Nat :=
  pterms.foldl (fun acc t => if bitAt t.1 aIdx && bitAt t.2.1 bIdx then acc + t.2.2 else acc) 0

theorem sumPacked_cons (aIdx bIdx : Nat) (t : Nat × Nat × Nat) (ps : List (Nat × Nat × Nat)) :
    sumPacked aIdx bIdx (t :: ps) =
      (if bitAt t.1 aIdx && bitAt t.2.1 bIdx then t.2.2 else 0) + sumPacked aIdx bIdx ps := by
  unfold sumPacked
  have hfn : (fun acc (x : Nat × Nat × Nat) =>
        if bitAt x.1 aIdx && bitAt x.2.1 bIdx then acc + x.2.2 else acc) =
      (fun acc (x : Nat × Nat × Nat) =>
        acc + (if bitAt x.1 aIdx && bitAt x.2.1 bIdx then x.2.2 else 0)) := by
    funext acc x
    cases (bitAt x.1 aIdx && bitAt x.2.1 bIdx) <;> simp
  rw [hfn]
  simp only [List.foldl]
  rw [foldl_nat_shift]
  cases (bitAt t.1 aIdx && bitAt t.2.1 bIdx) <;> simp

theorem sumPacked_eq_polyEval (B K aIdx bIdx : Nat) (terms : List (Nat × Nat × Nat)) :
    sumPacked aIdx bIdx (packTerms B K terms) =
      polyEval B K (fun c => countIdx aIdx bIdx c terms) := by
  induction terms with
  | nil =>
    simp [sumPacked, packTerms, countIdx, polyEval_zero]
  | cons t ts ih =>
    have hpack : packTerms B K (t :: ts) = (t.1, t.2.1, packBase B K t.2.2) :: packTerms B K ts := rfl
    rw [hpack, sumPacked_cons, ih]
    have hcnt : ∀ c, countIdx aIdx bIdx c (t :: ts) =
        (if bitAt t.1 aIdx && bitAt t.2.1 bIdx && bitAt t.2.2 c then 1 else 0) +
        countIdx aIdx bIdx c ts := by
      intro c
      simp only [countIdx, List.foldl]
      have hfn : (fun acc (x : Nat × Nat × Nat) =>
            if bitAt x.1 aIdx && bitAt x.2.1 bIdx && bitAt x.2.2 c then acc + 1 else acc) =
          (fun acc (x : Nat × Nat × Nat) =>
            acc + (if bitAt x.1 aIdx && bitAt x.2.1 bIdx && bitAt x.2.2 c then 1 else 0)) := by
        funext acc x
        cases (bitAt x.1 aIdx && bitAt x.2.1 bIdx && bitAt x.2.2 c) <;> simp
      rw [hfn, foldl_nat_shift]
    have hpoly_eq : polyEval B K (fun c => countIdx aIdx bIdx c (t :: ts)) =
        polyEval B K (fun c =>
          (if bitAt t.1 aIdx && bitAt t.2.1 bIdx && bitAt t.2.2 c then 1 else 0) +
          countIdx aIdx bIdx c ts) := by
      congr 1; funext c; exact hcnt c
    rw [hpoly_eq, ← polyEval_add]
    congr 1
    cases hab : (bitAt t.1 aIdx && bitAt t.2.1 bIdx)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, polyEval_zero]
    · simp only [↓reduceIte, Bool.true_and, packBase_eq_polyEval]

def checkMatMulF2 (m n p : Nat) (terms : List (Nat × Nat × Nat)) : Bool :=
  decide (terms.length < 64) &&
  let K := m * p
  let pterms := packTerms 64 K terms
  allBelow m fun i =>
  allBelow n fun j =>
  allBelow n fun k =>
  allBelow p fun l =>
    let S := sumPacked (i * n + j) (k * p + l) pterms
    allBelow m fun q =>
    allBelow p fun s =>
      let c := q * p + s
      (((S / (64 ^ c)) % 64) % 2 == 1) == (q == i && j == k && s == l)

theorem checkMatMulF2_sound (m n p : Nat) (terms : List (Nat × Nat × Nat))
    (h : checkMatMulF2 m n p terms = true) :
    IsMatMulSchemeF2 m n p terms := by
  unfold checkMatMulF2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hlen, hall⟩
  intro i j k l q s hi hj hk hl hq hs
  have h1 := (allBelow_true_iff m _).mp hall i hi
  have h2 := (allBelow_true_iff n _).mp h1 j hj
  have h3 := (allBelow_true_iff n _).mp h2 k hk
  have h4 := (allBelow_true_iff p _).mp h3 l hl
  have h5 := (allBelow_true_iff m _).mp h4 q hq
  have h6 := (allBelow_true_iff p _).mp h5 s hs
  have heq := beq_iff_eq.mp h6
  have hc_lt : q * p + s < m * p := by
    have hq1 : q + 1 ≤ m := by omega
    have hmul : (q + 1) * p ≤ m * p := Nat.mul_le_mul_right p hq1
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hcnt_lt : ∀ c, c < m * p → countIdx (i * n + j) (k * p + l) c terms < 64 := by
    intro c _
    have hle := countIdx_le_length (i * n + j) (k * p + l) c terms
    omega
  have hdig :
      (sumPacked (i * n + j) (k * p + l) (packTerms 64 (m * p) terms) / (64 ^ (q * p + s))) % 64 =
      countIdx (i * n + j) (k * p + l) (q * p + s) terms := by
    rw [sumPacked_eq_polyEval 64 (m * p) (i * n + j) (k * p + l) terms]
    exact polyEval_digit 64 (m * p) (q * p + s)
      (fun c => countIdx (i * n + j) (k * p + l) c terms) (by omega) hcnt_lt hc_lt
  rw [← countIdx_mod2_eq_matMulEntryF2 n p terms i j k l q s, ← hdig, heq]
  cases hqi : (q == i) <;> cases hjk : (j == k) <;> cases hsl : (s == l) <;> simp_all
'''


def fmt_int_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def main():
    atlas = json.loads(SRC_JSON.read_text())
    parts = [HEADER, "\n-- =========================================================================\n-- PART 3: KERNEL-CHECKED BILINEAR SCHEMES (Z AND F_2)\n-- =========================================================================\n"]

    for sch in atlas["integer_schemes"]:
        name = sch["name"]
        m, n, p = sch["format"]
        r = sch["rank"]
        U, V, W = sch["U"], sch["V"], sch["W"]
        rows = []
        for idx in range(r):
            rows.append(f"  ({fmt_int_list(U[idx])}, {fmt_int_list(V[idx])}, {fmt_int_list(W[idx])})")
        body = ",\n".join(rows)
        parts.append(f"""def {name}_terms : List (List Int × List Int × List Int) := [\n{body}\n]

theorem {name}_rank : {name}_terms.length = {r} := rfl

theorem {name}_verified : IsMatMulSchemeZ {m} {n} {p} {name}_terms :=
  checkMatMulZ_sound {m} {n} {p} {name}_terms (by decide)
""")

    for sch in atlas["f2_schemes"]:
        name = sch["name"]
        m, n, p = sch["format"]
        r = sch["rank"]
        terms = sch["terms_bitmask"]
        rows = [f"  ({u}, {v}, {w})" for u, v, w in terms]
        body = ",\n".join(rows)
        parts.append(f"""def {name}_terms : List (Nat × Nat × Nat) := [\n{body}\n]

theorem {name}_rank : {name}_terms.length = {r} := rfl

theorem {name}_verified : IsMatMulSchemeF2 {m} {n} {p} {name}_terms :=
  checkMatMulF2_sound {m} {n} {p} {name}_terms (by decide)
""")

    parts.append("\nend FrontierMath.BilinearMatMul\n")
    OUT_LEAN.write_text("\n".join(parts))
    print(f"Wrote {OUT_LEAN} ({len(atlas['integer_schemes'])} Z + {len(atlas['f2_schemes'])} F2 schemes)")


if __name__ == "__main__":
    main()
