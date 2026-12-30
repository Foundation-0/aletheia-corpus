module

public import AbcConjecture.NumberFields.HeightInequalities.Towers.ChartModel.Sizes

public section

namespace AbcNumberFields.Extra.Towers.Gate
open AbcNumberFields.V.Four AbcNumberFields.TorusTowers

namespace ChartModelBounds

theorem pow_mono {B m n : ℕ} (hB : 1 ≤ B) (h : m ≤ n) : B ^ m ≤ B ^ n :=
  Nat.pow_le_pow_right hB h

theorem le_pow_of_le_two_pow {B c : ℕ} (k : ℕ) (hB : 2 ≤ B) (hc : c ≤ 2 ^ k) : c ≤ B ^ k :=
  hc.trans (Nat.pow_le_pow_left hB k)

theorem le_pow {B k : ℕ} (hB : 1 ≤ B) (hk : 1 ≤ k) : B ≤ B ^ k := by
  simpa using pow_mono hB hk

theorem cube_le {a B : ℕ} (h : a + 2 ≤ B) : a ^ 3 + 12 * a + 8 ≤ B ^ 3 := by
  have h3 : (a + 2) ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left h 3
  have e3 : (a + 2) ^ 3 = a ^ 3 + 6 * a ^ 2 + 12 * a + 8 := by ring
  omega

theorem twice_cube_le {a B : ℕ} (h : a + 2 ≤ B) : 2 * a ^ 3 + 2 * a + 2 ≤ B ^ 4 := by
  have h3 := cube_le h
  have e : B ^ 4 = B * B ^ 3 := by ring
  have h2 : 2 * B ^ 3 ≤ B * B ^ 3 := Nat.mul_le_mul_right _ (by omega)
  omega

theorem chartCount_le {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a) (hW : W ≤ a ^ 3) :
    chartCount N s' W ≤ B ^ (6 * a + 4) := by
  unfold chartCount
  have hB1 : 1 ≤ B := by omega
  have hW4 : 2 * W + 1 ≤ B ^ 4 := by have := twice_cube_le hB; omega
  have h1 : (2 * W + 1) ^ N ≤ B ^ (4 * a) :=
    calc (2 * W + 1) ^ N ≤ (B ^ 4) ^ N := Nat.pow_le_pow_left hW4 N
      _ = B ^ (4 * N) := by rw [← pow_mul]
      _ ≤ B ^ (4 * a) := pow_mono hB1 (by omega)
  have h2 : (N + 1) ^ (N + s' + 1) ≤ B ^ (2 * a + 1) :=
    calc (N + 1) ^ (N + s' + 1) ≤ B ^ (N + s' + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ B ^ (2 * a + 1) := pow_mono hB1 (by omega)
  have h6 : 6 ≤ B ^ 3 := le_pow_of_le_two_pow 3 (by omega) (by norm_num)
  calc 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) ≤ B ^ 3 * B ^ (4 * a) * B ^ (2 * a + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul h6 h1) h2
    _ = B ^ (6 * a + 4) := by rw [← pow_add, ← pow_add]; ring_nf

theorem valueCount_le {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a) (hW : W ≤ a ^ 3) :
    valueCount N s' W ≤ B ^ (6 * a + 10) := by
  unfold valueCount
  have hc := chartCount_le hB hN hs hW
  have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : chartCount N s' W + 1 ≤ 2 * B ^ (6 * a + 4) := by
    have := Nat.one_le_pow (6 * a + 4) B (by omega)
    omega
  have h16 : 16 ≤ B ^ 4 := le_pow_of_le_two_pow 4 (by omega) (by norm_num)
  calc 8 * (N + 1) ^ 2 * (chartCount N s' W + 1) ≤ 8 * B ^ 2 * (2 * B ^ (6 * a + 4)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
    _ = 16 * (B ^ 2 * B ^ (6 * a + 4)) := by ring
    _ ≤ B ^ 4 * (B ^ 2 * B ^ (6 * a + 4)) := Nat.mul_le_mul_right _ h16
    _ = B ^ (6 * a + 10) := by rw [← pow_add, ← pow_add]; ring_nf

theorem chartSize_le {a B N W D l' : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3) (hD : D ≤ W)
    (hl : l' ≤ D) : chartSize N W D l' ≤ B ^ 8 := by
  unfold chartSize
  have h2 : W + N + 2 ≤ B ^ 3 := by have := cube_le hB; omega
  have h3 : D + l' + 2 ≤ B ^ 4 := by have := twice_cube_le hB; omega
  calc (N + 2) * (W + N + 2) * (D + l' + 2) ≤ B * B ^ 3 * B ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) h2) h3
    _ = B ^ 8 := by ring

theorem tangentSize_le {a g B N : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) : tangentSize N g ≤ B ^ 3 := by
  unfold tangentSize
  calc (N + 1) * (2 * g + N + 2) ≤ B * (2 * B) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2 * B * B := by ring
    _ ≤ B * B * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = B ^ 3 := by ring

theorem chartTransferSize_le {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3) (hD : D ≤ W)
    (hl : l' ≤ D) : chartTransferSize N g W D l' ≤ B ^ 12 := by
  unfold chartTransferSize
  have hB1 : 1 ≤ B := by omega
  have hcs := chartSize_le (by omega : a + 2 ≤ B) hN hW hD hl
  have hts := tangentSize_le hB hN
  have hNN : N * N ≤ B ^ 2 := by
    calc N * N ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
      _ = B ^ 2 := by ring
  have h38 : B ^ 3 ≤ B ^ 8 := pow_mono hB1 (by norm_num)
  have h28 : B ^ 2 ≤ B ^ 8 := pow_mono hB1 (by norm_num)
  have h48 : 4 ≤ B ^ 8 := le_pow_of_le_two_pow 8 (by omega) (by norm_num)
  have h16 : 16 ≤ B ^ 4 := le_pow_of_le_two_pow 4 (by omega) (by norm_num)
  calc 4 * (chartSize N W D l' + tangentSize N g + N * N + 4) ≤ 16 * B ^ 8 := by omega
    _ ≤ B ^ 4 * B ^ 8 := Nat.mul_le_mul_right _ h16
    _ = B ^ 12 := by ring

theorem valueSize_le {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3) (hD : D ≤ W)
    (hl : l' ≤ D) : valueSize N g W D l' ≤ B ^ 23 := by
  unfold valueSize
  have hB1 : 1 ≤ B := by omega
  have hcs := chartSize_le (by omega : a + 2 ≤ B) hN hW hD hl
  have hts := tangentSize_le hB hN
  have h38 : B ^ 3 ≤ B ^ 8 := pow_mono hB1 (by norm_num)
  have h48 : 3 ≤ B ^ 8 := le_pow_of_le_two_pow 8 (by omega) (by norm_num)
  have h1 : chartSize N W D l' + tangentSize N g + 3 ≤ 3 * B ^ 8 := by omega
  have h2 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 : tangentSize N g + g + 2 ≤ 2 * B ^ 3 := by
    have := le_pow hB1 (by norm_num : 1 ≤ 3)
    omega
  have h600 : 600 ≤ B ^ 10 := le_pow_of_le_two_pow 10 (by omega) (by norm_num)
  calc 100 * (chartSize N W D l' + tangentSize N g + 3) * (N + 1) ^ 2 * (tangentSize N g + g + 2)
      ≤ 100 * (3 * B ^ 8) * B ^ 2 * (2 * B ^ 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 h1) h2) h3
    _ = 600 * B ^ 13 := by ring
    _ ≤ B ^ 10 * B ^ 13 := Nat.mul_le_mul_right _ h600
    _ = B ^ 23 := by ring

end ChartModelBounds

open ChartModelBounds in
theorem chartModelBounds_holds : ChartModelBounds := by
  intro a g N s' W D l' hN hs hW hD hl
  unfold chartModelBound fair
  obtain ⟨B, hBdef⟩ : ∃ B, a + g + 2 = B := ⟨_, rfl⟩
  rw [hBdef]
  have hB : a + g + 2 ≤ B := hBdef.le
  have haB : a + 2 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hB2 : 2 ≤ B := by omega
  have hvc := valueCount_le haB hN hs hW
  have hvs := valueSize_le hB hN hW hD hl
  have hfit := chartTransferSize_le hB hN hW hD hl
  have hcc := chartCount_le haB hN hs hW
  have hpos : ∀ k, 1 ≤ B ^ k := fun k => Nat.one_le_pow k B (by omega)
  have h8 : 8 ≤ B ^ 3 := le_pow_of_le_two_pow 3 hB2 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1 : B ^ (6 * a + 10) ≤ B ^ (6 * a + 49) := pow_mono hB1 (by omega)
    have h2 : 2 * B ^ (6 * a + 49) ≤ B ^ (6 * a + 50) :=
      calc 2 * B ^ (6 * a + 49) ≤ B * B ^ (6 * a + 49) := Nat.mul_le_mul_right _ hB2
        _ = B ^ (6 * a + 50) := by rw [← pow_succ']
    have h3 : 2 * B ≤ B ^ (6 * a + 49) :=
      calc 2 * B ≤ B * B := Nat.mul_le_mul_right _ hB2
        _ = B ^ 2 := by ring
        _ ≤ B ^ (6 * a + 49) := pow_mono hB1 (by omega)
    omega
  · exact hvs.trans (pow_mono hB1 (by omega))
  ·
    have h1 : chartTransferSize N g W D l' + 1 ≤ 2 * B ^ 12 := by have := hpos 12; omega
    have h2 : valueCount N s' W * valueSize N g W D l' + 1 ≤ 2 * (B ^ (6 * a + 10) * B ^ 23) := by
      have h := Nat.mul_le_mul hvc hvs
      have := Nat.mul_le_mul (hpos (6 * a + 10)) (hpos 23)
      omega
    calc 2 * (chartTransferSize N g W D l' + 1) * (valueCount N s' W * valueSize N g W D l' + 1)
        ≤ 2 * (2 * B ^ 12) * (2 * (B ^ (6 * a + 10) * B ^ 23)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
      _ = 8 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := by ring
      _ ≤ B ^ 3 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := Nat.mul_le_mul_right _ h8
      _ = B ^ (6 * a + 48) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := pow_mono hB1 (by omega)
  ·
    have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : B ^ 2 ≤ B ^ (6 * a + 4) := pow_mono hB1 (by omega)
    have := hpos 2
    calc chartCount N s' W + 3 * (N + 1) ^ 2 + 4 ≤ 8 * B ^ (6 * a + 4) := by omega
      _ ≤ B ^ 3 * B ^ (6 * a + 4) := Nat.mul_le_mul_right _ h8
      _ = B ^ (6 * a + 7) := by rw [← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := pow_mono hB1 (by omega)
  ·
    have hc := cube_le haB
    have ht := twice_cube_le haB
    have hW3 : W + 1 ≤ B ^ 3 := by omega
    have h1 : D + l' + N + 2 ≤ B ^ 4 := by omega
    have h4 : 4 ≤ B ^ 2 := le_pow_of_le_two_pow 2 hB2 (by norm_num)
    calc 4 * (W + 1) * (D + l' + N + 2) ≤ B ^ 2 * B ^ 3 * B ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul h4 hW3) h1
      _ = B ^ 9 := by ring
      _ ≤ B ^ (6 * a + 50) := pow_mono hB1 (by omega)
  ·
    exact pow_mono hB1 (by nlinarith)

end AbcNumberFields.Extra.Towers.Gate
