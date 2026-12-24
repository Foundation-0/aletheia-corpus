def suvarnaAndi : Nat := 16 * 4
def suvarnaJau : Nat := suvarnaAndi * 4
-- jau = 25/4 kala, so 4 * kala = 25 * jau
def suvarnaKala : Nat := 1600
def suvarnaPada : Nat := suvarnaKala * 4
def suvarnaMudri : Nat := suvarnaPada * 4

theorem biruni_indian_weight_chains :
    suvarnaAndi = 64 ∧ suvarnaJau = 256 ∧
    4 * suvarnaKala = 25 * suvarnaJau ∧
    suvarnaPada = 6400 ∧ suvarnaMudri = 25600 ∧
    8 * 2 = 16 ∧ 8 * 2 * 16 = 256 ∧
    4 * 4 * 16 = suvarnaJau ∧
    4 * 4 * 4 = 64 ∧ 8 * 8 * 4 = 256 ∧ 8 * 8 * 4 * 4 = 1024 := by
  decide

