def toSec (d h m s : Nat) : Nat := d * 86400 + h * 3600 + m * 60 + s

theorem battani_closer_to_modern :
    toSec 365 5 46 24 < toSec 365 5 48 46 ∧
    toSec 365 5 48 46 < toSec 365 5 55 12 ∧
    toSec 365 5 48 46 - toSec 365 5 46 24 = 142 ∧
    toSec 365 5 55 12 - toSec 365 5 48 46 = 386 ∧
    toSec 365 5 48 46 - toSec 365 5 46 24 < toSec 365 5 55 12 - toSec 365 5 48 46 := by
  decide

