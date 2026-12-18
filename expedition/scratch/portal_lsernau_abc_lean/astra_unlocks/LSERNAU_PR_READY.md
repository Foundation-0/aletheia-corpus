# feat/sharpen-explicit-abc-constant
Commit d8e7713d153babf820a48c67cbfa913f7136ce13
`lake build Theorems.Abc Theorems.Fermat Theorems.AbcNumberField Statements` passed (RC=0, 19626 jobs, Lean 4.36.0).
`lake build New.Corollaries.Szpiro` passed (RC=0). Zero sorry in src and Statements. All three changed statement and axiom checks passed.
```text
 Statements.lean                            |  12 +--
 src/New/Corollaries/Szpiro.lean            |   5 +-
 src/New/Vojta/Abc/AuxiliaryPolynomial.lean |  60 ++++++++++++
 src/New/Vojta/Abc/Rational.lean            |  20 ++--
 src/New/Vojta/Abc/SlopeOne.lean            | 148 +++++++++++++++++++++++++++--
 src/New/Vojta/Abc/SlopeTwo.lean            |   2 +-
 src/New/Vojta/Abc/WittVanishingOnLine.lean |  18 ++--
 src/New/WittVanishing/Main.lean            |   4 +-
 src/New/WittVanishing/Range.lean           |  58 +++++------
 src/Theorems/Abc.lean                      |   6 +-
 src/Theorems/AbcNumberField.lean           |   4 +-
 src/Theorems/Bridge/FermatEquation.lean    |  12 +--
 src/Theorems/Fermat.lean                   |   6 +-
 13 files changed, 269 insertions(+), 86 deletions(-)
```
