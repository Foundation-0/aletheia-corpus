# quecto-tex

A LaTeX maths renderer for Jetpack Compose. Reads a formula, draws it as a box tree. Apache-2.0.

1. **Compose is the only dependency, and the list is closed.** A shape this cannot draw gets
   drawn, not imported. The one bundled asset is the subset font.
2. **Smallest possible artifact.** Size is a feature; added weight has to justify itself.
3. **Only reading may fail.** `Formula.parse` returns null rather than guessing, because the
   caller still holds the source and a wrong drawing cannot be spotted.
4. **The public surface is three declarations:** `Formula`, `TexFormula`, `MathMetrics`.
   `explicitApi()` makes widening it a compile error rather than a release.
5. **No theme is read.** Colour and size are parameters, or this is usable by one app only.
6. **Every proportion is a fraction of the font size and lives in `MathMetrics`,** tuned on a
   device with `:tuner` rather than guessed.
7. **Comments are stateless and short:** two lines of prose, five for a file header, KDoc tags
   excepted. `./gradlew commentLength` enforces it.
8. **One component per file, 300 lines at most,** named after it. `./gradlew fileLength`.
9. **A new symbol means re-running `tools/subset-font.py`.** `GlyphCoverageTest` catches it.
10. **Geometry is tested on a device,** as relations between measured edges rather than
    numbers, which change with the font.
