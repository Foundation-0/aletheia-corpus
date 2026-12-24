# quecto-tex

LaTeX maths for Jetpack Compose. About 1,500 lines, one 33KB font, no dependency but Compose,
and roughly 55KB of a release APK measured by building one with it and one without.

```kotlin
val formula = Formula.parse("""\int_0^\infty e^{-x^2}\,dx = \frac{\sqrt{\pi}}{2}""")

if (formula != null) {
    TexFormula(formula, colour = MaterialTheme.colorScheme.onSurface, size = 16.sp)
} else {
    Text(source)  // it could not be read, so the source is what a reader gets
}
```

That is the whole API. Reading and drawing are separate because only reading can fail:
`Formula.parse` returns null rather than guessing, and a reader can follow LaTeX source but
cannot tell that a formula was drawn wrong.

## Getting it

Not on Maven Central yet. Clone it beside your project, add it to `settings.gradle.kts`:

```kotlin
includeBuild("../quecto-tex")
```

then depend on it as though it were published and Gradle substitutes the local project:

```kotlin
implementation("com.jgulfo:quecto-tex:0.1.0-SNAPSHOT")
```

## What it draws

TeX's box-and-glue model, cut to what a model actually writes: fractions, roots, scripts, big
operators, matrices, cases, aligned blocks and stretchy brackets. Bars, radicals and brackets
are **stroked paths sized to their content**, which is what lets a bracket grow over four
matrix rows without a font carrying every size of it. Variables use the Mathematical Italic
alphabet, so the slant is drawn rather than sheared on.

Not inline maths, which keeps its source. Not text selection. Not `\overline`, `\overbrace`
or `\substack`, which come back `null` rather than as a wrong drawing.

The bundled font is Noto Sans Math, subset to the 317 characters the reader can emit and
metric-normalised to Roboto's box. That is for determinism, not coverage: every proportion is
a fraction of a *measured* box. `tools/subset-font.py` rebuilds it and `GlyphCoverageTest`
fails when `TexSymbols.kt` outgrows it.

Those proportions all live in `MathMetrics`, tuned on a phone rather than guessed.
`./gradlew :tuner:installRelease` puts formulas above and sliders below, with a button that
copies the whole set to the clipboard.

## Tests

```
./gradlew verify                                 # length checks, detekt, lint, 25 unit tests
./gradlew :quecto-tex:connectedDebugAndroidTest  # 19 geometry tests, on a real screen
```

Geometry assertions are relations between measured edges, never numbers, because the numbers
come from the font.

## Licence

Apache-2.0. The bundled font is Noto Sans Math, copyright 2022 Google LLC under
[OFL-1.1](OFL.txt), with no Reserved Font Name.
