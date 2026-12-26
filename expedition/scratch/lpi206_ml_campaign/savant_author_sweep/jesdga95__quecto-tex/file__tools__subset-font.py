#!/usr/bin/env python3
"""Rebuilds the bundled font from Noto Sans Math, cut down to what the reader can emit.

Run after adding anything to TEX_SYMBOLS, TEX_PUNCTUATION, TEX_ACCENTS, TEX_BLACKBOARD or
TEX_DELIMITERS. GlyphCoverageTest is what fails on a device if this was not run.

    python3 -m venv .venv && .venv/bin/pip install fonttools brotli
    .venv/bin/python tools/subset-font.py
"""
import re
import pathlib
import subprocess
import sys
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "quecto-tex/src/main/java/com/jgulfo/tex"
OUT = ROOT / "quecto-tex/src/main/res/font/noto_sans_math_subset.ttf"

# The upstream this is cut from. Pinned, so a rebuild produces the same font.
UPSTREAM = (
    "https://cdn.jsdelivr.net/npm/@fontsource/noto-sans-math@5.3.0"
    "/files/noto-sans-math-latin-400-normal.woff2"
)


def table(text, name):
    """The right-hand side of every `"x" to "y"` pair inside a named table."""
    start = text.index(name)
    depth, at = 0, text.index("(", start)
    begin = at
    while at < len(text):
        if text[at] == "(":
            depth += 1
        elif text[at] == ")":
            depth -= 1
            if depth == 0:
                break
        at += 1
    return re.findall(r'to\s+"((?:[^"\\]|\\.)*)"', text[begin:at])


def unescape(s):
    """Kotlin escapes only. A blanket unicode_escape reads the UTF-8 bytes as latin-1."""
    s = re.sub(r"\\u([0-9A-Fa-f]{4})", lambda m: chr(int(m.group(1), 16)), s)
    return s.replace("\\\\", "\\").replace('\\"', '"').replace("\\n", "\n").replace("\\t", "\t")


def vocabulary():
    chars = set()
    symbols = (SRC / "TexSymbols.kt").read_text()
    for name in ("TEX_SYMBOLS", "TEX_PUNCTUATION", "TEX_BLACKBOARD"):
        for value in table(symbols, name):
            chars.update(unescape(value))
    for code in re.findall(r"'\\u([0-9A-Fa-f]{4})'", symbols):
        chars.add(chr(int(code, 16)))
    for value in table((SRC / "TexCommands.kt").read_text(), "TEX_DELIMITERS"):
        chars.update(unescape(value))
    # Written straight out by the reader rather than looked up in a table.
    chars.update("0123456789.abcdefghijklmnopqrstuvwxyz")
    chars.update("ABCDEFGHIJKLMNOPQRSTUVWXYZ")
    chars.update("+-=<>()[]{}|/,;:!?'\"*@#%&_^~−′")
    # The Mathematical Italic alphabets, which is what a variable is actually set in. Planck's
    # constant took the italic h's place in Unicode, so that one letter comes from elsewhere.
    # U+1D455 is unassigned: Planck's constant at U+210E took the italic h's place, which is
    # why MathItalic.kt maps that one letter there and why this skips the hole.
    chars.update(chr(0x1D44E + i) for i in range(26) if 0x1D44E + i != 0x1D455)
    chars.update(chr(0x1D434 + i) for i in range(26))
    chars.add("\u210e")
    return {c for c in chars if ord(c) > 32}


# Roboto's vertical metrics at 1000 units per em, which is the box every proportion in
# MathMetrics was tuned against. Noto Sans Math's own box is 27% taller and its descent 73%
# deeper, and since the dials are fractions of a measured box, that moved all of them at once.
ROBOTO_BOX = {
    "ascent": 928,
    "descent": -244,
    # The clipping metrics stay generous: only the radical's ink reaches past the ascent, and
    # a root is drawn as a path rather than set as a glyph, so nothing normally rides that high.
    "win_ascent": 1100,
    "win_descent": 271,
}


def normalise(path):
    """Puts the font in a Roboto-sized box, so a measured baseline means what it used to."""
    from fontTools.ttLib import TTFont

    font = TTFont(path)
    upem = font["head"].unitsPerEm
    scale = upem / 1000
    hhea, os2 = font["hhea"], font["OS/2"]
    hhea.ascent = round(ROBOTO_BOX["ascent"] * scale)
    hhea.descent = round(ROBOTO_BOX["descent"] * scale)
    hhea.lineGap = 0
    os2.sTypoAscender = hhea.ascent
    os2.sTypoDescender = hhea.descent
    os2.sTypoLineGap = 0
    os2.usWinAscent = round(ROBOTO_BOX["win_ascent"] * scale)
    os2.usWinDescent = round(ROBOTO_BOX["win_descent"] * scale)
    # Off, so the platform reads hhea rather than the typo metrics, the way Roboto is read.
    os2.fsSelection &= ~(1 << 7)
    font.save(path)
    print(f"box normalised to {hhea.ascent}/{hhea.descent} at {upem} upem")


def main():
    work = ROOT / "build" / "font"
    work.mkdir(parents=True, exist_ok=True)
    source = work / "upstream.woff2"
    if not source.exists():
        urllib.request.urlretrieve(UPSTREAM, source)

    chars = vocabulary()
    text = work / "vocabulary.txt"
    text.write_text("".join(sorted(chars)))
    print(f"{len(chars)} characters")

    OUT.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(
        [
            sys.executable, "-m", "fontTools.subset", str(source),
            f"--text-file={text}",
            f"--output-file={OUT}",
            # Positions the combining marks \hat, \bar and \vec put on a letter.
            "--layout-features=ccmp,mark,mkmk",
            # The MATH table is a whole layout engine's worth of data this does not read,
            # and hinting is half the remaining bytes for no gain at phone resolutions.
            "--drop-tables+=MATH",
            "--no-hinting",
            "--notdef-outline",
            "--recommended-glyphs",
        ],
        check=True,
    )
    normalise(OUT)
    print(f"{OUT.relative_to(ROOT)}  {OUT.stat().st_size} bytes")


if __name__ == "__main__":
    main()
