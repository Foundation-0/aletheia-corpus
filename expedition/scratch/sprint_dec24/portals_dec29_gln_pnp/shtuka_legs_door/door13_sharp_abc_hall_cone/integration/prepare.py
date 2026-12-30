"""Reproducible local ports of the named proof sources. Input files are immutable."""
from pathlib import Path
import sys

root = Path(__file__).resolve().parent / ".build"
if "steps" in sys.argv:
    for step, cut in ((16, 24), (32, 4464)):
        p = root / f"RationalAbcStep{step}.lean"
        s = p.read_text()
        key = "theorem " + ("second_branch_lt_first" if step == 16 else "exponent_lt_step16")
        i = s.index("  omega", s.index(key))
        s = s[:i] + f"  by_cases big : {cut} ≤ n\n  · omega\n  · interval_cases n <;> decide" + s[i+7:]
        p.write_text(s)
if "port" in sys.argv:
    src = (root / "Sub74ProjectiveAbc.lean").read_text()
    src = src[:src.index("/-! #### Headline Universal")]
    src = src.replace("import New.WittVanishing.Main", "import AbcImproved.Vanishing")
    src = src.replace("import New.Vojta.Abc.Rational", "import AbcImproved.Rational")
    src = src.replace("Sub74ProjectiveAbc", "SharpProjective")
    src = src.replace("2 ^ 35", "211815584").replace("2 ^ 13", "6464")
    src = "-- Door 13 port of math0 #268 through projective_abc_of_Bexp. Uses #199 range.\n" + src
    (root / "SharpProjective.lean").write_text(src + "\nend RationalAbc\nend SharpProjective\n#print axioms SharpProjective.projective_abc_of_Bexp\n")
