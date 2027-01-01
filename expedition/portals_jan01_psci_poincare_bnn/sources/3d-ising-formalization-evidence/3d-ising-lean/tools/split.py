"""Reproduce the modular comparator inputs using only the two Mathlib-only specifications.

Lean caches auxiliary proofs within a module. Keep the original definition boundaries
so references to generated declarations match exactly. Never read solution sources.
"""
import argparse
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "Verification" / "Statements"

# Module, section heading in Challenges/PaperI.lean, prerequisites.
PAPER_I = [
    ("PressureSeries", "Finite boxes and the high-temperature pressure series", []),
    ("Spins", "Spins", ["PressureSeries"]),
    ("EqualTransverse", "Equal transverse couplings", ["PressureSeries"]),
    ("Regularity", "Rational functions regular at a point", []),
    ("MixedJets", "Transverse coefficients and mixed jets", ["EqualTransverse"]),
    ("HasseDerivatives", "Hasse derivatives and Laurent series", []),
    ("ModTwoJets", "Jets in characteristic two", ["HasseDerivatives"]),
    ("ThermodynamicJets", "Thermodynamic series and weighted jet spans", ["PressureSeries", "ModTwoJets"]),
    ("Growth", "The growth condition", ["ThermodynamicJets"]),
    ("PlusBoundary", "Plus boundary conditions and the finite-volume sum", ["Spins"]),
    ("MeromorphicSeries", "Series for the meromorphic transcendence theorem", ["PressureSeries"]),
    ("GeometricBounds", "Geometric bounds on coefficients", []),
    ("RationalPressure", "The pressure over the rationals", ["MeromorphicSeries"]),
    ("LowTemperature", "The formal low-temperature series", ["MixedJets", "PlusBoundary"]),
    ("LowTemperatureAnalysis", "Analytic functions at low temperature", ["LowTemperature"]),
    ("LaurentAlgebra", "Laurent series over the complex numbers", []),
    ("SlitDomain", "Pressure and partition function on a slit domain", ["LowTemperatureAnalysis"]),
    ("AnisotropicFunctions", "Anisotropic pressures and their derivatives", ["LowTemperatureAnalysis"]),
    ("OrdinaryDerivatives", "Ordinary transverse derivatives on a domain", ["LowTemperatureAnalysis"]),
    ("PartitionFunction", "The partition function per site", ["RationalPressure"]),
    ("MeromorphicField", "The field of meromorphic germs", ["MeromorphicSeries", "GeometricBounds"]),
]


def imports(paper, deps):
    if not deps:
        return "import Verification.Statements.Prelude\n"
    return "".join(f"import Verification.Statements.{paper}.{name}\n" for name in deps)


def split():
    out = {"Prelude.lean": "module\n\npublic import Mathlib\n"}
    for paper, path, ns in [("PaperI", "Challenges/PaperI.lean", "Ising3D"),
                            ("PaperII", "Challenges/PaperII.lean", "IsingGalois")]:
        source = (ROOT / path).read_text(encoding="utf-8")
        if source.count("/-! # Part II.") != 1 or source.count("/-! # Part I.") != 1:
            raise ValueError(f"Unexpected top-level sections in {paper}")
        part = source.index("/-! # Part II.")
        if paper == "PaperI":
            opening = source[source.index("noncomputable section\n"):source.index("/-! # Part I.")]
            blocks = re.split(r"(?=^/-! ## )", source[:part], flags=re.M)[1:]
            # Some sections have an explanatory paragraph in the same doc comment.
            headings = [block.splitlines()[0].removesuffix(" -/") for block in blocks]
            if headings != [f"/-! ## {title}" for _, title, _ in PAPER_I]:
                raise ValueError("Paper I definition headings or their order changed")
            chunks = [(item[0], block) for item, block in zip(PAPER_I, blocks)]
            deps = {key: required for key, _, required in PAPER_I}
        else:
            opening = source[source.index("open Polynomial Filter Topology Metric MeasureTheory\n"):
                             source.index("/-! # Part I.")]
            start = source.index("/-! # Part I.")
            germ = source.rindex("/-- ", start, source.index("def IsExactPressureGerm "))
            after = source.index("/-! ## 6. Differential transcendence · C69\n", germ)
            three = source.index("/-! ## Three consecutive terms", after)
            # The germ has its own module. This keeps Lean from reusing auxiliary
            # proofs generated earlier for alphaV and truncatedPressure.
            chunks = [("Model", source[start:germ] + source[after:three]),
                      ("PressureGerm", source[germ:after]),
                      ("ThreeTerms", source[three:part])]
            deps = {"Model": [], "PressureGerm": ["Model"], "ThreeTerms": ["Model"]}
        for name, chunk in chunks:
            out[f"{paper}/{name}.lean"] = (
                imports(paper, deps[name]) + "\n" + opening + chunk + f"end {ns}\n")
        # The complete theorem section, with its original scopes and closing commands.
        out[f"{paper}.lean"] = imports(paper, list(deps)) + "\n" + opening + source[part:]
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the derived sources")
    args = parser.parse_args()
    files = split()
    if args.write:
        for name, data in files.items():
            path = DEST / name
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_bytes(data.encode("utf-8"))
    actual = {p.relative_to(DEST).as_posix(): p.read_bytes() for p in DEST.rglob("*.lean")}
    changed = [f for f in sorted(set(actual) | set(files))
               if f not in files or actual.get(f) != files[f].encode("utf-8")]
    if changed:
        raise SystemExit("Unexpected, missing or modified files: " + ", ".join(changed))
    print(f"All {len(files)} comparator modules match the two standalone challenges.")
