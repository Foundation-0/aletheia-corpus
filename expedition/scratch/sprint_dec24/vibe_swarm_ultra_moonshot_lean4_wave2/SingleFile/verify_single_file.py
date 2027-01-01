"""Reconstruct and verify the single-file variants from the frozen modular edition."""
from hashlib import sha256
from pathlib import Path
import re
import runpy
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
MANIFEST = "807e53b488768f89527592fa7ae9d93e03887820d4c2d64016ea34e11f61a9ae"


def check(ok, problem):
    if not ok:
        raise ValueError(problem)


def validated_inputs():
    data = (ROOT / "SHA256SUMS.txt").read_bytes()
    check(sha256(data).hexdigest() == MANIFEST, "modular manifest")
    for line in data.decode("utf-8").splitlines():
        h, rel = line.split("  ", 1)
        check(sha256((ROOT / rel).read_bytes()).hexdigest() == h, "changed input " + rel)


def assemble(name, spec, syntax):
    _, target, _, _, univs, base, _, _ = spec
    # All original dependencies live in this pinned Mathlib distribution.
    # The two restricted imports alone do not provide the Formula development.
    extra = ("Mathlib",) if name == "FormulaHitting" else ()
    header = "".join("import " + item + "\n" for item in base + extra)
    seen, pending, parts = set(), set(), []
    private = set()
    raw = (ROOT / (name + "Proof.lean")).read_text(encoding="utf-8")
    if name == "EuclideanRamseySpherical":
        return raw, 0, 0, extra

    def visit(mod):
        if mod == "Mathlib" or mod.startswith("Mathlib.") or mod == "Lean.Elab.Tactic.Omega":
            return
        check(mod.startswith("OAI.") and mod not in pending, "foreign or cyclic import " + mod)
        if mod in seen:
            return
        pending.add(mod)
        path = Path(*mod.split(".")).with_suffix(".lean")
        text = (ROOT / path).read_text(encoding="utf-8")
        _, deps, _, _ = syntax(text)
        for dep in deps:
            visit(dep)
        body = text[text.index("namespace OAI\n"):].rstrip()
        check(body.endswith("\nend OAI"), mod + " needs an explicit closing namespace")
        check(syntax(body)[0] == syntax(text)[0][sum(
            1 + len(re.findall(r"[\w']+|\S", d)) for d in deps):], mod + " preamble loss")
        for key in re.findall(r"(?m)^private (?:theorem|def) ([\w']+)", body):
            check(key not in private, "overlapping private declaration " + key)
            private.add(key)
        parts.append("-- openai/math, lean/" + path.as_posix() + "\n" + body)
        pending.remove(mod)
        seen.add(mod)

    for dep in syntax(raw)[1]:
        visit(dep)
    # Every helper universe and local instance is scoped by its own namespace.
    # Keeping the separate namespace openings preserves the source boundaries.
    tail = raw[raw.index("/- uncompiled_source"):]
    note = ("\n/- uncompiled_source\n"
            "   Single-file edition, Apache-2.0, openai/math. The lower modules are\n"
            "   in dependency order with their original namespace boundaries. -/\n\n")
    merged = header + note + "\n\n".join(parts) + "\n\n" + tail
    check(syntax(tail)[2] == univs.split(), "public universe declaration " + target)
    return merged, len(seen), len(private), extra


def main():
    check(sys.argv[1:] in ([], ["--write"]), "use no arguments to check or --write to reproduce")
    validated_inputs()
    audit = runpy.run_path(str(ROOT / "verify_lean4_wave2_independent.py"))
    static = runpy.run_path(str(ROOT / "verify_lean4_wave2_static.py"))
    syntax = audit["syntax"]
    live = (ROOT / "refs").exists()
    print("uncompiled_source | comparison", "live and pinned" if live else "pinned")
    for name, spec in static["TARGETS"].items():
        ns, target, _, _, _, base, _, _ = spec
        dest = HERE / (name + "Proof.lean")
        root = (ROOT / dest.name).read_text(encoding="utf-8")
        static["inspect"](name, root, live)
        text, count, private, extra = assemble(name, spec, syntax)
        check(count == {"FormulaHitting": 23, "ProjectionVolume": 28,
                        "EuclideanRamseySpherical": 0, "GrothendieckElementaryExpansion": 55}[name],
              "support closure " + name)
        if sys.argv[1:]:
            dest.write_bytes(text.encode("utf-8"))
        check(dest.read_bytes() == text.encode("utf-8"), "different bytes " + name)
        deps, _, line, scopes, sig = static["parse"](text, target)
        check(scopes == ["OAI", ns] and sig == static["parse"](root, target)[-1], "signature " + name)
        check(deps == list(base + extra), "imports " + name)
        tokens, imports, _, decls = syntax(text)
        key = audit["TOKEN"].findall(audit["HEADERS"][name][2])
        [(pos, path, at)] = [(p, n, a) for t, p, n, a in decls if t == target]
        check(path == ("OAI", ns) and pos > 0 and tokens[pos:pos+len(key)] == key
              and imports == deps and at == line, "independent parse " + name)
        print(dest.name, "target line", line, "inlined", count, "private", private,
              "imports", "exact" if not extra else "+ Mathlib")
    print("PASS | reconstructed bytes, scopes, active tokens, target declarations and dependency order")


if __name__ == "__main__":
    main()
