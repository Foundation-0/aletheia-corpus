#!/usr/bin/env python3
"""Independent exact verifier for Foundation-0/math0 PR #291 (LPI-200).

Zero shared code with scripts/lean_closure.py: this file does not import it, does
not use the `re` module, and re-derives every count with its own scanner.
Integer arithmetic only (0 floats), no bare `assert` (every check goes through
`check`, which records and reports). Exit code 0 only if every check passes.

Usage: python3 -I -B verify_pr291.py
Expects, relative to this file's directory:
  pr291_repo/   checkout of PR head cd2afeb94a6dcb611016da22cff71effddb48080
  bsd-further/  checkout of 1446e4a2e8e4e4ca21710aa47ace935c2db14e9f
"""
import hashlib
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok), detail))
    print(("PASS " if ok else "FAIL ") + name + ((" | " + detail) if detail else ""))
    return bool(ok)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


# ---------- independent Lean header scanner (no regex, own state machine) ----------

def header_imports(data):
    """Return the module names imported in the header of one .lean source.

    Independent implementation: byte-level scan, explicit comment-depth counter,
    whitespace tokenisation by hand. Header ends at the first line whose first
    token is not an import command, `module`, or `prelude`.
    """
    # Strip comments with an explicit depth counter over bytes.
    out = bytearray()
    depth = 0
    i = 0
    n = len(data)
    while i < n:
        two = data[i:i + 2]
        if depth == 0 and two == b"--":
            j = data.find(b"\n", i)
            i = n if j < 0 else j
        elif two == b"/-":
            depth += 1
            i += 2
        elif depth > 0 and two == b"-/":
            depth -= 1
            i += 2
        elif depth > 0:
            i += 1
        else:
            out.append(data[i])
            i += 1
    found = []
    for raw in bytes(out).split(b"\n"):
        tokens = raw.split()
        if not tokens:
            continue
        words = [t.decode("utf-8", "replace") for t in tokens]
        if words[0] in ("module", "prelude"):
            continue
        # import command: optional modifiers, then 'import', optional 'all', then name
        k = 0
        while k < len(words) and words[k] in ("public", "private", "meta"):
            k += 1
        if k < len(words) and words[k] == "import":
            k += 1
            if k < len(words) and words[k] == "all":
                k += 1
            if k < len(words):
                found.append(words[k])
            continue
        break
    return found


def count_lines_bytes(data):
    """Line count and byte count, derived independently (binary mode)."""
    lines = data.count(b"\n") + (1 if data and not data.endswith(b"\n") else 0)
    return lines, len(data)


def module_path(base, module):
    return os.path.join(base, *module.split(".")) + ".lean"


def closure(base, roots, local_roots, allow_roots):
    """Breadth-first import closure. Returns (modules->(lines,bytes), errors)."""
    seen = {}
    errors = []
    queue = list(roots)
    while queue:
        mod = queue.pop(0)
        if mod in seen:
            continue
        path = module_path(base, mod)
        if not os.path.isfile(path):
            errors.append("missing module %s (%s)" % (mod, path))
            continue
        with open(path, "rb") as f:
            data = f.read()
        lines, nbytes = count_lines_bytes(data)
        seen[mod] = (lines, nbytes)
        for dep in header_imports(data):
            top = dep.split(".")[0]
            if top in local_roots:
                queue.append(dep)
            elif top not in allow_roots:
                errors.append("disallowed import %s in %s" % (dep, path))
    return seen, errors


def totals(seen):
    mods = len(seen)
    lines = sum(v[0] for v in seen.values())
    nbytes = sum(v[1] for v in seen.values())
    return mods, lines, nbytes


def git_tracked(base, patterns):
    out = subprocess.run(
        ["git", "-c", "core.quotepath=false", "ls-files", "--"] + patterns,
        cwd=base, capture_output=True, text=True, check=True).stdout
    return sorted(l for l in out.splitlines() if l)


def main():
    math0 = os.path.join(HERE, "pr291_repo")
    bsd = os.path.join(HERE, "bsd-further")
    lean_base = os.path.join(math0, "lean")

    # --- provenance hashes (for the receipt) ---
    for rel in ["pr291_repo/scripts/lean_closure.py",
                "pr291_repo/scripts/test_lean_closure.py",
                "pr291_repo/studies/bsd-further-transfers/bridge/WeakBSDBridge.lean",
                "pr291_repo/studies/bsd-further-transfers/hasse-weil/HasseWeilRat.lean",
                "pr291_repo/studies/bsd-further-transfers/hasse-weil/Check.lean"]:
        p = os.path.join(HERE, rel)
        print("SHA256 %s %s" % (sha256_file(p), rel))
    print("SHA256 %s verify_pr291.py (this file)" % sha256_file(os.path.abspath(__file__)))

    # --- head SHAs ---
    def head(repo):
        return subprocess.run(["git", "rev-parse", "HEAD"], cwd=repo,
                              capture_output=True, text=True, check=True).stdout.strip()
    check("pr291_repo HEAD == cd2afeb94a6dcb611016da22cff71effddb48080",
          head(math0) == "cd2afeb94a6dcb611016da22cff71effddb48080", head(math0))
    check("bsd-further HEAD == 1446e4a2e8e4e4ca21710aa47ace935c2db14e9f",
          head(bsd) == "1446e4a2e8e4e4ca21710aa47ace935c2db14e9f", head(bsd))
    dirty = subprocess.run(["git", "status", "--porcelain"], cwd=bsd,
                           capture_output=True, text=True, check=True).stdout.strip()
    check("bsd-further checkout is unmodified", dirty == "", dirty[:200])

    # --- claim 1: math0 tree closure (PR: 266 modules, 80,191 lines) ---
    allow = {"Mathlib", "FormalConjectures", "Lean", "Std", "Init", "Batteries"}
    seen, errors = closure(lean_base, ["Math0"], {"Math0"}, allow)
    check("math0 closure from Math0 has no errors", not errors, "; ".join(errors[:3]))
    m, l, b = totals(seen)
    check("math0 module count == 266", m == 266, "got %d" % m)
    check("math0 line count == 80191", l == 80191, "got %d" % l)
    check("math0 byte count == 3771320", b == 3771320, "got %d" % b)

    reached = sorted(os.path.relpath(module_path(lean_base, mod), lean_base).replace(os.sep, "/")
                     for mod in seen)
    tracked = git_tracked(lean_base, ["Math0.lean", "Math0/*.lean"])
    check("math0 tracked set == reached set (no orphan, no untracked)",
          tracked == reached,
          "tracked=%d reached=%d diff=%s" % (len(tracked), len(reached),
                                             sorted(set(tracked) ^ set(reached))[:5]))

    # --- claim 1b: every Statements file reached from Math0.Statements ---
    seen_s, errors_s = closure(lean_base, ["Math0.Statements"], {"Math0"}, allow)
    check("Math0.Statements closure has no errors", not errors_s, "; ".join(errors_s[:3]))
    stmt_files = []
    sdir = os.path.join(lean_base, "Math0", "Statements")
    for root, _dirs, files in os.walk(sdir):
        for fn in files:
            if fn.endswith(".lean"):
                stmt_files.append(os.path.relpath(os.path.join(root, fn), lean_base)
                                  .replace(os.sep, "/"))
    reached_s = set(os.path.relpath(module_path(lean_base, mod), lean_base).replace(os.sep, "/")
                    for mod in seen_s)
    missing = sorted(set(stmt_files) - reached_s)
    check("all %d Statements files reached from Math0.Statements" % len(stmt_files),
          not missing, "missing=%s" % missing[:5])

    # --- claim 2: bsd-further full proof count (PR: 14,016 / 1,925,837 / 73,680,086) ---
    bsd_allow = {"Mathlib", "Lean", "Std", "Init"}
    full, errors_f = closure(bsd, ["OAI.NumberTheory.BSD.WeakBSD"], {"OAI"}, bsd_allow)
    check("bsd-further full closure has no errors", not errors_f, "; ".join(errors_f[:3]))
    m, l, b = totals(full)
    check("bsd-further full modules == 14016", m == 14016, "got %d" % m)
    check("bsd-further full lines == 1925837", l == 1925837, "got %d" % l)
    check("bsd-further full bytes == 73680086", b == 73680086, "got %d" % b)

    # --- claim 3: Hasse-Weil subset (PR: 1,405 / 188,376 / 7,211,768) ---
    hw_roots = ["OAI.NumberTheory.RankCircuits.LT.Coda",
                "OAI.NumberTheory.BSD.RADCOM.C09.Energy.Analytic",
                "OAI.NumberTheory.RankCircuits.Analytic.HW.Model",
                "OAI.NumberTheory.RankCircuits.XL.Classic.Song",
                "OAI.NumberTheory.Transcendence.Modularity.GalEC.Model",
                "OAI.NumberTheory.BSD.AtlasEuler"]
    hw, errors_h = closure(bsd, hw_roots, {"OAI"}, bsd_allow)
    check("bsd-further HW closure has no errors", not errors_h, "; ".join(errors_h[:3]))
    m, l, b = totals(hw)
    check("HW subset modules == 1405", m == 1405, "got %d" % m)
    check("HW subset lines == 188376", l == 188376, "got %d" % l)
    check("HW subset bytes == 7211768", b == 7211768, "got %d" % b)
    check("HW subset is contained in the full closure",
          set(hw) <= set(full),
          "extra=%s" % sorted(set(hw) - set(full))[:5])

    # --- claim 4: the six HW root modules exist at the pin ---
    for r in hw_roots:
        check("HW root exists: %s" % r, os.path.isfile(module_path(bsd, r)))

    # --- negative controls: the checks must have teeth ---
    import tempfile
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(os.path.join(d, "P"))
        with open(os.path.join(d, "P.lean"), "wb") as f:
            f.write(b"import P.A\n")
        with open(os.path.join(d, "P", "A.lean"), "wb") as f:
            f.write(b"import Elsewhere.X\n")
        with open(os.path.join(d, "P", "Orphan.lean"), "wb") as f:
            f.write(b"def o := 1\n")
        subprocess.run(["git", "init", "-q", d], check=True)
        subprocess.run(["git", "-C", d, "add", "-A"], check=True)
        seen_nc, errors_nc = closure(d, ["P"], {"P"}, {"Mathlib"})
        check("negative control: disallowed import is flagged",
              any("Elsewhere.X" in e for e in errors_nc), "; ".join(errors_nc))
        reached_nc = sorted(os.path.relpath(module_path(d, mod), d).replace(os.sep, "/")
                            for mod in seen_nc)
        tracked_nc = git_tracked(d, ["P.lean", "P/*.lean"])
        check("negative control: orphan tracked file is flagged",
              tracked_nc != reached_nc,
              "tracked=%s reached=%s" % (tracked_nc, reached_nc))
        # comment-nesting control: an 'import' inside a nested comment must not count
        with open(os.path.join(d, "P", "A.lean"), "wb") as f:
            f.write(b"/- outer\n/- import Fake.Inner -/\nstill comment -/\nimport P.B\n")
        with open(os.path.join(d, "P", "B.lean"), "wb") as f:
            f.write(b"def b := 1\n")
        imps = header_imports(open(os.path.join(d, "P", "A.lean"), "rb").read())
        check("negative control: nested-comment import ignored, real import kept",
              imps == ["P.B"], "got %s" % imps)

    # --- summary ---
    failed = [r for r in RESULTS if not r[1]]
    print("----")
    print("%d checks, %d failed" % (len(RESULTS), len(failed)))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
