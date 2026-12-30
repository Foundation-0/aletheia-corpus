#!/usr/bin/env python3
"""Deterministic static auditor for constantterm/gln Challenge.lean.

Purely textual: never runs Lean.  Name resolution approximates Lean's
(namespace prefixes, `open`, dotted projections); it is an index/closure aid,
NOT an elaborator.  Limits are printed with the results.

Usage:
  audit_gln_challenge.py                 full audit (JSON on stdout)
  audit_gln_challenge.py --show NAME     print a declaration with its line numbers
  audit_gln_challenge.py --closure NAME  list transitive in-file dependencies
  audit_gln_challenge.py --mathlib DIR   also classify external leaves against a Mathlib tree
"""
import argparse
import bisect
import collections
import hashlib
import json
import os
import re
import sys

sys.dont_write_bytecode = True

HERE = os.path.dirname(os.path.abspath(__file__))
RAW = os.path.normpath(os.path.join(HERE, "..", "raw"))
LEAN = os.path.join(RAW, "mit_gln_challenge.lean")
COMP = os.path.join(RAW, "mit_gln_comparator.json")
SHA = {
    LEAN: "7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d",
    COMP: "ed38cb3f4b485b1110c11b77529d609d00f75b31283bc1e75ced2452e8e7b18e",
}

MODS = r"(?:(?:@\[[^\]]*\]|private|protected|noncomputable|unsafe|partial|scoped|local|nonrec|public|meta)\s+)*"
DECL_KW = ("def|abbrev|structure|class inductive|class|inductive|theorem|lemma|axiom|opaque|instance|"
           "irreducible_def|alias|macro|elab|syntax|notation|infixl|infixr|infix|prefix|postfix")
CMD_RE = re.compile(
    r"^(?P<mods>" + MODS + r")(?P<kw>" + DECL_KW +
    r"|namespace|section|end|open|variable|variables|attribute|set_option|new_file|export|import|"
    r"include|omit|universe|deriving|mutual)\b(?P<rest>.*)$")
IDENT = r"[^\W\d][\w'!?₀-₉ᵢⱼₐ-ₜ]*"
IDENT_RE = re.compile(r"(?<![\w.'])(?:_root_\.)?" + IDENT + r"(?:\.(?:" + IDENT + r"|\d+))*")
ALARM = ["axiom", "opaque", "unsafe", "implemented_by", "extern", "csimp", "macro", "macro_rules", "elab",
         "elab_rules", "syntax", "notation", "simproc", "run_cmd", "run_meta", "initialize", "native_decide",
         "partial", "sorry", "sorryAx", "Classical.choose", "Classical.choice", "Classical.epsilon",
         "Nonempty.some", "choose", "unsafeCast", "lcProof", "ofReduceBool", "trustCompiler", "modifyEnv",
         "addDecl", "debug.skipKernelTC", "reducible", "irreducible"]


class AuditError(RuntimeError):
    pass


def require(cond, msg):
    if not cond:
        raise AuditError(msg)


def read_checked(path):
    with open(path, "rb") as fh:
        data = fh.read()
    got = hashlib.sha256(data).hexdigest()
    require(got == SHA[path], "sha256 mismatch for %s: %s" % (path, got))
    return data.decode("utf-8")


def blank_comments(src):
    """Replace comments and string bodies by spaces, keeping offsets and newlines."""
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        two = src[i:i + 2]
        if depth:
            if two == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif two == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if src[i] == "\n" else " ")
                i += 1
        elif two == "/-":
            depth = 1
            out.append("  ")
            i += 2
        elif two == "--":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            body = src[i:min(j + 1, n)]
            out.append("".join("\n" if c == "\n" else " " for c in body))
            i = j + 1
        else:
            out.append(src[i])
            i += 1
    text = "".join(out)
    require(len(text) == len(src), "comment blanking changed length")
    return text


class Decl:
    __slots__ = ("name", "kind", "mods", "line", "end", "ns", "opens", "vars", "code", "sorries")

    def __init__(self, **kw):
        for k in self.__slots__:
            setattr(self, k, kw.get(k))


def split_name(rest):
    m = re.match(r"\s*(?:\(priority\s*:=[^)]*\)\s*)?(" + IDENT + r"(?:\.(?:" + IDENT + r"))*)", rest)
    return m.group(1) if m else None


def parse(src):
    text = blank_comments(src)
    lines = text.split("\n")
    # command starts: column-0 keyword lines (this file is formatted that way)
    starts = [k for k, ln in enumerate(lines) if CMD_RE.match(ln) or re.match(r"^@\[[^\]]*\]\s*$", ln)]
    cmds = []
    for a, b in zip(starts, starts[1:] + [len(lines)]):
        cmds.append((a, b))
    decls, raw_cmds = [], []
    scopes = [("root", "", [], [])]  # kind, name, opens, variables
    pending = None
    for a, b in cmds:
        m = CMD_RE.match(lines[a])
        body = "\n".join(lines[a:b]).rstrip()
        if m is None:  # attribute-only line, glue to following decl
            pending = a
            continue
        kw, rest = m.group("kw"), m.group("rest")
        begin = a if pending is None else pending
        pending = None
        ns = ".".join(s[1] for s in scopes if s[0] == "namespace" and s[1])
        raw_cmds.append((kw, a + 1, body))
        if kw == "namespace":
            for part in rest.strip().split("."):
                scopes.append(("namespace", part, [], []))
        elif kw == "section":
            scopes.append(("section", rest.strip(), [], []))
        elif kw == "end":
            require(len(scopes) > 1, "unbalanced end at line %d" % (a + 1))
            name = rest.strip()
            parts = name.split(".") if name else [""]
            require(len(scopes) > len(parts), "unbalanced end at line %d" % (a + 1))
            got = [s[1] for s in scopes[-len(parts):]]
            require(got == parts, "end mismatch at line %d: %r vs %r" % (a + 1, parts, got))
            del scopes[-len(parts):]
        elif kw == "open":
            toks = body[4:]
            toks = re.sub(r"\bin\s*$", "", toks)
            toks = re.split(r"\b(?:hiding|renaming)\b", toks)[0]
            toks = re.sub(r"\([^)]*\)", " ", toks)
            if " in " in body or body.rstrip().endswith(" in"):
                scopes[-1][2].append(("once", [t for t in toks.split() if t not in ("scoped", "private")]))
            else:
                scopes[-1][2].append(("keep", [t for t in toks.split() if t not in ("scoped", "private", "from")]))
        elif kw == "variable":
            scopes[-1][3].append(body[8:])
        elif re.fullmatch(DECL_KW, kw):
            nm = split_name(rest)
            if nm is None or nm in ("where",):
                nm = "_anon_%s_%d" % (kw.replace(" ", "_"), a + 1)
            full = nm[7:] if nm.startswith("_root_.") else (ns + "." + nm if ns else nm)
            opens = [o for s in scopes for grp in s[2] for o in grp[1]]
            varz = "\n".join(v for s in scopes for v in s[3])
            decls.append(Decl(name=full, kind=kw, mods=m.group("mods").strip(), line=begin + 1,
                              end=begin + 1 + body.count("\n") + (a - begin), ns=ns, opens=opens, vars=varz,
                              code=body, sorries=len(re.findall(r"\bsorry\b", body))))
            for s in scopes:
                s[2][:] = [g for g in s[2] if g[0] == "keep"]
    require(len(scopes) == 1, "unclosed scopes: %r" % (scopes[1:],))
    return text, decls, raw_cmds


class Resolver:
    def __init__(self, decls):
        self.by = collections.OrderedDict()
        self.dups = collections.defaultdict(list)
        for d in decls:
            if d.name in self.by:
                self.dups[d.name].append(d.line)
            self.by.setdefault(d.name, d)
        self.types = {d.name for d in decls if d.kind in ("structure", "class", "inductive", "abbrev", "def")}
        self.tails = collections.defaultdict(list)
        for n in self.by:
            self.tails[n.rsplit(".", 1)[-1]].append(n)
        self.namespaces = set()
        for n in self.by:
            p = n.split(".")
            for k in range(1, len(p)):
                self.namespaces.add(".".join(p[:k]))

    def prefixes(self, d):
        out = []
        p = d.ns.split(".") if d.ns else []
        # also the declaration's own name-namespace (e.g. `def Foo.bar` opens Foo)
        own = d.name.split(".")[:-1]
        for base in (own, p):
            for k in range(len(base), 0, -1):
                q = ".".join(base[:k])
                if q not in out:
                    out.append(q)
        opened = []
        for o in d.opens:
            for q in out + [""]:
                c = (q + "." + o) if q else o
                if c in self.namespaces and c not in opened:
                    opened.append(c)
        return out, opened

    def resolve(self, tok, pre, opened):
        if tok.startswith("_root_."):
            tok = tok[7:]
            pre, opened = [], []
        parts = tok.split(".")
        for k in range(len(parts), 0, -1):
            stem = ".".join(parts[:k])
            for q in pre:
                if q + "." + stem in self.by:
                    return q + "." + stem
            for q in opened:
                if q + "." + stem in self.by:
                    return q + "." + stem
            if stem in self.by:
                return stem
        return None

    def deps(self, d, with_vars=True):
        pre, opened = self.prefixes(d)
        hit, ext = set(), set()
        blob = d.code + ("\n" + d.vars if with_vars else "")
        for m in IDENT_RE.finditer(blob):
            t = m.group(0)
            r = self.resolve(t, pre, opened)
            if r and r != d.name:
                hit.add(r)
            elif not r:
                ext.add(t)
        return hit, ext

    def closure(self, root, with_vars=True):
        """Transitive closure.  Generalised dot notation `t.foo` is resolved to every in-file
        declaration `P.foo` whose parent type P is already in the closure (over-approximation)."""
        seen, ext, order, todo = {root}, set(), [], [root]
        fields = set()
        while todo:
            while todo:
                n = todo.pop(0)
                order.append(n)
                h, e = self.deps(self.by[n], with_vars)
                ext |= e
                fields.update(self.dotted(self.by[n], with_vars))
                for x in sorted(h):
                    if x not in seen:
                        seen.add(x)
                        todo.append(x)
            for f in sorted(fields):
                for x in self.tails.get(f, ()):
                    par = x.rsplit(".", 1)[0]
                    if x not in seen and (par in seen or self.alias_parent(par, seen)):
                        seen.add(x)
                        todo.append(x)
        return order, ext

    def alias_parent(self, par, seen):
        """`CF.rk`-style methods can live beside a type abbreviation with the same last name."""
        return par in self.types and par in seen

    def dotted(self, d, with_vars=True):
        blob = d.code + ("\n" + d.vars if with_vars else "")
        return {m.group(1) for m in re.finditer(r"\.(" + IDENT + r")", blob)}


def mathlib_index(root):
    """Best-effort set of fully qualified declaration names of a Mathlib checkout."""
    names = set()
    pat = re.compile(r"^\s*" + MODS + r"(def|abbrev|structure|class|inductive|theorem|lemma|instance|opaque|"
                     r"irreducible_def|namespace|end|section)\b\s*(" + IDENT + r"(?:\.(?:" + IDENT + r"))*)?")
    for dp, dn, fn in os.walk(root):
        dn.sort()
        for f in sorted(fn):
            if not f.endswith(".lean"):
                continue
            with open(os.path.join(dp, f), encoding="utf-8") as fh:
                stack = []
                for ln in fh:
                    m = pat.match(ln)
                    if not m:
                        continue
                    kw, nm = m.group(1), m.group(2)
                    if kw in ("namespace", "section"):
                        stack.append((kw, nm or ""))
                    elif kw == "end":
                        if stack:
                            stack.pop()
                    elif nm:
                        ns = ".".join(s[1] for s in stack if s[0] == "namespace")
                        names.add(nm[7:] if nm.startswith("_root_.") else (ns + "." + nm if ns else nm))
    return names


MARK = ["RiemannHypothesis", "riemannZeta", "completedRiemannZeta", "DirichletCharacter", "LSeries", "Complex.log",
        "Measure", "NumberField", "AdeleRing", "UpperHalfPlane", "Scheme", "Spec", "AbsoluteGaloisGroup",
        "HeightOneSpectrum", "GL", "CuspForm", "ModularForm", "CongruenceSubgroup", "AlgebraicClosure", "haar",
        "WeierstrassCurve", "FiniteAdeleRing", "InfiniteAdeleRing", "MeromorphicOn", "Differentiable", "Gamma"]


def audit(mathlib):
    src = read_checked(LEAN)
    comp = json.loads(read_checked(COMP))
    text, decls, cmds = parse(src)
    rs = Resolver(decls)
    offs = [0]
    for ln in text.split("\n"):
        offs.append(offs[-1] + len(ln) + 1)
    starts = [d.line for d in decls]

    def owner(line):
        k = bisect.bisect_right(starts, line) - 1
        return decls[k] if k >= 0 and line <= decls[k].end else None

    out = collections.OrderedDict()
    out["sha256"] = {os.path.basename(k): v for k, v in SHA.items()}
    out["lines"] = src.count("\n")
    out["kind_counts"] = dict(sorted(collections.Counter(d.kind for d in decls).items()))
    out["command_counts"] = dict(sorted(collections.Counter(c[0] for c in cmds).items()))
    out["duplicate_names_same_file"] = {k: [rs.by[k].line] + v for k, v in sorted(rs.dups.items())
                                        if "_anon_" not in k}
    alarms = collections.OrderedDict()
    for w in ALARM:
        locs = [bisect.bisect_right(offs, m.start()) for m in
                re.finditer(r"(?<![\w.])" + re.escape(w) + r"(?![\w])", text)]
        alarms[w] = {"count": len(locs), "lines": locs[:40]}
    out["alarm_tokens"] = alarms
    # `h.choose` / `.choose_spec` / `.some` are Classical.choice in dotted form
    dotted = collections.OrderedDict()
    for w in ("choose", "choose_spec", "some", "some_mem", "some_spec"):
        locs = [bisect.bisect_right(offs, m.start()) for m in re.finditer(r"\." + w + r"(?![\w])", text)]
        dotted[w] = {"count": len(locs), "lines": locs[:60]}
    out["dotted_choice_tokens"] = dotted
    rh = rs.by.get("Results.riemann_hypothesis_standard_and_pairs")
    require(rh is not None, "RH headline theorem missing")
    tl = text.split("\n")
    out["literal_root_RiemannHypothesis_in_headline"] = [
        [k, " ".join(tl[k - 1].split())] for k in range(rh.line, rh.end + 1)
        if re.search(r"(?<![\w.])_root_\.RiemannHypothesis(?![\w.])", tl[k - 1])]
    targets = comp["theorem_names"]
    tset = set(targets)
    require(len(tset) == len(targets), "duplicate comparator targets")
    out["comparator"] = {"targets": len(targets), "axioms": comp["permitted_axioms"],
                         "proof_N": sum(1 for t in targets if re.search(r"\._proof_\d+", t)),
                         "Results": sum(1 for t in targets if t.startswith("Results.")),
                         "solution_module": comp["solution_module"], "enable_nanoda": comp.get("enable_nanoda")}
    # every sorry: classify
    rows, covered = collections.Counter(), collections.Counter()
    data_sorry, uncovered = [], []
    for m in re.finditer(r"\bsorry\b", text):
        line = bisect.bisect_right(offs, m.start())
        d = owner(line)
        if d is None:
            rows["outside_decl"] += 1
            data_sorry.append(["?", line])
            continue
        rows[d.kind] += 1
        if d.name in tset:
            covered[d.kind] += 1
        elif d.kind in ("theorem", "lemma"):
            if not d.mods.startswith("private"):
                uncovered.append([d.name, line])
        else:
            aux = [t for t in targets if t.startswith(d.name + ".") or t.startswith(d.name + "_")]
            if not aux:
                data_sorry.append([d.name, line])
    out["sorry_by_kind"] = dict(sorted(rows.items()))
    out["sorry_decls_that_are_exact_comparator_targets"] = dict(sorted(covered.items()))
    out["sorry_theorems_not_in_comparator"] = uncovered
    out["sorry_in_def_without_proof_target"] = data_sorry
    named = [t for t in targets if not re.search(r"\._proof_\d+|\._simp_|\.eq_\d|\.match_|\._auto|\._sizeOf", t)]
    out["comparator_named_targets_absent_from_index"] = [t for t in named if t not in rs.by]
    out["theorems_with_real_proof_in_challenge"] = sum(1 for d in decls if d.kind in ("theorem", "lemma")
                                                      and not d.sorries)
    # the `m` indexed at the `elab` command is a syntax variable, not a declaration
    root_level = [d.name for d in decls if "." not in d.name and "_anon_" not in d.name
                  and d.kind not in ("elab", "macro", "syntax", "notation")]
    out["root_level_declarations"] = root_level
    out["root_RiemannHypothesis_defined_in_challenge"] = "RiemannHypothesis" in rs.by
    ml = mathlib_index(mathlib) if mathlib else None
    if ml is not None:
        out["challenge_names_colliding_with_mathlib"] = sorted(n for n in rs.by if n in ml)
    res = collections.OrderedDict()
    for d in decls:
        if not d.name.startswith("Results."):
            continue
        order, ext = rs.closure(d.name)
        _, vext = rs.closure(d.name, False)
        row = {"line": d.line, "in_file_closure": len(order),
               "line_span": sum(rs.by[n].end - rs.by[n].line + 1 for n in order),
               "markers": [w for w in MARK if any(w == p for t in ext for p in t.split("."))],
               "external_tokens": len(ext)}
        if ml is not None:
            leaves = set()
            for t in ext:
                t = t[7:] if t.startswith("_root_.") else t
                p = t.split(".")
                for k in range(len(p), 0, -1):
                    if ".".join(p[:k]) in ml:
                        leaves.add(".".join(p[:k]))
                        break
            row["mathlib_leaves"] = sorted(leaves)
        res[d.name] = row
    out["results"] = res
    out["limits"] = ("textual closure: over-approximates via variables and open-namespace guesses, may miss "
                     "generic dot-notation, instances found by synthesis, and names hidden behind notation")
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--show", action="append", default=[])
    ap.add_argument("--closure")
    ap.add_argument("--dump", action="append", default=[], help="print source of the closure of NAME")
    ap.add_argument("--minus", action="append", default=[], help="omit declarations in the closure of NAME")
    ap.add_argument("--mathlib")
    ns = ap.parse_args()
    if ns.show or ns.closure or ns.dump:
        src = read_checked(LEAN)
        raw = src.split("\n")
        _, decls, _ = parse(src)
        rs = Resolver(decls)
        for nm in ns.show:
            hits = [n for n in rs.by if n == nm or n.endswith("." + nm)]
            if not hits:
                print("NOT FOUND: " + nm)
            for n in hits:
                d = rs.by[n]
                print("== %s [%s] L%d-%d" % (n, d.kind, d.line, d.end))
                for k in range(d.line, d.end + 1):
                    print("%6d  %s" % (k, raw[k - 1]))
        if ns.dump:
            keep, drop = set(), set()
            for bag, names in ((keep, ns.dump), (drop, ns.minus)):
                for nm in names:
                    require(nm in rs.by, "unknown declaration " + nm)
                    bag.update(rs.closure(nm)[0])
            last_ns, last_v = None, None
            for d in sorted((rs.by[n] for n in keep - drop), key=lambda d: d.line):
                if d.ns != last_ns:
                    print("## " + d.ns)
                if d.vars != last_v and d.vars.strip():
                    print("   var " + " ".join(d.vars.split()))
                last_ns, last_v = d.ns, d.vars
                for k in range(d.line, d.end + 1):
                    if raw[k - 1].strip():
                        print("%d %s" % (k, raw[k - 1]))
        if ns.closure:
            hits = [n for n in rs.by if n == ns.closure or n.endswith("." + ns.closure)]
            require(len(hits) == 1, "closure target ambiguous or missing: %r" % hits)
            order, _ = rs.closure(hits[0])
            for n in order:
                print("%6d-%-6d %-10s %s" % (rs.by[n].line, rs.by[n].end, rs.by[n].kind, n))
        return 0
    json.dump(audit(ns.mathlib), sys.stdout, indent=1, sort_keys=False, ensure_ascii=False)
    sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AuditError as exc:
        sys.stderr.write("AUDIT FAILED: %s\n" % exc)
        sys.exit(1)
