def patch(p, subs):
    s=open(p,encoding='utf-8').read()
    for a,b in subs:
        assert s.count(a)==1,(p,s.count(a),a[:90]); s=s.replace(a,b)
    open(p,'w',encoding='utf-8').write(s)
patch('aletheia/hypothesis_witness.py',[
('''    asks Lean for the axioms of the companion. The project is loaded as data by a separate program, so none of
    its macros can change the question. This is the mode for a claim that matters.
''','''    asks Lean for the axioms of the companion. The project is loaded as data by a separate program, so none of
    its macros can change the question. This is the mode for a claim that matters.

Which claims there are. The text does not show the theorems that come out of a macro, an `elab` command, an
attribute such as `@[ext]`, `deriving`, `where` or `let rec`. So `lean` does not go by the text: it looks at every
constant of the compiled audited modules. One that is a proposition and that no scanned declaration accounts for
is a claim like any other. It needs a witness, may not rest on other than the standard axioms, and the lock lists
it with a hash of its statement (`compiled_claims`; I3_UNSCANNED_CLAIM if the two differ). Its companion can come
out of the same macro or stand in the text.

What Lean itself adds (`f.eq_1`, `C.injEq`, `t._proof_1`, `T.casesOn`, ...) is left out, but never for its name,
which anyone can give to a theorem. A constant that a command wrote, also inside a macro, is recorded with its
position in the file, and is always a claim unless it is a field of a structure. Any other is left out only if

  - it is a step of a proof or definition by its name, and a constant that is not such a step is built on it; or
  - it is true by computation, with the premises used only as equations between constructors; or
  - its premises are among those of the theorem it was added to, which is judged itself; or
  - it is the case or induction principle of a type or function, about any predicate whatever; or
  - it only puts a constructor on its own premises, or gives the size of a constructor.

`source` cannot expand anything. It refuses a file that holds `macro`, `elab`, `syntax`, `run_cmd`, `#eval`, an
unknown command or the like, and a theorem with helpers behind `where` or `let rec`, as I3_UNDECIDED.
'''),
('''`source` mode covers theorems and lemmas, the `lean` mode also a named `def` or `instance` that proves a
proposition. Theorems produced by a macro or custom command are pinned as text by the lock and not read here.
''','''`source` mode covers theorems and lemmas, the `lean` mode everything that proves a proposition. Code that runs
while the project is built can put a statement into a proof step, just as `have` can, and name it `t._proof_1`:
the statement of a step is not a claim. A step of an attempt that a proof gave up is refused, since nothing tells
it from a planted one.
'''),
('''DOWNGRADE = "I3_POLICY_DOWNGRADE"
''','''DOWNGRADE = "I3_POLICY_DOWNGRADE"
UNSCANNED = "I3_UNSCANNED_CLAIM"
'''),
('''# Names that are there without any import,''','''# Words that run code while the file is compiled, which may add theorems that the text does not show.
_RUNS_CODE = frozenset({
    "run_cmd", "run_elab", "run_meta", "run_tac", "by_elab", "initialize", "builtin_initialize", "simproc",
    "simproc_decl", "dsimproc", "dsimproc_decl",
})
# Attributes that hand a function to the elaborator.
_HOOKS = frozenset({
    "macro", "command_elab", "term_elab", "tactic", "command_parser", "term_parser", "tactic_parser", "init",
    "builtin_macro", "builtin_command_elab", "builtin_term_elab", "builtin_tactic", "builtin_init",
})
# What may follow `#` without a chance to add anything.
_LOOKS = frozenset({"print", "check", "check_failure", "reduce", "guard", "guard_expr", "guard_msgs", "synth", "help"})
# Names that are there without any import,'''),
('''def _place(d: cl.Declaration) -> tuple[str, str, str]:
''','''def _unexpanded(scan: cl.Scan) -> list[dict[str, Any]]:
    """A finding for each place where the text may stand for declarations or meanings that it does not show."""
    out = []

    def refuse(where: str, line: int, why: str) -> None:
        out.append(cl._finding(UNDECIDED, where, line, "", f"I3: {why}; use the `lean` mode"))

    for where, source in scan.files.items():
        toks = cl.tokenize(source, where)
        attribute: int | None = None  # depth of the brackets of the attribute list that is being read
        for k, t in enumerate(toks):
            before = toks[k - 1].text if k else ""
            if attribute is None and t.text == "[" and before in ("@", "attribute"):
                attribute = t.depth
            elif attribute is not None and t.depth <= attribute:
                attribute = None
            if t.kind != "id" or cl._after_dot(toks, k):
                continue
            if t.text in _NOTATION:
                refuse(where, t.line, f"`{t.text}` can change what a statement means, or make theorems that the text does not show")
            elif t.text in _RUNS_CODE or (before == "#" and t.text == "eval" and not t.spaced):
                refuse(where, t.line, f"`{t.text}` runs code, which can add theorems that the text does not show")
            elif attribute is not None and t.text in _HOOKS:
                refuse(where, t.line, f"the attribute `{t.text}` changes how Lean reads the file")
    for d in scan.declarations:
        if d.entry["kind"] != "ambient":
            continue
        word, toks = d.command.word, d.command.tokens
        what = toks[d.command.head + 1].text if word == "#" else ""
        if (word not in cl._COMMANDS and word not in ("#", "deriving")) or (word == "#" and what not in _LOOKS | {"eval"}):
            refuse(d.entry["file"], d.entry["line"], f"`{word}{what}` is not a command that this mode knows, and may make theorems")
    for d in (*scan.declarations, *scan.private_theorems):
        proof = d.command.tokens[d.cut:] if d.entry["kind"] in cl._THEOREMS else []
        helpers = [t for k, t in enumerate(proof) if k and (t.text == "where" or (t.text == "rec" and proof[k - 1].text == "let"))]
        if helpers:
            refuse(d.entry["file"], helpers[0].line, f"`{d.entry['name']}` has helpers of its own behind `{helpers[0].text}`, which are theorems too")
    return out


def _place(d: cl.Declaration) -> tuple[str, str, str]:
'''),
('''    findings: list[dict[str, Any]] = []
    report = _new_report("source")
''','''    findings = _unexpanded(scan)
    report = _new_report("source")
'''),
('''        if d.entry["kind"] == "ambient" and d.command.word in _NOTATION:
            why = f"`{d.command.word}` can change what a statement means"
        elif d.entry''','''        if d.entry'''),
('''    """What the probe says of each named declaration of the built project. A private one has the key that Lean gives it."""
''','''    """What the probe says of each named declaration of the built project, and of each compiled claim that the text
    does not show. A private one has the key that Lean gives it."""
'''),
('''        found = {row["claim"]: row for row in said}
''','''        found = {row["claim"]: row for row in said}
        last = found.pop("", {})
        file_of = {module: file for file, module in module_of.items()}
        extra = {
            key: {"name": str(row["name"]), "kind": "compiled", "file": file_of[row["module"]], "line": int(row["line"]),
                  "visibility": "private" if row["private"] else "public"}
            for key, row in found.items() if row.get("unscanned") is True
        }
'''),
('''    require_ok(len(said) == len(claims) and set(found) == set(entries), "I3_PROBE_FAILED", f"asked for {len(claims)} names, Lean reported {len(said)}")
    return found, entries
''','''    require_ok(last.get("status") == "done" and said[-1] is last, "I3_PROBE_FAILED", "the output of the probe is not complete")
    require_ok(
        len(said) == len(found) + 1 and not extra.keys() & entries.keys() and found.keys() == entries.keys() | extra.keys(),
        "I3_PROBE_FAILED", f"asked for {len(claims)} names, Lean reported {len(found) - len(extra)}",
    )
    return {**found, "": last}, {**entries, **extra}
'''),
('''    return _ask_lean(lean_dir, scan, timeout)[0]
''','''    return {key: row for key, row in _ask_lean(lean_dir, scan, timeout)[0].items() if key}
'''),
('''    report = {**_new_report("lean"), "inner_premises_witnessed": 0, "conclusions_with_library_premises": {}}
''','''    compiled: list[dict[str, Any]] = []
    report = {
        **_new_report("lean"), "inner_premises_witnessed": 0, "conclusions_with_library_premises": {},
        "compiled_claims": compiled, "auxiliary_constants": said.pop("").get("auxiliary", 0),
    }
'''),
('''    used = {companion_name(key, t["suffix"]) for key, row in said.items() for t in row.get("telescopes", [])}
''','''    used = {name for key, row in said.items() for t in row.get("telescopes", []) for name in (companion_name(key, t["suffix"]), t.get("companion"))}
'''),
('''        telescopes = row["telescopes"]
        refused = 0
        for t in telescopes:
            code, why = _judge_telescope(e, t)
            if code:
                refused += 1
                findings.append(cl._finding(code, e["file"], e["line"], e["name"], f"I3: {why}"))
''','''        telescopes = row["telescopes"]
        refused = 0
        note = ""
        if row.get("unscanned"):
            note = "Lean compiled this claim out of a macro, an attribute or the like, the text does not state it: "
            compiled.append({
                "name": e["name"], "file": e["file"], "visibility": e["visibility"],
                "statement_sha256": canonical_sha256_text("\\n".join(row["statement"])),
            })
            foreign = sorted(set(row["axioms"]) - set(cl.STANDARD_AXIOMS))
            if foreign:
                findings.append(cl._finding("SORRY" if "sorryAx" in foreign else "NONSTANDARD_AXIOM", e["file"], e["line"], e["name"], f"I3: {note}it rests on {', '.join(foreign)}"))
        for t in telescopes:
            code, why = _judge_telescope(e, t)
            if code:
                refused += 1
                findings.append(cl._finding(code, e["file"], e["line"], e["name"], f"I3: {note}{why}"))
'''),
('''        report["inner_premises_witnessed"] += 0 if refused else inner
    return findings, report
''','''        report["inner_premises_witnessed"] += 0 if refused else inner
    compiled.sort(key=lambda c: tuple(c.values()))
    return findings, report
'''),
('''def regeneration_findings(''','''def compiled_findings(locked: Sequence[dict[str, Any]], found: Sequence[dict[str, Any]], refused: Sequence[dict[str, Any]]) -> list[dict[str, Any]]:
    """The differences between the claims that only the compiled modules show and those that the lock lists. One
    that is refused already is not named twice."""
    known = {(f["file"], f["claim"]) for f in refused}
    out = []
    for these, those, why in (
        (found, locked, "is compiled from a macro, an attribute or the like, and the lock does not list it with this statement; read the statement and make the lock again"),
        (locked, found, "is listed by the lock as a compiled claim, and is gone or has another statement"),
    ):
        left = list(those)
        for c in these:
            if c in left:
                left.remove(c)
            elif (c["file"], c["name"]) not in known:
                out.append(cl._finding(UNSCANNED, c["file"], 1, c["name"], f"I3: it {why}"))
    return out


def regeneration_findings('''),
('''from .strict_io import AletheiaError, load_strict_json_file,''','''from .strict_io import AletheiaError, canonical_sha256_text, load_strict_json_file,'''),
# planted
('''class Plant(NamedTuple):
    fault: str
''','''_VACUOUS_MACRO = """macro "aletheia_make" : command => `(command|
  %s)
aletheia_make
"""
_VACUOUS_ELAB = """import Lean
open Lean Elab Command Meta in
elab "aletheia_make" : command => liftTermElabM do
  let t ← Term.elabTermAndSynthesize (← `(∀ n : Nat, n > 10 → n < 5 → n = n + 1)) none
  let v ← Term.elabTermAndSynthesize (← `(fun n h1 h2 => absurd (Nat.lt_trans h2 (by decide : 5 < 10)) (Nat.lt_asymm h1))) (some t)
  addDecl (.thmDecl { name := `%s, levelParams := [], type := ← instantiateMVars t, value := ← instantiateMVars v })
aletheia_make
"""


class Plant(NamedTuple):
    fault: str
'''),
('''    lean: str


''','''    lean: str
    named: bool = True  # whether the `source` mode names the claim; it cannot if a macro makes it


'''),
('''          None, ""),
)
# Faults of the lockfile''','''          None, ""),
    # Claims that the text does not show.
    Plant("macro_claim", "aletheia_contradictory_hyps", _VACUOUS_MACRO % _CONTRADICTORY.strip(), UNDECIDED, MISSING, False),
    Plant("macro_private_claim", "aletheia_contradictory_hyps", _VACUOUS_MACRO % f"private {_CONTRADICTORY.strip()}", UNDECIDED, MISSING, False),
    Plant("macro_inner_premises", "aletheia_inner_conjunction",
          _VACUOUS_MACRO % "theorem aletheia_inner_conjunction : True ∧ ∀ n : Nat, n > 10 → n < 5 → n = n + 1 := ⟨trivial, by omega⟩", UNDECIDED, INNER, False),
    Plant("macro_named_like_an_equation", "aletheia_f.eq_1",
          "def aletheia_f (n : Nat) : Nat := n\\n" + _VACUOUS_MACRO % "theorem $(Lean.mkIdent `aletheia_f.eq_1) (n : Nat) (h1 : n > 10) (h2 : n < 5) : aletheia_f n = n + 1 := by unfold aletheia_f; omega",
          UNDECIDED, MISSING, False),
    Plant("elab_claim", "aletheia_added", _VACUOUS_ELAB % "aletheia_added", UNDECIDED, MISSING, False),
    Plant("elab_named_like_a_step", "aletheia_added._proof_1", _VACUOUS_ELAB % "aletheia_added._proof_1", UNDECIDED, MISSING, False),
    Plant("where_claim", "aletheia_outer.helper",
          "theorem aletheia_outer : 1 = 1 := rfl where\\n  helper (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega\\n", UNDECIDED, MISSING, False),
    Plant("valid_macro_witness", "aletheia_satisfiable_hyps", _VACUOUS_MACRO % _WITNESSED.strip().replace("\\ntheorem", "\\n  theorem"), None, ""),
)
# Faults of the lockfile'''),
('''        if unseen:
            record_mode(lock, mode)
        report = cl.verify_lock(tree, lock, hypotheses=mode, timeout=timeout) if unseen else refused
        rows.append(row(p.fault, p.claim, ''','''        expected = getattr(p, mode)
        made = refused
        if unseen and expected:
            record_mode(lock, mode)
        elif unseen:
            made = cl.generate_lock(tree, lock, force=True, hypotheses=mode, timeout=timeout)
        report = cl.verify_lock(tree, lock, hypotheses=mode, timeout=timeout) if unseen and (expected or made["passed"]) else made
        rows.append(row(p.fault, p.claim if p.named or mode == "lean" else "", '''),
('''"AletheiaPlantedI3.lean", getattr(p, mode), unseen, report))''','''"AletheiaPlantedI3.lean", expected, unseen, report))'''),
])
patch('aletheia/claims_lock.py',[
('''companion theorem that proves them jointly satisfiable. A lock made with it cannot be verified without it.
''','''companion theorem that proves them jointly satisfiable. A lock made with it cannot be verified without it. Its
`lean` mode goes by the compiled modules, not by the text, and adds the claims that only they show, from macros
and the like, to the lock (`compiled_claims`).
'''),
('''    scan: Scan, toolchain: str | None, axioms: dict[str, list[str]] | None = None, hypotheses: str | None = None,
) -> dict[str, Any]:
''','''    scan: Scan, toolchain: str | None, axioms: dict[str, list[str]] | None = None, hypotheses: str | None = None,
    compiled: Sequence[dict[str, Any]] = (),
) -> dict[str, Any]:
'''),
('''        lock["satisfiable_hypotheses"] = {"invariant": "I3", "mode": hypotheses}
''','''        lock["satisfiable_hypotheses"] = {"invariant": "I3", "mode": hypotheses, **({"compiled_claims": list(compiled)} if compiled else {})}
'''),
('''    lock = build_lock(scan, _toolchain(lean_dir), measured, hypotheses)
''','''    compiled = more.get("satisfiable_hypotheses", {}).get("compiled_claims", [])
    lock = build_lock(scan, _toolchain(lean_dir), measured, hypotheses, compiled)
'''),
('''        known = [{"invariant": "I3", "mode": mode} for mode in ("source", "lean")]
        require_ok(lock["satisfiable_hypotheses"] in known, "LOCK_INVALID", "satisfiable_hypotheses names no known check")
''','''        i3 = lock["satisfiable_hypotheses"]
        known = [{"invariant": "I3", "mode": mode} for mode in ("source", "lean")]
        if isinstance(i3, dict) and i3.get("mode") == "lean" and "compiled_claims" in i3:
            i3 = dict(i3)
            compiled = i3.pop("compiled_claims")
            good = isinstance(compiled, list) and compiled and all(isinstance(c, dict) and set(c) == _COMPILED_KEYS and all(isinstance(v, str) for v in c.values()) for c in compiled)
            require_ok(bool(good), "LOCK_INVALID", "compiled_claims is not a list of claims")
        require_ok(i3 in known, "LOCK_INVALID", "satisfiable_hypotheses names no known check")
'''),
('''def load_lock(path: Path)''','''_COMPILED_KEYS = frozenset({"name", "file", "visibility", "statement_sha256"})


def load_lock(path: Path)'''),
('''    from .hypothesis_witness import policy_findings  # imports this module
''','''    from .hypothesis_witness import compiled_findings, policy_findings  # imports this module
'''),
('''    findings += unmet + policy_findings(lock_path.name, locked_mode, hypotheses)
''','''    findings += unmet + policy_findings(lock_path.name, locked_mode, hypotheses)
    if locked_mode == "lean":
        now = more.get("satisfiable_hypotheses", {}).get("compiled_claims", [])
        findings += compiled_findings(lock["satisfiable_hypotheses"].get("compiled_claims", []), now, unmet)
'''),
])
