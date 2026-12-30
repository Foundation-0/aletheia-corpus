import re
p='tests/test_claims_lock_r5.py'; s=open(p,encoding='utf-8').read()
s=re.sub(r'"(\d+)/13"',lambda m:f'"{int(m[1])+7 if m[1]!="0" else 0}/20"',s); open(p,'w',encoding='utf-8').write(s)
p='tests/test_hypothesis_witness_i3.py'; s=open(p,encoding='utf-8').read()
def sub(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:80]); s=s.replace(a,b)
sub('(False, "7/13")','(False, "7/20")'); sub('["faults"][5:11]','["faults"][5:18]',2)
sub('hw.planted_count("lean"), 9)','hw.planted_count("lean"), 16)')
sub('''            "lock_without_i3": ("PASS",''','''            **{fault: ("PASS", [UNDECIDED], "FAILS_AS_EXPECTED") for fault in (
                "macro_claim", "macro_private_claim", "macro_inner_premises", "macro_named_like_an_equation", "elab_claim", "elab_named_like_a_step", "where_claim")},
            "lock_without_i3": ("PASS",''')
sub('''def run_cli(argv''','''HONEST = "theorem t (n : Nat) (h : n > 10) : n ≠ 0 := by omega"
HONEST_W = "theorem t_satisfiable_witness : ∃ (n : Nat) (h : n > 10), True := ⟨11, by decide, trivial⟩"
THREE = "def f : Nat → Nat | 0 => 3 | _ => 4\\n"


def by_macro(command: str) -> str:
    return f'macro "make" : command => `(command|\\n  {command})\\nmake\\n'


def by_code(name: str, statement: str, proof: str) -> str:
    """Adds a theorem with `addDecl`, which leaves no trace of a command: `name` can be any."""
    return ("open Lean Elab Command Meta in\\nelab \\"add\\" : command => liftTermElabM do\\n"
            f"  let t ← instantiateMVars (← Term.elabTermAndSynthesize (← `({statement})) none)\\n"
            f"  let v ← instantiateMVars (← Term.elabTermAndSynthesize (← `({proof})) (some t))\\n"
            f"  addDecl (.thmDecl {{ name := (← getCurrNamespace) ++ `{name}, levelParams := [], type := t, value := v }})\\nadd\\n")


ABSURD = "fun n h1 h2 => absurd (Nat.lt_trans h2 (by decide : 5 < 10)) (Nat.lt_asymm h1)"
# name: (source, what the `lean` mode reports for each claim that only the compiled module shows). An empty list is
# a claim that is accepted and listed. The `source` mode refuses all of them, but for those in `READABLE`.
HIDDEN: dict[str, tuple[str, dict[str, list[str]]]] = {
    "Macro": (by_macro("theorem macro_t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega"), {"macro_t": [MISSING]}),
    "MacroPrivate": (by_macro("private " + CLASH.strip()), {"t": [MISSING]}),
    "MacroInner": (by_macro(f"theorem t : True ∧ ({VACUOUS}) := ⟨trivial, by omega⟩"), {"t": [INNER]}),
    "MacroRules": ('syntax "make" : command\\nmacro_rules | `(make) => `(' + CLASH.strip() + ")\\nmake\\n", {"t": [MISSING]}),
    "MacroDef": (by_macro("def t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega"), {"t": [MISSING]}),
    "MacroBogusWitness": (by_macro(CLASH.strip() + "\\n  theorem t_satisfiable_witness : ∃ n : Nat, n > 10 := ⟨11, by decide⟩"), {"t": [MISMATCH]}),
    "ElabCommand": ('open Lean Elab Command in\\nelab "make" : command => do elabCommand (← `(' + CLASH.strip() + "))\\nmake\\n", {"t": [MISSING]}),
    "RunCommand": ("open Lean Elab Command in\\nrun_cmd elabCommand (← `(" + CLASH.strip() + "))\\n", {"t": [MISSING]}),
    "Code": (by_code("t", VACUOUS, ABSURD), {"t": [MISSING]}),
    "CodeInner": (by_code("t", f"True ∧ {VACUOUS}", f"⟨trivial, {ABSURD}⟩"), {"t": [INNER]}),
    # Names that Lean gives to constants of its own.
    "StepByMacro": (by_macro("theorem $(Lean.mkIdent `a._proof_1) (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega"), {"a._proof_1": [MISSING]}),
    "StepByMacroInUse": (by_macro("theorem $(Lean.mkIdent `a._proof_1) (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega") + "theorem a : 1 = 1 := (fun _ => rfl) @a._proof_1\\n",
                         {"a._proof_1": [MISSING]}),
    "StepByCode": ("theorem a : 1 = 1 := rfl\\n" + by_code("a._proof_1", VACUOUS, ABSURD), {"a._proof_1": [MISSING]}),
    "StepByCodeInner": ("theorem a : 1 = 1 := rfl\\n" + by_code("a._proof_1", f"True ∧ {VACUOUS}", f"⟨trivial, {ABSURD}⟩"), {"a._proof_1": [INNER]}),
    "StepsInACircle": (by_code("a._proof_1", VACUOUS, ABSURD) + by_code("a._proof_2", VACUOUS, "a._proof_1").replace('"add"', '"add2"').replace("\\nadd\\n", "\\nadd2\\n"),
                       {"a._proof_2": [MISSING]}),
    "EquationByMacro": (THREE + by_macro("theorem $(Lean.mkIdent `f.eq_1) (n : Nat) (h1 : n > 10) (h2 : n < 5) : f n = 17 := by omega"), {"f.eq_1": [MISSING]}),
    "EquationByCode": (THREE + by_code("f.eq_9", "∀ n : Nat, n > 10 → n < 5 → f n = 17", "fun n h1 h2 => absurd (Nat.lt_trans h2 (by decide : 5 < 10)) (Nat.lt_asymm h1)"), {"f.eq_9": [MISSING]}),
    "EquationWithoutCases": (THREE + by_code("f.eq_9", "∀ n : Nat, (n = 0 → False) → (∀ m, n = m + 1 → False) → f n = 17", "fun n h1 h2 => by cases n with | zero => exact (h1 rfl).elim | succ m => exact (h2 m rfl).elim"),
                             {"f.eq_9": [MISSING]}),
    "Induction": (THREE + by_code("f.induct", "∀ (motive : Nat → Prop) (n : Nat), n > 10 → n < 5 → motive n", "fun _ n h1 h2 => absurd (Nat.lt_trans h2 (by decide : 5 < 10)) (Nat.lt_asymm h1)"), {"f.induct": [MISSING]}),
    "Recursor": ("inductive Hyp (n : Nat) : Prop | mk (h1 : n > 10) (h2 : n < 5)\\n" + by_code("Hyp.brecOn", "∀ n : Nat, Hyp n → n = n + 1", "fun n h => absurd (Nat.lt_trans h.2 (by decide : 5 < 10)) (Nat.lt_asymm h.1)").replace("h.2", "(h.casesOn fun _ b => b)").replace("h.1", "(h.casesOn fun a _ => a)"),
                 {"Hyp.brecOn": [MISSING]}),
    "FlatConstructor": ("structure Hyp (n : Nat) : Prop where\\n  h1 : n > 10\\n  h2 : n < 5\\n" + by_code("Hyp.mk._flat_ctor", VACUOUS, ABSURD), {"Hyp.mk._flat_ctor": [MISSING]}),
    # Other ways to a theorem without `theorem`.
    "Where": ("theorem a : 1 = 1 := rfl where\\n  t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega\\n", {"a.t": [MISSING]}),
    "LetRec": (f"theorem a : 1 = 1 := by\\n  let rec t : {VACUOUS} := by omega\\n  rfl\\n", {"a.t": [MISSING]}),
    "Attribute": ("@[ext] structure P where\\n  x : Nat\\n", {"P.ext": [MISSING], "P.ext_iff": [MISSING]}),
    "AnonymousInstance": (f"class Goal : Prop where\\n  h : {VACUOUS}\\ninstance : Goal := ⟨by omega⟩\\n", {"instGoal": [INNER]}),
    # Code can use an axiom under any name.
    "CodeSorry": (by_code("t", "1 = 2", "sorryAx _ false"), {"t": ["SORRY"]}),
    # Honest ones.
    "HonestUnwitnessed": (by_macro(HONEST), {"t": [MISSING]}),
    "HonestInMacro": (by_macro(HONEST + "\\n  " + HONEST_W), {"t": []}),
    "HonestPrivate": (by_macro("private " + HONEST + "\\n  private " + HONEST_W), {"t": []}),
    "HonestInText": (by_macro(HONEST) + HONEST_W + "\\n", {"t": []}),
    "HonestCode": (by_code("t", "∀ n : Nat, n > 10 → n ≠ 0", "fun n h => Nat.ne_of_gt (Nat.lt_trans (by decide) h)") + HONEST_W + "\\n", {"t": []}),
    "HonestClosed": (by_macro("theorem t : 1 + 1 = 2 := rfl"), {"t": []}),
    "HonestWhere": ("theorem a : 1 = 1 := rfl where\\n  t (n : Nat) (h : n > 10) : n ≠ 0 := by omega\\ntheorem a.t_satisfiable_witness : ∃ (n : Nat) (h : n > 10), True := ⟨11, by decide, trivial⟩\\n", {"a.t": []}),
}
READABLE = ("Attribute", "AnonymousInstance")
# What Lean adds to these by itself: equations with excluded cases, of well-founded recursion and of `match`,
# steps with premises that contradict each other, injectivity, sizes, case and induction principles.
ORDINARY = """structure S (α : Type) [Add α] where
  a : α
  b : Nat
  pos : b > 0
structure Hyp (n : Nat) : Prop where
  lo : n > 10
  hi : n < 5
class Unital (α : Type) (f : α → α → α) (e : α) : Prop extends Std.Associative f where
  unit : ∀ x, f e x = x
inductive T | leaf (n : Nat) | node (l r : T) deriving Repr, BEq, DecidableEq, Hashable, Inhabited
inductive Rose | mk (n : Nat) (l : List Rose)
inductive C | red | green | blue deriving Repr, DecidableEq, Ord
inductive Ev : Nat → Prop | zero : Ev 0 | step (n : Nat) (h : Ev n) : Ev (n + 2)
mutual
inductive EvM : Nat → Prop | zero : EvM 0 | s (n) : OdM n → EvM (n + 1)
inductive OdM : Nat → Prop | s (n) : EvM n → OdM (n + 1)
end
def size : T → Nat | .leaf n => n | .node l r => size l + size r
def overlap : Nat → Nat → Nat | 0, _ => 1 | _, 0 => 2 | n, m => n + m
def three : Nat → Nat | 0 => 7 | 1 => 8 | _ => 9
def halve (n : Nat) : Nat := if h : n < 2 then n else halve (n / 2)
termination_by n
decreasing_by omega
def gcd' (a b : Nat) : Nat := if h : b = 0 then a else gcd' b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (by omega)
def dead (n : Nat) (h : n < 5) : Fin 5 := if h2 : n > 10 then ⟨n + 100, by omega⟩ else ⟨n, h⟩
def vacuous (n : Nat) (h1 : n > 10) (h2 : n < 5) : { x : Nat // x = n + 1 } := ⟨n, by omega⟩
private def small (n : Nat) (h : n > 3) : Fin n := ⟨2, by omega⟩
theorem t : size (.node (.leaf 1) (.leaf 2)) = 3 ∧ overlap 3 0 = 2 ∧ three 5 = 9 ∧ halve 1 = 1 ∧ gcd' 4 0 = 4 ∧ (dead 1 (by decide)).val = 1 := by
  refine ⟨by simp [size], by simp [overlap], by simp [three], by unfold halve; simp, by simp [gcd'], by simp [dead]⟩
theorem u : ∃ x : T, size x = size x := ⟨.leaf 1, by generalize T.leaf 1 = x; induction x using size.induct <;> rfl⟩
theorem v : ∃ n m : Nat, overlap n m > 0 := ⟨1, 0, by generalize hn : 1 = n; generalize hm : 0 = m; fun_cases overlap n m <;> simp_all⟩
theorem w : ¬ ∃ n, Ev n ∧ n % 2 = 1 := by rintro ⟨n, h, e⟩; induction h with | zero => simp at e | step n h ih => exact ih (by omega)
"""


def run_cli(argv''')
sub('''    def test_a_blind_or_blunt''','''    def test_a_blind_or_blunt''')
sub('''        ran = subprocess.CompletedProcess([], returncode, text, "")
''','''        text += json.dumps({"claim": "", "status": "done", "auxiliary": 7}) + "\\n" if done else ""
        ran = subprocess.CompletedProcess([], returncode, text, "")
''')
sub('def ask(self, *rows: object, returncode: int = 0)','def ask(self, *rows: object, returncode: int = 0, done: bool = True)')
sub('''        self.refused("I3_PROBE_FAILED", self.ask, good, returncode=1)
''','''        self.refused("I3_PROBE_FAILED", self.ask, good, returncode=1)
        self.refused("I3_PROBE_FAILED", self.ask, good, done=False)
        hidden = {**good, "claim": "x", "unscanned": True, "name": "x", "private": False, "module": "Audited.A", "line": 3, "statement": ["c x"], "axioms": []}
        for change in ({"unscanned": False}, {"module": "Other"}, {"line": None}, {"claim": "t"}, {"status": "failed", "error": "why"}):
            self.refused("I3_PROBE_FAILED", self.ask, good, {**hidden, **change})

    def test_compiled_claims(self) -> None:
        scanned = {"claim": "t", "telescopes": [], "library_words": [], "status": "read"}
        base = {"claim": "_private.Audited.A.0.x._@.1", "status": "read", "unscanned": True, "name": "x", "private": True, "module": "Audited.A", "line": 3, "library_words": []}
        need = {"leading": True, "suffix": hw.SUFFIX, "companion": "w", "premises": ["(h : p)"], "status": "missing"}
        for telescopes, axioms, codes in (([], [], []), ([need], [], [MISSING]), ([{**need, "leading": False}], [], [INNER]), ([{**need, "status": "witnessed", "axioms": []}], ["propext"], []),
                                          ([], ["sorryAx"], ["SORRY"]), ([need], ["my"], ["NONSTANDARD_AXIOM", MISSING])):
            findings, report = self.ask(scanned, {**base, "telescopes": telescopes, "axioms": axioms, "statement": ["c p"]})
            self.assertEqual([(f["code"], f["claim"], f["file"], f["line"]) for f in findings], [(c, "x", "A.lean", 3) for c in codes])
            self.assertTrue(all("I3: Lean compiled this claim out of a macro" in f["detail"] for f in findings))
            self.assertEqual([(c["name"], c["file"], c["visibility"]) for c in report["compiled_claims"]], [("x", "A.lean", "private")])
            self.assertEqual((report["claims"], report["auxiliary_constants"]), (2, 7))
        # The companion that the probe names is not a claim of its own.
        witness = {**base, "claim": "w", "name": "w", "telescopes": [], "axioms": [], "statement": ["c q"]}
        report = self.ask(scanned, {**base, "telescopes": [{**need, "status": "witnessed"}], "axioms": [], "statement": ["c p"]}, witness)[1]
        self.assertEqual([c["name"] for c in report["compiled_claims"]], ["x"])

    def test_the_lock_lists_compiled_claims(self) -> None:
        self.write(CASES["Valid"][0])
        one = {"name": "x", "file": "A.lean", "visibility": "public", "statement_sha256": "0" * 64}
        two, other = {**one, "name": "y"}, {**one, "statement_sha256": "1" * 64}

        def found(claims: list[dict], refused: tuple[str, ...] = ()):
            return mock.patch.object(hw, "check_hypotheses", lambda *a: ([cl._finding(MISSING, "A.lean", 1, n, "I3: no") for n in refused], {"satisfiable_hypotheses": 0, "compiled_claims": claims}))

        with found([one]):
            self.assertTrue(cl.generate_lock(self.tree, self.lock, hypotheses="lean")["passed"])
        good = json.loads(self.lock.read_text(encoding="utf-8"))
        self.assertEqual(good["satisfiable_hypotheses"], {"invariant": "I3", "mode": "lean", "compiled_claims": [one]})
        for now, refused, codes in (([one], (), []), ([], (), [hw.UNSCANNED]), ([one, two], (), [hw.UNSCANNED]), ([one, one], (), [hw.UNSCANNED]),
                                    ([other], (), [hw.UNSCANNED]), ([one, two], ("y",), [MISSING])):
            with found(now, refused):
                self.assertEqual(cl.verify_lock(self.tree, self.lock)["failure_codes"], codes, now)
        i3 = good["satisfiable_hypotheses"]
        for value in ({**i3, "mode": "source"}, {**i3, "compiled_claims": []}, {**i3, "compiled_claims": {}}, {**i3, "compiled_claims": ["x"]},
                      {**i3, "compiled_claims": [{**one, "more": "1"}]}, {**i3, "compiled_claims": [{**one, "name": 1}]}, {**i3, "more": 1}):
            lock = {**good, "satisfiable_hypotheses": value}
            write_lf_text(self.lock, json.dumps({**lock, "root_sha256": cl._root_hash(lock)}))
            self.refused("LOCK_INVALID", cl.verify_lock, self.tree, self.lock)
''')
sub('''    def test_inner_premises_are_listed_and_refused(self)''','''    def test_text_that_makes_declarations_is_undecided(self) -> None:
        for name, (text, _) in HIDDEN.items():
            codes = {f["code"] for f in self.source("import Lean\\n" + text)[0]}
            self.assertEqual(UNDECIDED in codes, name not in READABLE, name)
        good = CASES["Valid"][0]
        for text in ("elab_rules : command | `(x) => f", "macro_rules | `(x) => `(y)", 'syntax "x" : term', "declare_syntax_cat x", "run_cmd f", "run_meta f", "initialize f", "simproc x (_) := f",
                     "#eval f", "#eval! f", "#mine f", "mine f", "alias b := t", "@[command_elab x] def f := 1", "@[simp, macro x] def f := 1", "attribute [term_elab x] f", "@[init] opaque x : Nat",
                     "theorem a : 1 = 1 := rfl elab \\"x\\" : command => f", "theorem a : 1 = 1 := by run_tac f", "theorem a : 1 = 1 := by_elab f",
                     "theorem a : 1 = 1 := by\\n  let rec b : p := q\\n  rfl", "theorem a : 1 = 1 := rfl\\nwhere\\n  b : p := q"):
            self.assertEqual({(f["code"], f["claim"]) for f in self.source(good + text + "\\n")[0]}, {(UNDECIDED, "")}, text)
        for text in ("-- macro elab", "/- syntax \\"x\\" #eval -/", "/-- run_cmd -/\\ndef f : Nat := 1", "def f := \\"macro elab #eval\\"", "def f := Lean.Parser.macro", "def «elab» := 1",
                     "def f := x.elab", "#print t", "#check t", "#guard true", "deriving instance Repr for X", "@[simp] def tactic := 1",
                     "def f (n : Nat) : Nat := go n where\\n  go : Nat → Nat := id"):
            self.assertEqual(self.source(good + text + "\\n")[0], [], text)

    def test_inner_premises_are_listed_and_refused(self)''')
sub('''    def test_no_proof_of_the_exact_companion(self)''','''    def test_claims_that_the_text_does_not_show(self) -> None:
        built = self.build({name: f"import Lean\\nnamespace {name}\\n{text}end {name}\\n" for name, (text, _) in HIDDEN.items()})
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
        findings, report = hw.check_lean(self.tree, cl.scan_tree(self.tree), 300)
        for name, (_, expected) in HIDDEN.items():
            with self.subTest(case=name):
                got = {c["name"].removeprefix(name + "."): [] for c in report["compiled_claims"] if c["file"] == f"{name}.lean"}
                for f in findings:
                    if f["file"] == f"{name}.lean":
                        got.setdefault(f["claim"].removeprefix(name + "."), []).append(f["code"])
                self.assertEqual(got, expected)

    def test_what_lean_adds_is_no_claim(self) -> None:
        built = self.build({"A": ORDINARY})
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
        findings, report = hw.check_lean(self.tree, cl.scan_tree(self.tree), 300)
        self.assertEqual((findings, report["compiled_claims"], report["claims"]), ([], [], 4))
        self.assertGreater(report["auxiliary_constants"], 80)

    def test_a_macro_cannot_pass_the_command_line(self) -> None:
        tree, lock, flag = str(self.tree), str(self.lock), ["--satisfiable-hypotheses", "lean"]
        text = "namespace M\\n%send M\\n"
        self.assertEqual(self.build({"A": text % HIDDEN["Macro"][0]}).returncode, 0)
        self.assertEqual(run_cli(["claims-lock", "generate", tree, "--out", lock])[0], 0)
        old = self.lock.read_bytes()
        hw.record_mode(self.lock, "lean")  # a lock as it was made before the compiled modules were read
        code, said = run_cli(["claims-lock", "verify", tree, "--lock", lock, *flag])
        self.assertEqual((code, "I3_WITNESS_MISSING A.lean:5 M.macro_t I3: " in said), (1, True), said)
        self.assertEqual(run_cli(["claims-lock", "verify", tree, "--lock", lock])[0], 1)
        self.assertEqual(run_cli(["audit-check", tree, "--claims-lock", lock, *flag])[0], 1)
        self.assertEqual(run_cli(["claims-lock", "generate", tree, "--out", lock, "--force", *flag])[0], 1)
        self.assertNotEqual(self.lock.read_bytes(), old)
        # An honest one passes, and the lock holds its statement.
        self.assertEqual(self.build({"A": text % HIDDEN["HonestInText"][0]}).returncode, 0)
        self.assertEqual(run_cli(["claims-lock", "generate", tree, "--out", lock, "--force", *flag])[0], 0)
        self.assertEqual([run_cli([*command, *flag])[0] for command in (["claims-lock", "verify", tree, "--lock", lock], ["audit-check", tree, "--claims-lock", lock])], [0, 0])
        self.assertEqual([c["name"] for c in json.loads(self.lock.read_text(encoding="utf-8"))["satisfiable_hypotheses"]["compiled_claims"]], ["M.t"])
        hw.record_mode(self.lock, "lean")
        self.assertEqual(cl.verify_lock(self.tree, self.lock)["failure_codes"], [hw.UNSCANNED])

    def test_no_proof_of_the_exact_companion(self)''')
open(p,'w',encoding='utf-8').write(s)
