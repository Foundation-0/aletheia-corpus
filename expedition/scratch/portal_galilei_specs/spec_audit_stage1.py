#!/usr/bin/env python3
"""GALILEI-1 Stage-1 prototype auditor (zero-shared-code).

Closes three blind spots from Galilei's "Who Specs the Provers?":
  Leg 1  Transitive-import axiom/sorry/opaque/partial/unsafe/implemented_by/csimp
         closure auditor + static-scan vs live `#print axioms` cross-check.
  Leg 2  Docstring/spec-to-formal alignment + hypothesis non-vacuity checks on
         headline theorems, with synthetic planted-defect negative controls.
  Leg 3  --spec-completeness mutation kill gate: statement perturbations must
         be REJECTED by the existing proof for the right error class.

R4 parity: runs under `python3 -I -B`, `python3 -I -O -B`,
`python3 -I -B -W error`. Contains zero bare `assert` statements (all
validation goes through require()/check() which raise AuditError), so the
-O flag cannot silently disable any check. Stdlib only, deterministic output.

Exit code 0 iff every kill gate passes; 1 otherwise (fail-closed).
"""

import argparse
import datetime
import json
import os
import re
import shutil
import subprocess
import sys

SCHEMA = "galilei-stage1-verdict/v1"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_KEYWORDS = [
    ("AXIOM_DECL", re.compile(r"\baxiom\b")),
    ("SORRY", re.compile(r"\bsorry\b")),
    ("SORRY_AX", re.compile(r"\bsorryAx\b")),
    ("ADMIT", re.compile(r"\badmit\b")),
    ("OPAQUE_DECL", re.compile(r"\bopaque\b")),
    ("PARTIAL_DECL", re.compile(r"\bpartial\b")),
    ("UNSAFE_DECL", re.compile(r"\bunsafe\b")),
    ("IMPLEMENTED_BY", re.compile(r"implemented_by")),
    ("CSPIMP", re.compile(r"csimp")),
]

SEV_CRITICAL = "critical"
SEV_REVIEW = "review"
SEV_INFO = "info"


class AuditError(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise AuditError(msg)


# ---------------------------------------------------------------------------
# Lean source lexical stripping (comments + strings) for keyword scanning.
# ---------------------------------------------------------------------------

def strip_comments_strings(text):
    """Replace comment and string-literal content with spaces (newlines kept)
    so keyword regexes only see real code. Handles nested /- -/ blocks,
    -- line comments, and \"...\" strings with escapes."""
    out = []
    i = 0
    n = len(text)
    depth = 0          # block comment nesting depth
    in_str = False
    in_line = False
    while i < n:
        c = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line:
            if c == "\n":
                in_line = False
                out.append(c)
            else:
                out.append(" ")
            i += 1
        elif in_str:
            if c == "\\":
                out.append(" ")
                if i + 1 < n:
                    out.append("\n" if text[i + 1] == "\n" else " ")
                i += 2
            elif c == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif c == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        else:
            if c == "/" and nxt == "-":
                depth = 1
                out.append("  ")
                i += 2
            elif c == "-" and nxt == "-":
                in_line = True
                out.append("  ")
                i += 2
            elif c == '"':
                in_str = True
                out.append(" ")
                i += 1
            else:
                out.append(c)
                i += 1
    return "".join(out)


def scan_forbidden(text):
    """Return list of (line_no, code) forbidden-construct findings."""
    stripped = strip_comments_strings(text)
    findings = []
    for lineno, line in enumerate(stripped.splitlines(), start=1):
        for code, rx in FORBIDDEN_KEYWORDS:
            for _ in rx.finditer(line):
                findings.append((lineno, code))
    return findings


# ---------------------------------------------------------------------------
# Import graph / transitive closure.
# ---------------------------------------------------------------------------

IMPORT_RX = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$")


def parse_imports(text):
    mods = []
    for line in text.splitlines():
        m = IMPORT_RX.match(line)
        if m:
            mods.append(m.group(1))
    return mods


def module_to_path(src_root, mod):
    p = os.path.join(src_root, *mod.split(".")) + ".lean"
    return p if os.path.isfile(p) else None


def transitive_closure(target_files, src_root):
    """BFS over imports restricted to modules resolving inside src_root.
    Returns (repo_modules:set, module->path, external_roots:dict)."""
    seen = set()
    paths = {}
    external = {}
    queue = []
    for tf in target_files:
        with open(tf, encoding="utf-8") as f:
            queue.extend(parse_imports(f.read()))
    while queue:
        mod = queue.pop()
        if mod in seen:
            continue
        seen.add(mod)
        p = module_to_path(src_root, mod)
        if p is None:
            root = mod.split(".")[0]
            external[root] = external.get(root, 0) + 1
            continue
        paths[mod] = p
        with open(p, encoding="utf-8") as f:
            queue.extend(parse_imports(f.read()))
    return seen, paths, external


# ---------------------------------------------------------------------------
# Leg 1 live check: compile targets, harvest `#print axioms` output.
# ---------------------------------------------------------------------------

PRINT_AXIOMS_RX = re.compile(r"^'([^']+)' depends on axioms: \[(.*)\]\s*$")
PRINT_NO_AXIOMS_RX = re.compile(r"^'([^']+)' does not depend on any axioms\s*$")


def run_lean(repo, lock, lean_file, timeout=900):
    cmd = ["flock", lock, "lake", "env", "lean", lean_file]
    try:
        proc = subprocess.run(cmd, cwd=repo, capture_output=True, text=True,
                             timeout=timeout)
        return proc.returncode, proc.stdout + proc.stderr
    except subprocess.TimeoutExpired:
        return 124, "TIMEOUT"


def parse_print_axioms(output):
    """Return (prints: list of (name, [axioms]), unparsed_print_lines)."""
    prints = []
    for line in output.splitlines():
        m = PRINT_AXIOMS_RX.match(line.strip())
        if m:
            axioms = [a.strip() for a in m.group(2).split(",") if a.strip()]
            prints.append((m.group(1), axioms))
            continue
        m = PRINT_NO_AXIOMS_RX.match(line.strip())
        if m:
            prints.append((m.group(1), []))
    return prints


# ---------------------------------------------------------------------------
# Leg 2: theorem statement + docstring extraction and alignment checks.
# ---------------------------------------------------------------------------

DECL_RX = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable)\s+)*"
    r"(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)")


def extract_declaration(text, name):
    """Extract (start_line, header, conclusion, docstring) for theorem `name`.
    header = binder text between name and the top-level ':';
    conclusion = type text after that ':' up to the terminating ':='."""
    lines = text.splitlines()
    decl_idx = None
    for i, line in enumerate(lines):
        m = DECL_RX.match(line)
        if m and m.group(1).split(".")[-1] == name:
            decl_idx = i
            break
    if decl_idx is None:
        return None
    # Collect statement lines until a line whose stripped form ends with
    # ':=' or ':='-initiated proof (':= by', ':= fun', ...). Mid-statement
    # 'let x := ...' lines do not end with ':='.
    stmt_lines = []
    j = decl_idx
    while j < len(lines):
        stmt_lines.append(lines[j])
        s = lines[j].strip()
        if s.endswith(":=") or ":= by" in s or s.endswith(":= by"):
            break
        j += 1
    else:
        raise AuditError("unterminated statement for %s" % name)
    raw = "\n".join(stmt_lines)
    # Split header vs conclusion at the first ':' outside brackets after
    # the declaration keyword/name.
    m = DECL_RX.match(lines[decl_idx])
    after_name = raw[m.end():]
    depth = 0
    split_at = None
    for k, ch in enumerate(after_name):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == ":" and depth == 0:
            split_at = k
            break
    require(split_at is not None, "no top-level ':' in statement of %s" % name)
    header = after_name[:split_at]
    conclusion = after_name[split_at + 1:]
    # Strip the trailing ':=' (and anything after) from conclusion.
    cstrip = conclusion.strip()
    for marker in (":= by", ":="):
        idx = cstrip.rfind(marker)
        if idx != -1:
            cstrip = cstrip[:idx]
            break
    conclusion = cstrip
    # Docstring: scan upward over blank/attribute lines for a /-- ... -/ block.
    doc = None
    k = decl_idx - 1
    while k >= 0 and (lines[k].strip() == "" or lines[k].strip().startswith("@[")):
        k -= 1
    if k >= 0 and lines[k].strip().endswith("-/"):
        block = [lines[k]]
        k -= 1
        while k >= 0:
            block.append(lines[k])
            if "/--" in lines[k] or "/-" in lines[k]:
                break
            k -= 1
        doc = "\n".join(reversed(block))
    return {
        "line": decl_idx + 1,
        "header": header.strip(),
        "conclusion": conclusion.strip(),
        "docstring": doc,
        "raw_statement": raw,
    }


BINDER_RX = re.compile(r"[\(\{]\s*([A-Za-z0-9_]+(?:\s+[A-Za-z0-9_]+)*)\s*:\s*([^\)\}]+)[\)\}]")


def parse_binders(header):
    """Return list of (names, type_str) from binder header text."""
    out = []
    for m in BINDER_RX.finditer(header):
        names = m.group(1).split()
        out.append((names, m.group(2).strip()))
    return out


UNIVERSAL_DOC_RX = re.compile(r"\b(for all|every|each|any|all)\b", re.IGNORECASE)
EXISTENTIAL_DOC_RX = re.compile(r"\b(there exists|exists some|some )\b", re.IGNORECASE)
STRICT_DOC_RX = re.compile(r"\bstrictly\b|\bstrict\b", re.IGNORECASE)


def check_statement(name, decl):
    """Run Leg-2 alignment checks. Returns list of findings:
    (code, severity, detail)."""
    findings = []
    header = decl["header"]
    concl = decl["conclusion"]
    doc = decl["docstring"] or ""
    binders = parse_binders(header)

    # V1: vacuous False hypothesis.
    for names, t in binders:
        if re.search(r"\bFalse\b", t):
            findings.append(("VACUOUS_FALSE_HYPOTHESIS", SEV_CRITICAL,
                             "binder(s) %s have type mentioning False: %s"
                             % (",".join(names), t)))
    # V2: precondition binder not textually reflected in conclusion (info).
    concl_tokens = set(re.findall(r"[A-Za-z0-9_]+", concl))
    for names, t in binders:
        for nm in names:
            if nm not in concl_tokens and nm != "_":
                findings.append(("UNREFLECTED_PRECONDITION", SEV_INFO,
                                 "binder '%s' (%s) does not occur in the "
                                 "conclusion type" % (nm, t)))
    # V3: Nat subtraction truncation trap in conclusion.
    nat_names = set()
    for names, t in binders:
        if t in ("ℕ", "Nat"):
            nat_names.update(names)
    guard_pairs = set()
    for names, t in binders:
        m = re.match(r"^\s*([A-Za-z0-9_]+)\s*≤\s*([A-Za-z0-9_]+)\s*$", t)
        if m:
            guard_pairs.add((m.group(2), m.group(1)))  # (left, right): right ≤ left
            guard_pairs.add((m.group(1), m.group(2)))
    for m in re.finditer(r"([A-Za-z0-9_]+)\s*-\s*([A-Za-z0-9_]+)", concl):
        left, right = m.group(1), m.group(2)
        if left in nat_names and right in nat_names:
            if (left, right) not in guard_pairs:
                findings.append(("NAT_SUB_TRUNCATION_RISK", SEV_REVIEW,
                                 "Nat subtraction '%s - %s' in conclusion with "
                                 "no guarding hypothesis" % (left, right)))
    # V4: docstring quantifier vs conclusion head quantifier.
    head_q = None
    depth = 0
    for ch in concl:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif depth == 0 and ch in "∀∃":
            head_q = ch
            break
    if doc:
        if head_q == "∃" and UNIVERSAL_DOC_RX.search(doc):
            findings.append(("DOC_QUANTIFIER_MISMATCH", SEV_REVIEW,
                             "docstring uses universal language but conclusion "
                             "is ∃-headed"))
        if head_q == "∀" and EXISTENTIAL_DOC_RX.search(doc):
            findings.append(("DOC_QUANTIFIER_MISMATCH", SEV_REVIEW,
                             "docstring uses existential language but "
                             "conclusion is ∀-headed"))
        # V5: strictness language vs statement.
        if STRICT_DOC_RX.search(doc) and "<" not in concl:
            findings.append(("DOC_STRICTNESS_MISMATCH", SEV_REVIEW,
                             "docstring says 'strict' but conclusion contains "
                             "no '<'"))
    # V6: mixed ℕ/ℝ coercion review (info).
    if nat_names and re.search(r"ℝ", concl):
        casts = set(re.findall(r"\(([A-Za-z0-9_]+)\s*:\s*(?:ℝ|ℤ|ℚ)", concl))
        uncast = sorted(n for n in nat_names if n in concl_tokens
                        and n not in casts)
        findings.append(("MIXED_COERCION_REVIEW", SEV_INFO,
                         "ℕ binders %s appear in ℝ-mixed conclusion; explicit "
                         "casts present for %s; no cast token for %s"
                         % (sorted(nat_names), sorted(casts), uncast)))
    if not doc:
        findings.append(("MISSING_DOCSTRING", SEV_INFO,
                         "no docstring found above declaration"))
    return findings


# ---------------------------------------------------------------------------
# Leg 2 negative controls (synthetic planted defects).
# ---------------------------------------------------------------------------

def run_negative_controls(workdir):
    """Plant synthetic defects; the SAME check functions used on real files
    must detect 100% of them (recall kill gate) and must NOT flag clean
    input (specificity control)."""
    os.makedirs(workdir, exist_ok=True)
    controls = []

    def add(cid, defect, detected, detail, expected=True):
        controls.append({
            "id": cid, "planted_defect": defect,
            "expected_detection": expected, "detected": bool(detected),
            "detail": detail,
            "pass": bool(detected) == expected,
        })

    # NC1: planted vacuous hypothesis (h : False).
    d = extract_declaration(
        "theorem nc1 (h : False) (x : ℕ) : x = x := by\n  exact False.elim h\n",
        "nc1")
    codes = [c for c, _, _ in check_statement("nc1", d)]
    add("NC1_vacuous_false_hypothesis", "hypothesis (h : False)",
        "VACUOUS_FALSE_HYPOTHESIS" in codes, "codes=%s" % codes)

    # NC2: planted Nat subtraction truncation trap (no guard).
    d = extract_declaration(
        "theorem nc2 (a b : ℕ) : a - b + b = a := by\n  omega\n", "nc2")
    codes = [c for c, _, _ in check_statement("nc2", d)]
    add("NC2_nat_subtraction_trap", "conclusion 'a - b + b = a' over ℕ without "
        "guard 'b ≤ a'", "NAT_SUB_TRUNCATION_RISK" in codes, "codes=%s" % codes)

    # NC3: planted hidden axiom in a transitively imported module.
    ng = os.path.join(workdir, "nc3_repo", "src")
    os.makedirs(ng, exist_ok=True)
    with open(os.path.join(ng, "Clean.lean"), "w") as f:
        f.write("def cleanDef : ℕ := 0\n")
    with open(os.path.join(ng, "Sneaky.lean"), "w") as f:
        f.write("import Clean\naxiom hiddenAxiom : 1 = 2\n")
    with open(os.path.join(ng, "UseSneaky.lean"), "w") as f:
        f.write("import Sneaky\ndef useIt : ℕ := 0\n")
    target = os.path.join(workdir, "nc3_target.lean")
    with open(target, "w") as f:
        f.write("import UseSneaky\n")
    seen, paths, _ext = transitive_closure([target], ng)
    findings = []
    for mod, p in sorted(paths.items()):
        with open(p) as f:
            for lineno, code in scan_forbidden(f.read()):
                findings.append((mod, lineno, code))
    add("NC3_hidden_axiom_in_transitive_import",
        "axiom hiddenAxiom in imported Sneaky.lean",
        any(c == "AXIOM_DECL" and m == "Sneaky" for m, _, c in findings),
        "findings=%s" % findings)
    add("NC3b_clean_module_not_flagged", "clean module Clean.lean",
        not any(m == "Clean" for m, _, _ in findings),
        "findings=%s" % findings, expected=True)

    # NC4: keyword matrix — one synthetic module planting every forbidden
    # construct; scanner must flag each code (and ignore comment prose).
    kw = os.path.join(workdir, "nc4_keywords.lean")
    with open(kw, "w") as f:
        f.write(
            "-- partial derivatives admit no sorry in this comment\n"
            "/- opaque unsafe axiom csimp implemented_by in a block comment -/\n"
            "axiom ax1 : True\n"
            "opaque op1 : True\n"
            "partial def p1 : ℕ := 0\n"
            "unsafe def u1 : ℕ := 0\n"
            "def s1 : ℕ := sorry\n"
            "def s2 : ℕ := sorryAx True trivial\n"
            "@[csimp] def c1 : ℕ := 0\n"
            "@[implemented_by u1] def i1 : ℕ := 0\n"
            "def a1 : ℕ := by admit\n")
    with open(kw) as f:
        found = set(c for _, c in scan_forbidden(f.read()))
    for code in ("AXIOM_DECL", "OPAQUE_DECL", "PARTIAL_DECL", "UNSAFE_DECL",
                 "SORRY", "SORRY_AX", "CSPIMP", "IMPLEMENTED_BY", "ADMIT"):
        add("NC4_keyword_%s" % code, "planted %s construct" % code,
            code in found, "found=%s" % sorted(found))

    # NC5: planted docstring quantifier mismatch (∀-prose vs ∃-statement).
    d = extract_declaration(
        "/-- Every n satisfies the bound. -/\n"
        "theorem nc5 : ∃ n : ℕ, n = n := by\n  exact ⟨0, rfl⟩\n", "nc5")
    codes = [c for c, _, _ in check_statement("nc5", d)]
    add("NC5_doc_quantifier_mismatch", "doc says 'Every n' but statement is ∃",
        "DOC_QUANTIFIER_MISMATCH" in codes, "codes=%s" % codes)

    # NC6: planted strictness mismatch (doc 'strictly' vs '≤' statement).
    d = extract_declaration(
        "/-- The value is strictly less than the bound. -/\n"
        "theorem nc6 (x : ℝ) (hx : 0 ≤ x) : x ≤ 1 := by\n  sorry\n", "nc6")
    codes = [c for c, _, _ in check_statement("nc6", d)]
    add("NC6_doc_strictness_mismatch", "doc says 'strictly less' but statement "
        "uses ≤", "DOC_STRICTNESS_MISMATCH" in codes, "codes=%s" % codes)

    # NC7 (specificity): clean theorem + clean module must produce no
    # critical/review findings.
    d = extract_declaration(
        "/-- For all positive reals the square is nonnegative. -/\n"
        "theorem nc7 (x : ℝ) (hx : 0 < x) : 0 ≤ x ^ 2 := by\n"
        "  positivity\n", "nc7")
    bad = [c for c, sev, _ in check_statement("nc7", d)
           if sev in (SEV_CRITICAL, SEV_REVIEW)]
    add("NC7_clean_input_not_flagged", "clean theorem nc7",
        len(bad) == 0, "unexpected=%s" % bad, expected=True)

    recalled = sum(1 for c in controls if c["pass"])
    return controls, recalled, len(controls)


# ---------------------------------------------------------------------------
# Leg 3: spec-completeness mutation kill gate.
# ---------------------------------------------------------------------------

MUTATIONS = [
    {
        "id": "M1_abc_explicit_sign_flip",
        "file": "AbcSharp70.lean",
        "theorem": "abc_explicit",
        "old": "(c : ℝ) ≤ exp ((2 : ℝ) ^ (2^70 : ℕ))",
        "new": "(c : ℝ) < exp ((2 : ℝ) ^ (2^70 : ℕ))",
        "expected_classes": ["type_mismatch"],
        "rationale": "tightening ≤ to < must break the existing proof",
    },
    {
        "id": "M2_tripod_ones_neg3_to_0",
        "file": "UniversalCurvatureRigidity.lean",
        "theorem": "tripod_ones",
        "old": "theorem tripod_ones : (1 : Fin 3 → ℝ) ⬝ᵥ (tripodGram *ᵥ 1) = -3 := by",
        "new": "theorem tripod_ones : (1 : Fin 3 → ℝ) ⬝ᵥ (tripodGram *ᵥ 1) = 0 := by",
        "expected_classes": ["unsolved_goals", "norm_num_failure",
                             "type_mismatch"],
        "rationale": "-3 → 0 must break the norm_num computation",
    },
    {
        "id": "M3_dirichlet_bessel_tighten_rhs",
        "file": "UniversalCurvatureRigidity.lean",
        "theorem": "dirichlet_bessel",
        "old": "(∑ i, profileMass (d i) ^ 2 / profileInner (d i) (d i)) = E ∧ E ≤ entropy Z := by",
        "new": "(∑ i, profileMass (d i) ^ 2 / profileInner (d i) (d i)) = E ∧ E ≤ entropy Z - 1 := by",
        "expected_classes": ["type_mismatch"],
        "rationale": "tightening RHS H(Z) → H(Z)-1 must break the exact proof term",
    },
]


def classify_error(output):
    if "type mismatch" in output:
        return "type_mismatch"
    if "unsolved goals" in output or "unsolved goal" in output:
        return "unsolved_goals"
    if "norm_num" in output and ("failed" in output or "could not" in output):
        return "norm_num_failure"
    if "did not find instance" in output or "motive" in output:
        return "rewrite_failure"
    return "other"


def first_error_line(output):
    for line in output.splitlines():
        if "error:" in line:
            return line.strip()
    return ""


def run_mutations(targets_by_basename, repo, lock, workdir):
    os.makedirs(workdir, exist_ok=True)
    results = []
    orig_cache = {}
    for mut in MUTATIONS:
        src = targets_by_basename.get(mut["file"])
        require(src is not None, "mutation target %s not in target set"
                % mut["file"])
        with open(src, encoding="utf-8") as f:
            text = f.read()
        occur = text.count(mut["old"])
        require(occur == 1, "mutation %s old-string occurs %d times (need 1)"
                % (mut["id"], occur))
        # Positive control: unmutated copy must compile RC=0 (cached per file).
        if mut["file"] not in orig_cache:
            orig_copy = os.path.join(workdir, mut["file"])
            shutil.copyfile(src, orig_copy)
            rc, _out = run_lean(repo, lock, orig_copy)
            orig_cache[mut["file"]] = rc
        pos_rc = orig_cache[mut["file"]]
        # Mutated copy must be REJECTED (RC != 0) with expected error class.
        mut_copy = os.path.join(workdir, "%s.mut.lean" % mut["id"])
        with open(mut_copy, "w", encoding="utf-8") as f:
            f.write(text.replace(mut["old"], mut["new"]))
        rc, out = run_lean(repo, lock, mut_copy)
        eclass = classify_error(out)
        killed = (pos_rc == 0 and rc != 0
                  and eclass in mut["expected_classes"])
        results.append({
            "id": mut["id"], "file": mut["file"],
            "theorem": mut["theorem"], "rationale": mut["rationale"],
            "old": mut["old"], "new": mut["new"],
            "positive_control_rc": pos_rc, "mutated_rc": rc,
            "error_class": eclass,
            "expected_classes": mut["expected_classes"],
            "first_error_line": first_error_line(out),
            "killed": killed,
        })
    return results


# ---------------------------------------------------------------------------
# Main audit driver.
# ---------------------------------------------------------------------------

HEADLINE_THEOREMS = [
    ("UniversalCurvatureRigidity.lean", "universal_curvature_rigidity"),
    ("UniversalCurvatureRigidity.lean", "haar_entropy_energy"),
    ("UniversalCurvatureRigidity.lean", "height_rigidity"),
    ("UniversalCurvatureRigidity.lean", "dirichlet_bessel"),
    ("UniversalCurvatureRigidity.lean", "tripod_gram_not_psd"),
    ("AbcSharp70.lean", "abc_explicit"),
    ("AbcSharp70.lean", "fermat_last_theorem_sharp"),
    ("Erdos977OrderClass.lean", "erdos_977"),
    ("Erdos977OrderClass.lean", "eq_G"),
    ("ManyTermsUnlocks.lean", "four_uniform"),
    ("ManyTermsUnlocks.lean", "factorial_three_high"),
    ("BrownianGramDirichlet.lean", "dirichlet_energy"),
]


def deep_strip_volatile(obj):
    # "flags" records the interpreter mode itself, which necessarily differs
    # across R4 parity runs; everything audit-related must be identical.
    if isinstance(obj, dict):
        return {k: deep_strip_volatile(v) for k, v in obj.items()
                if k not in ("generated_utc", "leg3_mutations", "parity",
                             "flags")}
    if isinstance(obj, list):
        return [deep_strip_volatile(v) for v in obj]
    return obj


def main():
    ap = argparse.ArgumentParser(description="GALILEI-1 Stage-1 spec auditor")
    ap.add_argument("--repo", required=True)
    ap.add_argument("--src", required=True, help="repo src root for module resolution")
    ap.add_argument("--target", action="append", required=True)
    ap.add_argument("--lock", default="/tmp/aletheia_lean_abc.lock")
    ap.add_argument("--workdir", default="/tmp/galilei_mut_check")
    ap.add_argument("--controls-workdir", default="/tmp/galilei_stage1_controls")
    ap.add_argument("--out", required=True)
    ap.add_argument("--no-live", action="store_true",
                    help="skip all lake/lean subprocess runs (static only)")
    ap.add_argument("--no-mutations", action="store_true",
                    help="skip Leg 3 mutation gate")
    ap.add_argument("--parity-against", action="append", default=[],
                    help="other verdict JSONs to deep-compare for R4 parity")
    args = ap.parse_args()

    targets = [os.path.abspath(t) for t in args.target]
    for t in targets:
        require(os.path.isfile(t), "missing target file %s" % t)
    targets_by_basename = {os.path.basename(t): t for t in targets}
    require(len(targets_by_basename) == len(targets),
            "target basenames must be unique")

    verdict = {
        "schema": SCHEMA,
        "generated_utc": datetime.datetime.now(
            datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "config": {
            "repo": args.repo, "src": args.src, "lock": args.lock,
            "python": sys.version.split()[0],
            "flags": {"isolated": not sys.flags.isolated == 0,
                      "optimize": sys.flags.optimize,
                      "dont_write_bytecode": sys.flags.dont_write_bytecode,
                      "warnings_error": None},
            "targets": targets,
        },
    }

    critical = []
    review = []

    # ---------------- Leg 1 ----------------
    leg1 = {"target_files": targets}
    seen, paths, external = transitive_closure(targets, args.src)
    leg1["repo_modules_in_closure"] = len(paths)
    leg1["external_roots"] = dict(sorted(external.items()))

    scan_findings = []
    for mod, p in sorted(paths.items()):
        with open(p, encoding="utf-8") as f:
            for lineno, code in scan_forbidden(f.read()):
                scan_findings.append({"module": mod, "file": p,
                                      "line": lineno, "code": code})
    for t in targets:
        with open(t, encoding="utf-8") as f:
            for lineno, code in scan_forbidden(f.read()):
                scan_findings.append({"module": os.path.basename(t),
                                      "file": t, "line": lineno, "code": code})
    leg1["forbidden_scan"] = {
        "keywords": [c for c, _ in FORBIDDEN_KEYWORDS],
        "modules_scanned": len(paths) + len(targets),
        "findings": scan_findings,
    }
    for f_ in scan_findings:
        critical.append("leg1: forbidden %s at %s:%d"
                        % (f_["code"], f_["file"], f_["line"]))

    leg1["print_axioms"] = {}
    if not args.no_live:
        nonstandard_total = []
        for t in targets:
            rc, out = run_lean(args.repo, args.lock, t)
            prints = parse_print_axioms(out)
            nonstd = sorted({a for _, axs in prints for a in axs}
                            - STANDARD_AXIOMS)
            leg1["print_axioms"][os.path.basename(t)] = {
                "rc": rc, "prints": len(prints),
                "axiom_union": sorted({a for _, axs in prints for a in axs}),
                "nonstandard": nonstd,
            }
            if rc != 0:
                critical.append("leg1: live compile RC=%d for %s" % (rc, t))
            if len(prints) == 0:
                critical.append("leg1: no #print axioms output for %s" % t)
            for a in nonstd:
                nonstandard_total.append((t, a))
                critical.append("leg1: nonstandard axiom %s via %s" % (a, t))
        # Static/live consistency: nonstandard live axioms require a matching
        # static finding (else the scanner has a blind spot).
        if nonstandard_total and not scan_findings:
            critical.append("leg1: INCONSISTENT - live nonstandard axioms but "
                            "static scan clean (scanner blind spot)")
            leg1["static_live_consistency"] = "INCONSISTENT"
        elif scan_findings:
            leg1["static_live_consistency"] = "STATIC Findings PRESENT"
        else:
            leg1["static_live_consistency"] = "CONSISTENT_CLEAN"
    else:
        leg1["static_live_consistency"] = "NOT_RUN(no-live)"
    leg1["verdict"] = "FAIL" if any(c.startswith("leg1")
                                    for c in critical) else "PASS"
    verdict["leg1_transitive_axiom_closure"] = leg1

    # ---------------- Leg 2 ----------------
    leg2 = {"theorems": []}
    for fname, tname in HEADLINE_THEOREMS:
        path = targets_by_basename.get(fname)
        entry = {"file": fname, "theorem": tname}
        if path is None:
            entry["findings"] = [["MISSING_THEOREM", SEV_CRITICAL,
                                  "file not in target set"]]
            critical.append("leg2: %s missing (file %s not targeted)"
                            % (tname, fname))
            leg2["theorems"].append(entry)
            continue
        with open(path, encoding="utf-8") as f:
            text = f.read()
        decl = extract_declaration(text, tname)
        if decl is None:
            entry["findings"] = [["MISSING_THEOREM", SEV_CRITICAL,
                                  "declaration not found"]]
            critical.append("leg2: theorem %s not found in %s" % (tname, fname))
            leg2["theorems"].append(entry)
            continue
        findings = check_statement(tname, decl)
        entry.update({
            "line": decl["line"],
            "docstring": decl["docstring"],
            "header": decl["header"],
            "conclusion": decl["conclusion"],
            "findings": [[c, s, d] for c, s, d in findings],
        })
        for c, s, d in findings:
            if s == SEV_CRITICAL:
                critical.append("leg2: %s/%s: %s (%s)" % (fname, tname, c, d))
            elif s == SEV_REVIEW:
                review.append("leg2: %s/%s: %s (%s)" % (fname, tname, c, d))
        leg2["theorems"].append(entry)

    controls, recalled, total = run_negative_controls(args.controls_workdir)
    leg2["negative_controls"] = controls
    leg2["planted_defect_recall"] = "%d/%d" % (recalled, total)
    if recalled != total:
        critical.append("leg2: negative-control recall %d/%d < 100%%"
                        % (recalled, total))
    leg2["verdict"] = "FAIL" if any(c.startswith("leg2")
                                    for c in critical) else "PASS"
    verdict["leg2_spec_alignment"] = leg2

    # ---------------- Leg 3 ----------------
    if args.no_mutations or args.no_live:
        verdict["leg3_mutations"] = {"status": "SKIPPED"}
    else:
        muts = run_mutations(targets_by_basename, args.repo, args.lock,
                             args.workdir)
        for m in muts:
            if not m["killed"]:
                critical.append("leg3: mutation %s SURVIVED (rc=%d class=%s)"
                                % (m["id"], m["mutated_rc"], m["error_class"]))
        verdict["leg3_mutations"] = {
            "status": "RUN", "workdir": args.workdir, "mutations": muts,
            "verdict": "PASS" if all(m["killed"] for m in muts) else "FAIL",
        }

    # ---------------- Parity ----------------
    if args.parity_against:
        self_stripped = deep_strip_volatile(verdict)
        parity = {"compared": [], "all_identical": True}
        for other in args.parity_against:
            with open(other) as f:
                o = json.load(f)
            o_stripped = deep_strip_volatile(o)
            same = (o_stripped == self_stripped)
            parity["compared"].append({"file": other, "identical": same})
            if not same:
                parity["all_identical"] = False
                critical.append("parity: output differs from %s" % other)
        verdict["parity"] = parity

    verdict["critical_findings"] = critical
    verdict["review_findings"] = review
    verdict["overall_verdict"] = "PASS" if not critical else "FAIL"

    with open(args.out, "w") as f:
        json.dump(verdict, f, indent=2, sort_keys=True)
        f.write("\n")
    print("verdict=%s critical=%d review=%d -> %s"
          % (verdict["overall_verdict"], len(critical), len(review), args.out))
    return 0 if not critical else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AuditError as e:
        print("AUDIT_ERROR: %s" % e, file=sys.stderr)
        sys.exit(2)
