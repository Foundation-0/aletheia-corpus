#!/usr/bin/env python3
"""Fail-closed apros prose gate (SOP-26 Option A).

Mechanically enforces the apros external-writing gates from
~/.agents/skills/apros/SKILL.md so no paper, HTML page, README, model card
or PR body containing em dashes or blatant AI-prose tells can go out.

Rules
-----
A1  ZERO em dashes: U+2014, HTML &mdash;/&#8212;/&#x2014; (any case),
    LaTeX \\textemdash and prose `---`. Excluded: Markdown horizontal
    rules, YAML frontmatter delimiters, Markdown table separator rows,
    fenced code blocks and verbatim environments (unless --check-code).
A2  ZERO spaced en dashes used as em-dash workarounds (` – ` and spaced
    HTML &ndash;/&#8211;/&#x2013;). Unspaced en dashes inside numeric or
    compound tokens (2–9, L24–27, Woodbury–Tikhonov) are permitted.
A3  ZERO spaced double hyphens (` -- ') in prose, outside code fences and
    inline code. CLI flags like --strict do not match.
A4  Stock AI cliché and clean-writing tell audit (hard fail by default;
    downgraded to warnings with --allow-soft-warnings; forced hard fail with
    --strict). Covers the cliché list plus the folded clean-writing v1.9.2
    tells: sentence-opening signposts, self-referential meta-framing,
    intensifier self-assurance, outcome forecasts, search narration, draft
    scaffolding, framing/cardinality openers, process hedges, empty closers.
A5  External leak hygiene unless --skip-hygiene: internal campaign IDs
    (W18-, W19-, LPI-, SOP-, EXP-Q, AUDIT-, CS-<digit>) and host home
    paths (/home/<user>/, /Users/<user>/).
A6  @-mentions in prose (self-ping candidates). Email addresses and LaTeX
    \\@ / macro-name @ are exempt. Soft-controllable like A4.
A7  Duplicate external references with --dupes: each URL, GitHub-style
    #NNN (two or more digits) and PR #NNN may appear only once per
    document. Skipped for .tex files (LaTeX macro parameters use #1..#9).
A8  Paragraph longer than 420 characters (clean-writing sweep rule).
    Always a warning, never a failure; table rows are exempt.

PDF files are fail-closed: page text is extracted with pymupdf (fallback
fitz). If no PDF library is importable the file FAILS with a message
naming the aletheia-gpu venv interpreter. PDFs are never silently skipped.

CLI
---
  verify_apros_gate.py <file1> [file2 ...] [--dir DIR] [--json]
                       [--self-test] [--strict] [--allow-soft-warnings]
                       [--skip-hygiene] [--check-code] [--dupes]

Exit status 0 only when every staged file passed. Contains zero bare
assert statements (explicit checks and exit codes only).
"""

import argparse
import hashlib
import json
import re
import sys
import xml.etree.ElementTree as ET
from html.parser import HTMLParser
from pathlib import Path

EM_DASH = "—"
EN_DASH = "–"

TEXT_EXTENSIONS = {".md", ".tex", ".html", ".txt", ".svg", ".json"}
PDF_EXTENSION = ".pdf"

FENCE_RE = re.compile(r"^\s*```")
VERBATIM_BEGIN = "\\begin{verbatim}"
VERBATIM_END = "\\end{verbatim}"
HR_RE = re.compile(r"^\s*---\s*$")
TABLE_SEPARATOR_RE = re.compile(r"^\s*\|?[\s:\-|]+\|?\s*$")
EM_DASH_RE = re.compile(re.escape(EM_DASH))
DASH3_RE = re.compile(r"-{3,}")
MDASH_ENTITY_RE = re.compile(r"&(?:mdash|#8212|#x2014);", re.IGNORECASE)
TEXTDASH_RE = re.compile(r"\\textemdash(?![A-Za-z])")
SPACED_EN_DASH_RE = re.compile(r"\s" + re.escape(EN_DASH) + r"\s")
NDASH_ENTITY_RE = re.compile(r"\s&(?:ndash|#8211|#x2013);\s", re.IGNORECASE)
SPACED_DOUBLE_HYPHEN_RE = re.compile(r"\s--\s")
INLINE_CODE_RE = re.compile(r"`[^`]*`")

MAX_PARAGRAPH_CHARS = 420

# clean-writing v1.9.2 tell phrases, folded into the A4 audit. Each is a
# candidate hit, never a verdict; word boundaries keep ordinary prose safe.
CLICHES = [
    "my strength is connecting",
    "delve into",
    "delving into",
    "serves as a testament",
    "stands as a testament",
    "paves the way for",
    "pave the way for",
    "underscores the importance",
    "rich tapestry",
    "intricate tapestry",
    "it is worth noting that",
    "in today's rapidly evolving",
    "a paradigm shift",
    "game-changer",
    "unlocking the potential",
    "in conclusion, we have demonstrated",
    # clean-writing folded tells
    "the right shape",
    "the right design",
    "exactly what is needed",
    "step in the right direction",
    "exciting times ahead",
    "and that is okay",
    "no shame in that",
    "not merely",
    "exactly as asked",
    "precisely what was requested",
    "i'd frame this differently",
    "i'd argue",
    "i would say",
    "i would argue",
    "worth settling",
    "worth pinning down",
    "something to consider",
    "the rest follows",
    "nothing else to add",
    "it turns out that",
    "after tracing",
    "stated plainly",
    "to put it plainly",
    "put simply",
    "i want to be upfront that",
    "one caveat worth flagging",
    "findings first",
    "the honest gap",
    "two things worth stating plainly",
    "the obvious choice",
    "the cleanest of",
    "pending your go",
    "here is the draft",
    "results are below",
    "i will now",
    "my earlier note was too broad",
    "two receipts from our side",
    "should be closed",
]
CLICHE_RES = [
    (re.compile(r"(?<!\w)" + re.escape(phrase) + r"(?!\w)", re.IGNORECASE), phrase)
    for phrase in CLICHES
]

# Sentence-initial signposts (capitalised, at line start or after . ! ?).
SENTENCE_OPENER_RE = re.compile(
    r"(?:^|(?<=[.!?])\s)(Notably|Importantly|At its core)\b")

# Regex tells from the clean-writing fold. Scoped tightly to avoid false
# positives on legitimate math, LaTeX and ordinary prose.
TELL_PATTERNS = [
    (re.compile(r"\bnot just\b[^.!?]{0,60}\bit (?:is|was)\b", re.IGNORECASE),
     "negative-parallelism"),
    (re.compile(r"\bonce this (?:ships|lands|merges)\b", re.IGNORECASE),
     "outcome-forecast"),
    (re.compile(r"\bwhen this merges\b", re.IGNORECASE), "outcome-forecast"),
    (re.compile(r"\bif this (?:one|change|pr|patch) lands\b", re.IGNORECASE),
     "outcome-forecast"),
    (re.compile(r"\bafter this (?:lands|ships|merges)\b", re.IGNORECASE),
     "outcome-forecast"),
    (re.compile(r"\bi checked\b[^.]{0,60}\bfound\b", re.IGNORECASE),
     "search-narration"),
    (re.compile(r"\bdraft [1-9]\b", re.IGNORECASE), "draft-scaffolding"),
]

# Line-initial framing openers that announce the message instead of being it.
# The cardinality frame must span the whole line (optional trailing punctuation)
# so ordinary sentences like "One reason this works is clear" never match.
FRAME_LINE_RES = [
    (re.compile(r"^(?i:two|three|one|four|five|six|seven|eight|nine|ten)"
                r"\s+(?:[\w-]+\s+)?"
                r"(?i:notes?|findings|thoughts|receipts|points|reasons"
                r"|observations)[.:]?\s*$"), "cardinality-frame"),
    (re.compile(r"^(?i:note on|a few thoughts|here is|here are)\b"),
     "action-frame"),
]

# @-mention candidates. Exempts emails (preceded by a word char or dot),
# LaTeX \\@ and macro names such as \\foo@bar.
MENTION_RE = re.compile(r"(?<![\w.\\/@])@[A-Za-z][A-Za-z0-9-]*")

# Duplicate external references (--dupes). GitHub-style refs need two or
# more digits so LaTeX macro parameters (#1..#9) never match; .tex files
# are skipped entirely for A7.
DUP_URL_RE = re.compile(r"https?://[^\s)\]>\"']+")
DUP_REF_RE = re.compile(r"(?<![\w#])#\d{2,}\b")
DUP_PR_RE = re.compile(r"\bPR #\d+\b", re.IGNORECASE)

HYGIENE_PATTERNS = [
    (re.compile(r"\bW18-"), "campaign-id-W18"),
    (re.compile(r"\bW19-"), "campaign-id-W19"),
    (re.compile(r"\bLPI-"), "campaign-id-LPI"),
    (re.compile(r"\bSOP-"), "campaign-id-SOP"),
    (re.compile(r"EXP-Q"), "campaign-id-EXP-Q"),
    (re.compile(r"\bAUDIT-"), "campaign-id-AUDIT"),
    (re.compile(r"\bCS-\d"), "campaign-id-CS"),
    (re.compile(r"/home/[^/\s]+/"), "host-home-path"),
    (re.compile(r"/Users/[^/\s]+/"), "host-home-path"),
]

PDF_LIB_MESSAGE = (
    "PDF text extraction unavailable: neither pymupdf nor fitz could be "
    "imported. Re-run under $HOME/.venvs/aletheia-gpu/bin/python3 -I -B. "
    "PDF files are never silently skipped."
)

_AUTO = object()


class GateOpts:
    def __init__(self, check_code=False, skip_hygiene=False,
                 allow_soft_warnings=False, strict=False, dupes=False):
        self.check_code = check_code
        self.skip_hygiene = skip_hygiene
        self.allow_soft_warnings = allow_soft_warnings
        self.strict = strict
        self.dupes = dupes


def _violation(rule, subtype, snippet, line=None, page=None):
    v = {"rule": rule, "subtype": subtype, "snippet": snippet.strip()[:120]}
    if line is not None:
        v["line"] = line
    if page is not None:
        v["page"] = page
    return v


def _hygiene_violations(line, opts, lineno, page):
    found = []
    if opts.skip_hygiene:
        return found
    for pattern, subtype in HYGIENE_PATTERNS:
        for _ in pattern.finditer(line):
            found.append(_violation("A5", subtype, line, line=lineno, page=page))
    return found


def _tell_violations(work, lineno, page):
    """A4 phrase, sentence-opener and regex tells on one line of prose."""
    found = []
    for cre, label in CLICHE_RES:
        if cre.search(work):
            found.append(_violation("A4", "cliche:" + label, work,
                                    line=lineno, page=page))
    for match in SENTENCE_OPENER_RE.finditer(work):
        found.append(_violation("A4", "sentence-opener:" + match.group(1),
                                work, line=lineno, page=page))
    for pattern, label in TELL_PATTERNS:
        for _ in pattern.finditer(work):
            found.append(_violation("A4", "tell:" + label, work,
                                    line=lineno, page=page))
    return found


def _strip_fences(text):
    """Return text with fenced code blocks and verbatim environments blanked."""
    out = []
    in_fence = False
    in_verbatim = False
    for line in text.splitlines():
        if not in_verbatim and FENCE_RE.match(line):
            in_fence = not in_fence
            out.append("")
        elif not in_fence and VERBATIM_BEGIN in line:
            in_verbatim = True
            out.append("")
        elif in_verbatim and VERBATIM_END in line:
            in_verbatim = False
            out.append("")
        elif in_fence or in_verbatim:
            out.append("")
        else:
            out.append(line)
    return "\n".join(out)


def scan_dupes(text, lineno_offset=0):
    """A7: each URL, #NNN (2+ digits) and PR #NNN may appear only once."""
    violations = []
    clean = _strip_fences(text)
    for regex, subtype in ((DUP_URL_RE, "duplicate-url"),
                           (DUP_REF_RE, "duplicate-ref"),
                           (DUP_PR_RE, "duplicate-pr-ref")):
        counts = {}
        for match in regex.finditer(clean):
            counts[match.group(0)] = counts.get(match.group(0), 0) + 1
        for token, count in sorted(counts.items()):
            if count > 1:
                violations.append(_violation(
                    "A7", subtype, f"{token} appears {count} times"))
    return violations


def scan_text(text, opts, source_name=""):
    """Scan markdown/tex/html/txt content line by line."""
    violations = []
    in_fence = False
    in_verbatim = False
    paragraph_lines = []

    def flush_paragraph():
        if not paragraph_lines:
            return
        block = "\n".join(l for l, _ in paragraph_lines)
        is_table = all(l.lstrip().startswith("|") for l, _ in paragraph_lines)
        if not is_table and len(block) > MAX_PARAGRAPH_CHARS:
            violations.append(_violation(
                "A8", "paragraph-too-long",
                f"paragraph of {len(block)} characters "
                f"(limit {MAX_PARAGRAPH_CHARS})",
                line=paragraph_lines[0][1]))
        paragraph_lines.clear()

    for lineno, line in enumerate(text.splitlines(), 1):
        fence_delim = False
        if not in_verbatim and FENCE_RE.match(line):
            in_fence = not in_fence
            fence_delim = True
        elif not in_fence and VERBATIM_BEGIN in line:
            in_verbatim = True
            fence_delim = True
        elif in_verbatim and VERBATIM_END in line:
            in_verbatim = False
            fence_delim = True
        code_region = in_fence or in_verbatim or fence_delim

        violations.extend(_hygiene_violations(line, opts, lineno, None))

        if not line.strip():
            flush_paragraph()
            continue
        if not code_region:
            paragraph_lines.append((line, lineno))

        if code_region and not opts.check_code:
            continue

        is_hr = HR_RE.match(line) is not None
        is_table = TABLE_SEPARATOR_RE.match(line) is not None

        for _ in EM_DASH_RE.finditer(line):
            violations.append(_violation("A1", "U+2014", line, line=lineno))
        for _ in MDASH_ENTITY_RE.finditer(line):
            violations.append(_violation("A1", "html-mdash-entity", line, line=lineno))
        for _ in TEXTDASH_RE.finditer(line):
            violations.append(_violation("A1", "latex-textemdash", line, line=lineno))
        if not is_hr and not is_table:
            for _ in DASH3_RE.finditer(line):
                violations.append(_violation("A1", "latex-dash3", line, line=lineno))

        for _ in SPACED_EN_DASH_RE.finditer(line):
            violations.append(_violation("A2", "spaced-en-dash", line, line=lineno))
        for _ in NDASH_ENTITY_RE.finditer(line):
            violations.append(_violation("A2", "html-en-dash-entity", line, line=lineno))

        work = INLINE_CODE_RE.sub("", line)
        for _ in SPACED_DOUBLE_HYPHEN_RE.finditer(work):
            violations.append(_violation("A3", "spaced-double-hyphen", line, line=lineno))
        if not line.lstrip().startswith(">"):
            violations.extend(_tell_violations(work, lineno, None))
            for pattern, label in FRAME_LINE_RES:
                if pattern.search(work):
                    violations.append(_violation("A4", "frame:" + label,
                                                 line, line=lineno))
            for match in MENTION_RE.finditer(work):
                violations.append(_violation("A6", "at-mention:" + match.group(0),
                                             line, line=lineno))
    flush_paragraph()

    if opts.dupes and not source_name.lower().endswith(".tex"):
        violations.extend(scan_dupes(text))
    return violations


def load_pdf_lib():
    try:
        import pymupdf
        return pymupdf
    except Exception:
        pass
    try:
        import fitz
        return fitz
    except Exception:
        return None


def scan_pdf_page(text, page_no, opts):
    """Scan extracted PDF page text (dashes, tells, hygiene)."""
    violations = []
    for lineno, line in enumerate(text.splitlines(), 1):
        violations.extend(_hygiene_violations(line, opts, lineno, page_no))
        for _ in EM_DASH_RE.finditer(line):
            violations.append(_violation("A1", "U+2014", line, line=lineno, page=page_no))
        for _ in SPACED_EN_DASH_RE.finditer(line):
            violations.append(_violation("A2", "spaced-en-dash", line, line=lineno, page=page_no))
        for _ in SPACED_DOUBLE_HYPHEN_RE.finditer(line):
            violations.append(_violation("A3", "spaced-double-hyphen", line, line=lineno, page=page_no))
        violations.extend(_tell_violations(line, lineno, page_no))
        for match in MENTION_RE.finditer(line):
            violations.append(_violation("A6", "at-mention:" + match.group(0),
                                         line, line=lineno, page=page_no))
    return violations


def scan_pdf_file(path, opts, pdf_lib=_AUTO):
    if pdf_lib is _AUTO:
        pdf_lib = load_pdf_lib()
    if pdf_lib is None:
        return [_violation("PDF-LIB", "pdf-lib-missing", PDF_LIB_MESSAGE)]
    try:
        doc = pdf_lib.open(str(path))
    except Exception as exc:
        return [_violation("IO", "pdf-open-failed", f"{type(exc).__name__}: {exc}")]
    try:
        violations = []
        pages = []
        for pno in range(doc.page_count):
            page_text = doc.load_page(pno).get_text()
            pages.append(page_text)
            violations.extend(scan_pdf_page(page_text, pno + 1, opts))
        if opts.dupes:
            violations.extend(scan_dupes("\n".join(pages)))
        return violations
    finally:
        doc.close()


class MarkupProse(HTMLParser):
    """Recover reader-facing text without counting CSS colours or SVG namespaces."""

    BLOCKS = {"title", "p", "h1", "h2", "h3", "h4", "h5", "h6", "div", "li",
              "caption", "figcaption", "td", "th", "text", "desc", "br"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.parts = []
        self.hidden = None
        self.link = None

    def handle_starttag(self, tag, attrs):
        if tag in {"style", "script"}:
            self.hidden = tag
        if self.hidden:
            return
        if tag in self.BLOCKS:
            self.parts.append("\n\n")
        for key, value in attrs:
            if value and key in {"alt", "title", "aria-label"}:
                self.parts.extend(("\n\n", value, "\n\n"))
            if tag == "a" and key in {"href", "xlink:href"} and value:
                if value.startswith(("https://", "http://")):
                    self.link = (value, len(self.parts))

    def handle_endtag(self, tag):
        if tag == self.hidden:
            self.hidden = None
        elif not self.hidden and tag in self.BLOCKS:
            self.parts.append("\n\n")
        if tag == "a" and self.link:
            url, start = self.link
            label = "".join(self.parts[start:])
            if url not in label:
                self.parts.extend(("\n", url, "\n"))
            self.link = None

    def handle_data(self, data):
        if not self.hidden:
            self.parts.append(data)


def scan_markup(text, opts, source_name):
    if source_name.lower().endswith(".svg"):
        try:
            root = ET.fromstring(text)
            if root.tag not in {"svg", "{http://www.w3.org/2000/svg}svg"}:
                return [_violation("IO", "svg-root", "expected an SVG root element")]
        except ET.ParseError as exc:
            return [_violation("IO", "svg-parse-failed", str(exc))]
    parser = MarkupProse()
    parser.feed(text)
    parser.close()
    prose = "".join(parser.parts)
    violations = scan_text(prose, opts, source_name)
    # Raw source must also be free of forbidden punctuation and host paths,
    # including in attributes, comments, and scripts. Semantic checks above
    # catch decoded entities and phrases split by inline markup.
    raw = scan_text(text, GateOpts(check_code=True, skip_hygiene=opts.skip_hygiene))
    prose_rules = {v["rule"] for v in violations}
    violations.extend(v for v in raw
                      if v["rule"] in {"A1", "A2", "A3", "A5"}
                      and v["rule"] not in prose_rules)
    return violations


def json_strings(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, list):
        for item in value:
            yield from json_strings(item)
    elif isinstance(value, dict):
        for key, item in value.items():
            yield key
            yield from json_strings(item)


def scan_file(path, opts):
    p = Path(path)
    if not p.is_file():
        return [_violation("IO", "missing-file", str(p))]
    suffix = p.suffix.lower()
    if suffix == PDF_EXTENSION:
        return scan_pdf_file(p, opts)
    if suffix not in TEXT_EXTENSIONS:
        return [_violation("IO", "unsupported-extension",
                           f"{p} (expected one of {sorted(TEXT_EXTENSIONS)} or .pdf)")]
    try:
        text = p.read_bytes().decode("utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        return [_violation("IO", "read-failed", f"{type(exc).__name__}: {exc}")]
    if suffix in {".html", ".svg"}:
        return scan_markup(text, opts, p.name)
    if suffix == ".json":
        try:
            value = json.loads(text)
        except ValueError as exc:
            return [_violation("IO", "json-parse-failed", str(exc))]
        text = "\n\n".join(json_strings(value))
    return scan_text(text, opts, source_name=p.name)


def collect_dir(directory):
    root = Path(directory)
    extensions = TEXT_EXTENSIONS | {PDF_EXTENSION}
    return sorted(p for p in root.rglob("*")
                  if p.is_file() and p.suffix.lower() in extensions)


def build_report(targets, opts):
    files = []
    totals = {}
    failures = 0
    warnings = 0
    for target in targets:
        viols = scan_file(target, opts)
        counts = {}
        entries = []
        file_failures = 0
        for v in viols:
            rule = v["rule"]
            counts[rule] = counts.get(rule, 0) + 1
            totals[rule] = totals.get(rule, 0) + 1
            is_warning = (rule == "A8") or (
                rule in ("A4", "A6") and opts.allow_soft_warnings
                and not opts.strict)
            if is_warning:
                warnings += 1
                severity = "warning"
            else:
                failures += 1
                file_failures += 1
                severity = "failure"
            entry = dict(v)
            entry["severity"] = severity
            entries.append(entry)
        files.append({
            "path": str(target),
            "ok": file_failures == 0,
            "counts": counts,
            "violations": entries,
        })
    return {
        "ok": failures == 0,
        "files": files,
        "summary": {"failures": failures, "warnings": warnings, "rules": totals},
    }


def print_human(report):
    for f in report["files"]:
        print(f"{'PASS' if f['ok'] else 'FAIL'} {f['path']}")
        for v in f["violations"]:
            loc = []
            if "page" in v:
                loc.append(f"page {v['page']}")
            if "line" in v:
                loc.append(f"line {v['line']}")
            where = " ".join(loc) if loc else "file"
            print(f"  [{v['severity']}] {v['rule']} {where} "
                  f"{v['subtype']}: {v['snippet']}")
    s = report["summary"]
    rules = " ".join(f"{k}={n}" for k, n in sorted(s["rules"].items()) if n)
    line = f"summary: {s['failures']} failure(s), {s['warnings']} warning(s)"
    if rules:
        line += f" | {rules}"
    print(line)


SELF_TEST_CASES = [
    {"name": "clean-prose-passes",
     "text": "The quick brown fox jumps over the lazy dog.", "expect": {}},
    {"name": "em-dash-fails",
     "text": "panels — 766 held out", "expect": {"A1": 1}},
    {"name": "html-mdash-entities-fail",
     "text": "a &mdash; b &MDASH; c &#8212; d &#x2014; e", "expect": {"A1": 4}},
    {"name": "latex-textemdash-fails",
     "text": "a \\textemdash b", "expect": {"A1": 1}},
    {"name": "latex-dash3-in-prose-fails",
     "text": "error --- distinct", "expect": {"A1": 1}},
    {"name": "markdown-hr-passes",
     "text": "---\n", "expect": {}},
    {"name": "yaml-frontmatter-delimiters-pass",
     "text": "---\ntitle: x\n---\nbody\n", "expect": {}},
    {"name": "markdown-table-divider-passes",
     "text": "|---|---|\n| a | b |", "expect": {}},
    {"name": "spaced-en-dash-fails",
     "text": "a – b", "expect": {"A2": 1}},
    {"name": "spaced-html-en-dash-fails",
     "text": "a &ndash; b", "expect": {"A2": 1}},
    {"name": "numeric-en-dash-ranges-pass",
     "text": "sum 2–9 and L24–27", "expect": {}},
    {"name": "compound-en-dash-names-pass",
     "text": "Woodbury–Tikhonov and Tangential–Kronecker", "expect": {}},
    {"name": "spaced-double-hyphen-fails",
     "text": "a -- b", "expect": {"A3": 1}},
    {"name": "cli-flag-passes",
     "text": "run --strict now", "expect": {}},
    {"name": "inline-code-double-hyphen-passes",
     "text": "use `a -- b` here", "expect": {}},
    {"name": "fenced-code-em-dash-passes",
     "text": "```\na — b\n```", "expect": {}},
    {"name": "fenced-code-em-dash-fails-with-check-code",
     "text": "```\na — b\n```", "kwargs": {"check_code": True},
     "expect": {"A1": 1}},
    {"name": "verbatim-em-dash-passes",
     "text": "\\begin{verbatim}\na — b\n\\end{verbatim}", "expect": {}},
    {"name": "cliche-delve-into-fails",
     "text": "We delve into the problem.", "expect": {"A4": 1}},
    {"name": "cliche-strength-is-connecting-fails",
     "text": "My strength is connecting these questions.", "expect": {"A4": 1}},
    {"name": "ordinary-not-only-but-also-passes",
     "text": "not only fast but also cheap", "expect": {}},
    {"name": "hygiene-campaign-id-fails",
     "text": "see W19-APROS-GATE", "expect": {"A5": 1}},
    {"name": "hygiene-home-path-fails",
     "text": "run [REDACTED_SECRET:unix_home_path]/x now", "expect": {"A5": 1}},
    {"name": "hygiene-skipped-passes",
     "text": "see W19-APROS-GATE [REDACTED_SECRET:unix_home_path]/x",
     "kwargs": {"skip_hygiene": True}, "expect": {}},
    # clean-writing folded tells (A4)
    {"name": "sentence-opener-notably-fails",
     "text": "Notably, the results hold.", "expect": {"A4": 1}},
    {"name": "sentence-opener-midline-fails",
     "text": "It works. Importantly, it scales.", "expect": {"A4": 1}},
    {"name": "sentence-opener-at-its-core-fails",
     "text": "At its core, this is simple.", "expect": {"A4": 1}},
    {"name": "lowercase-mid-sentence-notably-passes",
     "text": "It is notably faster.", "expect": {}},
    {"name": "tell-i-would-say-fails",
     "text": "I would say this is fine.", "expect": {"A4": 1}},
    {"name": "tell-right-shape-fails",
     "text": "It reads as the right shape.", "expect": {"A4": 1}},
    {"name": "tell-exactly-as-asked-fails",
     "text": "Delivered exactly as asked.", "expect": {"A4": 1}},
    {"name": "tell-no-shame-fails",
     "text": "And no shame in that.", "expect": {"A4": 1}},
    {"name": "tell-not-merely-fails",
     "text": "It is not merely a statement.", "expect": {"A4": 1}},
    {"name": "tell-negative-parallelism-fails",
     "text": "not just fast, it is cheap", "expect": {"A4": 1}},
    {"name": "tell-outcome-forecast-fails",
     "text": "once this ships, users win", "expect": {"A4": 1}},
    {"name": "tell-should-be-closed-fails",
     "text": "this should be closed", "expect": {"A4": 1}},
    {"name": "tell-past-tense-fact-passes",
     "text": "this one landed yesterday", "expect": {}},
    {"name": "tell-search-narration-fails",
     "text": "I checked the logs and found nothing", "expect": {"A4": 1}},
    {"name": "tell-turns-out-fails",
     "text": "it turns out that x holds", "expect": {"A4": 1}},
    {"name": "tell-draft-scaffolding-fails",
     "text": "DRAFT 1 of the plan", "expect": {"A4": 1}},
    {"name": "tell-pending-your-go-fails",
     "text": "PLAN, pending your go", "expect": {"A4": 1}},
    {"name": "frame-cardinality-fails",
     "text": "Three findings:", "expect": {"A4": 1}},
    {"name": "frame-cardinality-three-word-fails",
     "text": "Two integration notes.", "expect": {"A4": 1}},
    {"name": "frame-ordinary-one-reason-passes",
     "text": "One reason this works is clarity.", "expect": {}},
    {"name": "frame-action-here-is-fails",
     "text": "Here are the results:", "expect": {"A4": 1}},
    {"name": "frame-here-is-the-draft-double-hit",
     "text": "Here is the draft:", "expect": {"A4": 2}},
    {"name": "tell-stated-plainly-fails",
     "text": "stated plainly, the rule is", "expect": {"A4": 1}},
    {"name": "tell-put-simply-fails",
     "text": "Put simply, it works", "expect": {"A4": 1}},
    {"name": "tell-worth-settling-fails",
     "text": "worth settling later", "expect": {"A4": 1}},
    {"name": "tell-something-to-consider-fails",
     "text": "something to consider", "expect": {"A4": 1}},
    {"name": "tell-the-rest-follows-fails",
     "text": "the rest follows", "expect": {"A4": 1}},
    {"name": "tell-nothing-else-to-add-fails",
     "text": "nothing else to add", "expect": {"A4": 1}},
    {"name": "tell-obvious-choice-fails",
     "text": "the obvious choice", "expect": {"A4": 1}},
    {"name": "tell-upfront-fails",
     "text": "I want to be upfront that", "expect": {"A4": 1}},
    # A6 @-mentions
    {"name": "at-mention-fails",
     "text": "thanks @maintainer", "expect": {"A6": 1}},
    {"name": "email-address-passes",
     "text": "mail a@b.com today", "expect": {}},
    {"name": "latex-at-passes",
     "text": "\\@ and \\foo@bar here", "expect": {}},
    {"name": "at-mention-inline-code-passes",
     "text": "use `@user` here", "expect": {}},
    # A7 duplicate references (--dupes)
    {"name": "dupes-same-ref-fails",
     "text": "see #123 and #123", "kwargs": {"dupes": True},
     "expect": {"A7": 1}},
    {"name": "dupes-distinct-refs-pass",
     "text": "see #123 and #124", "kwargs": {"dupes": True}, "expect": {}},
    {"name": "dupes-same-url-fails",
     "text": "https://a.b/x and https://a.b/x",
     "kwargs": {"dupes": True}, "expect": {"A7": 1}},
    {"name": "dupes-latex-params-pass",
     "text": "\\def\\x#1{#1}", "kwargs": {"dupes": True},
     "source_name": "macro.tex", "expect": {}},
    {"name": "dupes-single-digit-refs-pass",
     "text": "see #1 and #1", "kwargs": {"dupes": True}, "expect": {}},
    {"name": "dupes-off-by-default-passes",
     "text": "see #123 and #123", "expect": {}},
    # A8 paragraph length (warning rule, still reported by scan_text)
    {"name": "long-paragraph-warns",
     "text": "word " * 100, "expect": {"A8": 1}},
    {"name": "table-row-long-passes",
     "text": "| " + "a |" * 200, "expect": {}},
    {"name": "fenced-code-long-paragraph-passes",
     "text": "```\n" + "word " * 100 + "\n```", "expect": {}},
    # math and latex false-positive guards
    {"name": "math-prose-passes",
     "text": "the integral of x^2 from 0 to 1 is 1/3", "expect": {}},
]


def run_self_test():
    results = []
    for case in SELF_TEST_CASES:
        opts = GateOpts(**case.get("kwargs", {}))
        counts = {}
        for v in scan_text(case["text"], opts,
                           source_name=case.get("source_name", "")):
            counts[v["rule"]] = counts.get(v["rule"], 0) + 1
        expected = case["expect"]
        ok = counts == expected
        detail = "" if ok else f" expected={expected} got={counts}"
        results.append((case["name"], ok, detail))

    pdf_viols = scan_pdf_file("self-test-dummy.pdf", GateOpts(), pdf_lib=None)
    ok = [v["rule"] for v in pdf_viols] == ["PDF-LIB"]
    results.append(("pdf-extraction-fail-closed", ok,
                    "" if ok else f" got={[v['rule'] for v in pdf_viols]}"))

    page_viols = scan_pdf_page("alpha — beta – gamma", 1, GateOpts())
    rules = sorted(v["rule"] for v in page_viols)
    ok = rules == ["A1", "A2"]
    results.append(("pdf-page-em-and-spaced-en-dash", ok,
                    "" if ok else f" got={rules}"))

    lines = []
    for name, ok, detail in results:
        lines.append(f"{'PASS' if ok else 'FAIL'} {name}{detail}")
    digest = hashlib.sha256("\n".join(lines).encode("utf-8")).hexdigest()
    for line in lines:
        print(line)
    passed = sum(1 for _, ok, _ in results if ok)
    print(f"SELF-TEST-DIGEST {digest}")
    print(f"SELF-TEST {passed}/{len(results)}")
    if passed == len(results):
        print("SELF-TEST PASS")
        return 0
    print("SELF-TEST FAIL")
    return 1


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Fail-closed apros prose gate (SOP-26 Option A).")
    parser.add_argument("files", nargs="*", help="files to gate")
    parser.add_argument("--dir", dest="dirs", action="append", default=[],
                        help="recursively scan DIR for .md/.tex/.html/.txt/.svg/.json/.pdf")
    parser.add_argument("--json", action="store_true",
                        help="machine-readable JSON report")
    parser.add_argument("--self-test", action="store_true",
                        help="run built-in deterministic rule tests and exit")
    parser.add_argument("--strict", action="store_true",
                        help="force A4 cliché hits to hard failures")
    parser.add_argument("--allow-soft-warnings", action="store_true",
                        help="downgrade A4 cliché hits to warnings")
    parser.add_argument("--skip-hygiene", action="store_true",
                        help="skip A5 external leak hygiene checks")
    parser.add_argument("--check-code", action="store_true",
                        help="also scan fenced code blocks and verbatim")
    parser.add_argument("--dupes", action="store_true",
                        help="fail when a URL, #NNN or PR #NNN appears more "
                             "than once in a document (skips .tex files)")
    args = parser.parse_args(argv)

    if args.self_test:
        return run_self_test()

    opts = GateOpts(check_code=args.check_code, skip_hygiene=args.skip_hygiene,
                    allow_soft_warnings=args.allow_soft_warnings,
                    strict=args.strict, dupes=args.dupes)

    targets = [Path(f) for f in args.files]
    for directory in args.dirs:
        if not Path(directory).is_dir():
            print(f"error: --dir not a directory: {directory}", file=sys.stderr)
            return 2
        targets.extend(collect_dir(directory))
    if not targets:
        print("error: no input files (pass files or --dir)", file=sys.stderr)
        return 2

    report = build_report(targets, opts)
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print_human(report)
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
