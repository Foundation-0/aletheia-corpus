#!/usr/bin/env python3
"""unittest suite for verify_apros_gate.py (SOP-26 Option A prose gate).

Run under any of:
  python3 -I -B scripts/test_verify_apros_gate.py
  python3 -I -O -B scripts/test_verify_apros_gate.py
  python3 -I -B -W error scripts/test_verify_apros_gate.py
"""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import verify_apros_gate as gate

SCRIPT = Path(__file__).resolve().parent / "verify_apros_gate.py"


def scan(text, **kwargs):
    return gate.scan_text(text, gate.GateOpts(**kwargs))


def rule_counts(violations):
    counts = {}
    for v in violations:
        counts[v["rule"]] = counts.get(v["rule"], 0) + 1
    return counts


class TextRuleTests(unittest.TestCase):
    def test_clean_prose_passes(self):
        self.assertEqual(scan("The quick brown fox jumps over the lazy dog."), [])

    def test_em_dash_fails(self):
        self.assertEqual(rule_counts(scan("panels — 766 held out")), {"A1": 1})

    def test_html_mdash_entities_fail(self):
        counts = rule_counts(scan("a &mdash; b &MDASH; c &#8212; d &#x2014; e"))
        self.assertEqual(counts, {"A1": 4})

    def test_latex_textemdash_fails(self):
        self.assertEqual(rule_counts(scan("a \\textemdash b")), {"A1": 1})

    def test_latex_dash3_in_prose_fails(self):
        self.assertEqual(rule_counts(scan("error --- distinct")), {"A1": 1})

    def test_markdown_hr_passes(self):
        self.assertEqual(scan("---\n"), [])

    def test_yaml_frontmatter_delimiters_pass(self):
        self.assertEqual(scan("---\ntitle: x\n---\nbody\n"), [])

    def test_markdown_table_divider_passes(self):
        self.assertEqual(scan("|---|---|\n| a | b |"), [])

    def test_spaced_en_dash_fails(self):
        self.assertEqual(rule_counts(scan("a – b")), {"A2": 1})

    def test_spaced_html_en_dash_fails(self):
        self.assertEqual(rule_counts(scan("a &ndash; b")), {"A2": 1})

    def test_numeric_en_dash_ranges_pass(self):
        self.assertEqual(scan("sum 2–9 and L24–27"), [])

    def test_compound_en_dash_names_pass(self):
        self.assertEqual(scan("Woodbury–Tikhonov and Tangential–Kronecker"), [])

    def test_spaced_double_hyphen_fails(self):
        self.assertEqual(rule_counts(scan("a -- b")), {"A3": 1})

    def test_cli_flag_passes(self):
        self.assertEqual(scan("run --strict now"), [])

    def test_inline_code_double_hyphen_passes(self):
        self.assertEqual(scan("use `a -- b` here"), [])

    def test_fenced_code_em_dash_passes_by_default(self):
        self.assertEqual(scan("```\na — b\n```"), [])

    def test_fenced_code_em_dash_fails_with_check_code(self):
        counts = rule_counts(scan("```\na — b\n```", check_code=True))
        self.assertEqual(counts, {"A1": 1})

    def test_verbatim_em_dash_passes(self):
        text = "\\begin{verbatim}\na — b\n\\end{verbatim}"
        self.assertEqual(scan(text), [])

    def test_cliche_delve_into_fails(self):
        self.assertEqual(rule_counts(scan("We delve into the problem.")), {"A4": 1})

    def test_cliche_strength_is_connecting_fails(self):
        text = "My strength is connecting these questions."
        self.assertEqual(rule_counts(scan(text)), {"A4": 1})

    def test_ordinary_not_only_but_also_passes(self):
        self.assertEqual(scan("not only fast but also cheap"), [])

    def test_hygiene_campaign_id_fails(self):
        self.assertEqual(rule_counts(scan("see W19-APROS-GATE")), {"A5": 1})

    def test_hygiene_home_path_fails(self):
        self.assertEqual(rule_counts(scan("run [REDACTED_SECRET:unix_home_path]/x now")), {"A5": 1})

    def test_hygiene_skipped_passes(self):
        text = "see W19-APROS-GATE [REDACTED_SECRET:unix_home_path]/x"
        self.assertEqual(scan(text, skip_hygiene=True), [])

    def test_sentence_opener_notably_fails(self):
        counts = rule_counts(scan("Notably, the results hold."))
        self.assertEqual(counts, {"A4": 1})

    def test_sentence_opener_midline_fails(self):
        counts = rule_counts(scan("It works. Importantly, it scales."))
        self.assertEqual(counts, {"A4": 1})

    def test_lowercase_mid_sentence_notably_passes(self):
        self.assertEqual(scan("It is notably faster."), [])

    def test_tell_i_would_say_fails(self):
        counts = rule_counts(scan("I would say this is fine."))
        self.assertEqual(counts, {"A4": 1})

    def test_tell_right_shape_fails(self):
        counts = rule_counts(scan("It reads as the right shape."))
        self.assertEqual(counts, {"A4": 1})

    def test_tell_exactly_as_asked_fails(self):
        counts = rule_counts(scan("Delivered exactly as asked."))
        self.assertEqual(counts, {"A4": 1})

    def test_tell_negative_parallelism_fails(self):
        counts = rule_counts(scan("not just fast, it is cheap"))
        self.assertEqual(counts, {"A4": 1})

    def test_tell_outcome_forecast_fails(self):
        counts = rule_counts(scan("once this ships, users win"))
        self.assertEqual(counts, {"A4": 1})

    def test_tell_past_tense_fact_passes(self):
        self.assertEqual(scan("this one landed yesterday"), [])

    def test_tell_search_narration_fails(self):
        counts = rule_counts(scan("I checked the logs and found nothing"))
        self.assertEqual(counts, {"A4": 1})

    def test_tell_draft_scaffolding_fails(self):
        counts = rule_counts(scan("DRAFT 1 of the plan"))
        self.assertEqual(counts, {"A4": 1})

    def test_frame_cardinality_fails(self):
        counts = rule_counts(scan("Three findings:"))
        self.assertEqual(counts, {"A4": 1})

    def test_frame_ordinary_one_reason_passes(self):
        self.assertEqual(scan("One reason this works is clarity."), [])

    def test_frame_action_here_is_fails(self):
        counts = rule_counts(scan("Here are the results:"))
        self.assertEqual(counts, {"A4": 1})

    def test_tell_stated_plainly_fails(self):
        counts = rule_counts(scan("stated plainly, the rule is"))
        self.assertEqual(counts, {"A4": 1})

    def test_tell_worth_settling_fails(self):
        counts = rule_counts(scan("worth settling later"))
        self.assertEqual(counts, {"A4": 1})

    def test_tell_the_rest_follows_fails(self):
        counts = rule_counts(scan("the rest follows"))
        self.assertEqual(counts, {"A4": 1})

    def test_at_mention_fails(self):
        counts = rule_counts(scan("thanks @maintainer"))
        self.assertEqual(counts, {"A6": 1})

    def test_email_address_passes(self):
        self.assertEqual(scan("mail a@b.com today"), [])

    def test_latex_at_passes(self):
        self.assertEqual(scan("\\@ and \\foo@bar here"), [])

    def test_at_mention_inline_code_passes(self):
        self.assertEqual(scan("use `@user` here"), [])

    def test_dupes_same_ref_fails(self):
        counts = rule_counts(scan("see #123 and #123", dupes=True))
        self.assertEqual(counts, {"A7": 1})

    def test_dupes_distinct_refs_pass(self):
        self.assertEqual(scan("see #123 and #124", dupes=True), [])

    def test_dupes_same_url_fails(self):
        text = "https://a.b/x and https://a.b/x"
        counts = rule_counts(scan(text, dupes=True))
        self.assertEqual(counts, {"A7": 1})

    def test_dupes_latex_params_pass(self):
        viols = gate.scan_text("\\def\\x#1{#1}", gate.GateOpts(dupes=True),
                               source_name="macro.tex")
        self.assertEqual(viols, [])

    def test_dupes_single_digit_refs_pass(self):
        self.assertEqual(scan("see #1 and #1", dupes=True), [])

    def test_dupes_off_by_default_passes(self):
        self.assertEqual(scan("see #123 and #123"), [])

    def test_long_paragraph_warns(self):
        counts = rule_counts(scan("word " * 100))
        self.assertEqual(counts, {"A8": 1})

    def test_table_row_long_passes(self):
        self.assertEqual(scan("| " + "a |" * 200), [])

    def test_fenced_code_long_paragraph_passes(self):
        self.assertEqual(scan("```\n" + "word " * 100 + "\n```"), [])

    def test_math_prose_passes(self):
        text = "the integral of x^2 from 0 to 1 is 1/3"
        self.assertEqual(scan(text), [])


class PdfRuleTests(unittest.TestCase):
    def test_pdf_extraction_fail_closed(self):
        viols = gate.scan_pdf_file("dummy.pdf", gate.GateOpts(), pdf_lib=None)
        self.assertEqual([v["rule"] for v in viols], ["PDF-LIB"])
        self.assertIn("aletheia-gpu", viols[0]["snippet"])

    def test_pdf_page_em_dash_and_spaced_en_dash(self):
        viols = gate.scan_pdf_page("alpha — beta – gamma", 1, gate.GateOpts())
        self.assertEqual(sorted(v["rule"] for v in viols), ["A1", "A2"])
        self.assertTrue(all(v["page"] == 1 for v in viols))

    def test_pdf_double_hyphen_and_mention(self):
        viols = gate.scan_pdf_page("alpha -- beta @maintainer", 1, gate.GateOpts())
        self.assertEqual(rule_counts(viols), {"A3": 1, "A6": 1})


class MarkupRuleTests(unittest.TestCase):
    def test_inline_svg_and_css_are_not_duplicate_references(self):
        svg = '<svg xmlns="http://www.w3.org/2000/svg"><text fill="#999999">Plot</text></svg>'
        markup = '<style>@page { color: #999999; }</style>' + svg + svg
        self.assertEqual(gate.scan_markup(markup, gate.GateOpts(dupes=True), "paper.html"), [])

    def test_markup_text_and_links_are_checked(self):
        markup = '<p>Not <em>merely</em> text &#8212; here.</p>'
        markup += '<a href="https://example.com">link</a>' * 2
        counts = rule_counts(gate.scan_markup(markup, gate.GateOpts(dupes=True), "paper.html"))
        self.assertEqual(counts, {"A4": 1, "A1": 1, "A7": 1})

    def test_svg_escaped_dash_and_bad_xml(self):
        svg = '<svg xmlns="http://www.w3.org/2000/svg"><text>a &#x2014; b</text></svg>'
        self.assertEqual(rule_counts(gate.scan_markup(svg, gate.GateOpts(), "figure.svg")), {"A1": 1})
        self.assertEqual(rule_counts(gate.scan_markup("<svg>", gate.GateOpts(), "figure.svg")), {"IO": 1})


class CliTests(unittest.TestCase):
    def run_cli(self, *args):
        return subprocess.run(
            [sys.executable, "-I", "-B", str(SCRIPT), *args],
            capture_output=True, text=True,
        )

    def test_self_test_rc0(self):
        proc = self.run_cli("--self-test")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("SELF-TEST PASS", proc.stdout)

    def test_json_report_counts(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "bad.md"
            target.write_text("panels — 766\n", encoding="utf-8")
            proc = self.run_cli("--json", str(target))
            self.assertEqual(proc.returncode, 1)
            report = json.loads(proc.stdout)
            self.assertFalse(report["ok"])
            self.assertEqual(report["summary"]["rules"]["A1"], 1)

    def test_clean_file_passes(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "clean.md"
            target.write_text("Clean prose only.\n", encoding="utf-8")
            proc = self.run_cli(str(target))
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_json_decodes_escaped_dash_and_rejects_invalid_json(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "meta.json"
            target.write_text(r'{"abstract": "a \u2014 b"}', encoding="utf-8")
            proc = self.run_cli("--json", str(target))
            self.assertEqual(proc.returncode, 1)
            self.assertEqual(json.loads(proc.stdout)["summary"]["rules"], {"A1": 1})
            target.write_text("{", encoding="utf-8")
            proc = self.run_cli("--json", str(target))
            self.assertEqual(proc.returncode, 1)
            self.assertEqual(json.loads(proc.stdout)["summary"]["rules"], {"IO": 1})

    def test_missing_file_fails_closed(self):
        proc = self.run_cli("/nonexistent/definitely-missing.md")
        self.assertNotEqual(proc.returncode, 0)

    def test_dir_scan(self):
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "a.md").write_text("clean\n", encoding="utf-8")
            (Path(tmp) / "b.tex").write_text("x — y\n", encoding="utf-8")
            proc = self.run_cli("--dir", tmp)
            self.assertEqual(proc.returncode, 1)

    def test_allow_soft_warnings_downgrades_a4(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "cliche.md"
            target.write_text("We delve into it.\n", encoding="utf-8")
            soft = self.run_cli("--allow-soft-warnings", str(target))
            self.assertEqual(soft.returncode, 0, soft.stdout + soft.stderr)
            strict = self.run_cli("--allow-soft-warnings", "--strict", str(target))
            self.assertEqual(strict.returncode, 1)

    def test_dupes_flag_fails_duplicate_ref(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "dup.md"
            target.write_text("see #123 and #123\n", encoding="utf-8")
            proc = self.run_cli("--dupes", str(target))
            self.assertEqual(proc.returncode, 1)
            plain = self.run_cli(str(target))
            self.assertEqual(plain.returncode, 0, plain.stdout + plain.stderr)

    def test_paragraph_length_is_warning_only(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "long.md"
            target.write_text("word " * 100 + "\n", encoding="utf-8")
            proc = self.run_cli(str(target))
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("warning", proc.stdout)


if __name__ == "__main__":
    unittest.main()
