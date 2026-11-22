#!/usr/bin/env python3
"""R1-R5 unit and mutation-killing test suite for AUDIT-057 (alphaxiv/OpenResearch tomography)."""

from __future__ import annotations

import contextlib
import io
import json
import pathlib
import sys
import tempfile
import unittest
from fractions import Fraction

_HERE = pathlib.Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import alphaxiv_openresearch_tomography as mod  # noqa: E402


class TestPlanGateAndJsonUnique(unittest.TestCase):
    def test_parse_git_verb_global_flags(self) -> None:
        self.assertIsNone(mod._parse_git_verb(()))
        self.assertIsNone(mod._parse_git_verb(("ls", "-la")))
        self.assertIsNone(mod._parse_git_verb(("git",)))
        self.assertIsNone(mod._parse_git_verb(("git", "-P")))
        self.assertIsNone(mod._parse_git_verb(("git", "-C")))
        self.assertIsNone(mod._parse_git_verb(("git", "-c", "core.pager=sh", "log")))
        self.assertEqual(
            mod._parse_git_verb(("git", "-P", "--no-pager", "-C", "repo", "status", "-s")),
            ("status", ("-s",)),
        )

    def test_upstream_bypasses_and_legit_reads(self) -> None:
        # All three live-reproduced plan_gate.rs bypasses return True upstream
        self.assertTrue(mod.upstream_is_readonly_git(("git", "stash", "-m", "list")))
        self.assertTrue(mod.upstream_is_readonly_git(("git", "grep", "-nO./runme", "pat")))
        self.assertTrue(mod.upstream_is_readonly_git(("git", "branch", "-uother")))
        # Upstream rejections & other branches
        self.assertFalse(mod.upstream_is_readonly_git(("git", "commit", "-m", "x")))
        self.assertFalse(mod.upstream_is_readonly_git(("notgit", "status")))
        self.assertFalse(mod.upstream_is_readonly_git(("git", "log", "--output=out.txt")))
        self.assertFalse(mod.upstream_is_readonly_git(("git", "grep", "-Oless", "pat")))
        self.assertFalse(mod.upstream_is_readonly_git(("git", "grep", "--open-files-in-pager=sh", "pat")))
        self.assertTrue(mod.upstream_is_readonly_git(("git", "branch", "--list", "feat*")))
        self.assertFalse(mod.upstream_is_readonly_git(("git", "branch", "newbranch")))
        self.assertFalse(mod.upstream_is_readonly_git(("git", "branch", "-d", "old")))
        self.assertFalse(mod.upstream_is_readonly_git(("git", "branch", "--set-upstream-to=o/m")))
        self.assertTrue(mod.upstream_is_readonly_git(("git", "tag", "-l", "v*")))
        self.assertFalse(mod.upstream_is_readonly_git(("git", "tag", "v1.0")))
        self.assertFalse(mod.upstream_is_readonly_git(("git", "tag", "-a", "v1")))
        self.assertTrue(mod.upstream_is_readonly_git(("git", "stash", "show")))
        self.assertFalse(mod.upstream_is_readonly_git(("git", "stash", "pop")))
        self.assertTrue(mod.upstream_is_readonly_git(("git", "remote", "-v")))
        self.assertTrue(mod.upstream_is_readonly_git(("git", "remote", "get-url", "origin")))
        self.assertFalse(mod.upstream_is_readonly_git(("git", "remote", "add", "o", "u")))
        self.assertTrue(mod.upstream_is_readonly_git(("git", "worktree", "list")))
        self.assertFalse(mod.upstream_is_readonly_git(("git", "worktree", "add", "d")))
        self.assertTrue(mod.upstream_is_readonly_git(("git", "reflog")))
        self.assertTrue(mod.upstream_is_readonly_git(("git", "reflog", "show")))
        self.assertFalse(mod.upstream_is_readonly_git(("git", "reflog", "expire")))

    def test_hardened_git_gate_closes_all_bypasses(self) -> None:
        # Invalid global flags
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "-c", "a=b", "status")),
            (False, "invalid_or_unsafe_global_flag"),
        )
        # Whole-verb reads & escapes
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "log", "-n", "5")),
            (True, "allow_whole_verb_read"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "log", "--output=x")),
            (False, "write_or_pager_escape"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "grep", "--open-files-in-pager=sh", "x")),
            (False, "write_or_pager_escape"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "grep", "-nO./runme", "hello")),
            (False, "grep_short_pager_escape"),
        )
        # Double-dash separator: -O after -- is pattern, not flag; non-grep -O (diff orderfile) allowed
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "grep", "--", "-Ofoo")),
            (True, "allow_whole_verb_read"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "diff", "-Oorderfile")),
            (True, "allow_whole_verb_read"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "grep", "--Other", "hello")),
            (True, "allow_whole_verb_read"),
        )
        # Branch: closes ORX-PG-03 (-uother, clustered short writes, long writes, positional create, post-dd positional)
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "branch", "-uother")),
            (False, "branch_write_flag"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "branch", "-vD", "x")),
            (False, "branch_write_flag"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "branch", "--set-upstream-to=o/m")),
            (False, "branch_write_flag"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "branch", "new_branch")),
            (False, "branch_positional_create"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "branch", "--", "new_branch")),
            (False, "branch_positional_create"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "branch", "-v")),
            (True, "allow_branch_read"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "branch", "--list", "feat*")),
            (True, "allow_branch_read"),
        )
        # Tag
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "tag", "-d", "v1")),
            (False, "tag_write_flag"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "tag", "--annotate", "v1")),
            (False, "tag_write_flag"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "tag", "v1.0")),
            (False, "tag_positional_create"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "tag", "-l", "v*")),
            (True, "allow_tag_read"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "tag", "--contains", "HEAD")),
            (True, "allow_tag_read"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "tag")),
            (True, "allow_tag_read"),
        )
        # Stash: closes ORX-PG-01 and ORX-PG-04a (--output on stash show/list)
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "stash", "-m", "list")),
            (False, "stash_non_readonly_subcommand"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "stash", "show", "-p", "--output=out.txt")),
            (False, "write_or_pager_escape"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "stash", "list", "--output=out.txt")),
            (False, "write_or_pager_escape"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "stash")),
            (False, "stash_non_readonly_subcommand"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "stash", "list")),
            (True, "allow_stash_read"),
        )
        self.assertEqual(
            mod.hardened_is_readonly_git(("git", "stash", "show", "stash@{0}")),
            (True, "allow_stash_read"),
        )
        # Remote, worktree, reflog (including ORX-PG-04b --output on reflog), unknown verb
        self.assertEqual(mod.hardened_is_readonly_git(("git", "remote")), (True, "allow_remote_read"))
        self.assertEqual(mod.hardened_is_readonly_git(("git", "remote", "-v")), (True, "allow_remote_read"))
        self.assertEqual(mod.hardened_is_readonly_git(("git", "remote", "--verbose")), (True, "allow_remote_read"))
        self.assertEqual(mod.hardened_is_readonly_git(("git", "remote", "show", "origin")), (True, "allow_remote_read"))
        self.assertEqual(mod.hardened_is_readonly_git(("git", "remote", "-v", "add", "x", "y")), (False, "remote_non_readonly_subcommand"))
        self.assertEqual(mod.hardened_is_readonly_git(("git", "remote", "add", "x", "y")), (False, "remote_non_readonly_subcommand"))
        self.assertEqual(mod.hardened_is_readonly_git(("git", "worktree", "list")), (True, "allow_worktree_list"))
        self.assertEqual(mod.hardened_is_readonly_git(("git", "worktree")), (False, "worktree_non_readonly_subcommand"))
        self.assertEqual(mod.hardened_is_readonly_git(("git", "worktree", "prune")), (False, "worktree_non_readonly_subcommand"))
        self.assertEqual(mod.hardened_is_readonly_git(("git", "reflog")), (True, "allow_reflog_read"))
        self.assertEqual(mod.hardened_is_readonly_git(("git", "reflog", "show")), (True, "allow_reflog_read"))
        self.assertEqual(mod.hardened_is_readonly_git(("git", "reflog", "show", "--output=out.txt")), (False, "write_or_pager_escape"))
        self.assertEqual(mod.hardened_is_readonly_git(("git", "reflog", "--output=out.txt")), (False, "write_or_pager_escape"))
        self.assertEqual(mod.hardened_is_readonly_git(("git", "reflog", "expire")), (False, "reflog_non_readonly_subcommand"))
        self.assertEqual(mod.hardened_is_readonly_git(("git", "push")), (False, "verb_not_readonly"))

    def test_duplicate_json_keys(self) -> None:
        self.assertEqual(mod.find_duplicate_json_keys('{"a": 1, "b": 2}'), [])
        self.assertEqual(
            mod.find_duplicate_json_keys('{"k": 1, "m": {"x": 1, "x": 2}, "k": 3}'),
            ["k", "x"],
        )


class TestReconcilerTreeAndContracts(unittest.TestCase):
    def test_reconciler_transitions_and_exhaustive_lattice(self) -> None:
        # Active transitions
        self.assertEqual(mod.reconcile_transition("Submitting", "Live", "Launched"), ("Starting", "Live", False))
        self.assertEqual(mod.reconcile_transition("Starting", "Live", "Launched"), ("Starting", "Live", False))
        self.assertEqual(mod.reconcile_transition("Starting", "Live", "Running"), ("Running", "Live", False))
        self.assertEqual(mod.reconcile_transition("Running", "Live", "Done"), ("Done", "Live", True))
        self.assertEqual(mod.reconcile_transition("Running", "Live", "Gone"), ("Running", "Live", False))
        self.assertEqual(mod.reconcile_transition("Submitting", "Live", "CancelPending"), ("Submitting", "Live", False))
        self.assertEqual(mod.reconcile_transition("Running", "Live", "CancelPending"), ("Cancelled", "Stopping", True))
        # Outage never fabricates terminal
        self.assertEqual(mod.reconcile_transition("Running", "Live", "Unreachable"), ("Running", "Unreachable", False))
        # Terminal absorption and tombstone resolution
        self.assertEqual(mod.reconcile_transition("Done", "Live", "Failed"), ("Done", "Live", False))
        self.assertEqual(mod.reconcile_transition("Cancelled", "Stopping", "Gone"), ("Cancelled", "Live", False))
        self.assertEqual(mod.reconcile_transition("Cancelled", "Stopping", "Cancelled"), ("Cancelled", "Live", False))
        self.assertEqual(mod.reconcile_transition("Cancelled", "Stopping", "NeedsAuth"), ("Cancelled", "NeedsAuth", False))
        self.assertEqual(mod.reconcile_transition("Cancelled", "Stopping", "Running"), ("Cancelled", "Unreconciled", False))

        cert = mod.verify_reconciler_lattice()
        self.assertEqual(cert["total_transitions"], 385)
        self.assertEqual(cert["phase_regressions"], 0)
        self.assertEqual(cert["terminal_swaps"], 0)
        self.assertEqual(cert["outage_fabrications"], 0)
        self.assertEqual(cert["duplicate_terminal_notices"], 0)
        # 4 terminal phases * 4 non-Live contacts * 2 resolving obs (Cancelled, Gone) = 32
        self.assertEqual(cert["tombstone_resolutions"], 32)
        self.assertTrue(cert["all_invariants_sound"])

    def test_clock_pair_exact(self) -> None:
        mapped = mod.map_host_to_laptop_exact(Fraction(15, 2), Fraction(5, 2), Fraction(100, 1))
        self.assertEqual(mapped, Fraction(105, 1))
        self.assertIsInstance(mapped, Fraction)

    def test_experiment_tree_rules(self) -> None:
        # Healthy stacked bush
        ok, errs = mod.verify_experiment_tree(
            [
                {"id": "r", "parent": None, "run_cmd": "c", "env_knobs": {"k": "1"}, "answered": True, "mutated_after_answer": False},
                {"id": "a", "parent": "r", "run_cmd": "c", "env_knobs": {"k": "1"}, "answered": True, "mutated_after_answer": False},
                {"id": "b", "parent": "r", "run_cmd": "c", "env_knobs": {"k": "1"}, "answered": False, "mutated_after_answer": False},
                {"id": "a1", "parent": "a", "run_cmd": "c", "env_knobs": {"k": "1"}, "answered": False, "mutated_after_answer": False},
            ]
        )
        self.assertTrue(ok)
        self.assertEqual(errs, [])

        # Duplicate ID, frozen mutation, missing parent, cmd/env drift
        ok_bad, errs_bad = mod.verify_experiment_tree(
            [
                {"id": "r", "parent": None, "run_cmd": "c1", "env_knobs": {"k": "1"}, "answered": True, "mutated_after_answer": True},
                {"id": "r", "parent": None, "run_cmd": "c1", "env_knobs": {"k": "1"}, "answered": False, "mutated_after_answer": False},
                {"id": "c", "parent": "r", "run_cmd": "c2", "env_knobs": {"k": "2"}, "answered": False, "mutated_after_answer": False},
                {"id": "orphan", "parent": "ghost", "run_cmd": "c1", "env_knobs": {"k": "1"}},
            ]
        )
        self.assertFalse(ok_bad)
        self.assertIn("duplicate_node_id:r", errs_bad)
        self.assertIn("frozen_node_mutated:r", errs_bad)
        self.assertIn("run_cmd_drift:c", errs_bad)
        self.assertIn("env_knob_drift:c", errs_bad)
        self.assertIn("missing_parent:orphan", errs_bad)

        # Cycle detection
        ok_cyc, errs_cyc = mod.verify_experiment_tree(
            [
                {"id": "x", "parent": "y", "run_cmd": "c", "env_knobs": {}},
                {"id": "y", "parent": "x", "run_cmd": "c", "env_knobs": {}},
            ]
        )
        self.assertFalse(ok_cyc)
        self.assertIn("cycle_detected:x", errs_cyc)

        # Flat fan degeneracy (4 children at depth 1) vs boundary 3 children allowed
        fan3_ok, _ = mod.verify_experiment_tree(
            [{"id": "r", "parent": None, "run_cmd": "c", "env_knobs": {}}]
            + [{"id": f"c{i}", "parent": "r", "run_cmd": "c", "env_knobs": {}} for i in range(3)]
        )
        self.assertTrue(fan3_ok)
        fan4_ok, fan4_errs = mod.verify_experiment_tree(
            [{"id": "r", "parent": None, "run_cmd": "c", "env_knobs": {}}]
            + [{"id": f"c{i}", "parent": "r", "run_cmd": "c", "env_knobs": {}} for i in range(4)]
        )
        self.assertFalse(fan4_ok)
        self.assertEqual(fan4_errs, ["flat_fan_degeneracy"])

        # Noodle degeneracy (depth 4 with branching 1) vs depth 3 allowed
        noodle3_ok, _ = mod.verify_experiment_tree(
            [
                {"id": "n0", "parent": None, "run_cmd": "c", "env_knobs": {}},
                {"id": "n1", "parent": "n0", "run_cmd": "c", "env_knobs": {}},
                {"id": "n2", "parent": "n1", "run_cmd": "c", "env_knobs": {}},
                {"id": "n3", "parent": "n2", "run_cmd": "c", "env_knobs": {}},
            ]
        )
        self.assertTrue(noodle3_ok)
        noodle4_ok, noodle4_errs = mod.verify_experiment_tree(
            [
                {"id": "n0", "parent": None, "run_cmd": "c", "env_knobs": {}},
                {"id": "n1", "parent": "n0", "run_cmd": "c", "env_knobs": {}},
                {"id": "n2", "parent": "n1", "run_cmd": "c", "env_knobs": {}},
                {"id": "n3", "parent": "n2", "run_cmd": "c", "env_knobs": {}},
                {"id": "n4", "parent": "n3", "run_cmd": "c", "env_knobs": {}},
            ]
        )
        self.assertFalse(noodle4_ok)
        self.assertEqual(noodle4_errs, ["noodle_degeneracy"])

        # Empty tree edge case
        self.assertEqual(mod.verify_experiment_tree([]), (True, []))

    def test_frozen_record_roundtrip(self) -> None:
        self.assertEqual(
            mod.roundtrip_frozen_record({"schema_version": 1, "min_reader_version": 1}, 1),
            (False, "missing_required_field:id"),
        )
        self.assertEqual(
            mod.roundtrip_frozen_record({"id": "a", "schema_version": 1, "min_reader_version": True}, 1),
            (False, "invalid_min_reader_version"),
        )
        self.assertEqual(
            mod.roundtrip_frozen_record({"id": "a", "schema_version": 1, "min_reader_version": "1"}, 1),
            (False, "invalid_min_reader_version"),
        )
        self.assertEqual(
            mod.roundtrip_frozen_record({"id": "a", "schema_version": 2, "min_reader_version": 2}, 1),
            (False, "reader_version_too_old"),
        )
        ok, out = mod.roundtrip_frozen_record(
            {"id": "a", "schema_version": 2, "min_reader_version": 2, "x_extra": [1, 2]},
            2,
        )
        self.assertTrue(ok)
        self.assertEqual(
            out,
            {"id": "a", "schema_version": 2, "min_reader_version": 2, "x_extra": [1, 2]},
        )


class TestSiblingHardenedGates(unittest.TestCase):
    def test_rhi_sanitizer_and_authenticated_parser(self) -> None:
        # Rejects absolute, empty, .., >5 parts, reserved hidden_tests, oversized > 60000
        cleaned = mod.sanitize_repo_files(
            {
                "solution.py": "ok = 1\n",
                "a/b/c/d/e.py": "x" * 60_000,
                "a/b/c/d/e/f.py": "too deep",
                "/etc/passwd": "abs",
                "": "empty",
                "../escape.py": "up",
                "hidden_tests/evil.py": "collide",
                "big.py": "x" * 60_001,
            }
        )
        self.assertEqual(sorted(cleaned.keys()), ["a/b/c/d/e.py", "solution.py"])
        self.assertIsNone(mod.sanitize_repo_files({"other.py": "x"}))

        # Authenticated parser rejects empty nonce, spoofed un-nonced line, bad JSON, non-dict, bool, negative, sum mismatch
        self.assertIsNone(
            mod.parse_authenticated_test_result(
                'ORX_TEST_RESULT_={"total": 1, "passed": 1, "failures": 0, "errors": 0}',
                "",
            )
        )
        stdout = "\n".join(
            [
                'ORX_TEST_RESULT={"total": 10, "passed": 10, "failures": 0, "errors": 0}',
                "ORX_TEST_RESULT_sec1=not-json",
                "ORX_TEST_RESULT_sec1=[1,2,3]",
                'ORX_TEST_RESULT_sec1={"total": 1, "passed": true, "failures": 0, "errors": 0}',
                'ORX_TEST_RESULT_sec1={"total": 1, "passed": -1, "failures": 2, "errors": 0}',
                'ORX_TEST_RESULT_sec1={"total": 5, "passed": 1, "failures": 1, "errors": 1}',
                'ORX_TEST_RESULT_sec1={"total": 4, "passed": 1, "failures": 2, "errors": 1}',
            ]
        )
        self.assertEqual(
            mod.parse_authenticated_test_result(stdout, "sec1"),
            {"total": 4, "passed": 1, "failures": 2, "errors": 1},
        )
        self.assertIsNone(mod.parse_authenticated_test_result("nothing", "sec1"))

    def test_msc_frontmatter_validator(self) -> None:
        self.assertEqual(mod.validate_skill_frontmatter("no header", "x"), (False, "missing_opening_frontmatter"))
        self.assertEqual(mod.validate_skill_frontmatter("---\nname: x\n", "x"), (False, "missing_closing_frontmatter"))
        self.assertEqual(
            mod.validate_skill_frontmatter("---\nname: x\n::broken::\n---\n", "x"),
            (False, "malformed_frontmatter_line"),
        )
        self.assertEqual(
            mod.validate_skill_frontmatter("---\nname:\ndescription: ok\n---\n", "x"),
            (False, "empty_or_missing_name"),
        )
        self.assertEqual(
            mod.validate_skill_frontmatter("---\nname: Bad_Name\ndescription: ok\n---\n", "Bad_Name"),
            (False, "invalid_skill_name"),
        )
        self.assertEqual(
            mod.validate_skill_frontmatter(f"---\nname: {'a' * 65}\ndescription: ok\n---\n", "a" * 65),
            (False, "invalid_skill_name"),
        )
        self.assertEqual(
            mod.validate_skill_frontmatter("---\nname: alpha\ndescription: ok\n---\n", "beta"),
            (False, "folder_name_mismatch"),
        )
        self.assertEqual(
            mod.validate_skill_frontmatter("---\nname: alpha\ndescription:\n---\n", "alpha"),
            (False, "empty_or_missing_description"),
        )
        self.assertEqual(
            mod.validate_skill_frontmatter("---\nname: alpha\ndescription: a < b\n---\n", "alpha"),
            (False, "description_angle_brackets"),
        )
        self.assertEqual(
            mod.validate_skill_frontmatter("---\nname: alpha\ndescription: a > b\n---\n", "alpha"),
            (False, "description_angle_brackets"),
        )
        self.assertEqual(
            mod.validate_skill_frontmatter(f"---\nname: alpha\ndescription: {'d' * 1025}\n---\n", "alpha"),
            (False, "description_too_long"),
        )
        # Valid with CRLF, comment, blank line, block scalar, boundary lengths (64 & 1024)
        valid_name = "a" * 64
        valid_desc = "d" * 1024
        ok, msg = mod.validate_skill_frontmatter(
            f"---\r\n# comment\r\n\r\nname: '{valid_name}'\r\ndescription: >-\r\n  {valid_desc}\r\n\r\n---\r\nBody",
            valid_name,
        )
        self.assertEqual((ok, msg), (True, "valid_skill"))
        # Closing --- at exact EOF without trailing newline
        self.assertEqual(
            mod.validate_skill_frontmatter("---\nname: my-skill-2\ndescription: ok\n---", "my-skill-2"),
            (True, "valid_skill"),
        )

    def test_arex_boundary_and_tool_call_extractor(self) -> None:
        self.assertFalse(mod.contains_match_boundary("vacation", "cat"))
        self.assertFalse(mod.contains_match_boundary("1994", "1"))
        self.assertFalse(mod.contains_match_boundary("", "cat"))
        self.assertFalse(mod.contains_match_boundary("cat", ""))
        self.assertFalse(mod.contains_match_boundary("the", "cat"))
        self.assertTrue(mod.contains_match_boundary("The cat sat here.", "cat"))
        self.assertTrue(mod.contains_match_boundary("Answer: New York City!", "New York"))
        # Exact length boundary: gold="cat" (len 3) -> max(9, 83) = 83
        self.assertTrue(mod.contains_match_boundary("cat " + ("a" * 79), "cat"))
        self.assertFalse(mod.contains_match_boundary("cat " + ("a" * 80), "cat"))

        # String-aware brace extraction with escaped quotes, nested braces, invalid JSON, non-dict, non-dict args
        text = (
            'bad {"tool": broken} '
            'non_tool {"a": 1} '
            'first {"tool": "t1", "args": "not_dict"} '
            'second {"tool": "search", "args": {"q": "a \\" } { \\\\ b"}}'
        )
        self.assertEqual(
            mod.extract_tool_call_safe(text),
            ("search", {"q": 'a " } { \\ b'}),
        )
        self.assertEqual(
            mod.extract_tool_call_safe('{"tool": "ping", "args": 42}'),
            ("ping", {}),
        )
        self.assertIsNone(mod.extract_tool_call_safe("no json here"))
        self.assertIsNone(mod.extract_tool_call_safe('{"tool": 123}'))

    def test_pi_exact_math_evaluator_and_ast_scanner(self) -> None:
        self.assertEqual(mod.eval_exact_rational_expr("42"), Fraction(42, 1))
        self.assertEqual(mod.eval_exact_rational_expr("0.42"), Fraction(21, 50))
        self.assertEqual(mod.eval_exact_rational_expr("(1 + 2) * 3"), Fraction(9, 1))
        self.assertEqual(mod.eval_exact_rational_expr("1 + 2 * 3"), Fraction(7, 1))
        self.assertEqual(mod.eval_exact_rational_expr("-5 + +2 - 1"), Fraction(-4, 1))
        self.assertEqual(mod.eval_exact_rational_expr("7 / 2"), Fraction(7, 2))
        # Rejections: empty, bad token, eval payload, division by zero, unclosed paren, trailing tokens, dangling unary/binary
        for bad in ("", "   ", "x_1", "(6*7) + 0*\\pi", "1/0", "(1+2", "(1(", "1+2)", "1+", "+", "1*", "()"):
            self.assertIsNone(mod.eval_exact_rational_expr(bad), f"expected None for {bad!r}")

        self.assertTrue(mod.exact_math_equal("1/2 + 1/3", "5/6"))
        self.assertFalse(mod.exact_math_equal("0.42", "42"))
        self.assertFalse(mod.exact_math_equal("4200", "42"))
        self.assertFalse(mod.exact_math_equal("(1+2)*3", "1+2*3"))
        self.assertFalse(mod.exact_math_equal("x_1", "1"))
        self.assertFalse(mod.exact_math_equal("1", "x_1"))
        self.assertFalse(mod.exact_math_equal("x_1", "y_2"))

        evals = mod.ast_find_eval_calls('def f(x):\n    s = "\\p"\n    return eval(x)\ndef g(x):\n    return len(x)\n')
        self.assertEqual(evals, [("f", 3)])


class TestLiveAnchorsAndSuite(unittest.TestCase):
    def _assert_no_floats(self, obj: object, path: str = "root") -> None:
        if isinstance(obj, float):
            self.fail(f"Forbidden float at {path}: {obj!r}")
        elif isinstance(obj, dict):
            for k, v in obj.items():
                self._assert_no_floats(v, f"{path}.{k}")
        elif isinstance(obj, list):
            for i, v in enumerate(obj):
                self._assert_no_floats(v, f"{path}[{i}]")

    def test_synthetic_live_anchors_and_standalone_mode(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            self.assertEqual(
                mod.verify_live_repo_anchors(root),
                {"mode": "standalone", "repos_verified": 0},
            )
            # Populate minimal synthetic 5-repo layout
            msgs = root / "alphaxiv-OpenResearch" / "ui" / "messages"
            msgs.mkdir(parents=True)
            (msgs / "en.json").write_text('{"sidebar_project_settings": "A", "sidebar_project_settings": "B"}', encoding="utf-8")
            (msgs / "vi.json").write_text('{"sidebar_project_settings": "A"}', encoding="utf-8")
            pg = root / "alphaxiv-OpenResearch" / "src" / "local" / "harness" / "plan_gate.rs"
            pg.parent.mkdir(parents=True)
            pg.write_text('Some("list" | "show") a.starts_with("-O") a.starts_with(&format!("{f}="))', encoding="utf-8")

            rhi = root / "alphaxiv-recursive-harness-self-improvement" / "reproduce" / "run_campaign.py"
            rhi.parent.mkdir(parents=True)
            rhi.write_text('re.search(r"ORX_TEST_RESULT=(\\{.*\\})", proc.stdout)\nhidden.mkdir()\n', encoding="utf-8")

            msc = root / "alphaxiv-meta-skill-creator-2035058f" / "skill-creator" / "scripts" / "validate_skill.py"
            msc.parent.mkdir(parents=True)
            msc.write_text("if name:\n    pass\nif description:\n    pass\n", encoding="utf-8")

            arex = root / "alphaxiv-arex-towards-a-recursively-self-improving-agent" / "repro"
            arex.mkdir(parents=True)
            (arex / "checker.py").write_text("return g in p\n", encoding="utf-8")
            (arex / "scaffold.py").write_text('elif text[i] == "}":\n', encoding="utf-8")

            grd = (
                root
                / "alphaxiv-paper-implementations"
                / "spurious_rewards"
                / "src"
                / "spurious_rewards"
                / "code"
                / "ttrl"
                / "verifier"
                / "qwen"
                / "grader.py"
            )
            grd.parent.mkdir(parents=True)
            grd.write_text("def handle_pi(s):\n    return eval(s)\n", encoding="utf-8")

            res = mod.verify_live_repo_anchors(root)
            self.assertEqual(res["mode"], "live_read_only")
            self.assertEqual(res["repos_verified"], 5)
            self.assertEqual(res["orx_i18n_total_files"], 2)
            self.assertEqual(res["orx_i18n_dup_files_count"], 1)
            self.assertEqual(res["orx_i18n_clean_files"], ["vi.json"])
            self.assertEqual(res["orx_i18n_dup_keys"], ["sidebar_project_settings"])
            self.assertTrue(res["orx_pg_01_anchor_present"])
            self.assertTrue(res["orx_pg_02_anchor_present"])
            self.assertTrue(res["orx_pg_03_anchor_present"])
            self.assertTrue(res["rhi_b1_anchor_present"])
            self.assertTrue(res["rhi_b2_anchor_present"])
            self.assertTrue(res["msc_b1_anchor_present"])
            self.assertTrue(res["arex_b1_anchor_present"])
            self.assertTrue(res["arex_b2_anchor_present"])
            self.assertEqual(res["pi_b1_eval_sites"], [["handle_pi", 2]])

    def test_full_suite_zero_floats_and_cli(self) -> None:
        report = mod.run_tomography_suite()
        self._assert_no_floats(report)
        self.assertEqual(report["audit_id"], "AUDIT-057")
        self.assertEqual(report["portal"], "R5-P02")
        for key in ("ORX-PG-01", "ORX-PG-02", "ORX-PG-03", "ORX-PG-04a", "ORX-PG-04b"):
            self.assertTrue(report["plan_gate_bypasses"][key]["upstream_allows_bypass"])
            self.assertFalse(report["plan_gate_bypasses"][key]["hardened_allows"])
        self.assertTrue(report["reconciler_lattice"]["all_invariants_sound"])
        self.assertTrue(report["clock_pair_exact"]["affine_invariance_holds"])
        self.assertEqual(report["clock_pair_exact"]["elapsed_exact"], "3/1")
        self.assertTrue(report["experiment_tree_valid"]["ok"])
        self.assertTrue(report["frozen_contract_roundtrip"]["ok"])
        self.assertTrue(report["frozen_contract_roundtrip"]["extra_preserved"])
        gates = report["sibling_hardened_gates"]
        self.assertEqual(
            gates["rhi_b1_authenticated_result"],
            {"total": 4, "passed": 0, "failures": 0, "errors": 4},
        )
        for flag in (
            "rhi_b2_hidden_tests_stripped",
            "msc_b1_empty_rejected",
            "msc_b1_crlf_accepted",
            "arex_b1_vacation_cat_rejected",
            "arex_b1_1994_1_rejected",
            "arex_b2_brace_in_string_parsed",
            "pi_b1_eval_payload_rejected",
            "pi_b2_percentage_100x_rejected",
            "pi_b2_grouping_collapse_rejected",
            "pi_b2_symbolic_subscript_safe",
        ):
            self.assertTrue(gates[flag], f"gate flag failed: {flag}")

        # CLI JSON & text modes
        buf_json = io.StringIO()
        with contextlib.redirect_stdout(buf_json):
            rc_json = mod.main(["--json", "--standalone"])
        self.assertEqual(rc_json, 0)
        parsed = json.loads(buf_json.getvalue())
        self._assert_no_floats(parsed)
        self.assertEqual(parsed["live_read_only_anchors"]["mode"], "standalone")

        buf_txt = io.StringIO()
        with contextlib.redirect_stdout(buf_txt):
            rc_txt = mod.main(["--standalone"])
        self.assertEqual(rc_txt, 0)
        self.assertIn("AUDIT-057 PASS", buf_txt.getvalue())
        self.assertIn("reconciler_transitions=385", buf_txt.getvalue())


if __name__ == "__main__":
    unittest.main()
