#!/usr/bin/env python3
"""Regression tests for author coverage and paginated GitHub responses."""
import importlib.util
import json
import subprocess
import unittest
from pathlib import Path
from unittest.mock import patch

path = Path(__file__).with_name('portal_repo_excavate.py')
spec = importlib.util.spec_from_file_location('portal_repo_excavate', path)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

class Coverage(unittest.TestCase):
    def rows(self, count):
        return [{'name': f'r{i}', 'full_name': f'alice/r{i}', 'private': False} for i in range(count)]

    def receipt(self, count, cap=0):
        def api(endpoint, *, paginate=False, **kwargs):
            if endpoint == 'users/alice':
                return {'public_repos': 301}
            self.assertTrue(paginate)
            self.assertIn('per_page=100', endpoint)
            return self.rows(count)
        return m.excavate_user('alice', max_author_repos=cap, max_author_repo_deep=0, api_fn=api)

    def test_paginate_slurp(self):
        rows = self.rows(301)
        pages = [rows[i:i + 100] for i in range(0, len(rows), 100)]
        result = subprocess.CompletedProcess([], 0, stdout=json.dumps(pages), stderr='')
        with patch.object(m.subprocess, 'run', return_value=result) as run:
            self.assertEqual(len(m._gh_api_json('users/alice/repos?per_page=100', paginate=True)), 301)
            self.assertIn('--paginate', run.call_args.args[0])
            self.assertIn('--slurp', run.call_args.args[0])

    def test_complete(self):
        receipt = self.receipt(301)
        self.assertEqual(receipt['sop10']['authors'][0]['unique_public_repos'], 301)
        self.assertEqual(m.verify_receipt_integrity(receipt), (True, []))

    def test_incomplete_and_explicit_cap(self):
        self.assertFalse(m.verify_receipt_integrity(self.receipt(200))[0])
        capped = self.receipt(301, 200)
        self.assertTrue(capped['sop10']['authors'][0]['author_graph_truncated'])
        self.assertTrue(m.verify_receipt_integrity(capped)[0])
        self.assertFalse(m.verify_receipt_integrity(self.receipt(150, 200))[0])

    def test_cli_rejects_before_writing(self):
        with patch.object(m, "excavate_user", return_value=self.receipt(200)):
            with self.assertRaisesRegex(RuntimeError, "Receipt integrity verification failed"):
                m.main(["--user", "alice"])

    def test_duplicate_and_missing_profile(self):
        receipt = self.receipt(301)
        author = receipt['sop10']['authors'][0]
        author['public_repos'][1] = author['public_repos'][0]
        receipt['receipt_sha256'] = m.compute_receipt_sha256(receipt)
        self.assertFalse(m.verify_receipt_integrity(receipt)[0])
        def api(endpoint, **kwargs):
            return {} if endpoint == 'users/alice' else []
        self.assertFalse(m.verify_receipt_integrity(m.excavate_user('alice', max_author_repo_deep=0, api_fn=api))[0])

if __name__ == '__main__':
    unittest.main()
