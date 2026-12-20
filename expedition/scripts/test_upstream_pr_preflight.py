import contextlib
import importlib.util
import io
import json
import unittest
from pathlib import Path
from unittest.mock import patch

spec = importlib.util.spec_from_file_location('preflight', str(Path(__file__).with_name('upstream_pr_preflight.py')))
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
A = 'a' * 40
B = 'b' * 40

class GateTests(unittest.TestCase):
    def run_gate(self, mode, body=None):
        args = m.parser().parse_args(['--repo', 'x/y', '--base-sha', A, '--touched-file', 'f', '--json'])
        if body is not None:
            args.body_file = '/mock/body'
        def api(path, pages=False):
            if '/commits/main' in path:
                return {'sha': B}
            if '/commits/' + B + '/pulls' in path:
                return [{'number': 5, 'merged_at': '2026-01-01T00:00:00Z'}]
            if '/pulls/5/files' in path:
                return [{'filename': 'f', 'status': 'modified'}]
            raise RuntimeError(path)
        def run(*cmd, **kwargs):
            if cmd[:2] == ('gh', 'pr'):
                return json.dumps([{'number': 5}] if mode == 'collision' else [])
            if cmd[:2] == ('gh', 'api'):
                if mode == 'error':
                    raise m.GateError('network failure')
                files = [{'filename': 'f', 'status': 'modified'}] if mode == 'drift' else []
                commits = [{'sha': B}] if mode == 'merged' else []
                return json.dumps([{'status': 'ahead', 'files': files, 'commits': commits, 'total_commits': 1 if mode in ('truncated', 'merged') else 0}])
            raise RuntimeError(cmd)
        output = io.StringIO()
        with patch.object(m, 'api', side_effect=api), patch.object(m, 'run', side_effect=run), patch('builtins.open', unittest.mock.mock_open(read_data=body or '')), contextlib.redirect_stdout(output):
            try:
                rc = m.preflight(args)
            except m.GateError:
                rc = 1
        return rc
    def test_pass(self): self.assertEqual(self.run_gate('pass'), 0)
    def test_drift(self): self.assertEqual(self.run_gate('drift'), 3)
    def test_collision(self): self.assertEqual(self.run_gate('collision'), 4)
    def test_merged_collision(self): self.assertEqual(self.run_gate('merged'), 4)
    def test_hygiene(self): self.assertEqual(self.run_gate('pass', 'SOP-26'), 5)
    def test_error(self): self.assertEqual(self.run_gate('error'), 1)
    def test_truncated(self): self.assertEqual(self.run_gate('truncated'), 1)

unittest.main()
