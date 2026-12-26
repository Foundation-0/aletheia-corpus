#!/usr/bin/env python3
"""Offline integration tests for Claude fallback handling."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest

RUNNER = Path.home() / '.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py'
MOCK = r'''#!/usr/bin/python3
import json, os, signal, subprocess, sys, time
from pathlib import Path
mode = os.environ['MOCK_MODE']
child = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)'])
Path(os.environ['MOCK_PID']).write_text(str(child.pid))
def stop(signum, frame):
    child.terminate()
    child.wait()
    sys.exit(0)
signal.signal(signal.SIGTERM, stop)
def emit(value):
    print(json.dumps(value), flush=True)
if mode in ('refusal', 'quick'):
    emit({'type':'system', 'subtype':'model_refusal_fallback', 'trigger':'refusal', 'fallback_model':'claude-opus-5-5'})
if mode != 'quick':
    model = 'claude-opus-5-6' if mode == 'matching' else 'claude-opus-5-5'
    emit({'type':'assistant', 'message':{'model':model}})
    end = time.monotonic() + 60
    while time.monotonic() < end and not Path(os.environ['MOCK_RELEASE']).exists():
        time.sleep(0.05)
child.terminate()
child.wait()
'''

class FallbackTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        (self.root / 'claude').write_text(MOCK)
        (self.root / 'claude').chmod(0o755)
        (self.root / 'prompt').write_text('Summarize this document.\n')
        self.env = dict(os.environ, PATH=str(self.root) + os.pathsep + os.environ['PATH'],
                        MOCK_PID=str(self.root / 'pid'), MOCK_RELEASE=str(self.root / 'release'),
                        ALETHEIA_ATIF_TELEMETRY=str(self.root / 'telemetry'))

    def launch(self, mode, fail):
        self.env['MOCK_MODE'] = mode
        cmd = [sys.executable, '-I', '-B', str(RUNNER), '--cli', 'claude', '--model', 'claude-opus-5-6',
               '--timeout', '60', '--pool-wait', '0', '--pool-lock-dir', str(self.root / 'pool'),
               '--prompt', str(self.root / 'prompt'), '--log', str(self.root / 'log')]
        if fail:
            cmd.append('--fail-on-fallback')
        started = time.monotonic()
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=self.env)
        self.addCleanup(self.cleanup_process, proc)
        return proc, started

    @staticmethod
    def cleanup_process(proc):
        if proc.poll() is None:
            proc.terminate()
            try:
                proc.communicate(timeout=8)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.communicate()
        else:
            proc.communicate()

    def no_child(self):
        pid = int((self.root / 'pid').read_text())
        with self.assertRaises(ProcessLookupError):
            os.kill(pid, 0)

    def test_a_abort_refusal_and_reap_group(self):
        proc, started = self.launch('refusal', True)
        out, err = proc.communicate(timeout=5)
        elapsed = time.monotonic() - started
        self.assertEqual(proc.returncode, 4, (out, err))
        self.assertLess(elapsed, 5)
        self.assertIn('[ext_worker_run] fallback: ABORTED_MID_STREAM rc=4', out)
        self.assertIn('model_refusal_fallback', (self.root / 'log').read_text())
        self.no_child()
        print(f'case A: {elapsed:.3f}s', flush=True)

    def test_b_no_flag_continues_and_reports(self):
        proc, started = self.launch('refusal', False)
        limit = time.monotonic() + 5
        while not (self.root / 'pid').exists() and time.monotonic() < limit:
            time.sleep(0.02)
        time.sleep(1.1)
        self.assertIsNone(proc.poll(), 'worker aborted while fail-on-fallback was off')
        (self.root / 'release').touch()
        out, err = proc.communicate(timeout=5)
        elapsed = time.monotonic() - started
        self.assertEqual(proc.returncode, 0, (out, err))
        self.assertIn('claude_models: SILENT_FALLBACK_DETECTED', out)
        self.no_child()
        print(f'case B: {elapsed:.3f}s', flush=True)

    def test_c_matching_model(self):
        (self.root / 'release').touch()
        proc, started = self.launch('matching', True)
        out, err = proc.communicate(timeout=5)
        elapsed = time.monotonic() - started
        self.assertEqual(proc.returncode, 0, (out, err))
        self.assertNotIn('ABORTED_MID_STREAM', out)
        self.assertIn('claude_models: pure=claude-opus-5-6', out)
        self.no_child()
        print(f'case C: {elapsed:.3f}s', flush=True)

    def test_mismatched_assistant_without_refusal(self):
        proc, _ = self.launch('mismatch', True)
        out, err = proc.communicate(timeout=5)
        self.assertEqual(proc.returncode, 4, (out, err))
        self.assertIn('ABORTED_MID_STREAM', out)
        self.no_child()

    def test_refusal_followed_by_immediate_exit(self):
        proc, _ = self.launch('quick', True)
        out, err = proc.communicate(timeout=5)
        self.assertEqual(proc.returncode, 4, (out, err))
        self.assertIn('ABORTED_MID_STREAM', out)
        self.no_child()

if __name__ == '__main__':
    unittest.main(verbosity=2)
