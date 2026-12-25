"""Watchdog for the Apple silicon engine's native calls.

A native prefill or decode step that never returns (a GPU command buffer that never completes) would otherwise hang
the request and every request after it while /health stays green. The engine is wrapped so that every heavy native
call records when it started and how long its prompt is; the server checks this every 2 s. A call that runs past its
time limit marks the server unhealthy (/health answers 503 and says why, new requests get 503), and shortly after the
process exits with a clear message so that a supervisor (or the user) restarts it: a native call that is stuck in the
GPU cannot be cancelled from Python, so an in-process restart is not possible.

Time limit: FERMION_NATIVE_TIMEOUT_S (default 120 s) + FERMION_NATIVE_TIMEOUT_MS_PER_TOKEN (default 30 ms) per prompt
token. FERMION_NATIVE_TIMEOUT_S=0 turns the watchdog off.
"""
from __future__ import annotations

import os
import sys
import threading
import time
from typing import Optional

# native calls that can run for long (prompt reading, decode steps, draft-head work, snapshot I/O)
_TIMED = {
    "prefill_tokens", "step_token", "verify_tree", "spec_draft", "draft_tree", "draft_expand", "draft_begin",
    "commit_tree_path", "snapshot_save", "snapshot_restore", "snapshot_save_file", "snapshot_load_file", "reset_cache",
}


def native_timeout_s(n_tokens: int) -> float:
    base = float(os.environ.get("FERMION_NATIVE_TIMEOUT_S", "120") or 120)
    if base <= 0:
        return 0.0
    per = float(os.environ.get("FERMION_NATIVE_TIMEOUT_MS_PER_TOKEN", "30") or 30) / 1000.0
    return base + per * max(0, int(n_tokens))


class NativeWatch:
    def __init__(self, kv_label: str = ""):
        self._lock = threading.Lock()
        self.kv_label = kv_label
        self.busy: Optional[tuple] = None  # (call name, start time, prompt tokens)
        self.stuck: Optional[str] = None

    def begin(self, name: str, n_tokens: int) -> None:
        with self._lock:
            self.busy = (name, time.monotonic(), int(n_tokens))

    def end(self) -> None:
        with self._lock:
            self.busy = None

    def check(self) -> Optional[str]:
        """A message when a native call has run past its time limit (stays set once it happened)."""
        if self.stuck:
            return self.stuck
        with self._lock:
            b = self.busy
        if b is None:
            return None
        name, t0, n = b
        limit = native_timeout_s(n)
        if limit <= 0:
            return None
        dt = time.monotonic() - t0
        if dt > limit:
            what = f"reading a {n:,}-token prompt" if name == "prefill_tokens" else f"a native {name} call"
            self.stuck = (f"the Neutrino-2 engine is stuck: {what} has not returned after {dt:.0f} s (limit {limit:.0f} s, "
                          f"cache {self.kv_label})")
        return self.stuck


class WatchedEngine:
    """Proxy for the native engine: heavy calls are timed for the watchdog; prompt reads are logged."""

    def __init__(self, engine, watch: NativeWatch, log=None):
        object.__setattr__(self, "_eng", engine)
        object.__setattr__(self, "_watch", watch)
        object.__setattr__(self, "_log", log if log is not None else (lambda s: print(s, file=sys.stderr, flush=True)))

    def __getattr__(self, name):
        attr = getattr(self._eng, name)
        if name not in _TIMED or not callable(attr):
            return attr
        watch, log, eng = self._watch, self._log, self._eng

        def timed(*a, **k):
            n = 0
            if name == "prefill_tokens" and a:
                try:
                    n = len(a[0])
                except TypeError:
                    n = 0
                try:
                    pos = int(eng.get_pos())
                except Exception:
                    pos = -1
                log(f"[neutrino-2] prefill: {n:,} new tokens at position {pos:,} (cache {watch.kv_label}, "
                    f"context {getattr(eng, 'max_seq', '?')})")
            watch.begin(name, n)
            try:
                return attr(*a, **k)
            finally:
                watch.end()

        return timed

    def __setattr__(self, name, value):
        setattr(self._eng, name, value)
