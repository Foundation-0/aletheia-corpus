"""CLI hook for `fermion doctor` (delegates to `fermion._neutrino2.doctor`)."""
from __future__ import annotations

from fermion._neutrino2.doctor import add_parser, run, run_early

__all__ = ["add_parser", "run", "run_early"]
