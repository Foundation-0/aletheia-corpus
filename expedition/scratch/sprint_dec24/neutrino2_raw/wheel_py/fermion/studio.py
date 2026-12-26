"""CLI hook for `fermion studio` (delegates to `fermion._neutrino2.studio`)."""
from __future__ import annotations

from fermion._neutrino2.studio import add_parser, run, run_early

__all__ = ["add_parser", "run", "run_early"]
