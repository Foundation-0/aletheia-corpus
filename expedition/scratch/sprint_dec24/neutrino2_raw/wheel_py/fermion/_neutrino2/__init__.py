"""Neutrino-2 Apple silicon runtime (Metal + Fermion-KV + speculative decoding) for `fermion-research`."""
from __future__ import annotations

from .profiles import (
    KV_PUBLIC_CHOICES,
    kv_display_label,
    kv_public_alias,
    parse_ctx_tokens,
    resolve_effective_kv_and_ctx,
    resolve_kv_mode,
)

__all__ = [
    "KV_PUBLIC_CHOICES",
    "kv_display_label",
    "kv_public_alias",
    "parse_ctx_tokens",
    "resolve_effective_kv_and_ctx",
    "resolve_kv_mode",
]
