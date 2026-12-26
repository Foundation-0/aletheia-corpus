"""fermion: the Phonon speech engines, the Neutrino language-model loader and the CLI.

Re-exports the hf_ternary integration (TRTC v4 -> native Transformers
models). If a standalone hf_ternary install is present it is used; otherwise
the vendored copy in _vendor/ is loaded.

`import fermion` imports nothing heavy: no torch, no
transformers, no MLX. The language-model loader is imported the first time
one of its symbols is used (`fermion.load_trtc_v4`, `fermion.read_header`,
`from fermion import TrtcV4ForCausalLM`, ...), when
`fermion.language_model_loader()` is called explicitly, or the first time
transformers' Auto classes look up the `trtc_v4` model type after
`import fermion` (any `from_pretrained` on a Neutrino directory); any of these
registers `trtc_v4` with the Auto classes, so

    import fermion
    from transformers import AutoModelForCausalLM
    model = AutoModelForCausalLM.from_pretrained("Neutrino-8B")

works as written, whether transformers is imported before or after fermion.
The speech engines import on first use as well.
"""
from __future__ import annotations

import sys as _sys

from fermion._brand import BRAND, DEFAULT_MODEL_ID, VERSION

_LLM_EXPORTS = (
    "TritLinearInference", "PackedInt8Embedding", "PackedInt8Linear",
    "TrtcV4Config", "TrtcV4ForCausalLM", "load_trtc_v4", "read_header",
    "register", "write_transformers_config", "resident_buffer_bytes")
_LLM_IMPORT_ERROR: BaseException | None = None
_LLM = None                     # the loader module, once imported


def language_model_loader():
    """Import the language-model loader now and return its module.

    Registers `trtc_v4` with transformers' Auto classes (once). Raises
    ImportError, with the original failure as its cause, when torch or
    transformers cannot be imported - the speech commands are unaffected by
    that and never call this.
    """
    global _LLM, _LLM_IMPORT_ERROR
    if _LLM is not None:
        return _LLM
    if _LLM_IMPORT_ERROR is not None:
        raise ImportError(_llm_error_text()) from _LLM_IMPORT_ERROR
    from fermion import _compat
    # Before torch/transformers load: a torchaudio built for another torch
    # must not take the import down with it (fermion never uses torchaudio).
    _compat.prepare_torch_stack()
    try:
        try:
            import hf_ternary as module
            for _name in _LLM_EXPORTS:          # a foreign hf_ternary that lacks
                getattr(module, _name)          # a symbol -> vendored copy
        except (ImportError, AttributeError):
            from fermion._vendor import hf_ternary as module
    except Exception as exc:                                   # noqa: BLE001
        # The loader needs torch + transformers. When that stack is broken (a
        # shared-library error out of some third package, an incompatible
        # transformers), `import fermion`, `fermion --version` and the speech
        # verbs keep working; the failure surfaces here, with its cause.
        _LLM_IMPORT_ERROR = exc
        raise ImportError(_llm_error_text()) from exc
    _LLM = module
    for _name in _LLM_EXPORTS:
        globals()[_name] = getattr(module, _name)
    return module


# transformers' Auto registry lives in this module. Registration itself is deferred to the first time the registry is
# asked about `trtc_v4` (AutoConfig / AutoTokenizer / AutoModel*.from_pretrained on one of our directories): by then
# transformers is fully imported, and nothing heavy is imported for a program that never asks.
_AUTO_MODULE = "transformers.models.auto.configuration_auto"
_MODEL_TYPE = "trtc_v4"
_REGISTERING = False


def _register_quietly() -> None:
    global _REGISTERING
    if _LLM is not None or _REGISTERING:
        return
    _REGISTERING = True
    try:
        language_model_loader()
    except ImportError:
        pass                    # no usable torch/transformers: explicit use raises with the cause
    finally:
        _REGISTERING = False


def _patch_registry(module) -> None:
    """Make the Auto config registry register trtc_v4 on its first lookup of that model type."""
    cls = getattr(module, "_LazyConfigMapping", None)
    if cls is None or not hasattr(cls, "__getitem__") or not hasattr(cls, "__contains__"):
        _register_quietly()     # unknown transformers layout: register now
        return
    if getattr(cls, "_fermion_trtc_hook", False):
        return
    getitem, contains = cls.__getitem__, cls.__contains__

    def __getitem__(self, key):
        if key == _MODEL_TYPE:
            _register_quietly()
        return getitem(self, key)

    def __contains__(self, item):
        if item == _MODEL_TYPE:
            _register_quietly()
        return contains(self, item)

    cls.__getitem__, cls.__contains__ = __getitem__, __contains__
    cls._fermion_trtc_hook = True


class _AutoRegistryHook:
    """Meta-path finder: patches transformers' Auto config registry right after that module is imported.

    It wraps that one module's loader and removes itself after its first use, so it costs nothing on any other
    import and never imports torch or transformers on its own.
    """

    def find_spec(self, name, path=None, target=None):
        if name != _AUTO_MODULE:
            return None
        try:
            _sys.meta_path.remove(self)
        except ValueError:
            pass
        import importlib.util
        spec = importlib.util.find_spec(name)
        if spec is None or spec.loader is None:
            return spec
        inner = spec.loader

        class _Loader:
            def create_module(self, s):
                return inner.create_module(s)

            def exec_module(self, module):
                inner.exec_module(module)
                _patch_registry(module)

        spec.loader = _Loader()
        return spec


def _install_registration() -> None:
    if _AUTO_MODULE in _sys.modules:
        _patch_registry(_sys.modules[_AUTO_MODULE])
    elif not any(isinstance(f, _AutoRegistryHook) for f in _sys.meta_path):
        _sys.meta_path.insert(0, _AutoRegistryHook())


def _llm_error_text() -> str:
    return (f"fermion's language-model loader could not be imported "
            f"({type(_LLM_IMPORT_ERROR).__name__}: {_LLM_IMPORT_ERROR}); "
            f"the speech commands are unaffected")


def load_speech(model: str, *, quiet: bool = True):
    """Load a speech model on this machine's engine and return it.

    `model` is what `fermion transcribe` takes: `phonon-2`, `phonon-1`, a repo id or a local model directory. The
    engine is chosen exactly as for the CLI (MLX on Apple silicon, the CPU engine elsewhere; `FERMION_DEVICE`).

        speech = fermion.load_speech("phonon-2")
        text, decode_s, audio_s = speech.transcribe("call.wav", hotwords=["Ada", "Quillon"])
        speech.set_hotwords(["Ada", "Quillon"], lam=2.0)    # or for every later call

    `transcribe`, `transcribe_detailed` (text + segments + word timestamps) and `transcribe_array` (16 kHz mono float32)
    take `hotwords=[...]` (at most 25 names and terms on Phonon-2) and `hotword_lambda=` (the bonus per matching word
    piece, default 2.0) for that call; an empty list is the plain decode.
    """
    from fermion._speech import backends, fetch
    from fermion.transcribe import _resolve
    repo, key, pin, local_dir = _resolve(model)
    kind = backends.resolve_for("`fermion.load_speech`", pin)
    backends.require_engine_for(kind, pin.get("backend", ""))
    model_dir = local_dir if local_dir is not None else fetch.ensure(repo, key, pin)
    return backends.load(kind, model_dir, profile=key, backend=pin["backend"], quiet=quiet)


def __getattr__(name):                                          # PEP 562
    if name in _LLM_EXPORTS:
        return getattr(language_model_loader(), name)
    raise AttributeError(f"module 'fermion' has no attribute {name!r}")


def __dir__():
    return sorted(set(globals()) | set(_LLM_EXPORTS))


_install_registration()

__version__ = VERSION
__all__ = [
    "TritLinearInference", "PackedInt8Embedding", "PackedInt8Linear",
    "TrtcV4Config", "TrtcV4ForCausalLM", "load_trtc_v4", "read_header",
    "register", "write_transformers_config", "resident_buffer_bytes",
    "language_model_loader", "load_speech", "BRAND", "DEFAULT_MODEL_ID", "VERSION",
]
