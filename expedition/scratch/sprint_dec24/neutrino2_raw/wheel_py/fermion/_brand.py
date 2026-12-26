"""Every user-facing name and model id lives here, nowhere else.

The command and import package are `fermion`; the language-model family is
Neutrino and the speech family is Phonon.
"""

BRAND = "fermion"                      # CLI name, import-package name
# PyPI distribution name. Anything that prints a `pip install ...` line uses
# this, not BRAND.
PIP_DIST = "fermion-research"
LAB = "fermionresearch"                # HF account (GitHub account is fermionresearch too)
DEFAULT_MODEL_ID = "fermionresearch/Neutrino-8B"  # HF repo id
NEUTRINO2_MODEL_ID = "FermionResearch/Neutrino-2"
NEUTRINO2_DRAFT_MODEL_ID = "FermionResearch/Neutrino-2-Draft"
TOKENIZER_FALLBACK = "Qwen/Qwen3-8B"   # flagship donor tokenizer (Apache-2.0)
def _version() -> str:
    """The installed distribution's version, read from its metadata. The
    literal below is the fallback for a source checkout pip has never seen."""
    try:
        from importlib.metadata import version
        return version(PIP_DIST)
    except Exception:                                       # noqa: BLE001
        return "0.3.30"


VERSION = _version()

# SPEECH. Model ids are names and live here; byte counts, SHA-256 pins,
# archive filenames and unpack directories live in _catalog.py.
# Each Phonon-1 profile is its own repository: `audio6` is `Phonon-1`,
# `parity` is `Phonon-1 Big`, `micro` is `Phonon-1 Micro`.
#
# HUMAN NAMES TAKE A SPACE, IDS TAKE A HYPHEN: "Phonon-1 Big" is what a person
# reads; `Phonon-1-Big` is what a repo id / filename / slug spells.
SPEECH_MODEL_ID = "FermionResearch/Phonon-1"              # audio6
SPEECH_BIG_MODEL_ID = "FermionResearch/Phonon-1-Big"      # parity
SPEECH_MICRO_MODEL_ID = "FermionResearch/Phonon-1-Micro"  # micro
SPEECH_MODEL_NAME = "Phonon-1"                    # what a human sees
SPEECH_BIG_MODEL_NAME = "Phonon-1 Big"
SPEECH_MICRO_MODEL_NAME = "Phonon-1 Micro"
SPEECH2_MODEL_ID = "FermionResearch/Phonon-2"             # Parakeet-TDT based
SPEECH2_MODEL_NAME = "Phonon-2"
# Phonon-2.5: the 25-language model and the English model, same container format and engines as Phonon-2.
SPEECH25_MODEL_ID = "FermionResearch/Phonon-2.5"
SPEECH25_MODEL_NAME = "Phonon-2.5"
SPEECH25_EN_MODEL_ID = "FermionResearch/Phonon-2.5-English"
SPEECH25_EN_MODEL_NAME = "Phonon-2.5 English"
# The 8.4 MB English model. ONE place to rename it: the alias a user types, the name a person reads, and the repository.
SPEECH_NANO_ALIAS = "phonon-nano"
SPEECH_NANO_MODEL_NAME = "Phonon Nano"
SPEECH_NANO_MODEL_ID = "FermionResearch/Phonon-Nano"
# The default speech model: a plain `fermion transcribe` / `listen` / `speech bench` / `serve` with no
# --model, and the bare aliases `phonon`, `speech`, `stt`, `asr`, all mean Phonon-2.5 English (0.2.22; Phonon-2 before).
# Phonon-2 stays one `phonon-2` away, Phonon-1 one `--model phonon-1` away.
DEFAULT_SPEECH_MODEL_ID = SPEECH25_EN_MODEL_ID
SPEECH_FAMILY = "Phonon"                          # the speech model family
LLM_FAMILY = "Neutrino"                           # the language-model family
# The two other published Neutrino repos, named here for `fermion models`.
DRAFT_MODEL_ID = "fermionresearch/Neutrino-0.6B"
CHAT_0P6B_MODEL_ID = "fermionresearch/Neutrino-0.6B-Chat"


# --- GGUF provenance ----------------------------------------------------------
# Neutrino GGUF files carry a provenance key so a file whose weight-type ids
# come from another producer is not decoded as ours. Files published before the
# key existed are accepted with --allow-legacy-gguf.
GGUF_PROVENANCE_KEY = "general.quantization_provenance"
GGUF_PROVENANCE_PREFIX = "fermion-"
LEGACY_GGUF_MESSAGE = (
    "This GGUF was published before Neutrino models carried a provenance "
    "marker, so it cannot be told apart from a file made by someone else that "
    "happens to use the same weight-type numbers. Download the current "
    "gguf/ files, or pass --allow-legacy-gguf to keep using this one."
)
