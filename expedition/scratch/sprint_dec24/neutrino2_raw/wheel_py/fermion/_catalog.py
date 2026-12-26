"""The model registry: every model `fermion` can run, language and speech alike.

Each entry's `kind` decides which runtime loads it, how it is downloaded and which endpoints `fermion serve` mounts, so
"which model is this?" is answered before anything is downloaded.

Each Phonon-1 speech profile lives in its own repository, so the model IS the profile and the CLI has no `--profile`
flag: `--model FermionResearch/Phonon-1-Big` is the whole interface.

Repo ids come from `fermion/_brand.py`; archive filenames, byte counts and SHA-256 pins live here. The pinned SHA-256
is authoritative: a repository's published `config.json` is a cross-check, and a disagreement refuses the download and
tells the user to update (`fermion/_speech/fetch.py`).
"""
from __future__ import annotations

from fermion._brand import (
    CHAT_0P6B_MODEL_ID,
    DEFAULT_MODEL_ID,
    DRAFT_MODEL_ID,
    LLM_FAMILY,
    NEUTRINO2_MODEL_ID,
    SPEECH_BIG_MODEL_ID,
    SPEECH_BIG_MODEL_NAME,
    SPEECH_FAMILY,
    SPEECH_MICRO_MODEL_ID,
    SPEECH_MICRO_MODEL_NAME,
    SPEECH_MODEL_ID,
    SPEECH_MODEL_NAME,
    SPEECH2_MODEL_ID,
    SPEECH2_MODEL_NAME,
    SPEECH25_EN_MODEL_ID,
    SPEECH25_EN_MODEL_NAME,
    SPEECH25_MODEL_ID,
    SPEECH25_MODEL_NAME,
    SPEECH_NANO_ALIAS,
    SPEECH_NANO_MODEL_ID,
    SPEECH_NANO_MODEL_NAME,
)

# --------------------------------------------------------------- speech facts
# Each profile's archive filename, byte counts and SHA-256 match the `artifact`
# block of its repository's published config.json.
#
# `unpack_dir` is the directory name the CLI unpacks each archive into.
#
# Phonon-2 family pins carry TWO downloads: `filename`/`sha256`/`download_bytes` is the default (`.fsq`, the smaller
# file, unpacked by the compiled decoder in `fermion/_speech/_fsq/`) and `fallback` is the `.bps.tar.zst` archive the
# runtime fetches instead wherever that decoder does not load. Both unpack to the identical directory.
# `lead_pad_s` is the leading silence, in seconds, the engines prepend to every decode window for that profile
# (`fermion._speech.engine.SpeechModel.lead_pad_s`); 0 or no key = the audio is decoded as it is.
# `final_sigma` turns a word-final Greek "σ" into "ς" in that profile's output (Phonon-2.5 only).

SPEECH_PROFILES = {
    # The DEFAULT is first, because `published_speech_profiles()` is the order
    # a user is shown and the flagship should lead.
    "audio6": {
        "repo": SPEECH_MODEL_ID,
        "name": SPEECH_MODEL_NAME,
        "character": "Recommended default; the Big build's accuracy "
                     "at a smaller download",
        "backend": "audio6",
        "filename": "phonon-audio6.bps.tar.zst",
        "sha256": "214c3b45aa57257013811a53f99a905848466ad4ab21f2b2f8368f7ac79427b2",
        "download_bytes": 415_077_202,
        "unpacked_bytes": 454_527_730,
        "unpack_dir": "model_v18_mlx_head8audio6_quint5",
        "published": True,
    },
    "parity": {
        "repo": SPEECH_BIG_MODEL_ID,
        "name": SPEECH_BIG_MODEL_NAME,
        "character": "Largest build; the quickest response",
        "backend": "parity-fold4-tiered4",
        "filename": "phonon-parity.bps.tar.zst",
        "sha256": "5dbd566d022a05bac045d1e84f0bf6188999494070e2a00dc5fd1bac6caffdb9",
        "download_bytes": 580_892_956,
        "unpacked_bytes": 822_143_951,
        "unpack_dir": "model_v18_mlx_quint5",
        "published": True,
    },
    "micro": {
        "repo": SPEECH_MICRO_MODEL_ID,
        "name": SPEECH_MICRO_MODEL_NAME,
        "character": "Smallest install; trades some accuracy for size",
        "backend": "micro",
        "filename": "phonon-micro.bps.tar.zst",
        "sha256": "8a03e55d78e65c10f6ce22aff7e32359ca6a7aaa27973435b9ebc3cdbff13f9c",
        "download_bytes": 285_083_584,
        "unpacked_bytes": 331_234_013,
        "unpack_dir": "model_v18_mlx_hybrid4_quint5",
        "published": True,
    },
    # Phonon-2: one container file (`model.fermion`) + the mlx-audio config; the
    # runtime is `fermion._speech.engine_phonon2` over `_engine_phonon2/`.
    "five-value": {
        "repo": SPEECH2_MODEL_ID,
        "name": SPEECH2_MODEL_NAME,
        "character": "Five-value Parakeet-TDT; English",
        "backend": "phonon2-five-value",
        "filename": "phonon-2.fsq",
        "sha256": "11ecbe2a8a7b308cfc54d96f13b3c910d28f496dd9b265794e86b942d8bc9e70",
        "download_bytes": 158_127_742,
        "fallback": {
            "filename": "phonon-2.bps.tar.zst",
            "sha256": "98125795b6dda72f5c6eee9ba33d19815df65dcb18b50a357bf9f73c9935309e",
            "download_bytes": 163_515_201,
        },
        "unpacked_bytes": 177_716_675,
        "unpack_dir": "model_phonon2_c4c_int6",
        "published": True,
    },
    # Phonon-2.5: 25 languages. Same container format and engines as Phonon-2; decoded with a short leading pad.
    "five-value-25": {
        "repo": SPEECH25_MODEL_ID,
        "name": SPEECH25_MODEL_NAME,
        "character": "Five-value Parakeet-TDT; 25 languages",
        "backend": "phonon2-five-value",
        "filename": "phonon-2.5.fsq",
        "sha256": "49da2dbe8301433caf7486368afa98c8d1a0e0477fbbc465895713ff6b510a66",
        "download_bytes": 156_181_652,
        "fallback": {
            "filename": "phonon-2.5.bps.tar.zst",
            "sha256": "1faa04053a472cabab3bc31d07f30c23f22906f71044ca10eb1f0de36d1f19a9",
            "download_bytes": 162_587_031,
        },
        "unpacked_bytes": 177_871_642,
        "unpack_dir": "model_phonon25_f25x1_48k_int6",
        "lead_pad_s": 0.25,
        # Greek: the model emits the medial sigma at word ends; the final form is written in (engine.py FINAL_SIGMA).
        "final_sigma": True,
        "published": True,
    },
    # Phonon-2.5 English: the English model of the 2.5 release; decoded as it is (no leading pad).
    "five-value-25-en": {
        "repo": SPEECH25_EN_MODEL_ID,
        "name": SPEECH25_EN_MODEL_NAME,
        "character": "Five-value Parakeet-TDT; English",
        "backend": "phonon2-five-value",
        "filename": "phonon-2.5-en.fsq",
        "sha256": "87dacb412f42c736967345a42455c05fa7b1835fd2d0b40ce2fbfbfd415bdadd",
        "download_bytes": 157_616_598,
        "fallback": {
            "filename": "phonon-2.5-en.bps.tar.zst",
            "sha256": "6bd8119ac5a637e5ece0666f5c1e43dbcd99e1c36b3d0ef3ec5f9b58260a9dd4",
            "download_bytes": 163_693_770,
        },
        "unpacked_bytes": 177_757_399,
        "unpack_dir": "model_phonon25_en_pen2u1125_int6",
        "lead_pad_s": 0.0,
        "published": True,
    },
}

# The 8.4 MB English model: two plain files (weights + tokenizer), each sha256-pinned, no archive to unpack; its own
# compiled engine (`fermion/_speech/engine_phonon_nano.py`), Apple silicon only in this release.
NANO_BACKEND = "phonon-nano"
SPEECH_PROFILES["nano"] = {
    "repo": SPEECH_NANO_MODEL_ID,
    "name": SPEECH_NANO_MODEL_NAME,
    "character": "8.4 MB; English, with punctuation and capitals",
    "backend": NANO_BACKEND,
    "filename": "phonon_nano.fmn",
    "sha256": "ca003905dbedc97f2fae7bbec58dbf9852b0b35212475fe4f40fdca30b7d7a88",
    "download_bytes": 8_390_703 + 270_755,
    "unpacked_bytes": 8_390_703 + 270_755,
    "unpack_dir": "model_phonon_nano",
    "raw_files": (
        {"filename": "phonon_nano.fmn", "sha256": "ca003905dbedc97f2fae7bbec58dbf9852b0b35212475fe4f40fdca30b7d7a88", "bytes": 8_390_703},
        {"filename": "tokenizer.model", "sha256": "c9922cddb77e5cbbad5df547cd107082430f0b75b75d6563540206e3c74d2544", "bytes": 270_755},
    ),
    "published": True,
}

# The speech family the bare aliases (`phonon`, `speech`, `stt`, `asr`) resolve to: the Phonon-2 family, whose default
# model is Phonon-2.5 English since 0.2.22 (Phonon-2 before). Phonon-1 stays one
# `--model phonon-1` away. The alias block in MODELS follows SPEECH_DEFAULT_IS_PHONON2.
DEFAULT_SPEECH_PROFILE = "five-value"
SPEECH_DEFAULT_IS_PHONON2 = DEFAULT_SPEECH_PROFILE == "five-value"

#: repo id -> profile key. The reverse lookup the CLI actually uses: a user
#: names a MODEL, and the model determines the profile.
SPEECH_REPOS = {p["repo"]: key
                for key, p in SPEECH_PROFILES.items() if p["repo"]}


def published_speech_profiles() -> list[str]:
    """Profile keys a user is offered, in the order they should be shown."""
    return [k for k, v in SPEECH_PROFILES.items() if v["published"]]


def profile_for_repo(repo: str) -> tuple[str, dict] | None:
    """(profile_key, pin) for a speech repo id, or None."""
    key = SPEECH_REPOS.get(repo)
    return (key, SPEECH_PROFILES[key]) if key else None


def final_sigma(profile: str | None) -> bool:
    """Does `profile` rewrite a word-final Greek sigma to its final form (ς)?"""
    return bool((SPEECH_PROFILES.get(profile or "") or {}).get("final_sigma", False))


def lead_pad_s(profile: str | None) -> float:
    """Seconds of leading silence the engines prepend to every decode window of `profile` (0.0 = none).

    `FERMION_P2_LEAD_PAD=<seconds>` overrides the catalog value for every profile (0 switches it off)."""
    import os
    env = os.environ.get("FERMION_P2_LEAD_PAD")
    if env is not None and env.strip() != "":
        try:
            return max(0.0, float(env))
        except ValueError:
            raise SystemExit(f"FERMION_P2_LEAD_PAD={env!r}: expected a number of seconds")
    pin = SPEECH_PROFILES.get(profile or "")
    return float((pin or {}).get("lead_pad_s", 0.0) or 0.0)


# ---------------------------------------------------------------- the models
# One entry per published repository. `kind` decides everything downstream:
# which runtime loads it, which download path fetches it, and which endpoints
# `fermion serve` mounts.
#
#   kind="llm"     TRTC v4 container; cli.resolve_model + the native/torch
#                  backends; /v1/chat/completions + /v1/completions.
#   kind="speech"  Phonon archive; fermion._speech; MLX on Apple silicon, the
#                  CPU engine elsewhere; /v1/audio/transcriptions.

MODELS = {
    NEUTRINO2_MODEL_ID: {
        "kind": "neutrino2",
        "family": LLM_FAMILY,
        "name": "Neutrino-2",
        "summary": "26.4B looped reasoning model with 131K context via Fermion-KV and lossless speculative decoding (`fermion chat neutrino-2`, `fermion serve neutrino-2`, `fermion studio neutrino-2`).",
        "aliases": ("neutrino-2", "neutrino2", "n2"),
        "default": True,
    },
    DEFAULT_MODEL_ID: {
        "kind": "llm",
        "family": LLM_FAMILY,
        "name": "Neutrino-8B",
        "summary": "An 8B language model for chat and generation (`fermion chat neutrino-8b`).",
        "aliases": ("neutrino", "neutrino-8b", "8b"),
        "default": False,
    },
    DRAFT_MODEL_ID: {
        "kind": "llm",
        "family": LLM_FAMILY,
        "name": "Neutrino-0.6B",
        "summary": "A 0.6B model that speeds up Neutrino-8B as its draft with --draft auto.",
        "aliases": ("neutrino-0.6b", "0.6b", "draft"),
        "default": False,
    },
    CHAT_0P6B_MODEL_ID: {
        "kind": "llm",
        "family": LLM_FAMILY,
        "name": "Neutrino-0.6B-Chat",
        "summary": "A 0.6B model tuned for conversation.",
        "aliases": ("neutrino-0.6b-chat", "0.6b-chat"),
        "default": False,
    },
    SPEECH2_MODEL_ID: {
        "kind": "speech",
        "family": SPEECH_FAMILY,
        "name": SPEECH2_MODEL_NAME,
        "summary": "English, the model before Phonon-2.5 English (`fermion transcribe phonon-2 audio.wav`).",
        "aliases": ("phonon-2", "phonon2"),
        "default": False,
        "profile": "five-value",
    },
    SPEECH25_MODEL_ID: {
        "kind": "speech",
        "family": SPEECH_FAMILY,
        "name": SPEECH25_MODEL_NAME,
        "summary": "Speech recognition in 25 languages (`fermion transcribe phonon-2.5 audio.wav`).",
        "aliases": ("phonon-2.5", "phonon25", "phonon-2-5"),
        "default": False,
        "profile": "five-value-25",
    },
    SPEECH25_EN_MODEL_ID: {
        "kind": "speech",
        "family": SPEECH_FAMILY,
        "name": SPEECH25_EN_MODEL_NAME,
        "summary": "The default speech model, English, from the Phonon-2.5 release (`fermion transcribe phonon-2.5-en audio.wav`).",
        "aliases": (("phonon-2.5-en", "phonon25-en", "phonon-2.5-english", "phonon", "speech", "stt", "asr") if SPEECH_DEFAULT_IS_PHONON2
                    else ("phonon-2.5-en", "phonon25-en", "phonon-2.5-english")),
        "default": False,
        "profile": "five-value-25-en",
    },
    SPEECH_NANO_MODEL_ID: {
        "kind": "speech",
        "family": SPEECH_FAMILY,
        "name": SPEECH_NANO_MODEL_NAME,
        "summary": f"English speech recognition in 8.4 MB (`fermion transcribe {SPEECH_NANO_ALIAS} meeting.m4a`); Apple silicon.",
        "aliases": (SPEECH_NANO_ALIAS,),
        "default": False,
        "profile": "nano",
    },
    SPEECH_MODEL_ID: {
        "kind": "speech",
        "family": SPEECH_FAMILY,
        "name": SPEECH_MODEL_NAME,
        "summary": "The earlier speech model, a 415 MB download.",
        # The bare family aliases point at the default speech model.
        "aliases": (("phonon-1",) if SPEECH_DEFAULT_IS_PHONON2 else ("phonon", "phonon-1", "speech", "stt", "asr")),
        "default": False,
        "profile": "audio6",
    },
    SPEECH_BIG_MODEL_ID: {
        "kind": "speech",
        "family": SPEECH_FAMILY,
        "name": SPEECH_BIG_MODEL_NAME,
        "summary": "The largest Phonon build.",
        "aliases": ("phonon-1-big", "phonon-big", "big"),
        "default": False,
        "profile": "parity",
    },
    SPEECH_MICRO_MODEL_ID: {
        "kind": "speech",
        "family": SPEECH_FAMILY,
        "name": SPEECH_MICRO_MODEL_NAME,
        "summary": "The smallest Phonon-1 build, for a small install. It "
                   "trades some accuracy for size.",
        "aliases": ("phonon-1-micro", "phonon-micro", "micro"),
        "default": False,
        "profile": "micro",
    },
}

# alias -> canonical repo id: a short name the user may type resolves to one
# real repo id.
ALIASES = {alias: repo
           for repo, entry in MODELS.items()
           for alias in entry["aliases"]}

# The repo ids themselves, case-folded, so `--model fermionresearch/phonon-1`
# reaches the same model as `--model FermionResearch/Phonon-1`. The Hub is
# case-insensitive about repo ids and users type what they read; the CANONICAL
# spelling is still what we send.
ALIASES.update({repo.lower(): repo for repo in MODELS})


def resolve_alias(spec: str) -> str:
    """Map an alias or a differently-cased repo id to its canonical repo id.

    Anything unknown passes through untouched, so a local path or a
    third-party repo id is passed on unchanged.
    """
    if not spec:
        return spec
    return ALIASES.get(str(spec).strip().lower(), spec)


def entry_for(spec: str) -> dict | None:
    """The catalog entry for a spec (repo id or alias), or None if unknown."""
    return MODELS.get(resolve_alias(spec))


def kind_of(spec: str) -> str:
    """"llm" | "speech" | "unknown" - WITHOUT touching the network or disk.

    This is the function `fermion serve` uses to decide which endpoints to
    mount, so it must never download anything to answer.

    An unknown spec is "unknown", not "llm": a local path or a third-party repo
    id is a perfectly legitimate thing to hand `--model`, and the caller
    decides what to do with it (serve treats unknown as llm).
    """
    entry = entry_for(spec)
    if entry is not None:
        return entry["kind"]
    return "unknown"


def is_speech(spec: str) -> bool:
    return kind_of(spec) == "speech"


def is_neutrino2(spec: str) -> bool:
    if kind_of(spec) == "neutrino2":
        return True
    low = str(spec or "").strip().lower()
    if low.endswith("-mac.weights") and "-draft-" not in low:
        return True
    return False
