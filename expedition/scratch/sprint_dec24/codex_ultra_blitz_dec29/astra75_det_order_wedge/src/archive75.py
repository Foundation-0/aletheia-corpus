"""Read-only adapter to the pinned pointer tapes and ASTRA-74 unary prompts."""
import os
import sys
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT/"src"
PREV = ROOT.parent/"astra74_margin_k4_adjudicator"
ENGINE = ROOT.parent/"astra58_gpu_prompt_cascade_512k"
GUARD = Path.home()/".gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
REG = ROOT/"PREREGISTRATION_GPU75.json"
OUT = ROOT/"phase2"
REV = "989aa7980e4cf806f80c7fef2b1adb7bc71aa306"


def need(ok, why):
    if not ok:
        raise ValueError(why)


def sha(p):
    with Path(p).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def read(p):
    return json.loads(Path(p).read_bytes())


sys.dont_write_bytecode = True
need(sha(PREV/"src/symcancel74.py") == "08a5a0e6b76a27caaf1ca0197518a93ba0b159f465cd3e9fe7ceb5466392987d", "archive adapter")
sys.path.insert(0, str(PREV/"src"))
import symcancel74 as M
from symcancel74 import DOC, OOD, LENGTHS, SHORT, NULL, dump, pin, encode

PHASE1 = "3ae510922b43634347fbc481fc5366c9c90b42e42d355124261cb18c2efb345a"
PHASE2 = "c5900a1bb62315384ac21f2155231c53b6e25efa0c917f1b6c8003e1a393ff5b"
ROLES = ("mentor", "friend", "partner")


def archive():
    M.check_manifest(PREV, PHASE1, 18)
    M.check_manifest(PREV/"phase2", PHASE2, 11)
    f = M.archive()
    need(f.SRC == ENGINE and tuple(f.REL) == ROLES and f.MODEL["revision"] == REV
         and f.MODEL["repository"] == "Qwen--Qwen2.5-1.5B-Instruct", "model or tape identity")
    need(sha(GUARD) == sha(M.GUARD), "guard digest")
    return f


def cpu():
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    M.cpu_only()
