from pathlib import Path

kit = Path("quant/dory2_4b_stage1b")


def edit(name, *pairs):
    path = kit / f"{name}.py"
    source = path.read_text()
    for old, new in pairs:
        if old not in source:
            raise RuntimeError(f"{name}: missing {old!r}")
        source = source.replace(old, new)
    path.write_text(source)


(kit / "stage1b_inputs.py").write_text("""# SPDX-License-Identifier: Apache-2.0
\"\"\"Local inputs shared by the Stage 1B entry points.\"\"\"

import os
from pathlib import Path

HERE = Path(__file__).resolve().parent
STAGE1A_DIR = Path(os.environ.get("DORY2_STAGE1A_DIR", HERE.parent / "dory2_4b_stage1a")).resolve()
CORPORA = Path(os.environ.get("DORY2_CORPORA", STAGE1A_DIR / "cal_eval_corpora.json")).resolve()
SNAPSHOT = Path(os.environ["DORY2_SNAPSHOT"]).resolve() if "DORY2_SNAPSHOT" in os.environ else None
TEACHER_MODEL = os.environ.get("DORY2_TEACHER_MODEL", "")
""")

edit("nebius_dory2_traces", (
    'STAGE = HERE.parent / "dory2_stage1a"\nREV = "d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be"\nBASE = (\n    Path.home()\n    / ".cache/huggingface/hub/models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots"\n    / REV\n)\nMODEL = "Qwen/Qwen3-30B-A3B-Instruct-2507"',
    'sys.path.insert(0, str(HERE))\nfrom stage1b_inputs import SNAPSHOT as BASE, STAGE1A_DIR as STAGE, TEACHER_MODEL as MODEL',
), ('require(row["source"] in ("offline-fixture", MODEL), "unrecognized source")',
    'require(row["source"] == "offline-fixture" or (MODEL and row["source"] == MODEL), "unrecognized source")'),
   ('    tok = Tokenizer.from_file(str(args.base / "tokenizer.json"))',
    '    require(args.base is not None, "set DORY2_SNAPSHOT or pass --base")\n    tok = Tokenizer.from_file(str(args.base / "tokenizer.json"))'),
   ('            args.out\n            and os.environ.get("KG336B_NEBIUS")',
    '            args.out and MODEL\n            and os.environ.get("DORY2_NEBIUS_BUDGET")'),
   ('Path.home() / ".kg336b-nebius.sqlite"', 'args.out.with_suffix(".sqlite")'))

edit("test_stage1b_dryrun", (
    '    env = {\n        k: os.environ[k]\n        for k in (',
    '    env = {\n        k: os.environ[k]\n        for k in (',
), ('            "TOKENIZERS_PARALLELISM",\n        )',
    '            "TOKENIZERS_PARALLELISM",\n            "DORY2_SNAPSHOT",\n            "DORY2_STAGE1A_DIR",\n            "DORY2_CORPORA",\n        )\n        if k in os.environ'))

edit("stage1b_train", (
    "Folds @dory-lyap-su2-probe's exact k=1..8 geometry discovery:",
    "Uses the measured geometry of loop depths k=1 through k=8:",
), ('# @dory-lyap-su2-probe 0-FLOP', '# 0-FLOP'),
   ('# KG-336B change: preserve recurrent stability tensors on HF load.',
    '# Preserve recurrent stability tensors on checkpoint load.'),
   ('    MODEL,\n', ''),
   ('sys.path.insert(0, str(STAGE))', 'from stage1b_inputs import CORPORA\n\nsys.path.insert(0, str(STAGE))'),
   ('(STAGE / "cal_eval_corpora.json").read_text()', 'CORPORA.read_text()'))

edit("modal_dory2_stage1b",
     ('sys.path.insert(0, str(HERE))', 'sys.path.insert(0, str(HERE))\nfrom stage1b_inputs import CORPORA'),
     ('KG336B_MODAL', 'DORY2_MODAL_BUDGET'), ('KG336B_IMAGE', 'DORY2_MODAL_IMAGE'),
     ('    tok = Tokenizer', '    if not MODEL or BASE is None:\n        raise ValueError("set DORY2_TEACHER_MODEL and DORY2_SNAPSHOT")\n    tok = Tokenizer'),
     ('"kg336b"', '"dory2-stage1b-preflight"'), ('"kg336b-stage1b"', '"dory2-stage1b-preflight"'),
     ('            "HF_HUB_OFFLINE": "1",', '            "HF_HUB_OFFLINE": "1",\n            "DORY2_TEACHER_MODEL": MODEL,'),
     ('''    for path in [
        HERE / f
        for f in ("stage1b_train.py", "eagle_mtp_dory2.py", "nebius_dory2_traces.py")
    ] + [
        STAGE / f
        for f in (
            "configuration_dory2.py",
            "modeling_dory2.py",
            "chat_template.jinja",
            "cal_eval_corpora.json",
        )
    ]:
        image = image.add_local_file(
            str(path), remote_path="/opt/kg/" + path.parent.name + "/" + path.name
        )''',
      '''    for name in ("stage1b_train.py", "eagle_mtp_dory2.py", "nebius_dory2_traces.py", "stage1b_inputs.py"):
        image = image.add_local_file(str(HERE / name), remote_path=f"/opt/dory/dory2_4b_stage1b/{name}")
    for name in ("configuration_dory2.py", "modeling_dory2.py", "chat_template.jinja"):
        image = image.add_local_file(str(STAGE / name), remote_path=f"/opt/dory/dory2_4b_stage1a/{name}")
    image = image.add_local_file(str(CORPORA), remote_path="/opt/dory/dory2_4b_stage1a/cal_eval_corpora.json")'''),
     ('/opt/kg/dory2_stage1b_kit', '/opt/dory/dory2_4b_stage1b'),
     ('Path.home() / ".kg336b-modal-reserved"', 'traces.with_suffix(".modal-reserved")'))

edit("synthesize_nebius_traces",
     ('Reads NEBIUS API key strictly in-memory from $HOME/Documents/aletheia/setup/chabi/nebius.txt',
      'Reads NEBIUS_API_KEY from the environment for live requests'),
     ('Qwen/Qwen3-30B-A3B-Instruct-2507 pricing', 'Recorded provider pricing'),
     ('import math\n', 'import math\nimport os\n'),
     ('''STAGE1A_DIR = HERE.parent / "dory2_stage1a"
REV = "d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be"
DEFAULT_BASE = (
    Path.home()
    / ".cache/huggingface/hub/models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots"
    / REV
)
CHABI_NEBIUS = Path.home() / "Documents/aletheia/setup/chabi/nebius.txt"
MODEL = "Qwen/Qwen3-30B-A3B-Instruct-2507"''',
      '''sys.path.insert(0, str(HERE))
from stage1b_inputs import SNAPSHOT as DEFAULT_BASE, STAGE1A_DIR, TEACHER_MODEL as MODEL'''),
     ('    tok = Tokenizer.from_file(str(args.base / "tokenizer.json"))',
      '    require(args.base is not None, "set DORY2_SNAPSHOT or pass --base")\n    tok = Tokenizer.from_file(str(args.base / "tokenizer.json"))'),
     ('        require(CHABI_NEBIUS.is_file(), "Missing Nebius credential file")\n        api_key = CHABI_NEBIUS.read_text(encoding="utf-8-sig").strip()\n        require(len(api_key) >= 16, "Empty Nebius credential")',
      '        require(MODEL, "set DORY2_TEACHER_MODEL to the model covered by the configured rates")\n        api_key = os.environ.get("NEBIUS_API_KEY", "").strip()\n        require(len(api_key) >= 16, "missing NEBIUS_API_KEY")'))

edit("modal_stage1b_runner",
     ('''KIT_DIR = HERE.parent / "dory2_stage1b_kit"
STAGE1A_DIR = HERE.parent / "dory2_stage1a"

# Ensure Modal SDK from uv tool install is importable when invoked via aletheia-gpu venv
_MODAL_SDK = Path.home() / ".local/share/uv/tools/modal/lib/python3.12/site-packages"
if _MODAL_SDK.is_dir() and str(_MODAL_SDK) not in sys.path:
    sys.path.append(str(_MODAL_SDK))''',
      '''sys.path.insert(0, str(HERE))
from stage1b_inputs import CORPORA, STAGE1A_DIR'''),
     ('str(KIT_DIR / ', 'str(HERE / '),
     ('''    .add_local_file(str(HERE / "eagle_mtp_dory2.py"),''',
      '''    .add_local_file(str(HERE / "stage1b_inputs.py"), remote_path="/opt/dory/dory2_4b_stage1b/stage1b_inputs.py")
    .add_local_file(str(HERE / "eagle_mtp_dory2.py"),'''),
     ('/opt/dory/dory2_stage1b_kit', '/opt/dory/dory2_4b_stage1b'),
     ('/opt/dory/dory2_stage1a', '/opt/dory/dory2_4b_stage1a'),
     ('str(STAGE1A_DIR / "cal_eval_corpora.json")', 'str(CORPORA)'),
     ('    # Budget math verification', '    if os.environ.get("WEIGHTS") == "0":\n        ap.error("cloud operations are unavailable with WEIGHTS=0")\n\n    # Budget math verification'),
     ('c4_cal — strictly disjoint from eval!', 'c4_cal, disjoint from evaluation'))

engine_imports = '''sys.path.insert(0, str(HERE))
from stage1b_inputs import CORPORA, STAGE1A_DIR

E2E_DIR = Path(os.environ.get("DORY2_E2E_DIR", HERE.parent / "dory2_4b_e2e_crystalspec")).resolve()
KERNELS_DIR = Path(os.environ.get("DORY2_KERNELS_DIR", HERE.parent / "dory2_sm86_e2e")).resolve()
for source_dir in (STAGE1A_DIR, KERNELS_DIR, E2E_DIR):
    sys.path.insert(0, str(source_dir))'''

edit("bench_stage1b_e2e",
     ('($HOME/hf-releases/dory2-4b-crystalspec-stage1b/)', 'from a local directory'),
     (' — ', '. '), ('import math\n', 'import math\nimport os\n'),
     ('''E2E_DIR = HERE.parent / "dory2_e2e_crystalspec"
STAGE1A_DIR = HERE.parent / "dory2_stage1a"
KIT_DIR = HERE.parent / "dory2_stage1b_kit"
SM86_DIR = HERE.parent / "dory2_sm86_kernels"
for _p in (str(E2E_DIR), str(STAGE1A_DIR), str(KIT_DIR), str(SM86_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)''', engine_imports),
     ('        default=Path.home() / "hf-releases" / "dory2-4b-crystalspec-stage1b",\n', ''),
     ('        default=HERE / "STAGE1B_E2E_BENCH.json",\n', ''),
     ('    require(torch.cuda.is_available(),', '    if os.environ.get("WEIGHTS") == "0" or args.ckpt_dir is None or args.out is None:\n        ap.error("GPU runs require --ckpt-dir and --out, with WEIGHTS=0 unset")\n    require(torch.cuda.is_available(),'),
     ('(STAGE1A_DIR / "cal_eval_corpora.json").read_text', 'CORPORA.read_text'),
     ('"$HOME/hf-releases/dory2-4b-crystalspec-stage1b"', 'args.ckpt_dir.name'))

edit("run_stage1b_longctx", ('import json\n', 'import json\nimport os\n'),
     ('''E2E_DIR = HERE.parent / "dory2_e2e_crystalspec"
STAGE1A_DIR = HERE.parent / "dory2_stage1a"
for _p in (str(E2E_DIR), str(STAGE1A_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)''', engine_imports),
     ('    ap.add_argument("--ckpt-dir", type=Path, default=Path.home() / "hf-releases" / "dory2-4b-crystalspec-stage1b")',
      '    ap.add_argument("--ckpt-dir", type=Path, required=True)'),
     ('    ap.add_argument("--out", type=Path, default=HERE / "STAGE1B_LONGCTX_DIAG.json")',
      '    ap.add_argument("--out", type=Path, required=True)\n    ap.add_argument("--allow-generated-code", action="store_true", help="Execute generated Python for the reasoning and code diagnostic")'),
     ('    require(torch.cuda.is_available(),',
      '    if os.environ.get("WEIGHTS") == "0":\n        ap.error("GPU diagnostics are unavailable with WEIGHTS=0")\n    require(torch.cuda.is_available(),'),
     ('(STAGE1A_DIR / "cal_eval_corpora.json").read_text', 'CORPORA.read_text'),
     ('lc.run_niah_suite', 'lc.run_niah_diagnostic'),
     ('    res_4c = lc.run_reasoning_and_code_suite(engine, tok)',
      '    res_4c = lc.run_reasoning_and_code_diagnostic(engine, tok) if args.allow_generated_code else None'),
     ('"$HOME/hf-releases/dory2-4b-crystalspec-stage1b"', 'args.ckpt_dir.name'))

edit("requant_and_ablate_stage1b",
     ('$HOME/hf-releases/dory2-4b-crystalspec-stage1b/ (WEIGHTS=0 in expedition/)', 'the requested local output directory'),
     ('import math\n', 'import math\nimport os\n'),
     ('''STAGE1A_DIR = HERE.parent / "dory2_stage1a"
KIT_DIR = HERE.parent / "dory2_stage1b_kit"
for _p in (str(STAGE1A_DIR), str(KIT_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)''',
      '''sys.path.insert(0, str(HERE))
from stage1b_inputs import CORPORA, SNAPSHOT, STAGE1A_DIR

sys.path.insert(0, str(STAGE1A_DIR))'''),
     (', find_hf_snapshot', ''),
     ('diag_data["diag_b_kg335g2_outlier_uniqueness"]', 'diag_data["diag_b_outlier_uniqueness"]'),
     ('build_token_batches(tok, STAGE1A_DIR / "cal_eval_corpora.json")', 'build_token_batches(tok, CORPORA)'),
     ('    ap.add_argument("--cpu-selftest", action="store_true")', '    ap.add_argument("--cpu-selftest", action="store_true")\n    ap.add_argument("--snapshot", type=Path, default=SNAPSHOT)\n    ap.add_argument("--stage1a-release", type=Path, help="Local Stage 1A output containing calib_and_gauge.pt")'),
     ('        default=Path.home() / "hf-releases" / "dory2-4b-crystalspec-stage1b",\n', ''),
     ('        default=HERE / "STAGE1B_W8_ABLATION.json",\n', ''),
     ('    _check(torch.cuda.is_available(),',
      '    if os.environ.get("WEIGHTS") == "0":\n        ap.error("requantization is unavailable with WEIGHTS=0")\n    if any(path is None for path in (args.snapshot, args.stage1a_release, args.out_release_dir, args.ablation_json)):\n        ap.error("requantization requires --snapshot, --stage1a-release, --out-release-dir and --ablation-json")\n    _check(torch.cuda.is_available(),'),
     ('    snap_dir = find_hf_snapshot()\n    stage1a_release = Path.home() / "hf-releases" / "dory2-4b-crystalspec-stage1"',
      '    snap_dir = args.snapshot\n    stage1a_release = args.stage1a_release'),
     ('"$HOME/hf-releases/dory2-4b-crystalspec-stage1b"', 'args.out_release_dir.name'))

edit("dory2_lyapunov_k1_to_k8",
     ('Clean-room diagnostic over the real Stage-1A CrystalSpec W4A16 checkpoint\n($HOME/hf-releases/dory2-4b-crystalspec-stage1/) using standalone modeling_dory2.py.',
      'Diagnostic over a local CrystalSpec W4A16 checkpoint using standalone modeling_dory2.py.'),
     ('LPI-320 ', ''), ('lpi320_', ''),
     ('''STAGE1A_DIR = SCRIPT_DIR.parent / "dory2_stage1a"
STAGE1_CKPT_DIR = Path.home() / "hf-releases" / "dory2-4b-crystalspec-stage1"''',
      '''sys.path.insert(0, str(SCRIPT_DIR))
from stage1b_inputs import CORPORA, STAGE1A_DIR'''),
     ('''    # 5. Verify Stage-1 checkpoint & Stage-1A code paths exist (no GPU allocation)
    _check(STAGE1_CKPT_DIR.exists(), f"Missing Stage-1 checkpoint dir: {STAGE1_CKPT_DIR}")
    _check((STAGE1_CKPT_DIR / "model.safetensors").exists(), "Missing Stage-1 model.safetensors")
    _check((STAGE1A_DIR / "modeling_dory2.py").exists(), "Missing Stage-1A modeling_dory2.py")
    _check((STAGE1A_DIR / "cal_eval_corpora.json").exists(), "Missing Stage-1A cal_eval_corpora.json")

''', ''),
     ('_run_live_gpu_body(dev: torch.device)', '_run_live_gpu_body(dev: torch.device, ckpt_dir: Path)'),
     ('STAGE1_CKPT_DIR', 'ckpt_dir'),
     ('build_token_batches(tok, STAGE1A_DIR / "cal_eval_corpora.json")', 'build_token_batches(tok, CORPORA)'),
     ('"$HOME/hf-releases/dory2-4b-crystalspec-stage1"', 'ckpt_dir.name'),
     ('def run_live_gpu(out_json: Path) -> dict[str, Any]:',
      'def run_live_gpu(out_json: Path, ckpt_dir: Path) -> dict[str, Any]:\n    _check(os.environ.get("WEIGHTS") != "0", "GPU diagnostics are unavailable with WEIGHTS=0")'),
     ('_run_live_gpu_body(dev)', '_run_live_gpu_body(dev, ckpt_dir)'),
     ('    ap.add_argument("--cpu-selftest"', '    ap.add_argument("--ckpt-dir", type=Path)\n    ap.add_argument("--cpu-selftest"'),
     ('        run_live_gpu(args.out)', '        if args.ckpt_dir is None:\n            ap.error("--ckpt-dir is required for a GPU run")\n        run_live_gpu(args.out, args.ckpt_dir)'))

edit("run_stage1b_lyapunov",
     ('''LYAP_DIR = HERE.parent / "dory2_lyap_su2_probe"
if str(LYAP_DIR) not in sys.path:
    sys.path.insert(0, str(LYAP_DIR))''', 'sys.path.insert(0, str(HERE))'),
     ('    ap.add_argument("--ckpt-dir", type=Path, default=Path.home() / "hf-releases" / "dory2-4b-crystalspec-stage1b")', '    ap.add_argument("--ckpt-dir", type=Path, required=True)'),
     ('    ap.add_argument("--out", type=Path, default=HERE / "STAGE1B_LYAP_K1_K8.json")', '    ap.add_argument("--out", type=Path, required=True)'),
     ('    lyap.STAGE1_CKPT_DIR = args.ckpt_dir\n    lyap.run_live_gpu(args.out)', '    lyap.run_live_gpu(args.out, args.ckpt_dir)'))
