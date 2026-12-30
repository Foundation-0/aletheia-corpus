"""Fast R4 parity: pilot dry_checks() directly (main() ROOT check needs writable hf-releases, denied by sandbox)."""
import json
import os
import sys
from pathlib import Path

if os.environ.get("CUDA_VISIBLE_DEVICES") != "":
    raise RuntimeError("CUDA must be hidden")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import pilot_stage1_v1_1 as p  # noqa: E402
import torch  # noqa: E402

torch.set_num_threads(1)
torch.use_deterministic_algorithms(True)
train = p.tensor(p.dataset(p.read_plan("train")))
out = p.dry_checks(train)
print(json.dumps(out, indent=1, sort_keys=True))
(HERE / "r4_fast.json").write_text(json.dumps(out, indent=1, sort_keys=True))
