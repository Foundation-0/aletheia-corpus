"""Run the suite in one process and verify CUDA teardown when enabled."""
import gc
from pathlib import Path
import sys

import pytest
import torch

sys.path.insert(0, str(Path.cwd()))


class ReceiptFixture:
    @pytest.fixture
    def base(self, request):
        return request.module.test_live_repo_and_strict_json()


args = sys.argv[1:]
plugins = []
if "--adapt-receipt-fixture" in args:
    args.remove("--adapt-receipt-fixture")
    plugins.append(ReceiptFixture())
gpu = torch.cuda.is_available()
try:
    status = pytest.main(args, plugins=plugins)
finally:
    if gpu:
        torch.cuda.synchronize()
        gc.collect()
        torch.cuda.empty_cache()
        allocated = torch.cuda.memory_allocated()
        print(f"torch.cuda.memory_allocated()={allocated}")
        if allocated:
            raise SystemExit(2)
raise SystemExit(status)
