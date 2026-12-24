#!/bin/bash
set -euo pipefail
sha256sum PROTOCOL.md ../BRIEF_LPI328B_CRYSTALLINE_STAGE1_GPU.md manifest_b.json partition_and_nulls.py run_crystalline_s1.sh monitor.py sensors.py worker.py packed.py gates.py decode.py ../gpu_async_hardware_mcp/{qwen_v3.py,qwen_v4.py,kernels_v4.py,kernels_v5.py,replay_v5.json} ../schurdiff_stage1/{replay_schurdiff_s1.json,telemetry.json,repair/telemetry.json} > freeze.sha256
