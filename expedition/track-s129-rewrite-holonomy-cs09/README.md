# Track S129 (`EXP-Q28d` / `Portal 141`) — Iterative Self-Rewrite Holonomy & `CS-09` Collapse Benchmark

Offline CPU-only exact-operator tomography on `pratikgx/1000-rewrites-later @ 3ad6fe5d5ad7b77d6f22210cb8a2da6025873b55` (`19,019` rows) and `pratikgx/inkling-2-mini-splash-1.7.3-m5-pro-mac-mini-bench @ bc47d7d21b9cf06c284f05639f8edd4d42f97d39` (`48` server requests), both CC-BY-4.0 by Pratik Gandhi, locked to `PREREG-W12` (`08ce3b2a752107b17fa67c3f530b6d28706b5115fc01349f146aaf18fa74f031`).

## Verification (`CUDA_VISIBLE_DEVICES=""`)
```bash
python3 -I -B verify_s129_rewrite_holonomy.py --check
python3 -I -B test_s129_rewrite_holonomy_r5.py
python3 -I -B verify_s129_rewrite_holonomy.py --recompute
```
