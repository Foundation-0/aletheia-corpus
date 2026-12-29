#!/bin/bash
exec [REDACTED_SECRET:unix_home_path]/.local/share/mise/installs/uv/latest/.mise-bins/uv run --offline --no-project --python 3.12 --with python-sat python -B "$@"
