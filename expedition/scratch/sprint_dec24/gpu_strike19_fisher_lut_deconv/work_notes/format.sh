set -eu
R=~/.cache/uv/archive-v0/3LujS0Mdng1ItbQu/bin/ruff
"$R" check --no-cache --select I --fix *.py
"$R" format --no-cache *.py
"$R" check --no-cache --select F821,E9 *.py
