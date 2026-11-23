#!/bin/zsh
# usage: sbx.sh <python flags...> -- script args   (runs under the no-network, write-limited sandbox)
W=$(cd "$(dirname "$0")" && pwd)
exec env -u ANTHROPIC_API_KEY -u CEREBRAS_API_KEY -u ANTHROPIC_BASE_URL PYTHONDONTWRITEBYTECODE=1 TMPDIR=$W/tmp nice -n 10 sandbox-exec -p "(version 1)(allow default)(deny network*)(deny file-write*)(allow file-write* (subpath \"$W\") (literal \"/dev/null\"))" perl -e 'alarm 1800; exec @ARGV' "${PYTHON:-python3.12}" "$@"
