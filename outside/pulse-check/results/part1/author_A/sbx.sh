#!/bin/zsh
# usage: sbx.sh <outfile-or-> <python flags...> -- script args   (runs under network-deny sandbox, niced)
W=<work>/recompute_A
exec env -u ANTHROPIC_API_KEY -u CEREBRAS_API_KEY -u ANTHROPIC_BASE_URL PYTHONDONTWRITEBYTECODE=1 TMPDIR=$W/tmp nice -n 10 sandbox-exec -p "(version 1)(allow default)(deny network*)(deny file-write*)(allow file-write* (subpath \"$W\") (literal \"/dev/null\"))" perl -e 'alarm 1800; exec @ARGV' python3.12 "$@"
