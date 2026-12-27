set -eu
until test -f chat-bf16.mib; do sleep 4; done
test -e chat-bf16.json
if test -f replay.json && grep -q '"identical_hidden_states": true' replay.json; then
    ./guarded.sh quality ih4 resume batched
else
    ./guarded.sh quality ih4 resume
fi
