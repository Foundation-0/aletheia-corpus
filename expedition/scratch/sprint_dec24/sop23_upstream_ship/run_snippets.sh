set -eo pipefail
export HF_HUB_OFFLINE=1 HF_DATASETS_OFFLINE=1
for name in config selection scale; do
  awk '/^```python/{on=1;next} /^```/{on=0} on' drafts/"$name".md | (cd audit/Superintelligence-1/src; "$HOME/.venvs/aletheia-gpu/bin/python3" -B -)
done
