set -eu
cd "$D/deliverable"
export TMPDIR="$D/work" HF_HUB_OFFLINE=1
for flags in '-I -B' '-I -O -B' '-I -B -W error'; do
  echo "python3 $flags"
  python3 $flags miner/build_init_lean_sft.py check > "$TMPDIR/check-$flags"
  sha256sum "$TMPDIR/check-$flags" |cut -d' ' -f1
  cmp "$TMPDIR/check-$flags" "$TMPDIR/check--I -B"
  python3 $flags tests/test_corpus.py
done
