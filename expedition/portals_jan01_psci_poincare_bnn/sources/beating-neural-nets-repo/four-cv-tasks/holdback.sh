#!/bin/bash
# Create an independent scoring directory with the original test filenames
# aliased to CamVid val in the copied reader. Link *only* training inputs/weights.
set -eu
cd "$(dirname "$0")"
mkdir -m 700 holdback holdback/camvid
cp datasets.py shared.py encode.py heads.py hog.py net.py train_net.py dataio.py maps.py map_ridge.py metrics.py matched_net.py *.md sources.json holdback/
cp -r author holdback/
sed -i 's/{split}\.txt/{split if split=="train" else "val"}.txt/; s/else 233/else 101/' holdback/datasets.py
ln -s ../camvid.zip holdback/camvid.zip
for f in camvid/train* camvid/cnn.pth camvid/dictionary.npz; do
  ln -s "../../$f" "holdback/$f"
done
diff -u datasets.py holdback/datasets.py >holdback/loader.diff || test "$?" -eq 1
( cd holdback && sha256sum *.py author/* *.md sources.json ) >holdback/SHA256SUMS
