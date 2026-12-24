set -eu
ulimit -c 0
lake build --wfail
lake env leanchecker -v WittWall
for m in WittWall.Count WittWall.Rank WittWall.Budget WittWall.Envelope WittWall.Threshold WittWall; do
  echo "Fresh $m"
  lake env leanchecker --fresh -v "$m"
done
