set -eu
python -B learn_words.py sample
cards=(${CUDA_VISIBLE_DEVICES//,/ })
CUDA_VISIBLE_DEVICES=${cards[0]} python -B learn_words.py shape 256 64 choice/shape.npz &
pid=$!
CUDA_VISIBLE_DEVICES=${cards[1]} python -B learn_words.py color 192 56 choice/color.npz &
pid2=$!
a=0
wait "$pid" || a=1
wait "$pid2" || a=1
exit "$a"
