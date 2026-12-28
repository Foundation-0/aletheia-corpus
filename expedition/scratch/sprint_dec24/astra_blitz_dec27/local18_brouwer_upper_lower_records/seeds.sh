export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
for f in $(grep -oE 'cwc/d8/a(4[45789]|5[0-5])\.8\.7\.[0-9]+H' raw/brouwer.txt); do curl -fsSL --retry 2 "https://aeb.win.tue.nl/codes/$f" -o raw/${f##*/}; done
