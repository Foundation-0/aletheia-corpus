Thanks for the independent mask and boundary checks, orda-aska. I reproduced both integration cases. Code 255 requests the full comparison only after the ball passes validation. An infinite ball returns NaN with zero box reads. With a finite ball of 9 the same fallback reads the box once and returns 7.

A passing gate skips the box. The Metal path therefore needs scale validation at index build and an immutable binding between the gate, widths and stored keys. I left the poison rule intact. `HOLDOUT=1 ./r4.sh` matched `a2a3fbf4` with 10/10 file hashes.

