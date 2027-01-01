#!/bin/sh
# External build recipe. Only files placed in deploy/ are needed to classify.
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
model=$1
fit=$2
mkdir deploy

python_weights() {
    if [ "$fit" = yes ]; then
        printf '%s\n' "$1" | python3 -I -S "$src/python/train.py" >&2
    else
        cp "$src/weights/$1" m
    fi
}

case $model in
    py17|py42|py167|py812|cooccur)
        python_weights "$model"
        case $model in
            py17) code=triples ;;
            cooccur) code=cooccur ;;
            *) code=patches ;;
        esac
        cp "$src/python/$code.py" deploy/predict.py
        mv m deploy/
        ;;
    wasm42)
        if [ "$fit" = yes ]; then
            python_weights py42
            clang --target=wasm32 -Os -nostdinc -ffreestanding -fno-strict-aliasing \
                -mbulk-memory -c "$src/wasm/predict.c" -o pixel.o
            python3 -I -S "$src/wasm/pack.py"
            mv predict.wasm deploy/
        else
            cp "$src/wasm/test.wasm" deploy/predict.wasm
        fi
        ;;
    lens)
        p=$src/python/lens
        cat "$p/features.py" "$p/predict.py" >deploy/predict.py
        cp "$p/batch.sh" deploy/
        if [ "$fit" = yes ]; then
            cat "$p/config.py" "$p/features.py" "$p/fit.py" >base.py
            if [ "$JOBS" = 1 ]; then
                cat base.py "$p/serial.py" >fit.py
                python3 -I -S fit.py >&2
            else
                cat base.py "$p/sketch.py" >sketch.py
                for role in worker coordinator; do
                    cat base.py "$p/team.py" "$p/$role.py" >"$role.py"
                done
                bash "$p/fit.sh" "$JOBS" >&2
            fi
            mv model deploy/
        else
            cp "$src/weights/lens" deploy/model
        fi
        ;;
    *)
        sh "$src/native/build.sh" "$model"
        case $model in
            short*)
                cp train.x train.y deploy/
                mv run deploy/
                ;;
            photos)
                ./blank fit <train.x 3<train.y >deploy/run
                chmod +x deploy/run
                ;;
            prefix1704)
                if [ "$fit" = yes ]; then
                    python_weights py812
                    mv m input.model
                    python3 -I -S "$src/native/prefix.py"
                    start=$((1+$(wc -c <prefix)))
                    { cat header1 && tail -c +"$start" every-byte; } >recorder
                    chmod +x recorder
                    ./recorder <train.x >notes
                    ./reorder <notes 3<train.y 4<every-byte >ranked
                    head -c 1704 ranked >deploy/run
                else
                    cat prefix "$src/weights/prefix1704" >deploy/run
                fi
                chmod +x deploy/run
                ;;
            *)
                if [ "$fit" = no ]; then
                    cp "$src/weights/$model" deploy/model
                elif [ "$model" = rules ]; then
                    ./learn fit <train.x 3<train.y 4>/dev/null 5>/dev/null >deploy/model
                else
                    ./run fit <train.x 3<train.y >deploy/model
                fi
                mv run deploy/
                ;;
        esac
        ;;
esac
