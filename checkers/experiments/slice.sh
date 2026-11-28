#!/bin/bash
# slice.sh N M RES MOD OUTDIR [CFLAG] : one geng res/mod slice through mrh, checkpointed by a .done file.
set -euo pipefail
N=$1; M=$2; R=$3; MOD=$4; OUT=$5; CF=${6:--C}
HERE=$(cd "$(dirname "$0")" && pwd)
GENG=${GENG:-$(command -v geng || true)}
MRH=${MRH:-$HERE/mrh}
if [ -z "${GENG}" ] || [ ! -x "$GENG" ]; then
  echo "slice.sh: geng not found (set GENG or PATH)." >&2; exit 1
fi
[ -f "$OUT/slices/$R.done" ] && exit 0
s=$(date +%s.%N)
"$GENG" $CF -d3 -q $N $M:$M $R/$MOD | "$MRH" > "$OUT/slices/$R.g6.tmp" 2> "$OUT/slices/$R.log.tmp"
e=$(date +%s.%N)
mv "$OUT/slices/$R.g6.tmp" "$OUT/slices/$R.g6"; mv "$OUT/slices/$R.log.tmp" "$OUT/slices/$R.log"
echo "slice $R/$MOD start=$s end=$e secs=$(python3 -c "print(round($e-$s,2))") $(cat "$OUT/slices/$R.log")" > "$OUT/slices/$R.done"
