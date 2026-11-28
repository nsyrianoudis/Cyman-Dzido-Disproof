#!/bin/bash
# small.sh: re-derive a(n) for 4<=n<=12 with mrh, among 2-connected graphs of minimum degree 3.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
GENG=${GENG:-$(command -v geng || true)}
MRH=${MRH:-$HERE/mrh}
if [ -z "${GENG}" ] || [ ! -x "$GENG" ]; then
  echo "small.sh: geng not found (set GENG or PATH)." >&2; exit 1
fi
OUT=${OUTDIR:-$ROOT/results/small_n4-12_mrh}; mkdir -p "$OUT"; : > "$OUT/table.txt"
for n in $(seq 4 12); do
  for m in $(seq $(( (3*n+1)/2 )) $(( n*(n-1)/2 ))); do
    s=$(date +%s.%N)
    st=$("$GENG" -C -d3 -q $n $m:$m | "$MRH" 2>&1 > "$OUT/n${n}_m${m}.g6")
    echo "n=$n m=$m secs=$(python3 -c "print(round($(date +%s.%N)-$s,2))") $st" | tee -a "$OUT/table.txt"
    [ -s "$OUT/n${n}_m${m}.g6" ] && break
    rm -f "$OUT/n${n}_m${m}.g6"
  done
done
