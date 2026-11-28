#!/bin/bash
# Exhaustive run: graphs on n vertices, exactly m edges, minimum degree at least 3, split into P parts.
# Usage: checkers/run_exh.sh n m method P [ -c | -C ]
#   method: arrow1 | arrow1c | arrow1f | arrow2
#   -c = connected (default); -C = 2-connected. arrow1c invokes arrow1 with the -c certificate prefilter
#   (the same flag name as geng's -c is coincidental; see arrow1.c).
# Requires compiled binaries in checkers/ (or $ARROW1 / $ARROW2) and geng from nauty 2.8.9 ($GENG or PATH).
set -euo pipefail
n=$1; m=$2; meth=$3; P=${4:-4}; GF=${5:--c}
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/.." && pwd)
GENG=${GENG:-$(command -v geng || true)}
if [ -z "${GENG}" ] || [ ! -x "$GENG" ]; then
  echo "run_exh.sh: geng not found (set GENG or PATH)." >&2; exit 1
fi
ARROW1=${ARROW1:-$HERE/arrow1}
ARROW2=${ARROW2:-$HERE/arrow2}
case $meth in
  arrow1)  X="$ARROW1" ;;
  arrow1c) X="$ARROW1 -c" ;;
  arrow1f) X="$ARROW1 -f" ;;
  arrow2)  X="$ARROW2" ;;
  *) echo "unknown method $meth" >&2; exit 1 ;;
esac
SUF=""; [ "$GF" = "-C" ] && SUF="_C"
O=${OUTDIR:-$ROOT/results/n${n}_m${m}_${meth}$SUF}; mkdir -p "$O"
echo "geng $GF -d3 $n $m:$m i/$P | $meth   (i=0..$((P-1)))  started $(date)" > "$O/cmd.txt"
for ((i=0;i<P;i++)); do
  ( "$GENG" ${GF}q -d3 $n $m:$m $i/$P | $X > "$O/part$i.g6" 2> "$O/part$i.err" ) &
done
wait
cat "$O"/part*.g6 > "$O/arrow.g6"
{
  echo "finished $(date)"
  cat "$O"/part*.err
  awk '/read/{gsub(",","");for(i=1;i<=NF;i++){if($i=="read")r+=$(i+1); if($i=="ARROW")a+=$(i+1)}} END{print "TOTAL read",r,"ARROW",a}' "$O"/part*.err
  sha256sum "$O/arrow.g6"
} > "$O/summary.txt"
