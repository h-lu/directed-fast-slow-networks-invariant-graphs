#!/bin/sh
set -eu
cd "$(dirname "$0")"
root=$(pwd)
mkdir -p "$root/.build"
export TZ=UTC LC_ALL=C.UTF-8 SOURCE_DATE_EPOCH=1798561308 FORCE_SOURCE_DATE=1
cd .
for pass in 1 2 3; do
 pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error -output-directory="$root/.build" paper.tex > "$root/.build/pass-$pass.txt"
done
python3 - "$root/.build/paper.pdf" "$root/Network.pdf" <<'PY2'
from pathlib import Path
import re,sys
a,b=[Path(x).read_bytes() for x in sys.argv[1:]]
def normalize(s):
    return re.sub(rb'/ID\s*\[[^\]]+\]',b'/ID[]',s)
assert normalize(a)==normalize(b), "PDF differs beyond tex-generated trailer ID"
print("Rebuilt PDF matches except for the directory-dependent PDF trailer ID.")
PY2
