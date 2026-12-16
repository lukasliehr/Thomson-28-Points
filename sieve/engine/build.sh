#!/bin/bash
set -eu
dest=$1; d=$2; r=$3; m=$4
mkdir -p "$dest"
key=$d-$r-$m
flags="-std=c++20 -march=native -fopenmp -DDEPTH=$d -DRANK=$r -DPIECES=$m"
compiler="${CXX:-g++}"
"$compiler" $flags -O3 engine/replay.cpp -o "$dest/verify$key" &
a=$!
width=''
if [ "$(uname -m)" = x86_64 ]; then width='-mprefer-vector-width=512'; fi
"$compiler" $flags -Ofast $width engine/search.cpp -o "$dest/solve$key" &
b=$!
wait $a; wait $b
