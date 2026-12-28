#!/bin/sh
# Compiles the programs, runs them and compares the results with output/.
# Needs a C++17 compiler (c++), uses up to four threads.
# About half an hour. The last two runs of quadratic2 take most of it.
cd "$(dirname "$0")" || exit 1
T=$(mktemp -d) || exit 1
trap 'rm -rf "$T"' EXIT
for p in small four four2 quadratic quadratic2; do
  c++ -std=c++17 -O3 -pthread "$p.cpp" -o "$T/$p" || exit 1
done
run() { # name of the output file, then the command
  o=$1; shift
  "$T/$@" > "$T/new.txt" || { echo "$o: FAILED"; exit 1; }
  cmp "$T/new.txt" "output/$o.txt" || exit 1
  echo "$o: agrees"
}
run small small
run four four
run four2 four2
run quadratic quadratic
run quadratic2-2-10 quadratic2 2 10
run quadratic2-2-11 quadratic2 2 11
run quadratic2-3-31 quadratic2 3 31
run quadratic2-3-32 quadratic2 3 32
run quadratic2-4-101 quadratic2 4 101
run quadratic2-4-100-44 quadratic2 4 100 44
echo "all results agree with the stored output"
