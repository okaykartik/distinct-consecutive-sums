#!/bin/sh
# Builds main.pdf in this folder. Prints LaTeX errors, undefined references and citations, and overfull boxes above 5pt.
cd "$(dirname "$0")" || exit 1
run() { pdflatex -interaction=nonstopmode -halt-on-error "$1.tex" > "$1.build.out" 2>&1 || { echo "ERROR in $1.tex:"; grep -n '^!' -A 8 "$1.build.out" | head -30; exit 1; }; }
run main; bibtex main > main.bibtex.out 2>&1; grep -h "Warning\|Error" main.bibtex.out | head
run main; run main; run main
echo "== main: $(grep 'Output written' main.build.out)"
grep 'Warning: Reference\|Warning: Citation\|multiply defined\|There were undefined' main.build.out | sort -u | head -20
grep -n 'Overfull \\hbox' main.build.out | awk -F'[(p]' '{ if ($2+0 > 5) print }' | head -10
rm -f main.build.out main.bibtex.out
