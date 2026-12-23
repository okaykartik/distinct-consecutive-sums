#!/bin/sh
# Builds main.pdf and supplement.pdf in this folder. Each document reads the labels of the other, so both are
# compiled alternately. Prints LaTeX errors, undefined references and citations, and overfull boxes above 5pt.
cd "$(dirname "$0")" || exit 1
run() { pdflatex -interaction=nonstopmode -halt-on-error "$1.tex" > "$1.build.out" 2>&1 || { echo "ERROR in $1.tex:"; grep -n '^!' -A 8 "$1.build.out" | head -30; exit 1; }; }
run main; run supplement; run main; run supplement
bibtex main > main.bibtex.out 2>&1; bibtex supplement > supplement.bibtex.out 2>&1
grep -h "Warning\|Error" main.bibtex.out supplement.bibtex.out | head
for i in 1 2 3; do run main; run supplement; done
for d in main supplement; do
  echo "== $d: $(grep 'Output written' $d.build.out)"
  grep 'Warning: Reference\|Warning: Citation\|multiply defined\|There were undefined' $d.build.out | sort -u | head -20
  grep -n 'Overfull \\hbox' $d.build.out | awk -F'[(p]' '{ if ($2+0 > 5) print }' | head -10
done
rm -f main.build.out supplement.build.out main.bibtex.out supplement.bibtex.out
