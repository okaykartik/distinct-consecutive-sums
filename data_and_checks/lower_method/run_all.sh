#!/bin/bash
# run_all.sh -- reruns every test of this folder and rewrites the logs.
# Usage: bash run_all.sh /path/to/lean/dir
#   (the folder that holds erdos34_lower_127142465567_358318080000.lean and erdos34_lower_1371049_3888000.lean)
# The tests read ../lower_new.tex (Table tau and the list of intervals in the proof of Lemma lower:lem:perm are
# parsed from the .tex file) and the two Lean files as text.  They run no Lean.
#   test_a_arrangement.py   Definition def:family, Lemma lower:lem:perm, against the Lean definition piT8G360
#   test_b_prefix.py        Lemma lower:lem:prog and Table lower:tab:prog on the actual arrangement; against famOfId
#   test_c_lemmas.py        Lemmas two, classes, margin, squares and Proposition witness (random instances and the
#                           actual arrangement at t = 5 and t = 485)
#   test_d_certificate.py   (T1)-(T5) in the printed form on the table of the Lean file; every count printed in the
#                           text; the small file
#   test_e_arithmetic.py    from the sum W to the inequality
# build_small_1371049.log   is the output of Lean 4.37.0 on erdos34_lower_1371049_3888000.lean (not rerun here).
set -e
cd "$(dirname "$0")"
LEAN=${1:?give the folder of the Lean files}
for t in test_a_arrangement test_b_prefix test_c_lemmas test_d_certificate; do
  python3 -I $t.py "$LEAN" > $t.log 2>&1; tail -1 $t.log
done
python3 -I test_e_arithmetic.py > test_e_arithmetic.log 2>&1; tail -1 test_e_arithmetic.log
