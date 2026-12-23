#!/bin/sh
# Runs every test of this directory and writes the logs. From this directory:  sh run_all.sh
# (test_sumset_bound.py takes several minutes; the others less than a minute each.)
for t in check_numbers table_values test_twoset test_recursion_steps test_paper_patterns test_mutation test_sumset_bound; do
  python3 $t.py > $t.log 2>&1; echo "exit=$?" >> $t.log; echo "$t: $(tail -1 $t.log)"
done
