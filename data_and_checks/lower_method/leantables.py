"""leantables.py -- reads the tables of a lower-bound Lean file as data.  It runs no Lean and proves nothing.

Shared by the test programs of this folder.  Everything is read from the text of the Lean source:
  cells      : the 2880 rows <fam, h, dir, ori> of cellChunk_0 .. cellChunk_159, in this order
               (the tree cellTree lists the chunks in this order; test_a checks the order against segTable)
  segs       : the 35 rows <tr, g0, len, fam, h0, dir, ori> of segTable
  fams       : the rows of famOfId: id grp A B C D E loS hiS pbase pslope poff
  wits       : the rows of witnessTable_chunk_*: uid vid delta d2 d3 d5 m2 m3 m5
  profs      : the rows (count, [witness indices]) of profileTable_chunk_*
  traps      : the rows <x0, x1, y0l, y1l, y0h, y1h, profId> of trapTable_chunk_*
"""
import re

MAIN = "erdos34_lower_127142465567_358318080000.lean"
SMALL = "erdos34_lower_1371049_3888000.lean"

ROW = re.compile(r"⟨([^⟩]*)⟩")
PROF = re.compile(r"\((\d+),\s*\[([^\]]*)\]\)")
DEF = re.compile(r"^(?:private\s+)?(?:def|theorem|structure|abbrev)\s+([A-Za-z0-9_'.]+)")
FAM = re.compile(r"\|\s*(\d+|_)\s*=>\s*⟨([^⟩]*)⟩")


def ints(s):
    return [int(x) for x in s.split(",")]


def read(path):
    cells, segs, fams, wits, profs, traps = [], [], [], [], [], []
    cur = None
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            m = DEF.match(line)
            if m:
                cur = m.group(1)
            if cur is None:
                continue
            if re.fullmatch(r"cellChunk_\d+", cur):
                cells += [tuple(ints(m.group(1))) for m in ROW.finditer(line)]
            elif cur == "segTable":
                segs += [tuple(ints(m.group(1))) for m in ROW.finditer(line)]
            elif cur == "famOfId":
                m = FAM.search(line)
                if m and m.group(1) != "_":
                    fams.append(tuple(ints(m.group(2))))
            elif cur.startswith("witnessTable"):
                wits += [tuple(ints(m.group(1))) for m in ROW.finditer(line)]
            elif cur.startswith("profileTable"):
                for m in PROF.finditer(line):
                    profs.append((int(m.group(1)), ints(m.group(2)) if m.group(2).strip() else []))
            elif cur.startswith("trapTable"):
                traps += [tuple(ints(m.group(1))) for m in ROW.finditer(line)]
    return dict(cells=cells, segs=segs, fams=fams, wits=wits, profs=profs, traps=traps)


def read_small(path):
    """The small file writes famOfId as  | k => <...>  with a last row  | _ => <...>  that is a real family."""
    d = read(path)
    fams = []
    cur = None
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            m = DEF.match(line)
            if m:
                cur = m.group(1)
            if cur == "famOfId":
                m = FAM.search(line)
                if m:
                    fams.append(tuple(ints(m.group(2))))
    d["fams"] = fams
    return d
