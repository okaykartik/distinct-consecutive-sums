#!/usr/bin/env python3
"""make_chart.py -- the chart of Appendix B (Figure 6 of the paper): chart_upper.pdf and chart_lower.pdf.

Input: owner_planes_and_ceilings.svg, the chart as its own program writes it (not changed by this script).
Only the wording of labels is replaced, by the table below, and the K of V_K and C_K is set as a subscript; no
mark, line, number or position is touched.  The chart with its first wording is written by make_owner_chart.py
(chart_upper_original.pdf, chart_lower_original.pdf, the whole chart owner_planes_and_ceilings.pdf).
Needs rsvg-convert.      usage: python3 make_chart.py"""
import os, subprocess, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
svg = open(os.path.join(HERE, "owner_planes_and_ceilings.svg"), encoding="utf8").read()
PI = "\u03c0"
REPL = [
    ("The planes of K = 0 to 8 at the original values, and the formula for every K (green)",
     "The values V_K for K = 0 to 8 (orange planes), and the bound for K blocks (green)"),
    ("6v+k", "6" + PI + "+k"),
    ("meetings across lengths in v", "meetings across lengths in " + PI),
    (">best1<", "><"), (">record cells<", "><"), (">camels<", "><"), (">tents<", "><"), (">mountain<", "><"),
    (">min53<", "><"), (">step multiples<", "><"), (">d = 6<", "><"), (">d = 4<", "><"),
    (">523<", "><"), (">6277<", "><"), (">4717<", "><"),
    (">snake<", ">1, n, 2, \u2026<"), (">digit lanes<", "><"),
    ("half-orbit antipodal chain, d = 1", "second arrangement"),
    ("cyclic delay chain, d = 1", "chain"),
    ("the value at each point (the most a count can be):", "the values V_K:"),
    ("t8_g360_res: the record", "the family of the lower bound"),
    ("proved in Lean (BND-45): 127142465567/358318080000", "formal proof: 127142465567/358318080000"),
    ("marker = polar class at q = 2", "marker = class of the repeated sums, by parity"),
    ("colour = spread W / n (log scale)", "colour = W(" + PI + ") / (2n) (log scale)"),
    ("size = shape loss", "size = 1/2 - counting bound by cells"),
    ("orange: planes joining K = 0 .. 8 at the original values; green: the formula for every K (dashed: the same less the pair 1/32)",
     "orange: planes joining K = 0 .. 8 at the values V_K; green: the bound for K blocks (dashed: the same less 1/32)"),
    ("half-orbit antipodal chain, delays 1 to 6", "second arrangement and five variants"),
    ("cyclic delay chain, delays 1 to 4", "chain and three variants"),
    ("The ceilings as curves of one formula", "The counting bound C(J) for eight sets J"),
    ("K, the number of even steps", "K, the number of levels"),
    ("orange bars: the level terms of", "orange bars: the terms"),
    ("the value, up to 13/32", "13/32 - C_K"),
    ("ceiling 0.40757...", "bound 0.40757..."),
    ("height: the ceiling of the layout", "height: the bound C(J) of the layout"),
    ("107 constructions and random levels, and the record", "107 constructions and random levels, and the family of the lower bound"),
]
for old, new in REPL:
    assert svg.count(old) >= 1, old
    svg = svg.replace(old, new)
# a subscript where the paper has one (the chart file is SVG, so this is a tspan)
SUB = '<tspan baseline-shift="sub" font-size="72%">K</tspan>'
svg = svg.replace("V_K", "V" + SUB).replace("C_K", "C" + SUB)
left = [w for w in ("BND-", "t8_g", "original", "polar class", "ceiling", "record", "6v+", " in v<") if w in svg]
print("working words still in the text:", left)
OLD = 'viewBox="0 0 1420 1740"'
assert svg.count(OLD) == 1
for name, (x, y, w, h) in {"chart_upper.pdf": (105, 0, 1545, 875), "chart_lower.pdf": (25, 905, 1390, 805)}.items():
    with tempfile.NamedTemporaryFile("w", suffix=".svg", delete=False, encoding="utf8") as fp:
        fp.write(svg.replace(OLD, 'viewBox="%d %d %d %d" width="%d" height="%d"' % (x, y, w, h, w, h)))
    subprocess.run(["rsvg-convert", "-f", "pdf", "-o", os.path.join(HERE, name), fp.name], check=True)
    os.unlink(fp.name); print("wrote", name)
