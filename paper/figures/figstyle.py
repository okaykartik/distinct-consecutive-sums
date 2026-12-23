"""figstyle.py -- one style for every figure of the paper (imported by the fig_*.py scripts of this folder).

The paper is an 11pt amsart with 1.15in margins: the text is 6.2in wide.  Figures are drawn at their final size, at most 6.1in wide
(include them with \\includegraphics{...}, no scaling), so the 9pt labels print as 9pt.  Fonts: Computer Modern
(the fonts shipped with matplotlib), embedded as TrueType.  Colours: three hues of the Okabe-Ito palette that
stay apart for colour-blind readers (checked with a palette validator: worst pair Delta E 11.0 under
deuteranopia); every colour is doubled by a marker shape, a line style or a direct label, so the figures can be
printed in black and white."""
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt

TEXTWIDTH = 6.1                 # inches; the text is 6.2in wide, 0.1in is left for the bounding box
BLUE, VERM, GREEN = "#0072B2", "#D55E00", "#009E73"
INK, GREY, LIGHT = "#000000", "#666666", "#BBBBBB"

plt.rcParams.update({
    "font.family": "serif", "font.serif": ["cmr10"], "mathtext.fontset": "cm",
    "axes.formatter.use_mathtext": True, "axes.unicode_minus": False,
    "font.size": 9, "axes.labelsize": 9, "xtick.labelsize": 8, "ytick.labelsize": 8, "legend.fontsize": 8,
    "axes.linewidth": 0.6, "xtick.major.width": 0.6, "ytick.major.width": 0.6, "xtick.minor.width": 0.4,
    "ytick.minor.width": 0.4, "xtick.major.size": 3, "ytick.major.size": 3, "xtick.minor.size": 1.8,
    "ytick.minor.size": 1.8, "lines.linewidth": 1.0, "lines.markersize": 4,
    "axes.spines.top": False, "axes.spines.right": False,
    "pdf.fonttype": 42, "savefig.pad_inches": 0.02, "figure.dpi": 150,
})


def save(fig, path):
    fig.savefig(path, bbox_inches="tight")
    plt.close(fig)
    print("wrote", path)
