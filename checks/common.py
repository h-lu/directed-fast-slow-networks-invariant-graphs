"""Shared paths, vector-plot settings and storage of regenerated tables."""
import csv
from pathlib import Path

import matplotlib as mpl
mpl.use("Agg")
from matplotlib import pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "evidence"
OUT = ROOT / ".build" / "regenerated"

WIDTH = 154/25.4
INK = "#282d34"
GUIDE = "#747c86"
mpl.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 8.4, "mathtext.fontset": "stix",
    "axes.labelsize": 9, "axes.titlesize": 8.6, "axes.titleweight": "bold",
    "axes.linewidth": .6, "axes.edgecolor": INK, "text.color": INK,
    "axes.labelcolor": INK, "xtick.color": INK, "ytick.color": INK,
    "xtick.major.size": 3., "ytick.major.size": 3.,
    "xtick.major.width": .6, "ytick.major.width": .6,
    "axes.spines.top": False, "axes.spines.right": False,
    "pdf.fonttype": 42, "pdf.compression": 9, "lines.linewidth": 1.45,
    "legend.fontsize": 8., "legend.frameon": False,
})


def stamp(ax, title):
    ax.set_title(title, loc="left", pad=6.)


def save(name, rows):
    OUT.mkdir(exist_ok=True, parents=True)
    target = OUT / (name + ".csv")
    with target.open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    return target


def export(fig, name, gray, script):
    directory = ROOT / ".build" / ("gray" if gray else "regenerated")
    directory.mkdir(exist_ok=True, parents=True)
    target = directory / (name+".pdf")
    fig.savefig(target, metadata={"Creator": "checks/"+script,
                                 "CreationDate": None, "ModDate": None})
    plt.close(fig)
    print(target.relative_to(ROOT))
