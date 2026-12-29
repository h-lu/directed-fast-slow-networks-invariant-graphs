"""Plot the pair of acyclic networks from saved data. No numerical solves."""
import argparse
import csv

import numpy as np
from common import DATA, GUIDE, WIDTH, export, plt, stamp


def load_table(name):
    with (DATA / (name+".csv")).open() as inp:
        return list(csv.DictReader(inp))


def make(gray):
    samples = load_table("branch_survival")
    critical = load_table("branch_threshold")
    assert len(samples) == 1501 and len(critical) == 32
    assert {int(d["n"]) for d in samples} == {1024}
    fig = plt.figure(figsize=(WIDTH, 2.77))
    left = fig.add_axes([.101, .19, .37, .654])
    right = fig.add_axes([.611, .19, .37, .654])
    stamp(left, "(a)  Survival at "+r"$n=1024$")
    stamp(right, "(b)  Graph threshold")
    colors = ("#212121", "#616161") if gray else ("#146eac", "#ce4a1c")
    t = np.array([float(d["t"]) for d in samples])
    right.axhline(8/5, color=GUIDE, lw=.7)
    right.text(5.1, 1.65, r"$8/5$", color=GUIDE, fontsize=9.3)
    for i, (color, column, line, marker) in enumerate(zip(
            colors, ("log10_light", "log10_heavier"), ("-", "--"), ("o", "s"))):
        vals = np.array([float(d[column]) for d in samples])
        assert np.max(np.diff(vals)) < 1.e-14
        left.plot(t, vals, line, color=color, lw=1.65 if i else 1.4)
        rows = [d for d in critical if int(d["rare"]) == i]
        x = np.log2([int(d["n"]) for d in rows])
        y = np.array([float(d["scaled_sq"]) for d in rows])
        assert np.array_equal(x, np.arange(5, 21))
        assert (y[5] < 1.6 if i else y[5] > 1.6)
        for d in rows:
            n = int(d["n"])
            assert int(d["neg_log2_delta"]) == (n//8 if i else 4*n)
            assert int(d["r"]) == (n*n+n-1).bit_length()+1
        right.plot(x, y, line, marker=marker, color=color, mfc="white",
                   lw=1.2, ms=3.1, mew=.98)
    left.set(xlabel=r"Scaled time $t$", ylabel=r"$\log_{10}\Pr(T_N>t)$",
             xlim=(.7, 2.2), ylim=(-56, 3), xticks=[.8, 1.1, 1.4, 1.7, 2.],
             yticks=[-50, -40, -30, -20, -10, 0])
    left.text(1.52, -34, r"$\delta_n=2^{-n/8}$", color=colors[1], fontsize=10)
    left.text(1.23, -48, r"$2^{-4n}$", color=colors[0], fontsize=10)
    right.set(xlabel=r"Size parameter $\log_2 n$",
              ylabel=r"$n^3\varepsilon_c^2$", xlim=(4.6, 20.4), ylim=(.45, 1.97),
              xticks=[5, 8, 11, 14, 17, 20], yticks=[.5, .8, 1.1, 1.4, 1.7])
    right.text(8.8, 1.827, r"$2^{-4n}$", color=colors[0], fontsize=10)
    right.text(12.2, 1.20, r"$2^{-n/8}$", color=colors[1], fontsize=10)
    export(fig, "branch", gray, "branch_figure.py")


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--gray", action="store_true")
    make(**vars(cli.parse_args()))
