"""Paired characteristic and trajectory plots for the graph obstruction."""
import argparse
import csv
import numpy as np
from scipy.optimize import brentq
from common import WIDTH, GUIDE, plt, stamp, export, save, DATA
from graph_passage import Graph, boundary


def make(gray, recompute=False):
    with (DATA/"graph_figure.csv").open() as inp:
        samples = list(csv.DictReader(inp))
    assert len(samples) == 3 * 401
    fig = plt.figure(figsize=(WIDTH, 2.76))
    left = fig.add_axes([.097, .189, .38, .659])
    right = fig.add_axes([.601, .189, .38, .659])
    colors = ("#555555", "#181818", "#777777") if gray else (
        "#146eac", "#03815e", "#ce4a1c")
    stamp(left, "(a)  Characteristic equation")
    stamp(right, "(b)  Phase along the trajectory")
    for ax in (left, right):
        ax.axhline(0., color=GUIDE, lw=.65, zorder=-1)
    rows = []
    n, r = 64, 7
    with open(DATA/"graph_boundary.csv") as fp:
        row = next(d for d in csv.DictReader(fp)
                   if d["n"] == str(n) and d["r"] == str(r))
    yc = int(row["y_lo_1e32"])*1.e-32
    eps0 = boundary()[n, r]
    for ratio, line, color in zip([.85, 1., 1.12], ["--", "-", "-."], colors):
        model = Graph(n, r, eps0*ratio, True)
        def test(y):
            k = 1. - y/n
            return model.a + model.B*k**(-r)*(k**(-n)-1-y)/y**2 - y
        y = np.linspace(.34, 2.86, 401)
        subset = [p for p in samples if float(p["ratio"]) == ratio]
        curve = np.array([float(p["D_minus_y"]) for p in subset])
        assert np.max(abs(y - [float(p["y"]) for p in subset])) < 1.e-14
        assert np.max(abs(curve - test(y))) < 1.e-12
        left.plot(y, curve, line, color=color, lw=1.45)
        for p in [.58, 1.65, 2.31]:
            val = sum(j*(1-p/n)**(-r-n+j-1) for j in range(1, n+1))
            assert abs(test(p)-(model.a+model.B*val/n**2-p)) < 1.e-12
        if ratio == 1.:
            left.plot(yc, 0., "o", color=color, ms=4.8, mfc="white", mew=1.3)
        if ratio < 1:
            left.plot(brentq(test, .4, 1.2), 0., "s", color=color,
                      ms=4.1, mfc="white", mew=1.2)
        t = np.linspace(0., 5.2, len(y))
        assert np.max(abs(t - [float(p["u"]) for p in subset])) < 1.e-14
        trace = np.array([float(p["X_weighted"]) for p in subset])
        discrepancy = float(subset[0]["refinement"])
        if recompute:
            coarse = model.integrate(.90, t[-1], tol=1.e-10, first=False, dense=True)
            sol = model.integrate(.90, t[-1], tol=4.e-13, first=False, dense=True)
            difference = max(abs(sol.sol(t)[0] - trace))
            assert difference < 1.e-8, difference
            trace = sol.sol(t)[0]
            discrepancy = max(abs(coarse.sol(t)[0]-trace))
        assert discrepancy < 1.e-8, discrepancy
        right.plot(t, trace, line, lw=1.45, color=color)
        zero = ""
        if ratio > 1:
            zero = float(subset[0]["first_time"])
            assert np.sum(np.diff(np.signbit(trace))) == 1
            assert trace[np.searchsorted(t, zero)-1] > 0 > trace[np.searchsorted(t, zero)]
            if recompute:
                assert len(sol.t_events[0]) == 1
                assert abs(zero - sol.t_events[0][0]) < 1.e-8
                zero = sol.t_events[0][0]
                assert abs(zero-coarse.t_events[0][0]) < 1.e-8
                assert abs(sol.sol(zero)[0]) < 1.e-12 and sol.sol(zero)[-1] > 0
            right.plot(zero, 0., "D", ms=4.5, color=color,
                       mfc="white", mew=1.25)
        print(ratio, "trace agreement", discrepancy, "first time", zero)
        for x, val, u, z in zip(y, test(y), t, trace):
            rows.append(dict(ratio=ratio, epsilon=model.eps,
                             y=x, D_minus_y=val, u=u, X_weighted=z,
                             refinement=discrepancy, first_time=zero))
    left.set(xlabel=r"Shift $y$", ylabel=r"$\mathcal{D}_N(-y)$",
             xlim=(.34, 2.86), ylim=(-.7, 1.55), xticks=[.5, 1., 1.5, 2., 2.5],
             yticks=[-.5, 0, .5, 1., 1.5])
    left.text(.60, 1.15, r"$\varepsilon/\varepsilon_c$", fontsize=10.)
    left.text(1.02, .65, "1.12", color=colors[2])
    left.text(2.27, .245, "1", color=colors[1])
    left.text(1.60, -.30, "0.85", color=colors[0])
    right.set(xlabel=r"Time $u=s/N$", ylabel=r"$e^{0.9u} X_N(u)$",
              xlim=(0, 5.2), ylim=(-.4, 2.65), xticks=range(6),
              yticks=[0, .5, 1., 1.5, 2., 2.5])
    right.text(3.05, 2.18, "0.85", color=colors[0])
    right.text(3.74, .65, "1", color=colors[1])
    right.text(1.40, .27, "1.12", color=colors[2])
    if recompute:
        save("graph_figure", rows)
    export(fig, "graph-passage", gray, "graph_figure.py")


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--gray", action="store_true")
    cli.add_argument("--recompute", action="store_true", help="repeat the six ODE integrations")
    make(**vars(cli.parse_args()))
