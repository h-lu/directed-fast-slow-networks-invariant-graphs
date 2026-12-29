"""Exact change of variables in a pair of blocks of a 64-step walk."""
import argparse
from fractions import Fraction as Q
from itertools import accumulate

from common import GUIDE, INK, WIDTH, export, plt, save


def diagram(gray=False):
    L = 4
    # This prefix starts at 0 and ends the first complete block at 7/2.
    up = Q(8, 3)
    prefix = [up, -Q(5, 2)]*5+[up]
    block = [-up, up]*6
    original = prefix + block*4 + block[:5]
    assert len(original) == L**3 and sum(prefix) == Q(7, 2)
    assert all(0 <= v <= L for v in accumulate(original, initial=0))

    total = sum(-d for d in block if d < 0)
    assert total == L**2 == sum(d for d in block if d > 0)

    def change(sign):
        factor = 1+sign*2*L/total
        return [d*factor if d < 0 else d for d in block]

    new_pair = change(-1)+change(1)
    assert all(a == b for a, b in zip(2*block, new_pair, strict=True) if a > 0)
    assert sum(new_pair) == sum(2*block)
    transformed = prefix + new_pair + original[len(prefix)+len(new_pair):]
    assert all(0 <= v <= 3*L for v in accumulate(transformed, initial=0))
    before = list(accumulate(2*block, initial=sum(prefix)))
    after = list(accumulate(new_pair, initial=sum(prefix)))
    assert after[12]-before[12] == 2*L
    assert before[0] == after[0] and before[-1] == after[-1]
    assert all(0 <= b-a <= 2*L for a, b in zip(before, after, strict=True))
    data = [dict(step=i, time=str(a), changed_time=str(b))
            for i, (a, b) in enumerate(zip(before, after, strict=True))]
    if not gray:
        save("walk", data)

    fig = plt.figure(figsize=(WIDTH, 2.29))
    ax = fig.add_axes([.10, .234, .878, .703])
    old, lifted = ("#666666", "#111111") if gray else ("#ac4c15", "#1266a1")
    ax.axhspan(0, L, facecolor="#f1f3f4", edgecolor="none")
    for y in [L, 2*L, 3*L]:
        ax.axhline(y, linestyle=(0, (2, 3)), lw=.62, color=GUIDE)
    x = list(range(25))
    ax.plot(x, list(map(float, before)), ls=(0, (3, 2)), color=old, marker="o",
            ms=3.5, mew=.9, mfc="white", lw=1.0, label="Original")
    ax.plot(x, list(map(float, after)), color=lifted, marker=".", ms=4, lw=1.2,
            label="Transformed")
    ax.annotate("", xy=(12, 11.10), xytext=(12, 3.90),
                arrowprops=dict(arrowstyle="<->", color=INK, lw=.85,
                                shrinkA=0, shrinkB=0, mutation_scale=8))
    ax.text(11.76, 7.10, "$2L$", fontsize=10.8, ha="right", va="center")
    ax.set(ylim=(0, 12.3), xlim=(-.3, 24.3), xticks=[0, 6, 12, 18, 24],
           yticks=[0, L, 2*L, 3*L], yticklabels=["0", "$L$", "$2L$", "$3L$"],
           ylabel="Backward time", xlabel="Integration step within the pair")
    ax.legend(loc="upper left", handlelength=2.3, handletextpad=.65,
              bbox_to_anchor=(.008, .976), fontsize=8.2)
    export(fig, "walk", gray, "walk_figure.py")


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--gray", action="store_true")
    diagram(**vars(cli.parse_args()))

