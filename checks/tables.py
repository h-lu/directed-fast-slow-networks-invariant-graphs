"""Light checks of the saved evidence. No root solves or ODE integrations."""
import csv
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import pairwise
from pathlib import Path

EVIDENCE = Path(__file__).resolve().parents[1] / "evidence"


def rows(name):
    with (EVIDENCE / (name + ".csv")).open() as source:
        return list(csv.DictReader(source))


def interval(record, name, power):
    low, high = (int(record[f"{name}_{side}_1e{power}"]) for side in ["lo", "hi"])
    assert 0 < low < high and (name != "y" or high-low == 1)
    return Q(low, 10**power), Q(high, 10**power)


def branch():
    table = rows("branch_threshold")
    assert len(table) == 32
    for j, row in enumerate(table):
        n = 2**(5+j//2)
        rare = j % 2
        assert [int(row[x]) for x in ("n", "N", "rare", "r", "neg_log2_delta")] == [
            n, n, rare, (n+n*n-1).bit_length()+1, n//8 if rare else 4*n]
        interval(row, "y", 24)
        lo, hi = interval(row, "scaled_sq", 24)
        if n >= 1024:
            assert (hi < Q(8, 5)) if rare else (lo > Q(8, 5))
        if n == 1024:
            a = 136921 if rare else 170736
            assert Q(a, 100000) < lo < hi < Q(a+2, 100000)
    assert Q(1, 2**128) < Q(3, 10**39)
    rational = rows("branch_rational")
    assert {(int(r["n"]), int(r["rare"]), Q(r["shift"])) for r in rational} == {
        (n, rare, y) for n in [4, 8, 16] for rare in [0, 1]
        for y in [Q(1, 8), Q(1), Q(3, 2), Q(5, 2)]}
    assert len(rational) == 24
    data = rows("branch_survival")
    assert len(data) == 1501
    for name in ("log10_light", "log10_heavier"):
        values = [float(r[name]) for r in data]
        assert max(values) < 1.e-14 and all(b <= a+1.e-14 for a, b in pairwise(values))
    print("Branch rows", len(table), len(rational), len(data), "including both 1024 brackets")


def chain():
    table = rows("graph_boundary")
    assert len(table) == 57 and sum(r["n"] == "limit" for r in table) == 4
    for row in table:
        interval(row, "y", 32)
        interval(row, "epsilon", 32)
    mid = next(r for r in table if r["n"] == "64" and r["r"] == "7")
    eps = float(interval(mid, "epsilon", 32)[0])
    data = rows("graph_figure")
    assert len(data) == 1203
    for ratio in ["0.85", "1.0", "1.12"]:
        sub = [row for row in data if row["ratio"] == ratio]
        assert len(sub) == 401
        assert all(abs(float(row["epsilon"])-float(ratio)*eps) < 1.e-17 for row in sub)
        assert max(float(row["refinement"]) for row in sub) < 2.e-10
        flips = [(a["u"], b["u"]) for a,b in pairwise(sub)
                 if float(a["X_weighted"]) > 0 >= float(b["X_weighted"])]
        if ratio == "1.12":
            hit = float(sub[0]["first_time"])
            assert len(flips) == 1 and float(flips[0][0]) < hit < float(flips[0][1])
        else:
            assert not flips
        # Independently evaluate the rounded characteristic entries with decimals.
        with localcontext() as ctx:
            ctx.prec = 55
            e = D(sub[0]["epsilon"])
            for row in sub:
                y = D(row["y"])
                q = 1/(1-y/64)
                m = q**7*(q**64-1-y)/y**2
                val = e*64 + (e*e*64**3/(1+e*e))*m - y
                assert abs(val - D(row["D_minus_y"])) < D("1e-12")
    print("Chain rows", len(table), len(data), "including all decimal characteristic checks")


def walks():
    t = rows("walk")
    assert len(t) == 25
    before = [Q(r["time"]) for r in t]
    after = [Q(r["changed_time"]) for r in t]
    assert before[0] == after[0] == before[-1] == after[-1] == Q(7, 2)
    assert after[12] - before[12] == 8
    assert min(before) > 0 and max(before) < 4
    assert min(after) > 0 and max(after) < 12
    for j in range(24):
        assert before[j+1]-before[j] == (1 if j % 2 else -1)*Q(8, 3)
        assert after[j+1]-after[j] == (Q(8, 3) if j % 2 else -Q(4, 3) if j < 12 else -4)
    for name, totals in [("paths", (11430, 147633, 47852)),
                         ("paths_fast", (11430, 168274, 53996))]:
        data = rows(name)
        assert tuple(sum(int(r[key]) for r in data)
                     for key in ("graphs", "paths", "stored")) == totals
    print("Walk figure coordinates and both path count tables agree")


if __name__ == "__main__":
    walks()
    branch()
    chain()

