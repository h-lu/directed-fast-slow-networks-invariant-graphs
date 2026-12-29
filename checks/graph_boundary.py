"""Optional regeneration of the saved 544-bit Arb tangency brackets.
b=l=1 throughout. See VERIFY.md for the decreasing scalar equation.
"""
import csv
from flint import arb, ctx
from common import DATA, save


ctx.prec = 544


def moments(y, n=None, r=0):
    """First two transform terms M(y), M'(y). A finite pole at n is excluded."""
    if n is None:
        p = y.exp()
        dp = p
        phase = (y * r).exp()
        rate = r
    else:
        base = 1 - y/n
        p = base**(-n)
        dp = p/base
        phase = base**(-r)
        rate = r/(n*base)
    m = phase*(p-1-y)/(y*y)
    return m, m*(rate-2/y) + phase*(dp-1)/(y*y)


def bracket(n, r):
    """b=l=1. Solve for the tangent test, or its scaled limit if n is None."""
    def test(y):
        m, mp = moments(y, n, r)
        if n is None:
            return m-y*mp
        j = n**3*mp
        if j < 1:
            return arb(1)
        assert j > 1
        return m+(n/(j-1).sqrt()-y)*mp

    den = 10**32
    lo = 1
    hi = (4 if n is None else n-1)*den
    assert test(arb(lo)/den) > 0 and test(arb(hi)/den) < 0
    while hi-lo > 1:
        mid = (hi+lo)//2
        val = test(arb(mid)/den)
        if val > 0:
            lo = mid
        else:
            assert val < 0
            hi = mid
    # Since dM'/dy > 0, epsilon is bounded using the endpoints in reverse order.
    seq = []
    for y in [arb(hi)/den, arb(lo)/den]:
        _, mp = moments(y, n, r)
        if n is None:
            seq.append((1/mp).sqrt())
        else:
            seq.append((1/(n**3*mp-1)).sqrt())
    sl, su = seq
    assert sl < su
    scale = 10**32
    left = int((sl.lower()*scale).floor().unique_fmpz())
    right = int((su.upper()*scale).ceil().unique_fmpz())
    assert arb(left)/scale < sl and arb(right)/scale > su
    return dict(n=n or "limit", r=r, y_lo_1e32=lo, y_hi_1e32=hi,
                epsilon_lo_1e32=left, epsilon_hi_1e32=right,
                scaled_epsilon=float(sl)*(n**1.5 if n else 1),
                squared_scaled=float(sl)**2*(n**3 if n else 1))


def main():
    with (DATA/"graph_boundary.csv").open() as inp:
        references = list(csv.DictReader(inp))
    rows = [bracket(None if d["n"] == "limit" else int(d["n"]), int(d["r"]))
            for d in references]
    for a, b in zip(references, rows, strict=True):
        for column in a:
            if column.endswith("_1e32"):
                assert int(a[column]) == b[column], (a, b)
    print("Reproduced", len(rows), "pairs of brackets at", ctx.prec, "bits")
    save("graph_boundary", rows)


if __name__ == "__main__":
    main()
