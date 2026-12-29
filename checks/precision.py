"""Finite arithmetic checks of the G3-R1 comparisons. See ENDPOINT.md for the proof."""
from fractions import Fraction as Q
from paths import advance, dynamic, enumerate_profiles, normalize


def endpoint():
    # The symbols r, L and d here are those in ENDPOINT.md.
    roots = sorted({Q(k, n) for n in range(2, 21) for k in range(1, n)})
    pairs = 0
    for r in roots:
        lam, L, d = r*r, 1-r, (1-r)**2
        B = 1+lam+d
        assert 0 < L < 1 and lam*lam/lam == lam
        assert L*(1-L-lam)/(1-L) == d
        assert (1-L)**2-lam == 0
        assert 1+lam-d == 2*r and 1+lam-d-lam/r == r and lam/r == r < 1
        def omega(h):
            return r*h/(r+h)
        for a in [r, (r+B)/2, B]:
            for b in [r, (r+B)/2, B]:
                assert abs(lam/a-lam/b) <= omega(abs(a-b))
                assert r <= 1+lam-d-lam/a <= 1+lam+d-lam/a <= B
                pairs += 1
        val = B-r
        for n in range(1, 65):
            val = omega(val)
            assert val == r*(B-r)/(r+n*(B-r)) <= r/n
    print("M1 |", len(roots), "distinct rational square roots |", pairs,
          "denominator pairs | 64 modulus iterates each root")


def paths():
    half = Q(1, 2)
    # Keep only the specified path. The target itself can be a different starting point.
    for fast, end, expected in [
            (False, (0, 1), (half, -half, -half, -half)),
            (False, (1, 1), (half, -3*half, -half, -half)),
            (False, (2, 2), (1, 1, 2, 1)),
            (True, (0, 1), (1, 0, 0, 0))]:
        inputs, parents = [(2, 2), end], [[], [0]]
        bounds = normalize(inputs, parents)
        start = dynamic(inputs, parents, fast)[0]
        assert start == {2: (2, -1, 0, 0) if fast else (1, 0, 0, -1)}
        next_eta, actual = advance(Q(2), start[2], *bounds[1])
        assert actual == expected and next_eta == end[1]
        # In the independent enumeration any zero-edge start precedes the incoming path.
        eta, power, g, k, ell = enumerate_profiles(bounds, parents, fast)[1][-1]
        assert eta == next_eta and (power, g+ell-k, g+ell, g) == expected
        print("G3 O2 |", "fast" if fast else "slow", "to", end,
              "| eta", eta, "| r L M R", *map(str, actual))


def velocity():
    # Use the same positive gap in both coefficients to isolate the derivative term.
    for A, C, gap in [(Q(2), Q(-1), Q(3, 4)), (Q(1, 3), Q(2), Q(1, 2))]:
        last = None
        for u in [10, 100, 1000, 10000]:
            affine = C+A*u
            exact = gap*affine-A
            leading = gap*affine+A
            assert exact > 0 and leading-exact == 2*A
            relative = (leading-exact)/leading
            assert last is None or 0 < relative < last
            last = relative
    # (10.13) has invariant F'^2 + q F^2 = A^2 + q C^2.
    # At a descending zero take A=1, C=1 and q=(1+t)^2-1, so F'=-(1+t).
    for j in range(1, 11):
        t = Q(1, 10**j)
        q = (1+t)**2-1
        derivative = -(1+t)
        assert q > 0 and derivative**2 == 1+q and abs(-derivative-1) == t
    print("G3 O3 | 8 affine comparisons with coefficient difference 2A and 10 descending zeros")
    # Arithmetic only, from the G3 numerics note. No new late-trajectory integration.
    shift = Q("7.00757")-Q("6.96884")
    deficit = (Q("55.0577")-Q("40.8395"))/Q("55.0577")
    print("G3 rounded diagnostic | time difference %.5f | weighted speed shortfall %.5f%%"
          % (shift, 100*deficit))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    endpoint()
    paths()
    velocity()
