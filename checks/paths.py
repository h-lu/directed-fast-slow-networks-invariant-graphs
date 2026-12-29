"""Compute sharp orders for both initializations on a component DAG.

Only the Python standard library is needed. Inputs are exact finite endpoint
pairs in topological order. A zero left endpoint means a purely fast block,
None on the right a purely slow one. There is one pair per component.
The input lists 'parents' contain the indices of incoming components.
The routine assumes that the component rate tests already passed.
"""
import argparse
import csv
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import random


def normalize(intervals, parents):
    assert len(parents) == len(intervals)
    bounds = [(Q(a), None if b is None else Q(b)) for a, b in intervals]
    for j, (a, b) in enumerate(bounds):
        assert 0 <= a and ((b is None and a > 0) or
                           (b is not None and b > 0 and a <= b))
        assert all(0 <= i < j for i in parents[j])
    return bounds


def advance(eta, record, a, b):
    """The three columns of the logarithm table, in order L, M, R."""
    r, left, middle, right = record
    if eta < a:
        return a, (r, left, left, left - (a == b))
    if eta == a:
        if a == b:
            return a, (r, middle+1, middle+2, middle+1)
        return a, (r, left, middle+1, middle+1)
    if b is None or eta < b:
        return eta, record
    if eta == b:
        return b, (r, middle+1, middle+1, right)
    factor = b/eta
    g = factor*right
    return b, (factor*r, g-(a == b), g, g)


def merge(table, eta, rec):
    old = table.get(eta)
    if old is None or rec[0] < old[0]:
        table[eta] = rec
    elif rec[0] == old[0]:
        table[eta] = tuple(max(x, y) for x, y in zip(rec, old, strict=True))


def dynamic(intervals, parents, fast_start=False):
    """Return all intermediate minima and coordinate maxima by current rate."""
    bounds = normalize(intervals, parents)
    tables = []
    for j, (a, b) in enumerate(bounds):
        table = {}
        if fast_start and b is not None:
            table[b] = (b, Q(-1 if a == b else 0), Q(0), Q(0))
        elif not fast_start and a:
            table[a] = (Q(1), Q(0), Q(0), Q(-1 if a == b else 0))
        for i in parents[j]:
            for eta, rec in tables[i].items():
                merge(table, *advance(eta, rec, a, b))
        tables.append(table)
    return tables


def exponents(intervals, parents):
    tables = dynamic(intervals, parents)
    options = [(r, -left)
               for (_, b), table in zip(intervals, tables, strict=True)
               if b is not None for r, left, _, _ in table.values()]
    if not options:  # the graph is constant
        return Q(1), Q(0)
    r, negated = min(options)
    return r, -negated


def decay(intervals, parents):
    """Return sharp (exponential rate, power) at every fast component."""
    tables = dynamic(intervals, parents, fast_start=True)
    result = {}
    for j, ((_, b), table) in enumerate(zip(intervals, tables, strict=True)):
        if b is not None:
            rate, negated = min((r, -left) for r, left, _, _ in table.values())
            result[j] = (rate, -negated)
    return result


def enumerate_profiles(bounds, parents, fast_start=False):
    """Independent enumeration in the variables g,k,l of the proof.
    Retain all paths, including nonoptimal ones. No call to advance or merge.
    """
    all_paths = []
    for j, (a, b) in enumerate(bounds):
        paths = []
        if fast_start and b is not None:
            paths.append((b, b, Q(0), int(a == b), 0))
        elif not fast_start and a:
            paths.append((a, Q(1), Q(-int(a == b)), 0, int(a == b)))
        for i in parents[j]:
            for eta, r, g, k, ell in all_paths[i]:
                ep = max(a, min(eta, b) if b is not None else eta)
                new_r = r*min(Q(1), ep/eta)
                if a == b:
                    if eta < a:
                        out = (g+ell-k-1, 0, 1)
                    elif eta == a:
                        out = (g+ell+1, 1, 1)
                    else:
                        out = (g*a/eta, 1, 0)
                elif eta < a:
                    out = (g+ell-k, 0, 0)
                elif eta == a:
                    out = (g+ell+1, k+1, 0)
                elif eta == b:
                    out = (g, 0, ell+1)
                elif b is not None and eta > b:
                    out = (g*b/eta, 0, 0)
                else:
                    out = (g, k, ell)
                paths.append((ep, new_r, *out))
        all_paths.append(paths)
    return all_paths


def compare(intervals, parents, fast_start):
    bounds = normalize(intervals, parents)
    paths = enumerate_profiles(bounds, parents, fast_start)
    fast = dynamic(bounds, parents, fast_start)
    ancestors = []
    strict = weak = True
    records = 0
    for j, ((a, b), values, table) in enumerate(zip(bounds, paths, fast, strict=True)):
        inherited = set(parents[j])
        for i in parents[j]:
            inherited.update(ancestors[i])
        ancestors.append(inherited)
        if b is not None:
            for i in inherited:
                strict &= bounds[i][0] < b
                weak &= bounds[i][0] <= b
        assert {item[0] for item in values} == set(table)
        for eta, saved in table.items():
            r = min(rec[1] for rec in values if rec[0] == eta)
            optimal = [(g+ell-k, g+ell, g)
                       for y, rr, g, k, ell in values if y == eta and rr == r]
            expected = (r, *(max(col) for col in zip(*optimal, strict=True)))
            assert saved == expected, (bounds, parents, j, eta, expected, saved)
            records += 1
    if fast_start:
        for j, (rate, power) in decay(bounds, parents).items():
            assert rate > 0
            local = min(bounds[i][1] for i in ancestors[j] | {j}
                        if bounds[i][1] is not None)
            assert rate <= local and (not weak or rate == local)
            assert (rate, -power) == min(
                (r, k-ell-g) for _, r, g, k, ell in paths[j])
    else:
        r, d = exponents(bounds, parents)
        assert (r == 1) == weak and (r == 1 and d <= 0) == strict
    return sum(map(len, paths)), records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fast", action="store_true",
                        help="check initial fast errors instead of slow increments")
    fast_start = parser.parse_args().fast
    alphabet = [(0, 1), (0, 2), (0, 3), (1, None), (3, None), (1, 1),
                (2, 2), (1, 2), (1, 3), (2, 3)]
    stats = []
    for size in range(1, 5):
        parents = [[]]+[[i] for i in range(size-1)]
        count = total = records = 0
        for seq in product(alphabet, repeat=size):
            p, q = compare(seq, parents, fast_start)
            count += 1
            total += p
            records += q
        stats.append(dict(family="chain", size=size, graphs=count, paths=total,
                          stored=records))
    rng = random.Random(2912)
    for size in [6, 9, 12, 15]:
        total = records = 0
        for _ in range(80):
            bounds = rng.choices(alphabet, k=size)
            parents = [[i for i in range(j) if rng.randrange(10) < 5]
                       for j in range(size)]
            p, q = compare(bounds, parents, fast_start)
            total += p
            records += q
        stats.append(dict(family="dag", size=size, graphs=80, paths=total,
                          stored=records))
    if fast_start:
        assert decay([(3, 3)], [[]]) == {0: (3, -1)}
        assert decay([(0, 2), (0, 2), (6, None), (0, 3)],
                     [[], [0], [1], [2]])[3] == (1, Q(1, 2))
        assert decay([(0, 1)]*5,
                     [[], [0], [1], [2], [3]])[4] == (1, 4)
        assert decay([(1, 1), (1, 1), (1, 1)],
                     [[], [0], [1]])[2] == (1, 3)
    else:
        assert exponents([(4, None), (0, 2), (6, None), (0, 3)],
                         [[], [0], [1], [2]]) == (Q(1, 4), 0)
        assert exponents([(2, 2), (0, 1)], [[], [0]]) == (Q(1, 2), Q(-1, 2))
        assert exponents([(3, 3), (1, 1)], [[], [0]]) == (Q(1, 3), Q(-4, 3))
        assert exponents([(1, None), (0, 1)], [[], [0]]) == (1, 1)
    print("Compared", sum(d["graphs"] for d in stats), "networks,",
          sum(d["paths"] for d in stats), "path records,",
          sum(d["stored"] for d in stats), "compressed records")
    out = Path(__file__).resolve().parents[1] / ".build" / "regenerated"
    out.mkdir(exist_ok=True, parents=True)
    name = "paths_fast.csv" if fast_start else "paths.csv"
    with (out / name).open("w", newline="") as dst:
        writer = csv.DictWriter(dst, fieldnames=list(stats[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(stats)


if __name__ == "__main__":
    main()
