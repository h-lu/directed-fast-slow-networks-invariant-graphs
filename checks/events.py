"""Record both Figure 3 event times in a fresh author replay, using the saved parameters."""
import csv

import numpy as np

from graph_passage import DATA, Graph, boundary


def main():
    n, r, ratio = 64, 7, 1.12
    model = Graph(n, r, boundary()[n, r]*ratio, True)
    with (DATA/"graph_figure.csv").open() as source:
        samples = [s for s in csv.DictReader(source) if float(s["ratio"]) == ratio]
    u = np.linspace(0., 5.2, 401)
    assert len(samples) == len(u) and all(float(s["epsilon"]) == model.eps for s in samples)
    assert all(float(s["u"]) == t for s, t in zip(samples, u, strict=True))
    times, traces = [], []
    print("Figure 3b | G3-R1 fresh DOP853 replay | N=64 r=7 A=0.8 ratio=1.12 frozen preparation")
    print("Residual is the signed dense-output value of exp(0.9 u) X_N(u) at each run's event.")
    print("run\trtol\tatol\tevent_u\tresidual\tweighted_phase_slope")
    for label, tol in (("coarse", 1.e-10), ("fine", 4.e-13)):
        run = model.integrate(.90, u[-1], tol=tol, first=False, dense=True)
        (event,) = run.t_events[0]
        state = run.sol(event)
        assert np.array_equal(state, run.y_events[0][0])
        assert abs(state[0]) < 1.e-12 and state[-1] > 0
        # At a zero the first equation in graph_passage.py reduces to -B*Im Z_n
        # in the weighted coordinates. Verify the crossing direction numerically.
        slope = -model.B*state[-1]
        assert slope < 0 and run.sol(event-1.e-6)[0] > 0 > run.sol(event+1.e-6)[0]
        print(label, tol, tol*.01, float(event), float(state[0]), float(slope), sep="\t")
        times.append(event)
        traces.append(run.sol(u)[0])
    shift = abs(times[1]-times[0])
    change = max(abs(traces[1]-traces[0]))
    assert shift < 1.e-8 and change < 1.e-8
    assert all(float(s["first_time"]) == times[1] and float(s["refinement"]) == change
               and float(s["X_weighted"]) == x for x, s in zip(traces[1], samples, strict=True))
    print("absolute event-time change", shift)
    print("max weighted trace change on 401 samples", change)
    print("Saved fine time, refinement and all 401 fine values matched exactly.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
