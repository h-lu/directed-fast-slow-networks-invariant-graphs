"""Chain ODE used in the phase trajectory plot. Floating-point illustration, no certification.
The feedback coefficients are b=l=1. The equal-depth filter equations and
the rotating Q solution have been substituted before time integration.
"""
from dataclasses import dataclass
from math import cos, sin, exp

import numpy as np
from scipy.integrate import solve_ivp

from common import DATA


def sinc(x):
    return sin(x)/x if x else 1.


@dataclass(frozen=True)
class Graph:
    n: int
    r: int
    eps: float
    critical: bool = True
    initial: float = .8

    @property
    def nu(self):
        return self.eps/(1+self.eps**2)

    @property
    def a(self):
        return self.eps*self.n

    @property
    def B(self):
        return self.nu*self.eps*self.n**3

    def integrate(self, sigma, stop, tol=3.e-11, first=True, dense=False):
        n, r = self.n, self.r
        # Real state = weighted X, weighted stages, unweighted Re Z,
        # weighted Im Z. Z_j = z_j/(nu*n). Root input has the n multiplier.
        init = np.zeros(1+r+2*n)
        init[0] = self.initial
        init[1:r+1] = n*sin(self.initial/n)
        a, B = self.a, self.B

        def deriv(u, p):
            change = np.empty_like(p)
            W = p[1:r+1]
            re = p[1+r:1+r+n]
            im = p[1+r+n:]
            dW = change[1:r+1]
            dre = change[1+r:r+1+n]
            dim = change[1+r+n:]
            factor = exp(-sigma*u)
            angle = factor*p[0]/n
            change[0] = ((sigma-a*sinc(2*angle))*p[0]
                         - B*(1-sin(angle)**4)*im[-1])
            dW[0] = (sigma-n)*W[0]+n*p[0]*sinc(angle)
            dW[1:] = (sigma-n)*W[1:]+n*W[:-1]
            source = 1.
            if self.critical:
                source -= exp(-n*u)*(cos(a*u)-self.eps*sin(a*u))
            dre[:] = source-n*re-W[-1]*factor**2*im
            dre[1:] += n*re[:-1]
            dim[:] = (sigma-n)*im+W[-1]*re
            dim[1:] += n*im[:-1]
            return change

        def hit(u, p):
            return p[0]

        hit.direction = -1
        hit.terminal = first
        result = solve_ivp(deriv, (0., stop), init, method="DOP853",
                           rtol=tol, atol=tol*.01, dense_output=dense,
                           events=hit)
        assert result.success
        return result


def boundary():
    # graph_boundary.py records rigorous intervals in decimal integer units.
    import csv
    with open(DATA / "graph_boundary.csv") as data:
        return {(int(d["n"]), int(d["r"])): float(d["epsilon_lo_1e32"])*1.e-32
                for d in csv.DictReader(data) if d["n"] != "limit"}
