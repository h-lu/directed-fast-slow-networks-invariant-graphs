# Invariant graphs, sharp regularity and first passage in directed fast–slow networks

[![Lean official mechanical verification](https://github.com/h-lu/directed-fast-slow-networks-invariant-graphs/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/directed-fast-slow-networks-invariant-graphs/actions/runs/52862016891)

**Formalization scope:** Theorems 1.3 and 1.4 (invariant graphs and sharp regularity/first passage): 2/2 exact principal targets passed official verification. [official run](https://github.com/h-lu/directed-fast-slow-networks-invariant-graphs/actions/runs/52862016891).

**Haibo Lu · Shanghai Institute of Technology**



[Read the preprint (64 pages)](Network.pdf) · [LaTeX source](paper.tex) · [Source and reproduction archive](artifacts/Network-source.zip) · [License](PAPER-LICENSE.md)

[Zenodo DOI](https://doi.org/10.5281/zenodo.25776466) · [Hexagon preprint](https://hexagonmath.org/2612.11921v1)

## Problem and contributions

A finite directed network couples slow angular variables and contracting fast blocks. In a fixed finite-dimensional system, normal hyperbolicity can yield a persistent graph of the fast variables over the slow state. However, in growing directed networks a spectral gap alone does not bound nonnormal transients or give graph estimates uniform in network size.

This paper studies the robust guarantee that **every admissible field** satisfying prescribed interaction bounds has a continuous invariant graph over the slow torus. It gives:

- a necessary and sufficient criterion expressed through rates in each strongly connected component, including degenerate singleton admissible intervals;
- a sharp regularity criterion based on comparing rate interval endpoints along directed paths, together with sharp continuity moduli, Lipschitz bounds, and sufficient regularity for $C^1$ graphs;
- a characterization of the joint guarantee of uniform Lipschitz constants and proportional exponential attraction by two matrix inequalities for bounded diagonal fast losses;
- under local interactions and uniform bounds on degrees, comparison row sums, dimensions and radii, sharp spatial decay of order $C\exp(-ck^{1/3})$ at graph distance $k$;
- transport examples separating tracking from invariant graph existence, and late first-passage times and velocities for shrinking phases under root splitting or vanishing feedback weights.

## Mathematical scope

The invariant graph theorems are on the prescribed invariant product with contracting fast blocks and the stated interaction classes. The spatial-decay conclusion needs the uniform local hypotheses. The passage formulas concern the specified transport family, not all nonlinear networks. The proof proceeds through directed comparison systems, pathwise estimates and explicit sharpness constructions. Finite checks and plotted examples support the interpretation; they are not substitutes for the analytical theorems.

The introduction and bibliography discuss the relations with normally hyperbolic invariant manifolds, nonnormal transient amplification and recent fast–slow network work. This is a research preprint. Official mechanical verification is tracked separately.

## Two principal class-wide theorems

For a mixed strongly connected component, let $A,U,V,D$ be the slow growth, fast-to-slow, slow-to-fast and fast loss comparison matrices restricted to that component. With $s(-D)$ the spectral abscissa, its admissible rate interval $I_j$ is defined by

$$
\rho(A+U(D-yI)^{-1}V)\le y,\qquad 0<y<-s(-D).
$$

Pure slow and pure fast components have the intervals specified in the paper. **Theorem 1.3:** on the prescribed product of radii $\varepsilon D^{-1}f$, every admissible field has a continuous invariant graph exactly when each mixed interval is nonempty. The graph is unique, consists of points having an entire past in the product and attracts vertically exponentially. A failed interval admits a globally analytic scalar-block obstruction. The positive conclusions extend to supplied forward-invariant products with the stated bounds.

**Theorem 1.4:** under existence, writing the component intervals as $[a_i,b_i]$, the class guarantees a Lipschitz graph exactly when $a_i<b_j$ for every proper directed reachability relation from $i$ to $j$. Singletons within components remain allowed, and the guarantee is actually $C^1$. The least nonnegative matrix $S$ and fast error generator satisfy

$$
DS=V+SA+SUS,\qquad H=D-SU.
$$

The graph increment is bounded componentwise by $S$ applied to the slow block distances. Vertical errors satisfy $e(s)\le \exp(-Hs)e(0)$. One analytic example attains both bounds to first order; when a proper reachability inequality fails, an analytic example has a graph that is not Lipschitz at an equilibrium. The proof uses positive comparisons of backward histories, matrix Riccati iteration and sharp analytic realizations.

## Lean formalization

Both frozen main results compiled and matched exactly. All 80 Solution modules passed local Lean replay; a separate Lean4Lean replay accepted 62,405 transitive constants from an empty environment. The subsequent official protected verification accepted both exact principal targets. All target proofs use only the three standard axioms. See [formalization guide](formalization/README.md), [complete target configuration](formalization/comparator.json), [official CI](https://github.com/h-lu/directed-fast-slow-networks-invariant-graphs/actions/workflows/lean.yml) and [licence scope](LICENSE-SCOPE.md). The official mechanical pass is not Palomar registry registration.

## Reproduction

```sh
python3 -m pip install -r requirements.txt
sha256sum -c SHA256SUMS
bash build.sh
python3 -B checks/precision.py
python3 -B checks/critical.py
```

The scientific checks and datasets in `checks/` and `evidence/` preserve the original finite calculations and figure data. The supplied figures and TeX compile offline. The build checks equality of the supplied PDF except for the automatically generated directory-dependent PDF trailer ID. Additional scripts reproduce path counts, transport characteristics and branch examples; some require SciPy and may consume significant time.

## Citation

Haibo Lu, *Invariant graphs, sharp regularity and first passage in directed fast–slow networks*, preprint, December 2026. Shanghai Institute of Technology. See the [license](PAPER-LICENSE.md) and the AI-use statement in the [manuscript](Network.pdf).
