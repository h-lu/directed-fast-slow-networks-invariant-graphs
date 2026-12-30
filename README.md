# Invariant graphs, sharp regularity and first passage in directed fast–slow networks

**Haibo Lu · Shanghai Institute of Technology**

[Read the preprint (64 pages)](Network.pdf) · [LaTeX source](paper.tex) · [Source and reproduction archive](artifacts/Network-source.zip) · [License](LICENSE.md)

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

The introduction and bibliography discuss the relations with normally hyperbolic invariant manifolds, nonnormal transient amplification and recent fast–slow network work. This is a research preprint, not an external journal or Lean certification.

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

Haibo Lu, *Invariant graphs, sharp regularity and first passage in directed fast–slow networks*, preprint, December 2026. Shanghai Institute of Technology. See the [license](LICENSE.md) and the AI-use statement in the [manuscript](Network.pdf).
