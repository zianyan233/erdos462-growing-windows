# Least prime factors in growing windows: separating two and three prime factors under RH

[Zenodo archive](https://doi.org/10.5281/zenodo.25835320)

**Yuanhongde Wang · Conditional preprint · 30 December 2026**

[Paper (PDF)](paper/main.pdf) · [TeX](paper/main.tex) · [Lean](Key.lean) · [Verification log](VERIFICATION.txt)

For composite integers in a closed interval, weight each by its least prime factor divided by the integer. Let $S_k$ be the contribution of integers with exactly $k$ prime factors, counted with multiplicity.

Under the classical Riemann hypothesis, Theorem 1 gives separate uniform estimates for $S_2$ and $S_3$ throughout
$\sqrt{x}\log^2 x\le H\le4x^{3/4}$. In particular, if $H/(x^{2/3}\log^2 x)\to\infty$ within that range,

$$ S_3 \sim \frac{81 H}{2x^{2/3}\log^3 x}. $$

At the longest windows the three-factor contribution is larger than the stated uncertainty in the two-factor integral. In shorter windows, writing $L=\log(\sqrt{x})$ and $H=C\sqrt{x}\log^2x$, the example $C=L^3$ gives a total of $4L^3+8L+O(\log L)$.

## Relation to Erdős 462

This is a quantitative extension for moving windows, **not** an unconditional solution or a proof of the fixed-coefficient conjecture. See [Zhang, Conjecture 1.8](https://arxiv.org/abs/2608.24930v2). The RH lower bounds of [Mori](https://doi.org/10.5281/zenodo.24210937), [Henriksson](https://doi.org/10.5281/zenodo.24422158) and [Martins](https://doi.org/10.5281/zenodo.24431352), and especially [Henriksson's Fourier estimate](https://doi.org/10.5281/zenodo.24516704), precede this work.

The Fourier estimate already uses triangular kernels and obtains an explicit logarithmic limiting error at fixed coefficient. Even a qualitative asymptotic at growing coefficient can be obtained by joining fixed-coefficient windows. Our distinction is the pair of absolute error estimates with varying parameters: retaining the prime logarithms gives a secondary term, and a reweighted cutoff lets us sum over a third prime. No absolute priority or peer-review claim is made.

## Reproduction and scope

With elan, the pinned Lean toolchain, Python 3 and a Mathlib cache:

```sh
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

The Lean file checks the passage from triangular tests to a sharp interval given the test estimates, the weight identity, and algebraic expansions and bounds. Six axiom queries are included. Python checks finite examples and computes the rational coefficients independently. The RH inputs, estimates for prime sums and analytic asymptotics are **paper proofs**, not end-to-end formalizations. AI tools assisted with research, checking and preparation.

Copyright © 2026 Yuanhongde Wang. [Rights and terms](LICENSE).
