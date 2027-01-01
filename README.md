# Sharp growth bounds and signed transfer at spectral crossings

[![Lean formal verification](https://github.com/h-lu/sharp-growth-signed-transfer-spectral-crossings/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/sharp-growth-signed-transfer-spectral-crossings/actions/runs/52653183366)

**Formalization scope:** 39 selected theorem and proof targets, covering growth bounds, signed transfer, connection and recovery margins and the exact entries in [STATEMENT-MAP.tsv](formalization/STATEMENT-MAP.tsv), passed official verification. [official run](https://github.com/h-lu/sharp-growth-signed-transfer-spectral-crossings/actions/runs/52653183366).

**Haibo Lu** · Shanghai Institute of Technology

[Read the paper (31 pages)](paper/crossings.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25721392) · [Hexagon preprint](https://hexagonmath.org/2612.10487v1) · [LaTeX source](paper/crossings.tex) · [Reproduction programs](reproduce/)

## The question

In singularly perturbed linear dynamics, the integral of the frozen eigenvalue growth rates is a natural predictor for the growth of evolving vectors and volumes. But the eigenspaces can rotate, coincide or become defective. Even two matrix paths with identical spectra at every point can yield radically different transfers.

How large can the actual growth exceed that moving spectral prediction? What information about particular incident vectors survives at an exit or terminal section? This paper gives sharp uniform growth bounds and a signed transfer method that works through arbitrary spectral coalescences without prescribing Jordan chains.

The work follows the multidimensional entry–exit literature, including [Joye (2007)](https://doi.org/10.1007/s00220-007-0299-y), [Colombini and Métivier (2018)](https://doi.org/10.1080/03605302.2017.1399906), and the author's [earlier coupled slow–fast study](https://hexagonmath.org/2612.09038v1). The present paper addresses a different issue: the sharp uniform excess against a varying spectral sum at every exterior degree, and the information carried by the complete signed linear transfer.

## Main theorem: growth and sharpness

Let $U(x,t)$ solve

$$
\varepsilon\partial_x U(x,t)=A(x)U(x,t),\qquad U(t,t)=I_n,
\quad a\leq t\leq x\leq b.
$$

The real or complex $n\times n$ matrix path may depend on $\varepsilon$. Assume a uniform $C^s$ bound for $0<s\leq 2$ on an interval of bounded length, and that every spectral disk of a fixed radius contains at most $m$ eigenvalues counted algebraically, where $1\leq m\leq n$. Taking $m=n$ leaves the spectrum unrestricted. Write the ordered real parts as $\alpha_1(A)\geq\cdots\geq\alpha_n(A)$ and define

$$
S_j(x,t)=\int_t^x\sum_{i=1}^j\alpha_i(A(u))\,du,
\qquad
d=\varepsilon^{\theta_m(s)}.
$$

Here $\theta_1(s)=\min\lbrace s,1\rbrace$ and, for $2\leq m\leq n$,

$$
\theta_m(s)=\min\left\lbrace\frac{s}{m+s},\frac{1}{m}\right\rbrace.
$$

**Theorem 1.1** proves that, for all sufficiently small $\varepsilon$, simultaneously on every subinterval and for every exterior degree $1\leq j\leq n$,

$$
\varepsilon\log\lVert\bigwedge^j U(x,t)\rVert
\leq S_j(x,t)+Cd.
$$

The constants depend only on the fixed class parameters. The unperturbed expression equals $S_n$ when $j=n$. For every proper degree $j<n$ there are real families satisfying the same class bounds whose excess is at least $cd$, so the order is sharp over the class. When $m=n\geq2$, a single irreducible family attains the lower order in all proper degrees; a fixed polynomial path suffices in the saturated regularity regime $s\geq m/(m-1)$.

The bound is one-sided, not a claim that every path has matching realized growth. The lower examples in the nonsaturated regime may depend on $\varepsilon$. For an integrable matrix perturbation $E$, the same upper estimate has additional term

$$
Cd^{1-m}\int_t^x\lVert E(u)\rVert\,du.
$$

## Signed transfer, recovery and first return

**Theorem 2.2 and Corollary 2.3.** A normalized ordered expansion works in each exterior degree on a common partition. For any fixed $K>0$, degree $O_K(1/(\varepsilon\log(1/\varepsilon)))$ yields approximation error at most $e^{-K/\varepsilon}$ relative to each full nonzero output norm. An enclosure of an individual scalar observation containing zero does not decide whether that observation vanishes.

**Theorem 6.1.** Under the stated terminal separation and regularity hypotheses, the paper recovers signed transport for terminal groups of arbitrary ranks. Its selected-row volume version gives

$$
\left|\varepsilon\log\frac{\lVert U_xv\rVert}{\lVert Y(x)v\rVert}\right|
\leq C\varepsilon^2+\varepsilon\log(1+C\widehat Q(x)),
\qquad v\ne0,
$$

where $Y(x)$ is the signed prediction and $\widehat Q(x)$ is the measured-row loss factor defined in equation (6.2). The smallness conditions needed for stronger relative vector and singular-value ordering conclusions are stated separately.

**Sections 5–7.** The first-return bounds require the indicated earlier exclusion and radial contact assumptions. Coupled examples show that every exterior norm can attain its predicted leading growth while one fixed input has superexponentially small projections onto several expanding groups along a sequence. The three vector diagrams explain regrouping, terminal volumes and competing returns.

This is a linear passage theorem in arbitrary fixed finite dimension, not an unconditional nonlinear entry–exit law. The earlier paper's nonlinear slow-feedback questions are separate.

## Reproduction

The manuscript contains the analytic proofs. The provided exact rational example checks validate individual algebraic identities and figures, not a replacement for the proof.

From the repository root, with Python 3.10+ and pdfLaTeX/standard TeX Live packages:

```sh
sha256sum -c RELEASE.sha256
python3 -B reproduce/build.py --compare
python3 -B reproduce/check_examples.py > /tmp/crossings-examples.txt
cmp /tmp/crossings-examples.txt evidence/examples.txt
python3 -B reproduce/check_affected.py > /tmp/crossings-affected.txt
cmp /tmp/crossings-affected.txt evidence/affected.txt
```

The reference build uses pdfTeX 1.40.28 / TeX Live 2025, three passes with shell escape disabled, and a fixed source date. Other TeX versions may reflow or change PDF bytes. The preserved optional row-projection example requires SymPy. The original scientific source and paper bytes are identical to the final manuscript.

## Lean formalization



[Formalization](formalization/README.md) contains 39 principal theorem statements and their Lean proof source. See [the exact target list and paper-to-proof map](formalization/STATEMENT-MAP.tsv) and the 12-group [official independent CI workflow](.github/workflows/lean.yml) for the scope and reproduction details.

## AI use and licensing

OpenAI Codex (GPT-6.3 Astra) was used extensively to assist in developing and checking mathematical arguments, searching the literature, preparing and revising the manuscript, and preparing and running reproducible computational materials. The mathematical conclusions are based on the arguments presented in the paper. The author takes responsibility for the manuscript.

See [License](PAPER-LICENSE.md) for CC BY 4.0 and third-party attribution.
