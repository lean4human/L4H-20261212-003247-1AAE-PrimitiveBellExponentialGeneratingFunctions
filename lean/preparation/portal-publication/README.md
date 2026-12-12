# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Exponential generating functions of the primitive m-Bell sequences

## Original statement

    For every integer $m\ge 3$ and every $r\in\{0,\ldots,m-1\}$, determine an explicit closed form for the exponential generating function
    $$A_{m,r}(x)=\sum_{n=0}^\infty B_n^{(m,r)}\frac{x^n}{n!}$$
    in terms of the regular hyper-Bessel solution and the hyper-Bessel functions of the second kind, as in Popov's formula for order two. Give the weights of the individual primitive sequence in the chosen basis.
    
    For the Lean formulation, use the positive real branch and the Frobenius normalization
    $$P_{m,k}(u)=\prod_{\ell=1}^k(u+m\ell)^m,\qquad H_{m,j}(t)=\sum_{k=0}^\infty [u^j]\frac{t^{u+mk}}{P_{m,k}(u)}\qquad(t>0,\ 0\le j<m).$$
    Here $[u^j]$ means the coefficient of $u^j$ in the Taylor expansion at zero. The empty product equals one. The function $H_{m,0}$ is the regular solution of $(t\,d/dt)^m f=t^m f$. The functions $H_{m,j}$ for $1\le j<m$ are the logarithmic Frobenius solutions called hyper-Bessel functions of the second kind in the paper.
    
    Set
    $$M_{ij}=\sum_{k=0}^\infty [u^j]\frac{(u+mk)^i}{P_{m,k}(u)}\qquad(0\le i,j<m),$$
    so that $M_{ij}$ is the $i$th Euler derivative of $H_{m,j}$ at $t=1$. Let $M[j\leftarrow e_r]$ denote replacement of column $j$ of $M$ by the unit vector $e_r$. Establish the closed form
    $$A_{m,r}(x)=\sum_{j=0}^{m-1}\frac{\det(M[j\leftarrow e_r])}{\det M}\,H_{m,j}(e^x)\qquad(x\in\mathbb R),$$
    including convergence of the series defining the functions and matrix entries, and $\det M\ne 0$.

## Source or original work

    Vencislav Popov, Generalized Bell and Stirling numbers, iterated binomial transforms, hyper-Bessel functions, and moments of the Conway–Maxwell–Poisson distribution, August 2026 preprint, DOI 10.48550/arXiv.2608.12011. Section Nine, subsection Three, Problem Nine dot Two, printed page twenty-nine.

## Definitions and assumptions

    The primitive sequence has the following initial values and recurrence.
    $$B_n^{(m,r)}=\delta_{n,r}\quad(0\le n<m),\qquad B_{n+m}^{(m,r)}=\sum_{k=0}^n\binom{n}{k}m^{n-k}B_k^{(m,r)}\quad(n\ge 0).$$
