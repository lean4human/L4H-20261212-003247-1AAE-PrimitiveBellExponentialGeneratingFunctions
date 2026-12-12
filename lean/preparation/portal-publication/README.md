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

    Vencislav Popov, m-Bell and m-Stirling numbers: Iterated binomial transforms, hyper-Bessel functions, and moments of the Conway–Maxwell–Poisson distribution, August 2026 preprint, DOI 10.48550/arXiv.2608.12011. Section Nine, subsection Three, Problem Nine dot Two, printed page twenty-nine.

## Definitions and assumptions

    The primitive sequence has the following initial values and recurrence.
    $$B_n^{(m,r)}=\delta_{n,r}\quad(0\le n<m),\qquad B_{n+m}^{(m,r)}=\sum_{k=0}^n\binom{n}{k}m^{n-k}B_k^{(m,r)}\quad(n\ge 0).$$

## Source attribution

Authors: Vencislav Popov

Location: Section Nine, subsection Three, Problem Nine dot Two, printed page twenty-nine.

Popov defined the primitive sequences, proved the order-two closed forms and the general differential equation, and identified the logarithmic Frobenius solutions. His generalized Dobinski formula gives the carrier-weighted sum of the primitive coefficients.

Previous manuscript commit: `c7992904eccb7c1593df720b5b57bf585521aef3`

## 中文题面

对于每个整数 $m\ge 3$ 及每个 $r\in\{0,\ldots,m-1\}$，仿照 Popov 给出的二阶公式，用正则超贝塞尔解和第二类超贝塞尔函数写出指数生成函数
$$A_{m,r}(x)=\sum_{n=0}^\infty B_n^{(m,r)}\frac{x^n}{n!}$$
的显式闭式，并给出各条原始序列在所选基底下的权重。

Lean 题面取正实分支，并采用如下 Frobenius 归一化。
$$P_{m,k}(u)=\prod_{\ell=1}^k(u+m\ell)^m,\qquad H_{m,j}(t)=\sum_{k=0}^\infty [u^j]\frac{t^{u+mk}}{P_{m,k}(u)}\qquad(t>0,\ 0\le j<m).$$
其中 $[u^j]$ 表示在零点展开的 Taylor 系数，空乘积取一。函数 $H_{m,0}$ 是 $(t\,d/dt)^m f=t^m f$ 的正则解。对 $1\le j<m$，函数 $H_{m,j}$ 是原文所称的第二类超贝塞尔函数，即带对数的 Frobenius 解。

令
$$M_{ij}=\sum_{k=0}^\infty [u^j]\frac{(u+mk)^i}{P_{m,k}(u)}\qquad(0\le i,j<m),$$
于是 $M_{ij}$ 是 $H_{m,j}$ 在 $t=1$ 处的 $i$ 阶 Euler 导数。记 $M[j\leftarrow e_r]$ 为将 $M$ 的第 $j$ 列换成单位向量 $e_r$ 所得的矩阵。证明闭式
$$A_{m,r}(x)=\sum_{j=0}^{m-1}\frac{\det(M[j\leftarrow e_r])}{\det M}\,H_{m,j}(e^x)\qquad(x\in\mathbb R),$$
并证明定义函数及矩阵元的级数收敛，且 $\det M\ne 0$。

## 中文来源说明

Vencislav Popov，《m-Bell 数和 m-Stirling 数：迭代二项变换、超贝塞尔函数及 Conway–Maxwell–Poisson 分布的矩》，二〇二六年八月预印本，DOI 10.48550/arXiv.2608.12011。印刷页第二十九页，第九节第三小节，第九点二问。
