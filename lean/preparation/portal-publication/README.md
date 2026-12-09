# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cigler’s Conjecture 1.4, second equality for shift-two Motzkin Hankel determinants

## Original statement

    Let $M_{r,k}(t)$ be the weight sum of Motzkin paths from $(0,0)$ to $(r,k)$ that stay at nonnegative height. Each up-step and down-step has weight $1$, and each horizontal step has weight $t$. Path weights are products of step weights. Put
    $$
    d_2^{(k)}(N,t)=\det\bigl(M_{2+i+j,k}(t)\bigr)_{0\le i,j<N}.
    $$
    
    Let $L_0(t)=2$, $L_1(t)=t$, and $L_{j+2}(t)=tL_{j+1}(t)-L_j(t)$ for $j\ge0$. Define $F_{-1}^{(k)}(t)=0$ and $F_0^{(k)}(t)=1$, with
    $$
    F_j^{(k)}(t)=L_{k+1}(t)F_{j-1}^{(k)}(t)-F_{j-2}^{(k)}(t)
    \qquad(j\ge1).
    $$
    For every integer $k\ge1$ and $n\ge0$, the second equality of (1.33) asserts the polynomial identity
    $$
    (-1)^{\binom{k+1}{2}n+\binom{k-1}{2}}\,
    d_2^{(k)}\bigl((k+1)n+k-1,t\bigr)
    =\bigl(F_n^{(k)}(t)\bigr)^2.
    $$

## Source or original work

    Johann Cigler, Some remarks and conjectures about Hankel determinants of polynomials which are related to Motzkin paths, arXiv:2204.09910v4 (2022). Section 1, p. 8, Conjecture 1.4, equation (1.33), second equality.

## Definitions and assumptions

    Treat $t$ as an indeterminate over $\mathbb Z$. The column index satisfies $k\ge1$, and $n\ge0$ includes $n=0$. The empty determinant is $1$, and $\binom{0}{2}=0$. The case $k=1$ is included, where the determinant size is $2n$ and the second equality coincides with the first.
