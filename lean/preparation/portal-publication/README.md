# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Barry’s Conjecture Thirteen on Hankel Determinants and Binary Runs

## Original statement

    Let $a_k=[x^k]g(x)$ be the coefficient of degree $k$ in $g(x)=x+\frac{1}{r(x^2)}$. For each $n\ge 0$, set $h_n=\det\!\left(a_{i+j}\right)_{0\le i,j\le n}$, using an integer Hankel matrix of size $n+1$. Prove that for every $n\ge 0$,
    $$
    |h_n|=\mathrm{A005811}(n+1).
    $$

## Source or original work

    Paul Barry, Conjectures and results on some generalized Rueppel sequences, July 2021 revision. Section Three, Conjecture Thirteen, page eight.

## Definitions and assumptions

    Work over the integer formal power series ring $\mathbb{Z}[[x]]$. The Rueppel series is $r(x)=\sum_{j\ge 0}x^{2^j-1}$. Its constant term is one, so $r(x^2)$ has a unique formal reciprocal. For $m\ge 1$, $\mathrm{A005811}(m)$ counts the maximal blocks of equal digits in the ordinary binary expansion of $m$, with no leading zeros.
