# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cayley permutation letter sums and primitive permutation counts

## Original statement

    For each nonnegative integer $m$, write $[m]=\{1,\ldots,m\}$, with $[0]=\varnothing$. Let $\operatorname{Cay}[m]$ be the set of Cayley permutations of length $m$: words $w=w_1\cdots w_m$ whose image is $[k]$ for some $0\le k\le m$. Let $\operatorname{Prim}[m]$ consist of the nonempty Cayley permutations in $\operatorname{Cay}[m]$ such that $w_i\ne w_{i+1}$ for every $1\le i<m$. In the paper's species notation, the derivative $\operatorname{Prim}'$ adds one new least element to the ordered set of positions, giving $|\operatorname{Prim}'[n]|=|\operatorname{Prim}[n+1]|$.
    
    The first equality in Conjecture 7.4 asks whether, for every integer $n\ge 1$,
    $$
    \frac{1}{2}\bigl|\operatorname{Prim}'[n]\bigr|
    =
    \frac{1}{n}\sum_{w\in\operatorname{Cay}[n]}\sum_{i=1}^{n}w_i.
    $$
    
    Prove or refute this equality for all such $n$. The equivalent integer identity used in the Lean target is
    $$
    n\bigl|\operatorname{Prim}[n+1]\bigr|
    =
    2\sum_{w\in\operatorname{Cay}[n]}\sum_{i=1}^{n}w_i.
    $$

## Source or original work

    Giulio Cerbai, Anders Claesson, Dana C. Ernst and Hannah Golab, Pattern-avoiding Cayley permutations via combinatorial species, Australasian Journal of Combinatorics, volume 94, issue 2, 2026, pages 267–299. Section Seven, Conjecture Seven dot Four, first equality, printed page 293.

## Definitions and assumptions

    The length parameter $n$ ranges over all positive integers. Letters in a Cayley permutation are positive and exhaust an initial segment of the positive integers. The sum ranges over every length-$n$ Cayley permutation and every one of its positions. The fractions in the original equality are ordinary rational quotients.
