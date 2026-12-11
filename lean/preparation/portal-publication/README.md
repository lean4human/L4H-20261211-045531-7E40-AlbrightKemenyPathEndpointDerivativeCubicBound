# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cubic bound for the endpoint derivative of Kemeny’s constant on paths

## Original statement

    For each integer $n\ge 3$, let $P_n$ be the simple path on vertices $0,\ldots,n-1$, with edges between consecutive vertices. Give its edges weight one, give the endpoint nonedge $\{0,n-1\}$ weight $t$, and keep all other weights zero. Write $A_n(t)$ for this symmetric weighted adjacency matrix, $D_n(t)$ for the diagonal matrix of its row sums, and
    $$
    L_n(t)=I-D_n(t)^{-1/2}A_n(t)D_n(t)^{-1/2}.
    $$
    Define $K_n(t)=\sum_{\lambda\ne 0}\lambda^{-1}$ over the nonzero eigenvalues of $L_n(t)$, counted with multiplicity.
    
    The conjecture is that there are a real constant $C>0$ and an integer $N\ge 3$ such that for every integer $n\ge N$ the derivative $K_n'(0)$ exists and
    $$
    \bigl|K_n'(0)\bigr|\le C n^3.
    $$

## Source or original work

    Connor Albright and coauthors, On the Edge Derivative of the Normalized Laplacian with Applications to Kemeny’s Constant, arXiv version two. Section three, subsection two, Conjecture three dot five, second sentence, printed page nineteen.

## Definitions and assumptions

    The real parameter $t$ varies in a neighborhood of zero in which every weighted degree is positive. Both symmetric adjacency entries for the endpoint pair vary with $t$, and the degrees in $D_n(t)$ are recomputed from $A_n(t)$. The derivative is the ordinary real derivative at zero.
