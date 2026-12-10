# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    González D’León–Wachs Conjecture 4.13(2) on real-rooted differences of weighted bond Möbius polynomials

## Original statement

    Is it true that for every such pair $G,H$ the polynomial
    $$(-1)^{n-k}\bigl(\mu_G(t)-\mu_H(t)\bigr)$$
    is real-rooted, i.e. splits over $\mathbb{R}$? The quantifiers include graphs with more than one connected component.

## Source or original work

    Rafael S. González D’León and Michelle L. Wachs, Weighted Bond Posets and a New Chromatic Symmetric Function, arXiv:2608.08692v1 (2026), DOI 10.48550/arXiv.2608.08692. §4, Conjecture 4.13(2), pp. 26–27 (assertion on p. 27). The weighted bond poset and Möbius polynomial are defined in §2, pp. 8–10, including equation (2.1).

## Definitions and assumptions

    Let $G$ be a finite simple graph on a vertex set $V$ of size $n$, with $k$ connected components. Let $H$ be a spanning subgraph of $G$ that also has $k$ connected components. For a finite graph $F$ on $V$, a weighted partition of $V$ is a partition into nonempty blocks $B$, each carrying an integer weight $w(B)$ with $0\le w(B)<|B|$. The weighted bond poset $W\Pi_F$ consists of the weighted partitions whose blocks each induce a connected subgraph of $F$. Its order is refinement with the following weight condition. If an upper block $B$ is the union of $\ell$ lower blocks $A_1,\ldots,A_\ell$, its weight minus the sum of the lower weights must belong to $\{0,1,\ldots,\ell-1\}$. The minimum $\hat 0$ is the partition into singletons of weight zero. Write $w(\pi)=\sum_{B\in\pi}w(B)$ for total weight and $\mu_{W\Pi_F}$ for the ordinary incidence-algebra Möbius function. The polynomial of the paper is
    $$\mu_F(t)=\sum_{\pi\in\operatorname{Max}(W\Pi_F)}\mu_{W\Pi_F}(\hat0,\pi)t^{w(\pi)}.$$
