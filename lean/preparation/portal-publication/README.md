# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Divisibility and signs at singular theta parameters

## Original statement

    The graph $\Theta_{a,b,c}$ consists of three paths of edge lengths $a,b,c$ with the same two terminals and disjoint interiors. Its edges are exactly the edges of those paths. For a graph $G$ with adjacency matrix $A$ and diagonal degree matrix $D$, put $M_e=D-eA$ for $e\in\{1,-1\}$. Thus $L=M_1$ is its Laplacian and $Q=M_{-1}$ its signless Laplacian. Multiplicity means algebraic multiplicity, the order of a real root of $\det(zI-X)$ for the matrix $X$, extended by zero at real numbers outside the spectrum. Define real polynomials by $p_{-1}(t)=0$, $p_0(t)=1$, and $p_{j+1}(t)=t p_j(t)-p_{j-1}(t)$ for $j\ge0$.
    
    Let the three integer edge lengths $\ell_1,\ell_2,\ell_3$ be at least two. For each $e\in\{1,-1\}$ the multiplicity for $M_e$ at every real value is at most two. Now take integers $1\le k<d$ with $\gcd(k,d)=1$ and put $t=2\cos(\pi k/d)$. Let $I=\{i:d\mid\ell_i\}$ be the set of singular path indices at this angle. Assume $I$ is nonempty and set $\sigma_i=(-1)^{k\ell_i/d}$ for $i\in I$.
    
    The multiplicity of $\lambda=2-et$ is two exactly in either of the following cases.
    
    - $I$ contains all three indices and their signs $\sigma_i$ all agree.
    - $I=\{i,j\}$ and $\sigma_i=\sigma_j=\sigma$. If $m$ is the remaining path index, then $d\mid(\ell_m-1)$ and $(-1)^{k(\ell_m-1)/d}=e\sigma$. The exponent in the second test is evaluated when the divisibility in the first test holds.
    
    In every other case with $I\ne\varnothing$ the multiplicity is at most one. It is one if all three paths are singular and the signs are not all equal. For exactly two singular paths it is zero when their signs differ, and one when the signs agree but the two tests on the remaining length fail to hold together.

## Source or original work

    The cited manuscript, version 3.

## Definitions and assumptions

    Every $\ell_i\ge2$. For the arithmetic test, $1\le k<d$ and $\gcd(k,d)=1$, and $I$ is nonempty. The uniform bound has no singularity premise.
