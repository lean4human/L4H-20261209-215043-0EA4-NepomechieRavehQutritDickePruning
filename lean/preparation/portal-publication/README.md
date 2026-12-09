# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nepomechie–Raveh’s qutrit Dicke state circuit-pruning conjecture

## Original statement

    For every integer $n\ge 2$ and every triple $\mathbf{k}=(k_0,k_1,k_2)$ of nonnegative integers with $k_0+k_1+k_2=n$, does the pruned circuit of Eqs. (4.24)–(4.28) prepare the corresponding $n$-qutrit Dicke state from the sorted computational basis state? In the gate order specified below, the conjectured identity is
    $$U_n(\mathbf{k})\lvert e(\mathbf{k})\rangle=\lvert D^n(\mathbf{k})\rangle.$$

## Source or original work

    Rafael I. Nepomechie and David Raveh, Qudit Dicke state preparation, Quantum Information and Computation 24 (2024), 37–56. DOI 10.26421/QIC24.1-2-2. arXiv:2301.04989v4 (23 October 2023). arXiv:2301.04989v4, §4.5 “Simplifying the circuit,” printed p. 13 (PDF p. 14). The preparation identity precedes Eq. (4.24). The conjectured pruning ranges and piecewise cutoff are Eqs. (4.26)–(4.28), with the block product in Eq. (4.25).

## Definitions and assumptions

    The input is $\lvert e(\mathbf{k})\rangle=\lvert 0\rangle^{\otimes k_0}\otimes\lvert 1\rangle^{\otimes k_1}\otimes\lvert 2\rangle^{\otimes k_2}$. The target has amplitude $1/\sqrt{n!/(k_0!\,k_1!\,k_2!)}$ at each basis word of occupation $\mathbf{k}$, and zero elsewhere.
    
    Put $l_1=k_1+k_2$ and $l_2=k_2$. Set $\widetilde k=k_2$ if $k_0=0$ and $\widetilde k=\max(k_1,k_2)$ if $k_0>0$. The circuit applies blocks $W_m(\mathbf{k})$ in time order $m=n,n-1,\ldots,2$, each on the leftmost $m$ qutrits. A block applies the retained $\mathrm{I}_{m,l}$ gates first in increasing $l$, then the retained $\mathrm{II}_{m,a,b}$ gates in increasing $b$ and, for each $b$, in increasing $a$. The inclusive ranges are
    $$\begin{aligned}
    \max(\widetilde k+m-n,1)&\le l\le \min(\widetilde k,m-1),\\
    \max(l_2+m-n,1)&\le b\le \min(l_2,m-2),\\
    \max(l_1+m-n,b+1)&\le a\le \min(l_1,m-1).
    \end{aligned}$$
    An empty range contributes the identity. The gates are those of §4.2, Eq. (4.8) and Figs. 3–5, and §4.3, Eq. (4.14) and Figs. 6–9. Within $\mathrm{I}_{m,l}$ the $V$ gates act on the pairs $(0,1),(0,2),(1,2)$ in that time order, as displayed in Eq. (4.8).
