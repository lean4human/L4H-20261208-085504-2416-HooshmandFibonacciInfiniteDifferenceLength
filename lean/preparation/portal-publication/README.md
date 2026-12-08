# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hooshmand’s Conjecture II on the infinite difference length of the Fibonacci numbers

## Original statement

    Let $F=\{F_n:n\ge1\}$ be the set of Fibonacci numbers and let $F_0^\ast=F\cup\{0\}$. For $S\subseteq\mathbb Z$, define
    $$
    \operatorname{Dif}^0(S)=S,\qquad
    \operatorname{Dif}^{n+1}(S)=\{b-a:a,b\in\operatorname{Dif}^n(S)\},\qquad
    \operatorname{Dif}^{\infty}(S)=\bigcup_{n\ge1}\operatorname{Dif}^n(S).
    $$
    The $\infty$-difference length $dl^\infty(S)$ is the least nonnegative integer $n$ for which $\operatorname{Dif}^{n}(S)=\operatorname{Dif}^{n+1}(S)$. If no such $n$ exists, the length is $\infty$.
    
    Prove Hooshmand’s Conjecture II that $dl^\infty(F)=\infty$ and $\mathbb Z=\langle F\rangle^{(\infty)}$. The second assertion means that $\operatorname{Dif}^{\infty}(F_0^\ast)=\mathbb Z$ and $dl^\infty(F_0^\ast)=\infty$.

## Source or original work

    Mohammad Hadi Hooshmand, Subindices and subfactors of infinite groups and numbers, arXiv:2604.08724v1 (9 April 2026), DOI 10.48550/arXiv.2604.08724. Section 3.1, printed and PDF p. 24, Conjecture II, immediately after Theorem 3.25.

## Definitions and assumptions

    The ambient group is $(\mathbb Z,+)$. The sequence satisfies $F_1=F_2=1$ and $F_{n+2}=F_{n+1}+F_n$ for every $n\ge1$.
