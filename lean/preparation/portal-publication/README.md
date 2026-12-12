# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The structural lower bound for the minimum abelian Cayley host order of the Desargues graph

## Original statement

    The Desargues graph $D$ has as vertices the two-element and three-element subsets of $[5]=\{1,2,3,4,5\}$. A two-element set and a three-element set are adjacent exactly when the former is contained in the latter.
    
    Give a structural argument excluding induced embeddings of $D$ into finite abelian Cayley graphs for all three host order and degree pairs
    $$
    (N,d)\in\{(30,5),(30,6),(31,6)\}.
    $$
    Proposition 4.11 constructs a host of order $32$ in the five-dimensional cube. Theorem 6.6 proves $\eta(D)\geq 30$ without computer assistance, so the three exclusions would complete a structural proof of $\eta(D)=32$. Theorem 5.1 already establishes the exact value by checked SAT exclusions and the construction.
    
    Remark 6.7 identifies the three remaining cases. The pair $(30,6)$ is tight in the counting bound, so Lemma 6.1 requires a nontrivial character $\chi$ with $\sum_{s\in S}\chi(s)=-3$. The counting bound is strict at $(30,5)$ and $(31,6)$.

## Source or original work

    Rigobert Fokam Souop and Laurent Bitjoka, Degree deficiency, rigidity and a spectral obstruction for induced embeddings into abelian Cayley graphs, arXiv version one, 2026. Problem Two in Section Eight, the structural argument for the Desargues graph. See also Remark Six dot Seven.

## Definitions and assumptions

    A host is $\operatorname{Cay}(\Gamma,S)$ for a finite abelian group $\Gamma$ and a connection set $S\subseteq\Gamma$ with $S=-S$ and $0\notin S$. Its order is $N=|\Gamma|$ and its degree is $d=|S|$. The order counts the entire group, and the host is allowed to be disconnected. An induced embedding is an injection $\lambda\colon V(D)\to\Gamma$ such that for all distinct $u,v\in V(D)$, $u$ and $v$ are adjacent in $D$ if and only if $\lambda(u)-\lambda(v)\in S$. The least possible order is $\eta(D)$.
