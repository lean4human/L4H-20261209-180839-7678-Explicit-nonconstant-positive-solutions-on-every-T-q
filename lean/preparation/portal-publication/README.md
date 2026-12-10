# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Explicit nonconstant positive solutions on every T_q

## Original statement

    For a graph with positive symmetric edge lengths $\ell_{ij}$, put $c_i=\sum_{j\sim i}\ell_{ij}^{-1}$, $d_i=\sum_{j\sim i}\ell_{ij}^{-2}$, $R_i=c_i/d_i$. A positive solution is a positive symmetric length assignment with $E_{ij}=\frac{R_i^2+R_j^2}{\ell_{ij}}-R_i-R_j=0$ on every edge. $T_q$ is the infinite $(q+1)$-regular tree. Fix an integer $q\ge2$, $t>0$, $r>0$ with $r\ne1$. Put $s_n=tr^n$ and $a=\frac{r^2+1}{r+1}$. Take a bi-infinite spine $(v_n)_{n\in\mathbb Z}$ and attach to each $v_n$ exactly $q-1$ disjoint rooted $q$-ary trees. Give the spine edge $v_nv_{n+1}$ length $as_n$, and give every branch edge at $v_n$ (attachment edge included) length $s_n$. Then the graph is a tree in which every vertex has $q+1$ neighbours, the lengths form a positive solution, $R_{v_n}=s_n$ and $R_i=s_n$ at every vertex of a branch attached at $v_n$, and the lengths are not all equal.

## Source or original work

    Mathesis: huang-stoica-xia-zhong-2020-tree-equations-nonconstant, version 2.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23935003-counterexamples-to-conjectures-3-and-4-of-huang-stoica-xia-and-zhong-arxiv/blob/182c0eba925ac8ecabee6122bd2ff6887815d0eb/versions/v2/manuscript/note.tex
    Statement location: quote_1: bytes 2705..3308 sha256 0bc9b15cd0554a1c40f12544053f6f30d99060a92168e3022d52175eb4cee503; quote_2: bytes 2121..2215 sha256 0aac3d7c178285cd5a139ababba475605d03204f7e43214d93b647853767ec38; quote_3: bytes 2565..2615 sha256 59835c93e189cd15bf1502edf34b782a19be91773dfaa02bfb405f0fd4a5cc0a
    Mathesis target: mathesis-papers/10.5281-zenodo.23935003-counterexamples-to-conjectures-3-and-4-of-huang-stoica-xia-and-zhong-arxiv/direct-a02dbbf2764b16192d8665a7
    Source SHA-256: 6410aad4e631faaf755d59fbabc48afbd5135aa12018a17ead90f42abb0d4409
    Target SHA-256: 2ebf8caa8c5cdf14e377dabccf71aba440251a711f98538535213a5546afc9ed
    Public package SHA-256: 2ab709a2f25cc13d0c8e6d9b3b996e489c7a576ed32f0fdfc440d1a97c31eab9

## Definitions and assumptions

    definitions: For a graph with positive symmetric edge lengths $\ell_{ij}$: $c_i=\sum_{j\sim i}\ell_{ij}^{-1}$, $d_i=\sum_{j\sim i}\ell_{ij}^{-2}$, $R_i=c_i/d_i$. A (positive) solution is a positive symmetric length assignment with $\E_{ij}=\frac{R_i^2+R_j^2}{\ell_{ij}}-R_i-R_j=0$ on every edge (eq. (3.1) of HSXZ, eq:motion). $T_q$ is the infinite $(q+1)$-regular tree. The construction: vertices are spine vertices $v_n$, $n\in\mathbb Z$, and for each $n$ and each of $q-1$ branch labels a copy of the rooted $q$-ary tree whose vertices are finite words over $\{1,\dots,q\}$ (empty word joined to $v_n$, each word joined to its $q$ one-letter extensions). Lengths: $s_n=tr^n$, $a=(r^2+1)/(r+1)$; $\ell(v_nv_{n+1})=as_n$; every branch edge at $n$ (including the attachment) has length $s_n$. Nonconstant means not all edge lengths are equal.
    
    domains: $q\in\mathbb N$, $t,r\in\mathbb R$, $n\in\mathbb Z$ (integer powers $r^n$), branch label in $\{0,\dots,q-2\}$, words in $\{1..q\}^*$.
    
    quantifiers: For all $q\ge2$, all $t>0$, all $r>0$ with $r\neq1$: the explicitly constructed graph is a $(q+1)$-regular tree, the explicit lengths form a positive solution, the lengths and ratios are as stated for every $n$, branch and word, and there exist two edges with different lengths.
    
    assumptions: $q\ge2$ integer, $t>0$, $r>0$, $r\ne1$.
    
    boundaries: $r=1$ is excluded (it gives the constant solution, as the note remarks); $q=1$ excluded (no branches); $t>0$ strictly.
    
    nonvacuity: Hypotheses are satisfied e.g. by $q=r=2$, $t=1$, the cubic example in the note (spine lengths $(5/3)2^n$, branch lengths $2^n$).
    
    prerequisites: Only the definitions; the proof is the direct computation $a(r+1)=r^2+1$ giving $R_{v_n}=s_n$, and residual checks on the three edge types.
