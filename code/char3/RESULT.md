# Characteristic 3: exact hull dimension and LCD criterion — PROVEN

## Statement (PROVEN, any field K of characteristic 3)

Let char K = 3, n = 3^e m with 3 ∤ m, g ∈ K[x] of degree d ≤ n with g(0) ≠ 0, M = g g*, and assume
M | x^{2n}+x^n+1 = (x^n-1)^2. For a monic irreducible p put μ_p = v_p(g) + v_p(g*) = v_p(M). Then

    dim Hull(<g>_n) = deg gcd(g g*, x^n - 1) - deg g = (1/2) Σ_{p | gg*} deg p · min(μ_p , 2·3^e - μ_p).

In particular <g>_n is LCD  ⟺  μ_p = 2·3^e = 2 v_p(x^n-1) for every irreducible p | g g*
⟺  gcd( g g*, (x^n-1)^2/(g g*) ) = 1  (g g* is a *unitary* divisor of (x^n-1)^2).

Special cases:
* g self-reciprocal: dim Hull = Σ_p deg p · min(v_p(g), 3^e - v_p(g)); LCD ⟺ v_p(g) ∈ {0, v_p(x^n-1)} for all p
  (exact Yang–Massey shape).
* 3 ∤ n: dim Hull = ½ Σ_{μ_p = 1} deg p; LCD ⟺ g g* is a constant times a square.
* g need not be self-reciprocal to be LCD: over F_3, g = (x^2+x+2)^2, n = 8 (μ = 2 = 2·3^0 for both x^2+x+2 and
  its reciprocal x^2+2x+2) gives an LCD [8,4] code with g ≠ λ g*.
* Example from the paper: g = x-1, n = 3: μ = 2, 3^e = 3, dim Hull = ½ min(2,4) = 1. ✓

The key lemma is characteristic-free; char 3 is used only to show γ := deg gcd(gg*, x^n-1) ≥ d.
(In char ≠ 3 the hypothesis forces gcd(M, x^n-1) = 1 since x^{2n}+x^n+1 ≡ 3 mod x^n-1, so the lemma
is vacuous there; the paper's Theorem covers that case by a different mechanism.)

## LaTeX-ready text

```latex
\begin{lemma}\label{lem:gamma}
Let $K$ be any field, $g\in K[x]$ of degree $d\le n$ with $g(0)\ne0$, $M=g\,g^*$, and
$G=\gcd(M,x^n-1)$, $\gamma=\deg G$. If $\gamma\ge d$, then $\dim\Hull(\langle g\rangle_n)=\gamma-d$.
\end{lemma}

\begin{proof}
By Theorem~\ref{thm:hull} it suffices to compute $\ker\varphi$. Let $(L,H)\in\ker\varphi$.
Since $G\mid x^n-1$ we have $x^n\equiv1\pmod G$, and since $G\mid M$,
$L+H\equiv L+x^nH\equiv0\pmod G$. As $\deg(L+H)<d\le\gamma$, this forces $L=-H$.
Hence
\[\ker\varphi=\{(-H,H):\ \deg H<d,\ M\mid(x^n-1)H\}.\]
Write $M=GM'$ and $x^n-1=Gw$. Then $\gcd(M',w)=1$: if an irreducible $p$ divides $M'$, then
$v_p(M)>v_p(G)=\min(v_p(M),v_p(x^n-1))$, so $v_p(G)=v_p(x^n-1)$ and $p\nmid w$.
Therefore $M\mid(x^n-1)H\iff M'\mid wH\iff M'\mid H$. Since $\deg M'=2d-\gamma\le d$,
the polynomials $H$ of degree $<d$ divisible by $M'$ form the space $M'\cdot K[x]_{<\gamma-d}$,
of dimension $\gamma-d$. Thus $\dim\ker\varphi=\gamma-d$.
\end{proof}

\begin{proposition}\label{prop:char3}
Let $\operatorname{char}K=3$, $n=3^em$ with $3\nmid m$, and let $g\in K[x]$ have degree $d\le n$,
$g(0)\neq0$, with $M=g\,g^*\mid x^{2n}+x^n+1$. For a monic irreducible $p$ put
$\mu_p=v_p(g)+v_p(g^*)=v_p(M)$. Then
\[\dim\Hull(\langle g\rangle_n)=\deg\gcd(g\,g^*,x^n-1)-d
   =\frac12\sum_{p\mid M}\deg p\cdot\min\bigl(\mu_p,\;2\cdot3^e-\mu_p\bigr).\]
In particular $\langle g\rangle_n$ is LCD if and only if $\mu_p=2\cdot3^e$ for every irreducible
$p\mid g\,g^*$, equivalently $\gcd\bigl(g\,g^*,(x^n-1)^2/(g\,g^*)\bigr)=1$.
\end{proposition}

\begin{proof}
In characteristic $3$, $x^{2n}+x^n+1=(x^n-1)^2$ and $x^n-1=(x^m-1)^{3^e}$. The polynomial
$x^m-1$ is separable, since $m\neq0$ in $K$ and $\gcd(x^m-1,mx^{m-1})=1$. Hence every irreducible
$p\mid x^n-1$ satisfies $v_p(x^n-1)=t:=3^e$. Every irreducible $p\mid M$ divides $(x^n-1)^2$,
hence $x^n-1$, and $\mu_p=v_p(M)\le v_p((x^n-1)^2)=2t$.
Let $G=\gcd(M,x^n-1)$ and $\gamma=\deg G$. Then $v_p(G)=\min(\mu_p,t)$, so
$\gamma=\sum_{p\mid M}\deg p\,\min(\mu_p,t)$, while $2d=\deg M=\sum_{p\mid M}\deg p\,\mu_p$. Therefore
\[\gamma-d=\sum_{p\mid M}\deg p\Bigl(\min(\mu_p,t)-\frac{\mu_p}2\Bigr)
 =\frac12\sum_{p\mid M}\deg p\,\min(\mu_p,2t-\mu_p)\ \ge0,\]
because $0\le\mu_p\le2t$. Lemma~\ref{lem:gamma} applies and gives the formula. Each summand is
$\ge0$ and vanishes iff $\mu_p\in\{0,2t\}$; for $p\mid M$ this means $\mu_p=2t$, i.e.
$p\nmid (x^n-1)^2/M$, since $v_p\bigl((x^n-1)^2/M\bigr)=2t-\mu_p$.
\end{proof}

\begin{corollary}
Under the hypotheses of Proposition~\ref{prop:char3}, if $g$ is self-reciprocal then
$\dim\Hull(\langle g\rangle_n)=\sum_{p}\deg p\cdot\min\bigl(v_p(g),\,3^e-v_p(g)\bigr)$, and
$\langle g\rangle_n$ is LCD iff $v_p(g)\in\{0,v_p(x^n-1)\}$ for every irreducible $p$.
If $3\nmid n$, then $\dim\Hull(\langle g\rangle_n)=\frac12\sum_{\mu_p=1}\deg p$, and
$\langle g\rangle_n$ is LCD iff $g\,g^*$ is a constant times a square.
\end{corollary}
```
(Corollary proof: self-reciprocal ⇒ v_p(g*) = v_p(g), so μ_p = 2v_p(g); for 3 ∤ n, t = 1 and μ_p ∈ {0,1,2}.)

## Computational verification (COMPUTED, all agree with the formula, 0 mismatches)

Two independent hull computations: (A) dim ker φ (paper's Theorem), (B) k − rank(G Gᵀ) from the generator matrix.

| run | field | range | codes | non-LCD | mismatches |
|---|---|---|---|---|---|
| `hull3.py 3 12 12` (brute force over all g, A and B) | F_3 | n ≤ 12, all d | 180 | 98 | 0 |
| `enum_factors.py 1 12` (factor enumeration, A and B) | F_3 | n ≤ 12 | 180 | 98 | 0 |
| `enum_factors.py 13 40 1500 20` (A; B for n ≤ 20) | F_3 | 13 ≤ n ≤ 40 (exhaustive except n=24,26,32,39,40: 1500 random each) | 9 789 | — | 0 |
| `hull3.py 9 12 4` (brute force, A and B) | F_9 | n ≤ 12, d ≤ 4 | 456 | 333 | 0 |

The 180/98 counts reproduce the paper's figures. Per-n data for F_3, n ≤ 40 (codes / non-LCD):
n=1:1/0, 2:3/0, 3:3/2, 4:7/0, 5:3/0, 6:15/12, 7:3/0, 8:47/16, 9:9/8, 10:15/0, 11:11/4, 12:63/56,
13:71/40, 14:15/0, 15:15/12, 16:287/160, 17:3/0, 18:99/96, 19:3/0, 20:191/64, 21:15/12, 22:143/80,
23:11/4, 24:1791(1500 tested)/1449, 25:7/0, 26:5183(1500)/1190, 27:27/26, 28:127/0, 29:3/0, 30:255/240,
31:3/0, 32:1727(1500)/1059, 33:111/96, 34:15/0, 35:47/16, 36:999/992, 37:7/0, 38:15/0, 39:3135(1500)/1442,
40:41471(1500)/1193.  (Full log: `out_F3_13_40.txt`, `out_F9_n12_d4.txt`.)

Note: when 3 | n, almost every code is non-LCD (LCD needs μ_p = 2·3^e, i.e. v_p(g)+v_p(g*) = 2·3^e for every
factor; with d ≤ n this is rare), which explains the 98/180.

## Scripts (in this folder)
* `hull3.py q nmax dmax` — GF(3)/GF(9) arithmetic, brute force over all monic g; computes (A), (B) and the
  prediction max(0, deg gcd(gg*, x^n−1) − d).
* `enum_factors.py n1 n2 CAP NGEN` — enumerates g as products of irreducible factors of x^m−1 over F_3 (sympy
  factorisation), checks (A) [and (B) for n ≤ NGEN] against ½Σ deg p·min(μ_p, 2·3^e−μ_p) and the LCD criterion.
