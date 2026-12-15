# Zero-field pressure of the simple-cubic Ising model

This repository gives a Lean 4 proof of an exact, uniformly convergent series
for the pressure per spin of the three-dimensional nearest-neighbor Ising
ferromagnet. The formula applies at every finite $K\ge 0$. All three side
lengths grow together.

[Paper](docs/CubicPressure.pdf) · [One-page formula](docs/CubicPressureSingle.pdf) · [Lean theorems](Cubic.lean) · [Verification guide](REPRODUCING.md)

## The pressure formula

On the periodic cube $\Lambda_N=(\mathbb Z/N\mathbb Z)^3$ with $N\ge3$,
each spin is $+1$ or $-1$. The three positive coordinate steps $e_d$ count
every bond once. With natural logarithms and zero external field,

```math
Z_N(K)=\sum_{\sigma\in\{-1,1\}^{\Lambda_N}}
\exp\!\left(K\sum_{v\in\Lambda_N}\sum_{d=1}^3 \sigma_v\sigma_{v+e_d}\right),
\qquad
p_3(K)=\lim_{N\to\infty}\frac{\log Z_N(K)}{N^3}.
```

Each term of the series uses two angles. At index $n$, set $L=n+1$,
$T_n=\lbrace 0,\ldots,n\rbrace^3$ with coordinates taken modulo $L$, and
$r_n=1-1/(2n)$. For $v=(v_1,v_2,v_3)$ define

```math
\begin{aligned}
q&=e^{-2K},\qquad s=\sqrt{1-q^2},\qquad z=r_n e^{it},\\
\omega_{v,d}&=2^{\,3(v_1+Lv_2+L^2v_3)+d-1},\\
D_v(\theta)&=\prod_{d=1}^{3}
\left(q+s e^{i\omega_{v,d}\theta}\right)
\left(q+s e^{-i\omega_{v-e_d,d}\theta}\right).
\end{aligned}
```

Then the pressure is

```math
\begin{aligned}
p_3(K)={}&3K+\sum_{n=2}^{\infty}
\frac{3}{2(n-1)(n+2)}
\Biggl\{1-\frac{1}{2\pi}\int_0^{2\pi}\\
&\quad\left[1+2\sum_{k=1}^{n-1}
\frac{(n-k)(n+1-k)}{n(n+1)}r_n^{-k}\cos(kt)\right]\\
&\quad{}\times\mathrm{Re}\!\left(
\frac{\displaystyle\int_0^{2\pi}(1-zD_0(\theta))
 \prod_{v\in T_n\setminus\{0\}}(1+zD_v(\theta))\,d\theta}
{\displaystyle\int_0^{2\pi}
 \prod_{v\in T_n}(1+zD_v(\theta))\,d\theta}
\right)\,dt\Biggr\}.
\end{aligned}
```

Only the origin changes sign in the numerator. Evaluate the two inner
integrals separately, divide, then take the real part. The denominator
never vanishes on the integration path. Both angles and $z$ are auxiliary.

## Accuracy and a worked example

Call the normalized outer integral $B_n(K)$. It lies in $[0,2]$ and is a
polynomial of degree at most $3(n-1)$ in $u=e^{-4K}$. The first two terms give

```math
\begin{aligned}
 B_2&=1-\tfrac23u^3,\\
 B_3&=1-u^3-2u^5+\tfrac73u^6,\\
 S_3&=3K+\tfrac25u^3+\tfrac3{10}u^5-\tfrac7{20}u^6.
\end{aligned}
```

At $K=0$ all spins are independent, so the exact pressure is $\log 2$.
The two corrections above give $S_3(0)=7/20$.

For the sum $S_M$ through index $M\ge1$, including $3K$, the error satisfies

```math
 |p_3(K)-S_M(K)|\le T_M
 =\frac12\left(\frac1M+\frac1{M+1}+\frac1{M+2}\right).
```

For instance, $T_3=47/120$ covers the gap between $7/20$ and $\log 2$.
The bound assumes exact integration. The largest single bond frequency
is $2^{3L^3-1}$, so coarse angular sampling can be unreliable.
Section 7 of the paper describes a finite evaluation with a smaller
frequency range. It can still be expensive.

## What Lean verifies

| Result | Proof |
| --- | --- |
| The [log partition function per spin](Cubic/Physical.lean) converges to the displayed series | [pressure_formula and two_angle_limit](Cubic.lean) |
| The denominator is nonzero and the outer integrand is nonnegative | [angular_sign](Cubic.lean) |
| The coefficients stabilize exactly once the side exceeds the moment index | [local_moments](Cubic/Local.lean) |
| The series converges uniformly and absolutely, with the stated error and finite-volume bound $2T_N$ | [uniform_absolute](Cubic.lean) and [truncation and torus_error](Cubic/Pressure.lean) |
| The degree bound and the first two polynomials hold for every $K\ge0$ | [polynomial_degree](Cubic.lean) and [first_terms](Cubic/FirstTerms.lean) |
| Free cubes have the same limit | [free_limit](Cubic/Free.lean) |

The formula sums the classical high-field expansion at zero field by
third-order Cesàro means. Section 9 explains the identity and gives references.
The paper also discusses directional couplings, a smaller quadrature rule
and spontaneous magnetization. Those extensions are outside the Lean proof.
The location and thermal behavior of the transition remain open here.
We make no claim of priority.

## Reproduce the proof

Install Git and [elan](https://lean-lang.org/install/). From the repository
root on Linux or WSL, run

```sh
lake exe cache get
bash verify
LEAN_NUM_THREADS=2 lake env leanchecker -v Cubic
```

Lean 4.33.1 and Mathlib are pinned. The [axiom report](verification/lean.txt)
lists only `propext`, `Classical.choice` and `Quot.sound`.
The [kernel replay](verification/kernel.txt) covers the compiled project modules.
See the [verification guide](REPRODUCING.md) for the correspondence between
the definitions in Lean and the formulas in the paper.
