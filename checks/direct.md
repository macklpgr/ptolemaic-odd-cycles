# A direct contradiction from seventeen labels on

Here is an alternative to the coefficient table in [Section 5](../paper/main.pdf#page=5) when $m\ge8$. It needs neither interpolation nor subdivision. Throughout, $h>0$ and $u>0$. Keep $x,\gamma,\ell,s,k,h_0,c,\Phi,\Psi$ as in the paper and put $\rho=1-x^2$, $q=(1+x)^{-1}$ and

$$
 \eta=1-X_0=c+(2-x^2)h-xu
      =c+xu/\rho+(q+\gamma)y .
$$

Before using the full strength of Lemma 1, the bounds $L\le1-b/2$ and $L+R\le P$ in the averaged Ptolemy inequality already give

$$
 u+xh\le\eta+\frac b2\left(1+\frac p d\right).
$$

## Large $s$

Suppose $2/5\le s\le1$. Since $s=(u-2b)/((m+1)a)$, we have

$$
 y\le \frac{xu(1-s)}{\gamma s},\qquad
 \lambda\le\frac{xu}{\gamma^2s},\qquad
 b\le (1-s)u/2.
$$

Use $X\ge1-\eta$ in (5). As $q+\gamma\le2$ and $1-\eta-a-y\le1$, dropping the positive $b$ gives

$$
 x-c+\gamma(1-s)\le(2+x/\rho+x/(\gamma^2s))u.
$$

Use $c\le x/4$ and $\gamma/x\ge7$ to bound $c/u$. Divide the Ptolemy bound by $u$ and use $p\le s$, $d\ge1/2$. Since $x\le1/8$ this yields

$$
 1\le\frac{2+8/63+8/(49s)}{3+28(1-s)}
 +\frac8{63}+\frac{2(1-s)}{7s}+\frac{(1-s)(1+2s)}4.
$$

The last term is at most $43/100-7s/20$, with slack $(s-3/5)^2/2$. The resulting upper bound is convex, by partial fractions in $s$ and $31-28s$. Its endpoint values are $4250611/4365900$ and $32096/33075$, both below one.

## Small $s$

Now $0\le s\le2/5$. Put $\alpha=3/4+x$, $\beta=2-x-x^2$ and recall $k=\gamma s$. We have $d\ge1-1/5-1/7>5/8$. Use $p\le k$ and $2b=u-(m+1)hk$ in the Ptolemy bound to obtain

$$
 (\alpha-2k/5)u\le c+
 \left[\beta-\frac{(m+1)k}4(1+8k/5)\right]h .
$$

Write $\Phi_0=\Phi(h_0)$ and $\Psi_0=\Psi(h_0)$. Then $\Phi(h)\le\Phi_0<9/4$ and $7/10<\Psi_0\le1$. Indeed $c\le1/32$, $h_0\le3/17$, $\ell\le9/7$, $1-c-4h_0>1/4$ and $x(2+x)\le\ell/4$. Also

$$
 \Psi'(h)\le17/64+(9/7)(24/17-31/32)<1.
$$

Thus (9) implies $\Phi_0u\ge\Psi_0-h_0+h-k$. Multiply the upper bound for $(\alpha-2k/5)u$ by $\Phi_0$ and insert this last lower bound. The left side minus the right is affine in $h$. At zero it is at least

$$
 (3/4-4/25)(7/10-3/17-2/5)-9/128>0.
$$

At $h_0$ the difference is

$$
 Z+(W-\alpha-2\Psi_0/5)k+(2/5+8W/5)k^2,
 \quad W=\frac{(m+1)h_0\Phi_0}4,
 \quad Z=\alpha\Psi_0-\Phi_0(c+\beta h_0).
$$

Here $W\ge5/6$ follows from $\Phi_0\ge2$, $h_0\ge1/6$ for $m\ge9$ and $\Phi_0\ge2+1/8$, $h_0=3/17$ for $m=8$. Expansion gives

$$
 Z-\frac1{30}=
 \frac{4m^6+14m^5-100m^4-583m^3-150m^2+455m+200}
 {60m^2(m-1)^2(2m+1)(4m+5)}>0,
$$

since $100+583/m+150/m^2<4m^2$. Thus the difference exceeds $1/30-53k/120+26k^2/15$, whose minimum is $173/33280>0$. Both endpoints give a contradiction, hence so does every $h$ in between.
