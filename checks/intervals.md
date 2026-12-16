# Independent interval check for seventeen or more labels

The proof in [Section 5](../paper/main.pdf#page=5) uses a polynomial in three variables for every $m\ge3$. [This optional calculation](sharp_check.py) verifies the exclusion of a nonconstant block for $m\ge8$ using weaker inequalities and closed rational intervals. It does not use the coefficient table.

Keep the paper's notation, in particular $h>0$ and $u>0$, and put

$$
 \rho=1-x^2,\quad q=(1+x)^{-1},\quad
 r=1-2b/u,\quad \bar t=u/\rho,\quad \eta=1-X_0.
$$

The variables in the interval search are $x,u,y,r$. Recover the others from

$$
 a=\frac{xu+\gamma y}{1+x},\qquad
 h=a/\gamma,\qquad \lambda=(1+x)a/\gamma^2,\qquad
 s=\frac{rxu}{xu+\gamma y}.
$$

Thus $0\le s\le r\le1$, $p\le\gamma s$, $b=(1-r)u/2$ and $d=1-(p+b)/2$. The identity $t=\bar t+y/(m+1)$ gives $t\ge\bar t$. Also

$$
 \eta=c+h+\gamma y=c+xu/\rho+(q+\gamma)y,
 \qquad c=\frac{x(1+x)}{4+5x}.
$$

## Necessary inequalities

The block average and the short path give

$$
 a\le\frac{\rho}{3(2+x)},\qquad 2\bar t\le T\le1+b/2.
$$

In (5) of the paper put $X=1-\eta$ and drop $+b$ from the left. This gives

$$
 1-\eta+2y\le 2u+\gamma s+\lambda(1-\eta-a-y).
$$

In the Ptolemy average before (7) use $\bar t$ in place of $t$, $L+R\le P$ and $L\le1-b/2-(h-p/2)_+$. They are weaker than the bounds used there. The resulting upper bound on $X$, compared with $X\ge 1-\eta$, gives

$$
 \eta\ge\bar t-\frac b2\left(1+\frac p d\right)
           +(h-p/2)_+\left(1-\frac{2\bar t-b}{d}\right).
$$

Here $0\le 2\bar t-b\le d$ by $u\ge 2b$ and $T\ge2\bar t$.

## When $2/5\le s\le1$

We have $y\le xu(1-s)/(\gamma s)$, $\lambda\le xu/(\gamma^2s)$ and $q+\gamma\le2$. The transfer inequality therefore implies

$$
 x-c+\gamma(1-s)\le(2+x/\rho+x/(\gamma^2s))u.
$$

Use $c\le x/4$, $x\le1/8$ and $\gamma/x\ge7$ to bound $c/u$. Divide the Ptolemy bound by $u$, omit the final nonnegative product and use $b\le(1-s)u/2$, $u\le4/7$, $p\le s$. This yields

$$
 1\le
 \frac{2+8/63+8/(49s)}{3+28(1-s)}+\frac8{63}
 +\frac{2(1-s)}{7s}
 +\frac{1-s}{4}\left(1+\frac{s}{1-s/2-(1-s)/7}\right).
$$

For each $[j/20,(j+1)/20]$, $8\le j<20$, bound positive numerator factors from above and denominators from below term by term. The largest upper bound is $43762091/46252080<1$.

## When $0\le s\le2/5$

By (2) of the paper and $u>0$, we have $y<(1+x)h\le(9/8)(3/17)<1/4$. Start with the box

$$
 [0,1/8]\times[0,4/7]\times[0,1/4]\times[0,1].
$$

Bound $a$ by endpoint arithmetic and intersect with the block average. Bound $s$ from above by monotonicity in $r,xu,\gamma y$ and by $2/5$. For the transfer use $1-\eta+2y=1-xu/\rho+(2-q-\gamma)y-c$. For Ptolemy bound $p$ from above by the upper bound for $\gamma s$, $d$ from below and the final factor from below by at least zero.

Discard only boxes violating a necessary inequality strictly. Otherwise bisect the widest coordinate after multiplying widths by $(6,5,10,1)$, breaking ties by coordinate order. Both children contain the midpoint. The search finishes at maximum depth 22 with 1,546 leaves. Of these, 215 violate the block average, 485 the transfer and 846 Ptolemy. An unresolved box raises an exception.
