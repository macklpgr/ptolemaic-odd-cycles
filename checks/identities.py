"""Algebra checks and a direct expansion of the polynomial in Section 5. Requires SymPy."""
import sympy as S

R = S.Rational
m, G, H, p, b, X, h, k, u, w, t, y = S.symbols('m G H p b X h k u w t y')
x = 1/m
gamma = 1-x
ell = (1+x)/gamma
n = 2*m+1
K = (m-1)*(2*m+3)**2/(4*(m+1))
c = x*(1+x)/(4+5*x)
h0 = (1+x)/(3*(2+x))
a = gamma*h
P = 1+(p-b)/2
T = 2-P
d = P-p


def same(left, right):
    difference = S.cancel(left-right)
    if difference != 0:
        raise ArithmeticError(difference)


def objective_change(shift):
    # Normalised probabilities give masses (1,1,m+1-shift,m+shift)/(2m+3).
    A, B = m+1-shift, m+shift
    Q = 4*(A**2*a + B**2*y + A*B*X +
           A*(P-G/m) + B*(T-H/(m-1)) + d)/(2*m+3)**2
    total = m**2*a + (m-1)**2*y + m*(m-1)*X + m*P-G + (m-1)*T-H + d
    return (m+1)*(K*Q - (total-2))


def audit():
    same(2/(1-4*K/n**2), m*(m+1)-(m**2-1)/(4*m+5))
    raw_u = (m+1)*a-(m-1)*y
    same((m**2*a-(m-1)**2*y)/(m-1), raw_u+x*h)
    same(objective_change(0), G*(m+1)/m+H+2*b-raw_u)
    same(objective_change(w)-objective_change(0),
         (m-1)*w*(X+2*y-2*raw_u-p+b+G/m-H/(m-1)-w*(X-a-y)))
    same((m-1)*ell*h, (m+1)*h)
    same(d+m*P+(m-1)*T, 2*m-b)
    same((1-b/2-h)*(T-2*t)+(P-p*h)*t,
         d*(1-t-h*(1-2*t))+b*P/2-b*h*(1-t))

    y0 = (1+x)*h-x*u/gamma
    eta = c+h+gamma*y0
    same(eta, c+(2-x*x)*h-x*u)
    D = 2+x*ell+x*ell*h*(1+1/gamma)
    E = 1-c+x*(2+x)*h-ell*h*(1-c-(4-x*x)*h)
    same((1-eta)+2*y0-2*u-ell*h*(1-eta-a-y0), E-D*u)
    same((1+x-2*h)*u - c-(1-x-x*x+2*x*h)*h,
         u+x*h+h*(1-2*(u+x*h))-eta)

    # The hand proof in direct.md.
    A, B = R(3, 4)+x, 2-x-x*x
    Z = (A*E-D*(c+B*h)).subs(h, h0)
    same(Z-R(1, 30), (4*m**6+14*m**5-100*m**4-583*m**3-150*m**2+455*m+200)/
         (60*m**2*(m-1)**2*(2*m+1)*(4*m+5)))
    minimum = R(1, 30)-R(53, 120)**2/(4*R(26, 15))
    same(minimum, R(173, 33280))
    for s, expected in [(R(2, 5), R(4250611, 4365900)), (1, R(32096, 33075))]:
        same((2+R(8, 63)+R(8, 49)/s)/(31-28*s) + R(8, 63)
             + R(2, 7)*(1-s)/s + R(43, 100)-R(7, 20)*s, expected)

    # Five-label extension and the three-site optimum.
    same((E-D*u-k+b).subs({m: 2, h: t/2, u: 3*t/4, k: R(1, 2)-4*b/(3*t)}),
         (117*t**2-346*t+40)/104+(1+4/(3*t))*b)
    mass, single = (m+1)/(2*m+3), 1/(2*m+3)
    optimal = 4*(n*mass*(1-mass)+single*(1-single)/2)
    same(optimal, 4*(m+1)**2/(2*m+3))
    same(K*optimal, m*m*n+2*m*(m+1)-n-2*(m+1))
    # Directly expand and compare all coefficients to the interpolation check.
    from coefficients import coefficients
    q, r, z = S.symbols("q r z")
    s = r/(1+r)
    k0 = gamma*s
    M = (m+1)*h
    weight = (R(1, 3)-x)*s
    f = R(1, 4)+k0/2
    J = 1+x-2*h-f*(1-weight*s)
    Z = c+(1-x-x*x+2*x*h)*h-f*(1-weight)*M*k0
    F = J*(E-k0-M*k0/2)-(D-R(1, 2))*Z
    multiplier = 216*m**4*(m-1)**2*(2*m+1)**3*(4*m+5)*(1+r)**7*(1+z)**3
    num, den = S.fraction(S.together(F.subs(h, h0*z/(1+z))))
    scale = S.cancel(multiplier/den)
    polynomial = S.Poly(num*scale, m, r, z, domain=S.ZZ).as_expr()
    expanded = S.Poly(polynomial.subs(m, q+3), q, r, z, domain=S.ZZ)
    expected = {i: c for i, c in coefficients().items() if c}
    if expanded.as_dict() != expected:
        raise ArithmeticError("direct expansion and interpolation differ")
    print("Symbolic identities and all polynomial coefficients agree.")


if __name__ == '__main__':
    audit()
