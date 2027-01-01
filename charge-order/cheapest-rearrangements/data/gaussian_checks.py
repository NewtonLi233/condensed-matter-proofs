"""Independent rational checks of scalar Gaussian integrals. Python 3, stdlib."""
from fractions import Fraction as Q
from math import isqrt, factorial
from decimal import Decimal, localcontext


def add(*xs):
    return tuple(sum(row) for row in zip(*xs))


def times(c, p):
    return tuple(sorted([p[0]*c, p[1]*c]))


def mul(p, q):
    xs = [a*b for a in p for b in q]
    return min(xs), max(xs)


def inv(p):
    assert p[0] > 0
    return 1/p[1], 1/p[0]


def scalar(x):
    return Q(x), Q(x)


def root1(x):
    assert x > 0
    B = 10**35
    j = isqrt(x.numerator * B**2 // x.denominator)
    return Q(j, B), Q(j+1, B)


def sqrt(p):
    return root1(p[0])[0], root1(p[1])[1]


def arctan_inv(k):
    n = 60
    s = sum(Q((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(n))
    return s, s + Q(1, (2*n+1)*k**(2*n+1))


# Machin formula and alternating arctangent series
pi = add(times(16, arctan_inv(5)), times(-4, arctan_inv(239)))
cut = Q(3,5)
prefactor = times(2, sqrt(times(cut, inv(pi))))


def low(k):
    # Taylor sum around t=0. Lagrange remainder bounded by next term
    # since all derivatives of exp(-x) have modulus <= 1 on [0,infty).
    n = 84
    f = sum((-k*cut)**j / (factorial(j)*(2*j+1)) for j in range(n))
    radius = (k*cut)**n / (factorial(n)*(2*n+1))
    return mul(prefactor, (f-radius, f+radius))


def high(k):
    return add(inv(sqrt(scalar(k))), times(-1, low(k)))


def lin(coeff, fn):
    return add(*(times(c, fn(k)) for k,c in coeff.items()))


def show(tag, val, lower, upper):
    assert Q(lower) < val[0] <= val[1] < Q(upper)
    with localcontext() as ctx:
        ctx.prec = 18
        print(tag, str(Decimal(val[0].numerator)/Decimal(val[0].denominator)),
              'certified in', (lower,upper))


def check():
    if not __debug__:
        raise RuntimeError("Do not use Python -O")
    show('W3-2W4', lin({3:1,4:-2}, high), '0.004899', '0.004900')
    show('universal width ratio', lin({1:3,3:-15,4:12,9:-30,12:-30,21:-150},high), '0.47889','0.47890')
    v_lo=lin({0:Q(197,100), 1:-5, 3:6, 4:-3},low)
    v_hi=lin({1:1,3:-6,4:3,7:12,9:-12,12:-12,21:-48},high)
    show('V lower function', add(v_lo,v_hi), '0.023399', '0.023400')
    g4_lo=times(-cut/3,prefactor)
    g4_hi=lin({1:2,3:-14,4:13,7:-6,9:-34,12:-49,21:-200},high)
    show('4*kappa-D1 lower function',add(g4_lo,g4_hi),'0.067671','0.067672')
    show('2U-V',lin({1:1,3:-4,4:3},lambda k:inv(sqrt(scalar(k)))),'0.190598','0.190600')
    # Elementary inequalities for the reciprocal-space tail at t = 3/5.
    assert 4*pi[0]**2/(9*cut)>Q(73,10)
    assert sum(Q(73,10)**j/factorial(j) for j in range(20))>1400
    assert 2*pi[1]/(sqrt(scalar(3))[0]*cut)<Q(61,10)
    r=Q(1,1400)
    assert Q(61,10)*(3*r + 36*r**4*(4-3*r)/(1-r)**2) < Q(15,1000)
    # Geometric tails for the real-space shell truncations.
    x=Q(11,20)
    assert 1/sum(cut**j/factorial(j) for j in range(6)) < x
    assert 1/(sum(cut**j/factorial(j) for j in range(6))+
              cut**6/factorial(6)/(1-cut/7)) > Q(27,50)
    assert 2+x**6+x**15*(4-3*x)/(1-x)**2 < 4
    assert 6+3*x**6+x**15*(16-23*x+9*x*x)/(1-x)**3 < 10
    assert 2*x+x**4+x**7*(5-4*x)/(1-x)**2 < 5
    def v(t):return 1-6*t**2+3*t**3+12*t**6-12*t**8-12*t**11-48*t**20
    def g(t):return 2-14*t**2+13*t**3-6*t**6-34*t**8-49*t**11-200*t**20
    assert 1-5*x*x+4*x**3-10*x**8-10*x**11-50*x**20 > 0
    assert -12+9*x+72*x**4 < 0 and -28+39*x < 0
    assert v(Q(27,50)) < 0 and g(Q(27,50)) < 0
    assert Q(197,100)-5*Q(27,50)+6*Q(27,50)**3-3*Q(27,50)**4<0
    print('All sign and tail checks passed.')


if __name__ == "__main__":
    check()


