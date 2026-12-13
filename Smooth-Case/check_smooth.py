"""Exact algebra checks for the candidate threefold argument.

Python 3.9+ with no third-party packages. Run with python3 check_smooth.py.
This checks polynomial identities and numerical constants only. There is no
assertion here about existence, convergence, regularity, or applicability.
The numbering in comments follows the initial 33-chapter manuscript.
"""
from fractions import Fraction as F
from math import factorial
from itertools import product


class Poly:
    """Sparse polynomial over Q. A key is a sorted tuple of variables."""
    def __init__(self, coefficients):
        self.c = {k: F(v) for k, v in coefficients.items() if v}

    @staticmethod
    def of(v):
        return v if isinstance(v, Poly) else Poly({(): v})

    def __add__(self, other):
        c = self.c.copy()
        for k, v in Poly.of(other).c.items():
            c[k] = c.get(k, 0) + v
        return Poly(c)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.c.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        c = {}
        for a, u in self.c.items():
            for b, v in Poly.of(other).c.items():
                k = tuple(sorted(a + b))
                c[k] = c.get(k, 0) + u * v
        return Poly(c)

    __rmul__ = __mul__

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError(n)
        out = Poly.of(1)
        for _ in range(n):
            out = out * self
        return out

    def subs(self, values):
        out = Poly.of(0)
        for names, c in self.c.items():
            term = Poly.of(c)
            for name in names:
                term *= values.get(name, var(name))
            out += term
        return out


def var(name):
    return Poly({(name,): 1})


def symbols(names):
    return [var(q) for q in names.split()]


def triangle(f):
    """Integrate in x,y on x>=0, y>=0, x+y<=1, holding other variables fixed."""
    out = Poly.of(0)
    for names, c in f.c.items():
        a, b = names.count("x"), names.count("y")
        v = F(factorial(a)*factorial(b), factorial(a+b+2))
        out += Poly({tuple(t for t in names if t not in ("x", "y")): c*v})
    return out


def dot(u, v):
    if len(u) != len(v):
        raise ValueError("incompatible vectors")
    return sum(x*y for x, y in zip(u, v))


def norm2(u):
    return dot(u, u)


def plus(u, v):
    return [x+y for x, y in zip(u, v)]


def times(s, u):
    return [s*x for x in u]


def J(u):
    return [-u[1], u[0]]


def hs(A):
    return sum(norm2(row) for row in A)


def mv(A, u):
    return [dot(row, u) for row in A]


checks = []


def check(name, lhs, rhs=0):
    diff = Poly.of(lhs) - rhs
    if diff.c:
        raise ArithmeticError((name, diff.c))
    checks.append(name)


# Chapters 3 and 4. Projective bundle pushforward. For rank 3 with c1=0
# the pushforwards of xi^2, xi^3, xi^4, xi^5 are 1, 0, -c2, c3.
a, c, e, d, x, y, q, u = symbols("a c e d x y q u")
from math import comb
check("D^5", sum(comb(5, i)*a**(5-i)*s for i, s in
                 enumerate([0, 0, 1, 0, -c, e])), 10*a**3 - 5*c*a + e)
check("D^4 P", sum(comb(4, i)*a**(4-i)*s for i, s in
                   enumerate([0, 0, 1, 0, -c])), 6*a**2-c)
check("surface bound with a=81/20", 6*F(81,20)**2, F(19683,200))
if not 4 < F(81,20) < 5 or not 6*F(81,20)**2 < 100:
    raise ArithmeticError("surface twist")
check("weighted quotient coefficient", F(120, 3*4*16**2), F(5,128))
check("pi_*(q xi+u P)^5 exponent at c=e=0", 2-3*F(3,4), F(-1,4))
check("sixfold exponent", 2-3*F(3,4)+1, F(3,4))
check("elevenfold exponent", 5-6*F(3,4), F(1,2))
check("ordinary line thickening", 120*triangle(x*y*(2-d-x-3*y)), 2-5*d)
check("rank one tensor constant on angle space", 2*F(1,3)**2+F(2,3)**2, F(2,3))

# Let p be the position and w its Hodge-unit derivative. In the basis p,w
# the four polar values are 1, 0, -1, ell. Check the acceleration and
# then the derivative of w^3.
l, b = symbols("ell b")
vec, tangent = (1,0), (0,1)


def cubic(v, w, z):
    return sum(xi*yj*zk*[1, 0, -1, l][i+j+k]
               for (i,xi),(j,yj),(k,zk) in product(enumerate(v),enumerate(w),enumerate(z)))


acc = (2, F(1,2)*l)
check("derivative of p^2 w", 2*cubic(vec,tangent,tangent)+cubic(vec,vec,acc))
check("derivative of p w^2", l+2*cubic(vec,tangent,acc))
check("derivative of w^3", 3*cubic(tangent,tangent,acc), F(3,2)*(l**2-4))
# For one Wilson label, beta(w)=-b. This assumes the two wall identities.
check("jump of tangent cubic", -(-b)**3, b**3)
check("jump of Chern slope", 2*(-b), -2*b)
# Chapter 5. Projective speeds and the cubic polarization bound.
R, S = symbols("R S")
check("R equation", dot(acc, (1,R))-R**2, 2+F(1,2)*l*R-R**2)
check("S equation", -dot(acc, (1,-S))+S**2, -2+F(1,2)*l*S+S**2)
h = var("root3")
v = (F(1,2)*x+F(1,2)*h*y)**3 + (F(1,2)*x-F(1,2)*h*y)**3
# The evaluation below removes h^2 using h^2=3.
reduced = Poly.of(0)
for names, coeff in v.c.items():
    m = names.count("root3")
    if m % 2:
        raise ArithmeticError("odd term in square root")
    reduced += Poly({tuple(t for t in names if t!="root3"):coeff*3**(m//2)})
check("polarization", reduced, F(1,4)*x**3+F(9,4)*x*y**2)
check("transverse norm factor", (4+F(1,2))*F(4,9), 2)

# Chapter 16. Compare the surviving terms in the one-form Bochner estimate.
eta, v, Q, r2 = symbols("eta v q R2")
a0 = symbols("a0 a1 a2 a3")
g = symbols("g0 g1 g2 g3")
lhs = norm2(g)+v**2+eta**2*(r2+3*norm2(a0)+Q**2)
rhs = norm2(plus(g,times(-eta,a0))) + (v-eta*Q)**2
check("five-dimensional Bochner difference", lhs-rhs,
      eta**2*(r2+2*norm2(a0))+2*eta*(dot(g,a0)+Q*v))

# Chapter 21. Rank-one symmetric vertical bracket, n=(b,t,0).
# Reduce modulo t^2=1-b^2 after expansion.
def unit_relation(f):
    out = Poly.of(0)
    for names, coeff in Poly.of(f).c.items():
        power = names.count("t")
        out += Poly({tuple(z for z in names if z!="t"):coeff})*t**(power%2)*(1-b**2)**(power//2)
    return out


t, k, z = symbols("t k hz")
theta = b**2
n = [b,t,0]
T = 2*k*theta
H = [[z-T, -2*k*b*t, 0], [-2*k*b*t, k*(2*theta-1), 0], [0,0,k]]
A = [[T,-H[0][1],-H[0][2]],[-H[0][1],H[2][2]+k-T,-H[1][2]],
     [-H[0][2],-H[1][2],H[1][1]+k-T]]
check("bracket shape", unit_relation(sum((A[i][j]-2*k*n[i]*n[j])**2
                                          for i,j in product(range(3),repeat=2))))
check("vertical Hessian", unit_relation(hs(H)), z**2-2*z*T+2*k*T+2*k**2)
check("primitive length derivative", unit_relation(dot(n,mv(H,n))),theta*(z-k)-k)
check("axis derivative", unit_relation(mv(H,n)[0]-b*dot(n,mv(H,n))),b*(1-theta)*(z-k))
check("vertical squares", unit_relation(2*(z-k)**2+hs(H)-(2*k-z)**2),
      2*(1-F(1,2)*theta)*z**2+4*theta*(k-z*F(1,2))**2)

# Chapter 23. Determinant of [n,B],[n,C] on span(B,C).
D,E,N = symbols("D E N")
check("surface bracket determinant", (t*D)*(-t*D)-(N+t*E)*(-N+t*E),
      N**2-t**2*(D**2+E**2))

# Chapters 26 and 29. Normalized projection contraction for all ranks.
for m in (1,2,3):
    check("trace-free projection for m=%s"%m,
          m*(1-F(m,3))**2+(3-m)*F(m,3)**2, F(m*(3-m),3))

# Chapter 30. The normal blocks, mixed square and final contraction.
a = symbols("a0 a1")
p = symbols("p0 p1")
P = symbols("P0 P1")
beta = symbols("b0 b1")
D = symbols("D0 D1")
q,L,sigma = symbols("q L sigma")


def block(V):
    ax, px, jpx, rx, jrx = [dot(Z,V) for Z in (a,p,J(p),P,J(P))]
    return [[ax,px,jpx],[px,rx,jrx],[jpx,jrx,-rx]]


def K(V):
    return [row[1:] for row in block(V)[1:]]


def Bnorm(V):
    # Horizontal action of B_nu, B_B, B_C on the plane.
    return q**2*norm2(V)+dot(J(a),V)**2+dot(J(p),V)**2+dot(p,V)**2


check("mixed block sum", Bnorm(beta),
      (q**2+norm2(p))*norm2(beta)+dot(J(a),beta)**2)
check("linear estimate pairing",
      dot(plus(times(q,beta), times(-sigma,a)),beta)+sigma*(dot(a,beta)+q*sigma),
      q*(norm2(beta)+sigma**2))
check("norm of K", hs(K(beta)), 2*norm2(P)*norm2(beta))
intrinsic = F(1,2)*L**2+q**2*norm2(beta)+norm2(plus(D,times(q,beta)))+dot(a,beta)**2
remainder = intrinsic + hs(block(beta)) + 2*Bnorm(beta) - norm2(D) - F(1,2)*L**2
check("projected Hodge inequality terms", remainder,
      2*q*dot(D,beta)+(4*q**2+2*norm2(a)+4*norm2(p)+2*norm2(P))*norm2(beta))
Lt = L+2*dot(a,beta)
mixed = dot(D,plus(D,times(2*q,beta)))
defect = L*Lt+mixed-F(1,2)*Lt**2-F(1,2)*L**2+remainder
check("completed mixed square", defect,
      norm2(plus(D,times(2*q,beta))) + 2*dot(J(a),beta)**2 +
      (4*norm2(p)+2*norm2(P))*norm2(beta))
Y = symbols("y0 y1")
real = [[1,0],[0,1]]
def rev(X):
    return [X[0],-X[1]]
check("trace-free derivative cancellation",
      sum(dot(mv(K(X),rev(Y)),rev(X)) for X in real))
check("connection contribution", -sum(dot(J(a),X)*dot(J(Y),X) for X in real), -dot(a,Y))
check("ordinary two-form normalization", F(9,6), F(3,2))

# Exterior algebra checks of the five-dimensional Hodge identity.
# Slots are in the order xi, e, Ie, f, If.  Test all trace-free symmetric
# Hessians at once by using algebraically independent entries.
from itertools import combinations


def sign(order):
    return (-1)**sum(order[i]>order[j] for i, j in combinations(range(len(order)),2))


def alternating_d(m):
    # m[i][j] = (nabla_i alpha)_j
    return {(i,j): m[i][j]-m[j][i] for i,j in combinations(range(len(m)),2)}


def wedge(a,b):
    out = {}
    for I, u in a.items():
        for M, v in b.items():
            if set(I).intersection(M):
                continue
            key = tuple(sorted(I+M))
            out[key] = out.get(key,0)+sign(I+M)*u*v
    return out


def star(d,a):
    out = {}
    for I,v in a.items():
        M = tuple(i for i in range(d) if i not in I)
        out[M] = sign(I+M)*v
    return out


def one_form(components):
    return {(i,):x for i,x in enumerate(components)}


def symmatrix(d, name):
    return [[var("%s%d%d"%(name,min(i,j),max(i,j))) for j in range(d)] for i in range(d)]


def formcheck(name,*vals):
    keys = set().union(*(x.keys() for x in vals))
    check(name, sum(Poly.of(sum(x.get(I,0) for x in vals))**2 for I in keys))


H5 = symmatrix(5,"H")
H5[0][0] = -sum(H5[i][i] for i in range(1,5))
dphi = one_form(H5[0])
ell = {(0,):1}
omega = {(1,2):1,(3,4):1}
Imat = [[0]+J(row[1:3])+J(row[3:5]) for row in H5]
dal = alternating_d(Imat)
check("codifferential of I df",sum(Imat[i][i] for i in range(5)))
formcheck("star of d(I df) in dimension five",star(5,dal),wedge(ell,dal),wedge(dphi,omega))

# Chapter 21. Check the full su(3) matrix relations before imposing
# the restriction to rank at most one. Order e,Je,xi,nu,B,C, with J nu=xi.
def suJ(u):
    return J(u[:2])+[u[3],-u[2]]+J(u[4:])


def basis(dim):
    return [[int(j==i) for j in range(dim)] for i in range(dim)]


def transpose(M):
    return [list(v) for v in zip(*M)]


def vectorcheck(name, pairs):
    check(name,sum(norm2(plus(u,times(-1,v))) for u,v in pairs))


t3 = symmatrix(3,'t')
dn = var('dn')
H3 = [[a, p, J(p)],[p,P,J(P)],[J(p),J(P),times(-1,P)]]
d3 = [dn,t3[0][1],t3[0][2]]
mats = []
for i in range(3):
    d0 = d3[i]
    tx,ty,tz = t3[i]
    horiz = times(-1,J(H3[i][0]))
    horizontal = []
    for j,X in enumerate(basis(2)):
        horizontal.append(times(tx-d0, J(X))+[-horiz[j]]+
                          [dot(X,H3[i][k]) for k in range(3)])
    horizontal.append(horiz+[0]+t3[i])
    vert = [[0,tz,-ty],[-tz,0,d0],[ty,-d0,0]]
    vertical = [times(-1,H3[i][j])+[-t3[i][j]]+vert[j] for j in range(3)]
    mats.append(horizontal+vertical)  # list the images S_a e_j
vectorcheck("skew operators in dimension six",((row,times(-1,col)) for M in mats
                                                   for row,col in zip(M,transpose(M))))
vectorcheck("commutation with J",((suJ(M[i]),mv(transpose(M),suJ(X))) for M in mats
                                   for i,X in enumerate(basis(6))))
check("zero complex trace",sum(sum(dot(row,suJ(X)) for row,X in zip(M,basis(6)))**2
                               for M in mats))
check("unimodular normal bracket",sum(sum(mats[j][3+i][3+j] for j in range(3))**2
                                         for i in range(3)))
T3 = t3[1][1]+t3[2][2]
A3 = [[T3,-t3[0][1],-t3[0][2]],[-t3[0][1],t3[2][2]+dn,-t3[1][2]],
      [-t3[0][2],-t3[1][2],t3[1][1]+dn]]
vectorcheck("vertical bracket columns",((plus(mats[i][j+3],times(-1,mats[j][i+3])),[0,0,0]+A3[k])
                                         for i,j,k in ((1,2,0),(2,0,1),(0,1,2))))
# Chapter 30. Differentiate the projected fields starting from a symmetric
# three-dimensional Hessian. Extend the quarter-turn by zero along the axis.
Hf = symmatrix(3,'g')
xi = [0,0,1]
xiD = [[-q,0,0],[0,-q,0],a+[0]]
T0 = beta+[sigma]
dsigma = [Hf[i][2]+dot(xiD[i],T0) for i in range(3)]
dbeta = [plus(plus(Hf[i],times(-dsigma[i],xi)),times(-sigma,xiD[i])) for i in range(3)]
dJbeta = [J(dbeta[i][:2])+[-dot(xiD[i][:2],J(beta))] for i in range(3)]
sL = sum(dbeta[i][i] for i in range(3))+dot(a,beta)
sLt = sL+2*dot(a,beta)
sZ = dsigma[2]+(k-q)*sigma
sD = plus(dsigma[:2],times(-sigma,a))
check("split measured divergence",sL+sZ,
      sum(Hf[i][i] for i in range(3))+dot(a,beta)+(q+k)*sigma)
vectorcheck("mixed Hessian symmetry",[(sD,plus(dbeta[2][:2],times(-q,beta)))])
check("projected exterior derivative",norm2(alternating_d(dbeta).values()),norm2(sD))
first = one_form(plus(dsigma,times(-sigma,a+[q-k])))
logwl = times(2,a+[q])
second = alternating_d([plus(row,times(logwl[i],J(beta)+[0])) for i,row in enumerate(dJbeta)])
check("weighted exact three-form",wedge(first,second)[0,1,2],
      sZ*sLt-dot(sD,plus(sD,times(2*q,beta))))

# Characteristic p. Finite instances of the truncated rank identities
# and of the exponent average in the determinant. No geometry of the
# reductions, uniform constants, or asymptotics are tested here.
for prime in (2,3,5,7,11):
    ranks = {}
    for rank in (2,3,5):
        row = [1]
        for step in range(rank):
            nxt = [0]*(len(row)+prime-1)
            for j,mult in enumerate(row):
                for extra in range(prime):
                    nxt[j+extra] += mult
            row = nxt
        ranks[rank] = row
    check("truncated flag convolution for p=%d"%prime,
          sum(Poly({("x",)*i:v}) for i,v in enumerate(ranks[2]))*
          sum(Poly({("x",)*i:v}) for i,v in enumerate(ranks[3])),
          sum(Poly({("x",)*i:v}) for i,v in enumerate(ranks[5])))
    check("mean exponent per variable for p=%d"%prime,
          F(sum(i*m for i,m in enumerate(ranks[5])),5*prime**5), F(prime-1,2))
    check("complementary ranks for p=%d"%prime,
          sum((n-(min(j,2*prime-2-j)+1))**2 for j,n in enumerate(ranks[2])))


# New checks for the smooth-case revision. The checks that precede this
# block retain the chapter numbers of the 33-chapter reference manuscript.

# Chapter 1. Evaluate the polarized jump in the cubic at the destination.
betaP, betaE, h = symbols("betaP betaE h")
delta = -(betaP + h*betaE)**3
check("destination and second variation under a flop", delta,
      -betaP**3 - 3*h*betaP**2*betaE - 3*h**2*betaP*betaE**2 - h**3*betaE**3)
# On a null direction of the Hodge form, both lower-order coefficients vanish.
cube, mixed1, mixed2 = symbols("cube mixed1 mixed2")
taylor = 1 + 3*h*mixed1 + 3*h**2*mixed2 + h**3*cube
check("opposite evaluations at a null direction",
      (taylor + taylor.subs({"h": -h})).subs({"mixed1":0,"mixed2":0}), 2)

# Chapter 5. Weight exponents and loss in one correction step.
def positive(label, c):
    if c <= 0:
        raise ArithmeticError(label)
    checks.append(label)

b0 = 1024
p0 = b0 + 4
positive("normal term absorbs the adjoint change", F(p0,8) - 2*(p0-b0)**2)
check("power gained at the cutoff strip", p0-b0-2, 2)
check("weighted dual pairing", F((b0-3)+(p0-1),2), b0)
check("order of squared weighted adjoint", 2 + (2-1), 3)
# tau = 1/(20(b0+N+20)). Cost, including one derivative, is
# (b0+3+N+2)*tau/2, strictly below 1/40 for every N>=4.
Nd = var("Nd")
check("uniform numerator margin for one derivative",
      (b0+Nd+20)-(b0+3+Nd+2), 15)
positive("strict margin in the residual exponent", F(3,2)-F(1,40)-F(4,3))
positive("strict margin for the scalar and its gradient", F(1,2)-F(1,40)-F(1,3))
positive("positive power after cutting off each increment",
         F(1,3)-F(1,20*(b0+4+20)))
# The scalar Hessian has trace n in real dimension 2n.
Nh, Hsq = symbols("Nh Hsq")
check("squared distance potential Bochner constant",
      Hsq-Nh+2*Nh*F(1,4), Hsq-F(1,2)*Nh)

# Chapter 18. Test the two halves of the commutator against Euclidean
# Fourier modes k (output), l (input), V=v exp(i(k-l).x). Omit a factor i.
# A=k.k, B=l.l, C=k.l, X=k.v, Y=l.v. For the time factor
# E=exp(-(t-u)A-uB), E'=(A-B)E. No division by A-B is required.
ak, bl, ckl, xk, yl, e0, em, et = symbols("ak bl ckl xk yl e0 em et")
dmode = xk-yl
shear = (ckl-bl)*xk + (ak-ckl)*yl
base = shear - dmode*ckl
check("commutator before midpoint", base + dmode*ak, (ak-bl)*xk)
check("commutator after midpoint", base + dmode*bl, (ak-bl)*yl)
check("both boundary terms and time integrals",
      dmode*(e0-em)+xk*(em-e0)+yl*(et-em), yl*(et-e0))
check("equal-frequency eigenvalues have zero commutator coefficient",
      (yl*(et-e0)).subs({"et":e0}))
check("Euclidean normalized quadratic moment",
      -10*F(-1,2*(2*2+1)), 1)
# At a change of heat slot, any preceding probe can be moved onto a
# blank kernel. The start and end slots at the marked point are blank.
for length in range(2,100):
    signed = [False]+[x for _ in range(length) for x in (True,False)]
    for j in range(len(signed)):
        occupied = signed[:]
        if occupied[j]:
            if j == 0 or occupied[j-1]:
                raise ArithmeticError("probe collision")
            occupied[j-1], occupied[j] = True,False
        if occupied[j] or sum(occupied)!=length or signed[0] or signed[-1]:
            raise ArithmeticError("missing probe")
checks.append("separated derivatives for moment orders 2 through 99")

# Chapter 19. Differentiate u^{-1}, u=l^2, at the lower bound
# Delta u >= 8 |dl|^2. Multiply by l^4 and use |d u|^2=4l^2|dl|^2.
grad2, excess = symbols("grad2 excess")
check("inverse chain rule and cylinder threshold",
      -(8*grad2+excess) + 2*4*grad2, -excess)
sid, coeff = symbols("sid coeff")
check("excess of normal over skew squared norm",
      2*sid*coeff**2-2*sid**2*coeff**2, 2*sid*(1-sid)*coeff**2)

if __name__ == "__main__":
    for i, name in enumerate(checks,1):
        print("%2d  %s" % (i,name))
    print("%s exact checks passed. No geometric or analytic hypotheses were tested." % len(checks))
