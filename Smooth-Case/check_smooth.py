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

# Chapter 2, ordinary jets. Check the exact jet ranks and determinant
# exponents by two enumerations, allowing dimensions beyond the application.
for n in range(1,11):
    d = 2*n+1
    for nk in range(1,21):
        m = (n+1)*nk
        Rjet = comb(m+d,d)
        jet_ranks = [comb(j+d-1,d-1) for j in range(m+1)]
        Cjet = sum(j*h for j,h in enumerate(jet_ranks))//d
        if sum(jet_ranks)!=Rjet or Cjet!=comb(m+d,d+1) or 2*Cjet!=Rjet*nk:
            raise ArithmeticError(("jet determinant",n,nk))
        count = sum((m+nk-i)*comb(i+n-1,n-1) for i in range(m+nk))
        if count != comb(m+nk+n,n+1):
            raise ArithmeticError(("thickening count",n,nk))
checks.append("jet ranks and canonical shift for 200 size and dimension pairs")
checks.append("conormal ranks on 200 diagonal thickenings")
check("relative cotangent convolution for i=0 through 100",
    sum((sum(comb(i-h+2,2)*(h+1) for h in range(i+1))-comb(i+4,4))**2
        for i in range(101)))
qv, cv, rv, b1v = symbols("qv cv rv b1v")
b2v = rv*qv-2*cv-b1v
check("sum of two coefficient weights after the canonical correction",
      (b1v+cv)+(b2v+cv),rv*qv)
check("thickened-section bound for W of dimension 5",
      F(7**6, factorial(6))*F(factorial(11), 6**11)*F(2,3),
      F(7**6 * 8*9*10*11*7*2, 3*6**11))
positive("rank fraction margin in dimension 3",
    F(1,4)-F(5**4,factorial(4))*F(factorial(7),4**7)*F(27,6)*2*F(1,10**5)**3)
positive("uniform margin using exp(1) below 11/4",
    F(1,4)-F(11,4)*F(3,10)**2)
# The fixed-flag coefficient identity uses the full leading constants.
for n in range(2,51):
    c1 = (F((n+2)**(n+1),factorial(n+1))*F(factorial(2*n+1),(n+1)**(2*n+1))
          *F((2*n+8)**n,factorial(n)))
    c2 = comb(2*n+1,n)*F(n+2,n+1)**(n+1)*F(2*n+8,n+1)**n
    if c1!=c2 or c1*F(3,160)**n>=F(1,4):
        raise ArithmeticError(("fixed flag coefficient",n))
checks.append("fixed-flag coefficient and leading bound for dimensions 2 through 50")

# On A^3 with coordinates x,y,z and one fibre parameter z, choose all
# monomials of degree <=m times the same monomial. The jet determinant
# is the corresponding monomial power. Verify it at a nonspecial point by
# evaluating all Taylor coefficients and using a fraction-free determinant.
def bareiss(A):
    work=[row[:] for row in A]
    last,sgn=1,1
    for j in range(len(work)-1):
        pivot=next((h for h in range(j,len(work)) if work[h][j]),None)
        if pivot is None:
            return 0
        if pivot!=j:
            work[j],work[pivot]=work[pivot],work[j]
            sgn*=-1
        v=work[j][j]
        for h in range(j+1,len(work)):
            for l in range(j+1,len(work)):
                w,rem=divmod(v*work[h][l]-work[h][j]*work[j][l],last)
                if rem:
                    raise ArithmeticError("Bareiss division")
                work[h][l]=w
        last=v
    return sgn*work[-1][-1]
for m in (1,2,3,4):
    point=(2,3,5)
    idx=[row for row in product(range(m+1),repeat=3) if sum(row)<=m]
    def jet_entry(r,s):
        value=1
        for h,d0 in enumerate(r):
            e0=s[h]+h+1
            if d0>e0:
                return 0
            value*=comb(e0,d0)*point[h]**(e0-d0)
        return value
    Ajet=[[jet_entry(r,s) for s in idx] for r in idx]
    check("monomial jet determinant through order %d"%m, bareiss(Ajet),
          (point[0]*point[1]**2*point[2]**3)**len(idx))

# Chapter 1. The destination formula gives a lower bound for f'' on
# each of two short intervals. Verify the rational endpoint bounds.
s1,s2=F(1,10),F(1,20)
check("one-sided cubic lower bound",1-3*s1*s1,F(97,100))
check("one-sided slope loss",6*s1,F(3,5))
positive("one-sided speed margin",4-(F(3,5)/(3*F(97,100)))**2-1/F(97,100))
check("one-sided tangent coefficient bound",3/s1,30)
positive("two-sided volume margin",1-3*s2*s2-30*s2**3-F(98,100))
check("two-sided slope loss",6*s2+90*s2**2,F(525,1000))
check("two-sided second derivative loss",6+180*s2,15)
positive("two-sided speed margin",4-(F(525,1000)/(3*F(98,100)))**2-F(15,6)/F(98,100))
positive("tangent radius after removing the radial part",s2-F(1,25)/(1-F(1,25)))

# Concave function on the positive orthant, dual construction for n=3.
# A tangent functional at u=(xyz)^(1/3)=1 has components 1/(3x_i).
# Take z(t)=(1/3-t,1/3,1/3) with 1-3t=r^3. Then m=r, P=(r^-2,r,r).
for i in range(1,99):
    r=F(i,99)
    z=[r**3/3,F(1,3),F(1,3)]
    p=[r**(-2),r,r]
    if p[0]*p[1]*p[2]!=1 or sum(u*v for u,v in zip(p,z))!=r:
        raise ArithmeticError("dual ray normalization")
    if any(z[j]!=r/(3*p[j]) for j in range(3)):
        raise ArithmeticError("dual ray tangent")
    if 3*(F(1,3)-(1-r**3)/3)!=r**3 or p[0]!=r**(-2):
        raise ArithmeticError("dual ray parameter")
checks.append("normalization and tangent of 98 orthant levels")
# A genuine unipotent action on the cone of positive semidefinite forms
# fixes alpha=the (2,2) entry. The top nilpotent coefficient belongs to
# its kernel and gives an integral ray, violating the no-lattice assumption.
a0,b0,d0,t0 = symbols("a0 b0 d0 t0")
aT=a0+2*t0*b0+t0*t0*d0
bT=b0+t0*d0
check("test unipotent orbit preserves determinant",aT*d0-bT*bT,a0*d0-b0*b0)
check("top nilpotent term of the test orbit",
      aT.subs({"t0":2})-2*aT.subs({"t0":1})+a0,2*d0)

# Chapter 23 in the shorter version. A completely general ambient Hessian.
from itertools import permutations
coords=range(6)
symmetric=[[var('S%d%d'%(min(i,j),max(i,j))) for j in coords] for i in coords]
j_sign=(1,-1,-1,1,1,-1)  # e,Je,xi,nu,B,JB with nu=-J xi
jor=lambda i:i ^ 1
real_kahler=[[j_sign[i]*int(jor(i)==j) for j in coords] for i in coords]
jpull=[[j_sign[i]*j_sign[j]*symmetric[jor(i)][jor(j)] for j in coords] for i in coords]
invar=[[(symmetric[i][j]+jpull[i][j])*F(1,2) for j in coords] for i in coords]
anti=[[(symmetric[i][j]-jpull[i][j])*F(1,2) for j in coords] for i in coords]
levi=[[j_sign[i]*symmetric[jor(i)][j]-j_sign[j]*symmetric[i][jor(j)] for j in coords] for i in coords]
trace_S=sum(symmetric[i][i] for i in coords)
check("orthogonal Kahler decomposition",hs(symmetric),hs(invar)+hs(anti))
check("trace of d d^c",sum(dot(a,b) for a,b in zip(levi,real_kahler)),2*trace_S)
check("norm of d d^c",hs(levi),4*hs(invar))
def wedge6(x0,x1,x2):
    w=0
    for p in permutations(coords):
        r=x2[p[4]][p[5]]
        if r:
            s=(-1)**sum(int(p[j]<p[i]) for i in coords for j in range(i+1,6))
            w+=F(s*r,8)*x0[p[0]][p[1]]*x1[p[2]][p[3]]
    return w
# The displayed order uses xi,nu, opposite to the Kahler orientation.
check("signed Kahler volume",wedge6(real_kahler,real_kahler,real_kahler),-6)
check("exact four-form paired with omega",wedge6(levi,levi,real_kahler),
      -(trace_S**2-F(1,2)*hs(levi)))
remaining=2*sum(anti[i][j]**2 for i in coords for j in coords if (i,j) not in ((2,2),(3,3)))
check("sharp anti-invariant entry loss",2*hs(anti)-(symmetric[2][2]-symmetric[3][3])**2,remaining)
Lh,qh,kh,sigh,ab,ph= symbols("Lh qh kh sigh ab ph")
Hnn=ab+(qh-kh)*sigh
lap=Lh-2*qh*sigh+ph+Hnn+2*kh*sigh
check("weighted plane trace",lap+Hnn-ph,Lh+2*ab)
check("energy inequality polarisation",lap**2-(Hnn-ph)**2,2*lap*(Lh+2*ab)-(Lh+2*ab)**2)

# Chapters 15 and 16. On the oriented five-space use 0 for the
# distinguished parallel direction. beta=e1^e2 + e3^e4 in a unitary
# basis for one of the hyperkahler structures on its orthogonal complement.
from itertools import combinations
beta15={(1,2):1,(3,4):1}
def hodge_star_in_5(a):
    out={}
    for inds,val in a.items():
        comp=tuple(k for k in range(5) if k not in inds)
        sign=(-1)**sum(j>k for j in inds for k in comp)
        out[comp]=val*sign
    return out
psi15=hodge_star_in_5(beta15)
if psi15!={(0,1,2):1,(0,3,4):1} or hodge_star_in_5(psi15)!=beta15:
    raise ArithmeticError("five-dimensional parallel star")
checks.append("hyperkahler star and extension by the oriented line")
def alt_value(a,i,j):
    return a.get((i,j),0)-a.get((j,i),0)
u15=symbols("u0 u1 u2 u3 u4")
r15=norm2(u15)
g15=[sum(u15[k]*alt_value(beta15,k,i) for k in range(5)) for i in range(5)]
check("squared contraction",norm2(g15),r15-u15[0]**2)
p15={(i,j):r15*alt_value(beta15,i,j)-u15[i]*g15[j]+u15[j]*g15[i] for i,j in combinations(range(5),2)}
check("positive pairing of the projection",sum(p15[ij]*v for ij,v in beta15.items()),r15+u15[0]**2)
check("norm of transverse projection",norm2(list(p15.values())),r15*(r15+u15[0]**2))
# The spacing of the marks is in [20,21] in scaled units.
positive("band cover margin",14-F(21,2)-F(21,10))
positive("no triple in the band construction",2*20-2*14)
positive("midpoint product axial margin",6-(14-F(20,2)))
positive("inclusion in the larger products",30-6-F(21,2))

# Earlier smooth-case version, Lemma 2.4. The first count is used in
# Proposition 2.3 of this revision. The second was needed for c2.
# The type j coefficient in the symmetric power has rank at least j+1.
# The two normal variables of a smooth curve in a threefold have rank k+1.
from math import comb
for m2 in range(8,513):
    for q2 in (1,2):
        n2=m2//8
        ranks2=[comb(3-q2+j-1,j)*comb(q2+m2-j-1,m2-j) for j in range(n2)]
        if any(sz<j+1 for j,sz in enumerate(ranks2)):
            raise ArithmeticError("rank of the negative-symbol block")
        if sum((n2-j)*sz for j,sz in enumerate(ranks2))<comb(n2+2,3):
            raise ArithmeticError("determinant order")
        if sum(comb(n2-j+1,2)*sz for j,sz in enumerate(ranks2))<comb(n2+3,4):
            raise ArithmeticError("rank of curve-jet quotient")
checks.append("both possible ranks of the last quotient, degree 8 through 512")
# Test the polynomial identities by differencing, including initial values.
nj=var("nj")
order2=lambda a:a*(a+1)*(a+2)*F(1,6)
cost2=lambda a:order2(a)*(a+3)*F(1,4)
check("discrete derivative of the determinant order",order2(nj)-order2(nj-1),nj*(nj+1)*F(1,2))
check("discrete derivative of the curve rank",cost2(nj)-cost2(nj-1),order2(nj))
check("initial values of the two counts",order2(0)+cost2(0))
k2,j2,beta2,gap2,sm2=symbols("k2 j2 beta2 gap2 sm2")
# Assume ad <= (1-4 beta)s. The degree estimate below uses beta*m=k+j+gap.
check("slope loss for a retained curve symbol",
      (2*k2+3*j2-4*(k2+j2+gap2))*sm2,
      -(k2+j2+gap2)*sm2-(k2+3*gap2)*sm2)
check("normalized curve obstruction, leading coefficient",
      120*F(1,24)*beta2**4*beta2*sm2,5*beta2**5*sm2)
check("normalized determinant order, leading coefficient",2*F(1,6)*beta2**3,F(1,3)*beta2**3)
positive("universal curve obstruction",F(5,2)*F(1,8)**5)

# Chapter 9: on R^k x K a fibre at distance s from the base point
# violates 2 |v| > sqrt(s^2+|v|^2) up to |v|=s/sqrt(3).
s9=var('s9')
check("horizontal and vertical squared radii at the last contracted distance",
      1-F(1,2)**2,F(3,4))
check("product calculation at the largest contraction",s9**2+s9**2*F(1,3),s9**2*F(4,3))
# Chapter 12: wedge cancellation. U is a complex derivative, represented
# by its real and imaginary parts on a real vector; the derivative on
# its rotation is i U. Use the Euclidean Hermitian pairing.
wr,wi,ur,ui= symbols('wr wi ur ui')
wu=wr*ur+wi*ui
wJu=wi*ur-wr*ui
check("Kato coefficient for the complex derivative",
      (2*wu)**2+(2*wJu)**2,
      2*(wr**2+wi**2)*(2*(ur**2+ui**2)))
invH=var('invH')
check("logarithmic remainder in the first branch",2-2*(1-invH*F(1,2)),invH)
u12,q12= symbols("u12 q12")
check("distance branch, after Young's inequality",u12**2+q12**2-2*u12*q12,(u12-q12)**2)
p12=16
e12=F(1,10**5)
positive("margin in the oscillation test at radius R",
         min(F(1,2*p12),F(1,4))-4*e12)
positive("row derivative error dominated by the maximal estimate",p12-2)
positive("bounded coefficient of the Hessian energy",p12-3)
# Check the exponents on (Q,H) simultaneously for R=Q^p and F=H^(1/4).
# Record Q^a H^b by the linear polynomial a*logq+b*logh.
logq, logh = symbols("logq logh")
logR, logF = p12*logq, F(1,4)*logh
log_weight = -logq - F(1,2)*logh
log_max = 2*(logF-logR)
# In the energy inequality |dQ| is at most C sqrt(Q) U plus errors.
check("weight of U^2 after using the interior logarithmic remainder",
      2*(logF-logh-logq)+logq, log_weight-logh)
check("relative logarithmic exponent of the absorbed distance error",
      log_weight+logq-2*logR-log_max, -logh)
# Control of R |dQ/Q|^2 * Q^-2 in the rough harmonic test.
check("two weights in the test on changing rows",
      (logR-4*logq+logq) + (logR-4*logq+2*(logq-logR)),
      (p12-3)*logq + log_max + (p12-2)*logq-F(1,2)*logh) 

# Chapter 2, Proposition 2.3, now applied directly to the conormal.
positive("slope margin at order m/32", 1-F(3,32)-F(17,4*5))
positive("fixed lower bound on normalized order", F(1,6*32**3))
check("weights after allowing earlier Taylor terms",
      (2*k2+3*j2)-(3*(k2+j2+gap2)), -k2-3*gap2)
# The two cohomological estimates of Chapter 3 use different powers
# of the scale. At a normalized ample P write D=aP+Dprim, t=-P Dprim^2.
ya, tprim = symbols("ya tprim")
pd2, hodge2, cone2 = ya**2-tprim, F(1,2)*ya**2+tprim, ya**2+tprim
check("Hodge and geometric norms", cone2-hodge2,F(1,2)*ya**2)
check("norm comparison at a primitive component", 2*hodge2-cone2, tprim)
check("a square-zero class", (hodge2.subs({"tprim":ya**2})), F(3,2)*ya**2)
check("second intersection at a nef destination", cone2+pd2, 2*ya**2)
# Chapter 7, express the Hodge formula without normalizing P^3.
# Test diagonal eigencoefficients for a Hermitian (1,1)-form at a
# unitary frame. For homogeneous forms in this test P^3=6 dvol.
d71,d72,d73 = symbols("d71 d72 d73")
w2d = 2*(d71+d72+d73)
wd2 = 2*(d71*d72+d71*d73+d72*d73)
check("Hodge identity with unnormalized volume",F(3,12)*w2d**2-wd2,
      d71**2+d72**2+d73**2)
check("scale exponent of the squared harmonic two-norm",2*2-6,-2)
check("scale exponent of the squared cubic operator",3*(6-2*2),6)
# Whitney identity in two derivative slots. The four labels include
# one redundant partition coordinate. No constraint on the 1-cochain
# besides alternation.
def check_whitney_slots():
    n=4
    def unit_sum(prefix,s):
        vals=[var(prefix+str(i)) for i in range(n-1)]
        return vals+[s-sum(vals)]
    val,dx,dy=unit_sum("value7",1),unit_sum("x7",0),unit_sum("y7",0)
    f={(i,j):var("f%d_%d"%(i,j)) for i in range(n) for j in range(i)}
    def ab(i,j):
        return 0 if i==j else f[i,j] if i>j else -f[j,i]
    def wed(i,j):
        return dx[i]*dy[j]-dx[j]*dy[i]
    abc=sum(val[i]*(ab(i,j)+ab(j,k)+ab(k,i))*wed(j,k)
            for i,j,k in product(range(n),repeat=3))
    check("Whitney representative on an overlap",abc,
          sum(ab(i,j)*wed(i,j) for i,j in product(range(n),repeat=2)))
    wx=[var("vx"+str(i)) for i in range(n)]
    wy=[var("vy"+str(i)) for i in range(n)]
    check("cancellation in the bounded primitive",
          sum(dx[i]*wy[i]-dy[i]*wx[i] for i in range(n))
          +sum(val[i]*(dx[j]*(wy[i]-wy[j])-dy[j]*(wx[i]-wx[j]))
               for i,j in product(range(n),repeat=2)))
check_whitney_slots()
# Chapter 20, real polygon. One spatial differential disappears.
check("polygon three-form harmonic cost",-3+3-1,-1)
check("polygon two-form harmonic cost",-2+3-1,0)
check("mesh exponent for intersection of independent graphs",3-1-1,1)

# Chapter 21. In an orthonormal oriented two-frame on the surface put
# P=(p,q), JP=(-q,p). H_e=[[p,-q],[-q,-p]], H_Je=[[q,p],[p,-q]]
# on the normal complex line. The axial eigenvalue is zero.
cp,cq,cx,cy,cu,cv,cz = symbols("cp cq cx cy cu cv cz")
aa = cp*cx+cq*cy
bb = -cq*cx+cp*cy
check("cylinder normal Hessian spectrum",cz*((cz-aa)*(cz+aa)-bb**2),
      cz**3-cz*(cp**2+cq**2)*(cx**2+cy**2))
check("cylinder normal Hessian squared norm",2*aa**2+2*bb**2,
      2*(cp**2+cq**2)*(cx**2+cy**2))
def cylinder_covariant_term(u,v,x,y):
    a,b = cp*x+cq*y, -cq*x+cp*y
    # R = diag(1,-1), hence R^{-1} H(X) R (u,v).
    return (a*u-b*v, -b*u-a*v)
check("cylinder trace with the antilinear rotation",
      cylinder_covariant_term(cu,cv,1,0)[0]+cylinder_covariant_term(cu,cv,0,1)[1])
# Derivative of y along arbitrary X, using unit (u,v) up to common scale.
d1 = (cu**2-cv**2)*cp-2*cu*cv*cq
d2 = (cu**2-cv**2)*cq+2*cu*cv*cp
check("cylinder directional logarithmic derivative",
      d1*cx+d2*cy,cu*(aa*cu+bb*cv)+cv*(bb*cu-aa*cv))
check("cylinder scalar exponent",d1**2+d2**2,(cp**2+cq**2)*(cu**2+cv**2)**2)
positive("squared absorption margin in the cylinder Poisson test",1-F(1,2))

# Chapters 9 and 25. Two successive contractions are used for the
# JOINT law of both endpoints. In affine coordinates the second contraction
# has denominator 1-d. Work with its numerator to avoid division.
trim=var("trim")
X0,X1=symbols("X0 X1")
midA=(1-trim)*X0+trim*X1
second_num=(1-2*trim)*X1+trim*midA
check("endpoint after two sequential contractions",
      second_num,(1-trim)*(trim*X0+(1-trim)*X1))
check("joint trim Jacobian in one dimension",(1-trim)**2-trim**2,1-2*trim)
# Direct finite test for the interior thirds, including truncation.
def test_intervals():
    for den in (4,11,128):
        q=F(1,den)
        for d in (F(1,11),F(1,1024),F(1,10**6)):
            t=d
            count=0
            while t<F(1,2):
                h=min(t,q)
                if t-h<0 or t+2*h>1:raise AssertionError(t)
                t+=h
                count+=1
            if count>den//2+d.denominator.bit_length()+1:raise AssertionError(count)
    checks.append("dyadic trimmed interval coverage in nine regimes")
test_intervals()

# Chapter 11. A Fourier test with a general vector field on the flat
# three-torus. Suppress a common factor of i and use k+p+q=0.
k11=symbols("k10 k11 k12")
p11=symbols("p10 p11 p12")
q11=[-x-y for x,y in zip(k11,p11)]
v11=symbols("v10 v11 v12")
check("Duhamel integrand for a vector field with nonzero divergence",
      dot(v11,p11)*(dot(q11,q11)-dot(p11,p11)),
      -dot(k11,p11)*dot(v11,q11)-dot(v11,p11)*dot(k11,q11)
      -dot(k11,p11)*dot(k11,v11))
It,Gt,St,Dt,dm,tt=symbols("It Gt St Dt dm tt")
# S=E|Hess|^2, D=Edelta^2/(N-d)+K I, trace=I-G'.
check("entropy derivative after multiplication by time",
      2*tt*It-F(1,2)*dm-2*tt**2*(St+Dt)-2*tt*Gt,
      -2*(tt**2*St-tt*(It-Gt)+F(1,4)*dm+tt**2*Dt))
# Constant anisotropic Euclidean Gaussian at complementary times s,1-s,
# covariance 2s(1-s) times inverse metric. Clear the scalar denominators.
s11=var("s11")
check("factor one half in the complementary heat tensor",
      2*s11*(1-s11), F(1,2)*(2*s11)*(2-2*s11))

# Chapter 14, first-order estimates. Use xi in slot 0 and the triple
# of left multiplications by i,j,k in slots 1 through 4.
def triple14(v):
    s,a,b,c,d=v
    return [[0,-b,a,-d,c],[0,-c,d,a,-b],[0,-d,-c,b,a]]

A14=symmatrix(5,"H14")
A14[0][0]=-sum(A14[j][j] for j in range(1,5))
d_alpha14=[alternating_d([triple14(r)[j] for r in A14]) for j in range(3)]
check("coercivity of the quaternionic harmonic errors on trace-free Hessians",
      sum(norm2(m.values()) for m in d_alpha14),2*hs(A14)-norm2(A14[0]))

# For a simple skew map M=u wedge v, the squared norm of its actions
# on xi and on the triple determines M. This gives the rank test at
# every symbol covector, including covectors not normal to the four-plane.
u14=[var("a14%s"%j) for j in range(5)]
v14=[var("b14%s"%j) for j in range(5)]
M14=[[a*d-b*c for c,d in zip(u14,v14)] for a,b in zip(u14,v14)]
def comm14(v,j):
    return plus(mv(M14,triple14(v)[j]),times(-1,triple14(mv(M14,v))[j]))
check("first-order symbol on decomposable two-forms",
      2*norm2(M14[0])+sum(norm2(comm14(e,j)) for e in basis(5) for j in range(3)),
      4*hs(M14))
# The product rule applied to a coordinate one-form on a five-ball.
F14=symmatrix(5,"f14")
F14[0][0]=-sum(F14[j][j] for j in range(1,5))
G14=symmatrix(5,"g14")
comp14=[]
for a in range(5):
    a1=-sum(G14[i][i]*v14[a]+u14[i]*F14[i][a]-
            G14[i][a]*v14[i]-u14[a]*F14[i][i] for i in range(5))
    a2=-sum(G14[a][i]*v14[i]+u14[i]*F14[a][i] for i in range(5))
    comp14.append(a1+a2+sum(G14[i][i] for i in range(5))*v14[a]+2*dot(F14[a],u14))
check("Hodge Laplacian on a function times a harmonic differential",norm2(comp14))

# Chapter 13, weighted energy. Work at one orthonormal frame. The first
# d-1 rows df_j are e_j, with Hessian A_j and drift h_j=-trace A_j.
# The last axis is Q. All entries of the frame Hessians are free.
def verify_weighted_projection(d):
    V=[var("v13%d"%i) for i in range(d)]
    p=[var("p13%d"%i) for i in range(d)]
    P=symmatrix(d,"P13")
    A=[symmatrix(d,"A13%d"%j) for j in range(d-1)]
    tr=lambda M: sum(r[j] for j,r in enumerate(M))
    h=[-tr(B) for B in A]+[var("h13")]
    H=symmatrix(d,"H13")
    H[-1][-1]=-dot(h,V)-sum(H[i][i] for i in range(d-1))
    F0=V[:-1]+[0]
    Y=[0]*(d-1)+[V[-1]]
    DPV=[[B[i][-1]*V[-1] for B in A]+
          [sum(V[j]*A[j][i][-1] for j in range(d-1))] for i in range(d)]
    DF=[plus(r[:-1]+[0],u) for r,u in zip(H,DPV)]
    DY=[plus(r,times(-1,s)) for r,s in zip(H,DF)]
    div=lambda X,D:tr(D)+dot(h,X)
    check("weighted harmonic field splits, dimension %d"%d,
          div(Y,DY)+div(F0,DF))
    leading=dot(p,mv(DY,Y))+norm2(Y)*dot(h,p)
    raw=-div(F0,DF)*dot(Y,p)+dot(Y,mv(DF,p))
    # Exact error quadratic in V containing only derivatives of frame rows.
    error=V[-1]**2*(sum(A[j][j][-1] for j in range(d-1))*p[-1]
           +sum((h[j]-A[j][-1][-1])*p[j] for j in range(d-1)))
    error-=V[-1]*sum(V[j]*dot(A[j][-1],p) for j in range(d-1))
    check("normal drift cancels in the weighted projection, dimension %d"%d,
          leading-raw,error)
    a=var("af")
    da=[var("dag%d"%j) for j in range(d)]
    moved=a*(dot(F0,mv(DY,p))-div(Y,DY)*dot(F0,p))
    moved+=(dot(da,F0)+2*a*dot(h,F0))*dot(Y,p)
    moved-=(dot(da,Y)+2*a*dot(h,Y))*dot(F0,p)
    # Divide the weighted divergence by w^2. In the coordinate rule one
    # drift comes from the measure, two more from differentiating w^2.
    def flux(X,DX,B,DB):
        return ((a*tr(DX)+dot(da,X)+3*a*dot(h,X))*dot(B,p)
              + a*dot(X,plus(mv(DB,p),mv(P,B))))
    check("IBP with weight w^2 including mixed derivatives, dimension %d"%d,
          moved-a*raw,flux(F0,DF,Y,DY)-flux(Y,DY,F0,DF))
for d13 in (2,3,5):
    verify_weighted_projection(d13)

# Chapter 11. On the weighted ray r^(D-1) dr take u=r^2/2 and v=r^p.
# Remove the common powers of r. This also tests the drop D -> 1.
D11,pow11=symbols("radDim radPow")
lap11=pow11*(pow11+D11-2)
check("radial commutator on a weighted ray",
    pow11*lap11-(pow11-2)*lap11,2*lap11)
gam11=F(1,2)*pow11**2*(2*pow11-2)*(2*pow11+D11-4)-pow11*(pow11-2)*lap11
check("weighted radial Bochner density",
    gam11,pow11**2*((pow11-1)**2+D11-1))
check("radial Bochner determinant after a dimension drop",
    D11*gam11-lap11**2,pow11**2*(D11-1)*(pow11-2)**2)

if __name__ == "__main__":
    for i, name in enumerate(checks,1):
        print("%2d  %s" % (i,name))
    print("%s exact checks passed. No geometric or analytic hypotheses were tested." % len(checks))
