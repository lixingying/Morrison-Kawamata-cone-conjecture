"""Exact algebra checks for Sections 18, 21 and 23. Run with Python 3.9+ and frames.py."""
from itertools import combinations, product
from fractions import Fraction as F
from frames import sym, wedge

# Order e, Je, xi, nu=-Jxi, B, C=JB. J[e] = sign[e] e_(e xor 1).
E=range(6)
V=range(3,6)
H=range(3)
J=[1,-1,-1,1,1,-1]
slots=list(product(V,combinations(E,2)))
area={(0,1):1,(2,3):-1,(4,5):1}
tri=[(4,5),(5,3),(3,4)]


def nullspace(rows, size):
    # Exact elimination to compute all solutions to homogeneous constraints.
    a=[list(map(F,row)) for row in rows if any(row)]
    pivot={}
    for col in range(size):
        p=next((i for i in range(len(pivot),len(a)) if a[i][col]),None)
        if p is None:
            continue
        n=len(pivot)
        pivot[col]=n
        a[n],a[p]=a[p],a[n]
        a[n]=[x/a[n][col] for x in a[n]]
        for i in range(len(a)):
            if i!=n and a[i][col]:
                a[i]=[x-a[i][col]*y for x,y in zip(a[i],a[n])]
    for j in range(size):
        if j not in pivot:
            yield [(-a[pivot[k]][j] if k in pivot else F(j==k)) for k in range(size)]


def tensor(coeff):
    # s[a][i][j] = <S_a e_i, e_j>. Skewness built into the parameterization.
    s={a:[[F(0)]*6 for _ in E] for a in V}
    for (a,(i,j)),value in zip(slots,coeff):
        s[a][i][j],s[a][j][i]=value,-value
    return s


def constraints(c, central_line):
    s=tensor(c)
    for a in V:
        for i,j in product(E,E):
            yield J[i]*s[a][i^1][j]+J[j]*s[a][i][j^1]
        yield sum(J[i]*s[a][i][i^1] for i in E)
        yield sum(s[a][v][v]-s[v][a][v] for v in V)
    for (a,b),j in product(tri,H):
        yield s[a][b][j]-s[b][a][j]
    if central_line:
        for (a,b),j in product(tri,[4,5]):
            yield s[a][b][j]-s[b][a][j]


def units(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def polarize(vectors):
    return vectors+[[x+y for x,y in zip(v,w)] for v,w in combinations(vectors,2)]


def conn():
    for case in [False,True]:
        basis=list(nullspace(zip(*(constraints(u,case) for u in units(45))),45))
        assert basis and all(not any(constraints(c,case)) for c in basis)
        print("Admissible vertical connections with image " +
              ("in R*nu" if case else "unrestricted") + f": dimension {len(basis)}")
        for row in polarize(basis):
            s=tensor(row)
            # H_ab dot e_i and matrix for ad by the oriented cross product.
            h=lambda a,b,i:-s[a][b][i]
            A=[[s[a][b][j]-s[b][a][j] for (a,b) in tri] for j in V]
            assert A==list(map(list,zip(*A)))
            a,b,z=[sum(h(v,v,i) for v in V) for i in H]
            k=sum(A[i][i] for i in H)/2
            q=z-k
            # The projected derivative of xi = J nu is pr_H J B_nu.
            dx=[[-J[j]*s[3][i][j^1] if j<2 else F(0) for j in H] for i in H]
            assert dx==[[-q,0,0],[0,-q,0],[a,b,0]]
            assert sum(dx[i][i] for i in H)+z==2*k-z
            if not case:
                continue
            assert [[h(i,j,2) for j in V] for i in V]==[[z-2*k,0,0],[0,k,0],[0,0,k]]
            # First component of nabla_X xi in the complex xi-line is <Ja,X>Jxi.
            assert s[3][2][:3]==[b,-a,0]
            K=[[[h(i,j,u) for j in (4,5)] for i in (4,5)] for u in [0,1]]
            p,d=h(4,4,0),h(4,4,1)
            assert K==[[[p,-d],[-d,-p]],[[d,p],[p,-d]]]
            assert [K[0][i][0]-K[1][i][1] for i in (0,1)]==[0,0]
            for x,y,m in polarize(units(3)):
                S33=h(3,3,0)*x+h(3,3,1)*y+h(3,3,2)*m
                Sww=sum(h(i,i,0)*x+h(i,i,1)*y+h(i,i,2)*m for i in (4,5))
                assert Sww==2*k*m
                Bt=[x*s[3][0][i]+y*s[3][1][i]+m*s[3][2][i] for i in H]
                assert (S33+k*m)**2+sum(t*t for t in Bt)==(a*a+b*b+q*q)*(x*x+y*y+m*m)
                assert 2*q*m+2*(a*x+b*y)==2*S33+Sww
                # Plane trace of X -> -<Ja,X>JY.
                assert -(-b)*(-y)-a*x==-(a*x+b*y)
    print("18.5, 21.4, 23.2-5, 23.8 and 23.15 connection blocks and trace signs checked")


def hessian():
    n=0
    for row in polarize([sum(M,[]) for M in sym(6,False)]):
        S=[row[6*i:6*i+6] for i in E]
        Jstar=lambda i,j:J[i]*J[j]*S[i^1][j^1]
        Sq=lambda inds,e:sum((S[i][j]+e*Jstar(i,j))**2 for i,j in product(inds,inds))/F(4)
        theta={(i,j):-J[j]*S[i][j^1]+J[i]*S[j][i^1] for i,j in combinations(E,2)}
        lap=sum(S[i][i] for i in E)
        h2=sum(x*x for x in theta.values())
        assert h2==2*Sq(E,1)
        assert sum(x*x for x in row)==Sq(E,1)+Sq(E,-1)
        assert wedge(wedge(theta,theta),area)=={k:(lap*lap-h2)*v/F(6) for k,v in wedge(wedge(area,area),area).items() if lap*lap!=h2}
        # Independent of the special form of S on W.
        diff=S[3][3]-S[2][2]
        assert diff**2+2*Sq([4,5],-1)<=2*Sq(E,-1)
        n+=1
    print(f"23.8 ddc and Kaehler trace checked on {n} polarizations of real symmetric 6x6 matrices")


if __name__=="__main__":
    conn()
    hessian()
