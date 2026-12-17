"""Exact finite-dimensional consistency tests for Section 14. No geometric hypotheses are inferred."""
from fractions import Fraction as F
from itertools import combinations, product


def rank(rows):
    # Rational row rank, independent of any numerical tolerance.
    pivots = {}
    for row in rows:
        x = list(map(F, row))
        for k, pivot in sorted(pivots.items()):
            x = [a-x[k]*b for a,b in zip(x,pivot)]
        i = next((i for i,a in enumerate(x) if a), None)
        if i is not None:
            pivots[i] = [v/x[i] for v in x]
    return len(pivots)


def sign(t):
    return (-1)**sum(x>y for x,y in combinations(t,2))


def wedge(a,b):
    c = {}
    for i,j in product(a,b):
        if set(i).isdisjoint(j):
            k = tuple(sorted(i+j))
            c[k] = c.get(k,0)+sign(i+j)*a[i]*b[j]
    return {i:x for i,x in c.items() if x}


def star(a,n):
    c = {}
    for i,x in a.items():
        j = tuple(k for k in range(n) if k not in i)
        if x:
            c[j] = sign(i+j)*x
    return c


def minus_sum(a,b):
    return {k:-v for k in (a.keys()|b.keys()) if (v:=a.get(k,0)+b.get(k,0))}


def sym(n,tracefree):
    for i in range(n):
        for j in range(i,n):
            if i==j==n-1 and tracefree:
                continue
            A = [[0]*n for _ in range(n)]
            A[i][j] = A[j][i] = 1
            if i==j and tracefree:
                A[-1][-1] = -1
            yield A


# e0=xi. Choose an oriented quaternionic basis on its orthogonal complement.
D=range(5)
pairs=list(combinations(D,2))
ell={(0,):1}
omegas=[{(1,2):1,(3,4):1},{(1,3):1,(2,4):-1},{(1,4):1,(2,3):1}]
Iq=[[[om.get((i,j),0)-om.get((j,i),0) for i in D] for j in D] for om in omegas]


def mul(a,b):
    return [[sum(a[i][k]*b[k][j] for k in D) for j in D] for i in D]


def exterior_identities():
    assert mul(Iq[0],Iq[1])==Iq[2]
    count=0
    skew_images=[]
    for H in sym(5, True):
        constraints=[]
        for I,omega in zip(Iq,omegas):
            IH=mul(I,H)
            A={(i,j):IH[j][i]-IH[i][j] for i,j in pairs}
            dphi={(i,):H[i][0] for i in D}
            assert star(A,5)==minus_sum(wedge(ell,A),wedge(dphi,omega))
            constraints.extend(A.values())
            count+=1
        skew_images.append(constraints)
    assert count==42 and rank(skew_images)==14
    print("14.7 star identity on 42 basis inputs, 14.8 antisymmetric constraints rank 14/14")


def symbol():
    # The zeroth-order tensors are frozen. Check the constraints on H for
    # e* = a xi* + b e1*. The all-direction argument uses the rank bound in the text.
    for a,b in [(1,0),(0,1),(3,4),(4,3),(5,12),(-3,4)]:
        v = [a,b,0,0,0]
        transverse = [[-b,a,0,0,0]]+[[int(j==i) for j in D] for i in [2,3,4]]
        rows=[]
        for H in sym(5,False):
            tr=sum(H[i][i] for i in D)
            r=[2*sum(v[i]*H[i][j] for i in D)-v[j]*tr for j in D]
            for t in transverse:
                h=[sum(H[i][j]*t[j] for j in D) for i in D]
                L=[[h[i]*v[j]-v[i]*h[j] for j in D] for i in D]
                r.extend(L[i][0] for i in D)
                for I in Iq:
                    B,C=mul(I,L),mul(L,I)
                    r.extend(B[i][j]-C[i][j] for i,j in product(D,D))
            rows.append(r)
        assert rank(rows)==15
    print("14.8 symbol constraints rank 15/15 in six directions, including axial and transverse")


def divergence():
    # Rows of A are horizontal derivatives of eta xi. The derivative of eta
    # and values of eta R, eta h0 are independent. Polarize their quadratic forms.
    Rbasis=[]
    for H in sym(5,False):
        H=[[H[i][j] if i*j else 0 for j in D] for i in D]
        J=Iq[0]
        JHJ=mul(J,mul(H,J))
        R=[[H[i][j]-JHJ[i][j] for j in D] for i in D]
        if rank([sum(r,[]) for r in Rbasis+[R]])>len(Rbasis):
            Rbasis.append(R)
    assert len(Rbasis)==4
    units=[[int(i==j) for j in range(13)] for i in range(13)]
    for row in units+[[a+b for a,b in zip(p,q)] for p,q in combinations(units,2)]:
        eta=row[:5]
        h0=[0]+row[5:9]
        R=[[sum(z*M[i][j] for z,M in zip(row[9:],Rbasis)) for j in D] for i in D]
        q=-F(sum(R[i][i] for i in D),2)
        A=[[eta[i]*(j==0)+(h0[j] if i==0 else R[j][i]) for j in D] for i in D]
        normh=sum(v*v for v in h0)
        lower=sum(x*x for x in sum(A,[]))+2*normh+q*q
        upper=sum((A[i][j]-A[j][i])**2 for i,j in pairs)+(q+sum(A[i][i] for i in D))**2
        assert lower-upper==sum(x*x for x in sum(R,[]))+2*normh+2*(q*eta[0]+sum(a*b for a,b in zip(h0,eta)))
    print("14.3 signed expansion on all 91 polarized inputs in 13 variables")


if __name__=="__main__":
    exterior_identities()
    symbol()
    divergence()
