"""Rational arithmetic checks for selected estimates in the printed proof.

A scalar inequality here checks the constant or exponent after geometric inputs.
No assertion of convergence or of geometric feasibility is encoded.
"""
from fractions import Fraction as R
from math import comb
from itertools import permutations

# The lower bound on f, the speed, and the length losses in 1.4.
for t,a in ((R(1,10),0),(R(1,20),-30)):
    f=1-3*t**2+a*t**3
    m=6*t-3*a*t*t
    h=6-6*a*t
    assert f>=R(97,100) and m<=R(3,5)
    assert (m/(3*f))**2+h/(6*f)<4
    assert 2*2*t < 1
assert R(3,1)/R(1,10)==30
assert R(1,25)/(1-R(1,25)) < R(1,20)

# Multiplicity of a polar, weighted jets and cubic cancellation in 2.3.
b=2**19
a=R(401,100)
threshold=R(1,200)-a/b
assert threshold>0 and 2*a/b<threshold**2
assert R(39,200)+a/5==R(997,1000)<1
assert R(9,2)*a*6/R(3,50)**3==501250<b
for H in range(1,128):
    assert sum((j+1)*(H-j) for j in range(H))==comb(H+2,3)
# The polynomial identities in m are degree at most d+1. Test d+2 distinct values.
for d in range(1,9):
    for m in range(1,d+3):
        assert sum(comb(j+d-1,d) for j in range(1,m+1))==comb(m+d,d+1)
        assert (d+1)*comb(m+d,d+1)==m*comb(m+d,d)
for w in range(1,6):
    assert sum((w-i)*comb(i+2,2) for i in range(w))==comb(w+3,4)
# Actual leading coefficients in the flag count (2.6) and 2-copy intersection in 2.8.
ell=R(1,10**5)
assert R(5**4,24)*R(27,6)*2*ell**3 < R(4**7,5040*4)
assert 2*64*ell<R(3,4)
assert 7*comb(6,3)==140
assert sum(comb(4,j) for j in range(1,5))==15
assert 15*2*ell**3<1
# 8.2. Combine two linear and three sixth-power bounds.
assert 2*1+3*6==5*4 and R(2,5)/2==R(1,5)
assert R(3,5)/2==R(3,10)
# 24.2. Track monomials in R,d,e5,e6 including the normalization by the mass.
R0,D,E,F=[tuple(int(i==j) for j in range(4)) for i in range(4)]
def mul(*args):return tuple(sum(t) for t in zip(*args))
def power(t,x):return tuple(x*r for r in t)
def div(x,y):return mul(x,power(y,-1))
P=mul(E,F)
B=mul(power(R0,3),D,P)
Lambda=div(power(R0,3),power(B,R(1,2)))
assert power(mul(div(D,R0),Lambda),2)==div(mul(R0,D),P)
assert mul(power(mul(R0,power(D,3),P),2),power(div(P,power(D,2)),3))==mul(power(R0,2),power(P,5))
# For 24.2 two applications of doubling retain beta/(128^2).
for beta in (R(1,2),R(1,4),R(1,10**5)):
    for j in range(2):
        c=beta/128
        assert (beta/64-c)/(1-c)>=c
        beta=c
# Check evaluation and the sign on every permutation of the oriented basis.
def det(A):
    ans=0
    for p in permutations(range(4)):
        val=(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
        for i,j in enumerate(p):val*=A[i][j]
        ans+=val
    return ans
I=(R0,D,E,F)
def pair(x,y):return x[0]*y[1]-x[1]*y[0]+x[2]*y[3]-x[3]*y[2]
def form(x,y,z,t):return pair(x,y)*pair(z,t)-pair(x,z)*pair(y,t)+pair(x,t)*pair(y,z)
for scale in (1,2,R(1,10)):
    for perm in permutations(I):
        A=[power(perm[0],scale),*perm[1:]]
        assert form(*A)==det(A)
        assert abs(form(*A))==scale
assert form((2,0,0,0),D,E,F)==2
assert R(1,10)*5 < 1   # a unit bump need not vanish at radius five
print('1.4, 2.3–2.8, 8.2, 24.2, 25.4 scalar and scale checks passed.')
print('The four-form has value 2 on the unnormalized diagonal frame. Orthogonal changes preserve its modulus.')
