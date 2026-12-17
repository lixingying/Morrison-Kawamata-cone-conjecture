"""An independent test of the heat commutator (18.4).

On a flat torus let f=e^(i m.x) and V=e^(i k.x) v. The outgoing frequency
is q=m+k. Remove the common factor i e^(i q.x). The two propagated heat
weights at the point of insertion multiply to
    E(u)=exp(-|q|^2(t-u)-|m|^2u).
Everything after factoring E(u) is a polynomial in the components of k,m,v.
This test compares all polynomial coefficients. It does not test convergence
on collapsing spaces.
"""
from collections import defaultdict
from itertools import product

def var(i):
    return {(i,):1}

def lin(*args):
    ans=defaultdict(int)
    for c,x in args:
        for key,a in x.items():
            ans[key]+=c*a
    return {x:v for x,v in ans.items() if v}

def mul(a,b):
    ans=defaultdict(int)
    for (x,c),(y,d) in product(a.items(),b.items()):
        ans[tuple(sorted(x+y))]+=c*d
    return {x:v for x,v in ans.items() if v}

def dot(x,y):
    assert len(x) == len(y)
    return lin(*((1,mul(a,b)) for a,b in zip(x,y)))

def check(n):
    m,k,v=([var(i) for i in range(j*n,(j+1)*n)] for j in range(3))
    q=[lin((1,a),(1,b)) for a,b in zip(m,k)]
    mq=dot(m,q)
    mm=dot(m,m)
    qq=dot(q,q)
    d=dot(k,v)
    delta=lin((1,qq),(-1,mm))
    # The old edge g is paired with -iq and f with +im.
    S2=lin((1,mul(dot(k,m),dot(v,q))),(1,mul(dot(v,m),dot(k,q))))
    bulk=lin((1,S2),(-1,mul(d,mq)))
    early=lin((1,bulk),(1,mul(d,qq)))
    late=lin((1,bulk),(1,mul(d,mm)))
    a=dot(v,q)
    b=dot(v,m)
    assert early==mul(a,delta)
    assert late==mul(b,delta)
    # E' = delta E, so integration does not involve division by delta.
    # Collect E(0), E(t/2), E(t). The two boundary terms have opposite signs.
    kernel=[lin((1,d),(-1,a)),lin((-1,d),(1,a),(-1,b)),b]
    # VP_t f - P_t(Vf) computed directly.
    assert kernel==[lin((-1,b)),{},b]
    assert lin((1,late),(-1,early))==mul(lin((-1,d)),delta)
    return len(early),len(late)

if __name__=='__main__':
    checked={i:check(i) for i in range(1,7)}
    print('(18.4) flat Fourier commutator polynomial identities verified for dimensions 1 to 6, including equal eigenvalues.',checked[6])
