"""Recompute the routes that supply the Chapter 14 inputs by separate proofs.
The primary graph still contains every printed call, with its original owner.
"""
from audit import *

# caller, removed use (external or edge), extra premise, caller lines, reason
substitutions=[
 ('14.Sign','14.242.c1.1','14.DirectSign','242',
  'The margin sign and its zero derivative glue the formal normal. The proof uses a common positively renormalized tuple and heat difference quotients before any openness result.'),
 ('14.TestForms','14.253.c1.1','14.TraceForms','253',
  'On a noncollapsed space the trace identity and the exterior product rule give negative contraction. Use it on tests before graph closure.'),
 ('14.Stokes','X.14.Stokes','14.TraceForms','257-262,278',
  'Localize the parallel volume from the stipulated tensor system. The negative contraction formula from scalar divergence applies without an almost Euclidean ball.'),
 ('14.Coordinates','14.SourceChart>14.Coordinates','14.Seed','293,306',
  'The only inputs here are a harmonic tuple of small error, interior gradient and Hessian bounds and all-scale geometric closeness. No injectivity, openness or chart theorem enters the iteration.'),
 ('14.WeakMetric','14.SourceChart>14.WeakMetric','14.Holes','347',
  'After the uniform distance estimate, near maximal interior Hausdorff mass excludes an omitted ball by the tangent half-space argument. This supplies openness and an interior image radius.'),
 ('14.Schauder','14.359.c1.1','14.Elliptic','355-359',
  'The same symbol, Hölder coefficients and coordinate domains support the independent frozen system estimates and difference quotients in the report.')]
# Only the listed calls change. All other premises, missing checks and problems stay in force.
g14={k:list(l)for k,l in data.items()}
a14={k:list(active[k])for k in data}
changes14={}
for k,r,j,l,why in substitutions:
 assert j not in g14[k] and j in data
 if '>' in r:
  x,y=r.split('>')
  assert y==k and x in g14[k]
  g14[k].remove(x)
 else:
  a14[k].remove(r)
 g14[k].append(j)
 changes14[k]=(r,j,refnumber(k,l),why)
assert len(changes14)==len(substitutions)
o14=kahn(g14)
assert len(o14)==len(g14) and not scc(g14)
TopologicalSorter(g14).prepare()
pos14={k:i+1 for i,k in enumerate(o14)}
up14=closure(g14,o14)
rev14=reverse(g14)
down14=closure(rev14,reversed(o14))
def roots14(name):
 if name in data:return {name}
 if name in byuse:
  k=byuse[name][0]
  return {k} if name in a14.get(k,[]) else set()
 if name in bitems:
  return set().union(*(roots14(j)for j in bybook[name]))
 if '>'in name:
  a,b=name.split('>',1)
  if a in g14.get(b,[]):return {b}
  if a in data.get(b,[]):return set()
 raise ValueError('Unknown use '+name)
def effect14(name):
 u=roots14(name)
 return u.union(*(down14[k]for k in u))
bad14={};todo14={};books14={}
for k in o14:
 omit={changes14[k][0]}if k in changes14 else set()
 bad14[k]=set.union(direct[k][0]-omit,*(bad14[j]for j in g14[k]))
 todo14[k]=set.union(direct[k][1]-omit,*(todo14[j]for j in g14[k]))
 books14[k]={byuse[x][-1]for x in a14[k]}.union(*(books14[j]for j in g14[k]))
bbp='M/arXiv-2412.19288';acm='M/ACMnotes'
def test_alternates():
 for k in ('14.9','14.2','14.1'):
  assert k in impact(bbp) and k in impact(acm)
  assert k not in effect14(bbp) and k not in effect14(acm)
  assert {bbp,acm}.isdisjoint(books14[k])
  assert {'14.DirectSign','14.TraceForms','14.Seed','14.Holes','14.Elliptic'} <= up14[k]
  assert '14.SourceChart' not in up14[k]
 assert not up14['14.Seed']&{'14.SourceChart','14.9','14.8','14.DirectSign','14.Coordinates'}
 assert '14.Distance' in up14['14.Holes'] and '14.Holes' not in up14['14.Distance']
 assert '14.WeakMetric' not in up14['14.Holes'] and '14.Holes' in up14['14.WeakMetric']
 assert not up14['14.DirectSign'] & {'14.Sign','14.Parallel','14.8','14.1','14.Holes'}
 assert '14.1' not in up14['14.2'] and '14.2' in up14['14.1']
 assert '14.8' not in up14['14.Extend'] and '14.Extend' not in up14['14.8']
 for k,r,j,l,why in substitutions:
  assert k not in effect14(r)
  assert k in effect14(j) and k in effect14(j+'>'+k)
  assert check(j)[0] in ('holds','detail')
  assert k not in todo14[k] or k not in nodes
 for x in data:
  dep={x}
  for k in o14:
   if dep.intersection(g14[k]):dep.add(k)
  assert dep==effect14(x)
 for item in set.union(*bad14.values()):
  assert effect14(item)=={k for k in o14 if item in bad14[k]}
def put_alternates():
 def rows():
  for k in o14:
   if reg[k]!='14':continue
   change=changes14.get(k,('','','',''))
   r,j,l,why=change
   yield (k,pos14[k],ids(data[k]),ids(g14[k]),r,j,l,why,ids(active[k]),ids(a14[k]),
     'yes'if k in effect14(bbp)else 'no','yes' if k in effect14(acm)else 'no',
     ids(bad14[k]),len(todo14[k]))
 tsv('Independent14','Step|New index|Original prerequisites|Independent prerequisites|Replaced use|Replacement|Use site|Justification|Original external inputs|Retained external inputs|Uses orientation paper|Uses Schauder notes|Defects|Outstanding checks',rows())
def query14(k):
 print('Independent Chapter 14 route at',k,'has',len(up14[k]),'prerequisites and',len(todo14[k]),'unchecked items')
 print('Issues still present',ids(bad14[k]) or 'none')
 print('Uses orientation paper',k in effect14(bbp),'| uses Schauder notes',k in effect14(acm))
 print('Replacement calls upstream')
 for t,r,j,l,why in substitutions:
  if t==k or t in up14[k]:print(r,'=>',j+'>'+t,'at',l,why)
