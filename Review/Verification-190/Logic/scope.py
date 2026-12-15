"""Index the review of every primary interval outside proof-step ownership."""
from audit import *

def tag(c,x,y):
 return f'{c}.{x}-{y}'

def intervals():
 for c,file,x,y,owner,kind in sections():
  if kind=='primary' and owner.startswith('@'):
   yield tag(c,x,y),(c,file,x,y,owner)

primary=dict(intervals())
scope={}
for part,why,ks,note in entries(Path('scopes.txt'),4):
 assert part in primary and part not in scope,part
 assert why in {'hypotheses','scope','inference','guide','format','sources','notation'},part
 steps=ks.split()
 assert len(steps)==len(set(steps)) and set(steps)<=set(data),(part,set(steps)-set(data))
 assert note and (bool(steps)==(why not in {'format','sources'})),part
 scope[part]=(why,steps,note)
assert set(primary)==set(scope),set(primary)-set(scope)

def overlaps(c,x,y):
 return {k for k in order if any(h==c and t=='added' and a<=y and x<=b for h,a,b,t in span[k])}

def links(c,x,y):
 return [e['key'] for e in refs+ext if e['c']==c and x<=e['i']<=y]

def index():
 for part,(c,file,x,y,owner) in primary.items():
  why,steps,note=scope[part]
  yield part,file,owner,why,ids(steps),ids(overlaps(c,x,y)),' '.join(links(c,x,y)),note

def export_scope():
 tsv('ScopeReview','Range|Path|Primary role|Function|Related steps|Overlapping proof steps|Printed references and citations|Inspection',index())

def test_scope():
 covered=set()
 for part,(c,file,x,y,owner) in primary.items():
  a={(c,i) for i in range(x,y+1)}
  assert not a & covered,part
  covered.update(a)
  why,steps,note=scope[part]
  o=overlaps(c,x,y)
  assert o<=set(steps),(part,o-set(steps))
  for key in links(c,x,y):
   if key in useids and byuse[key][2]=='proof':
    assert byuse[key][0] in steps,(key,byuse[key][0],part)
 assert covered=={i for i,v in own.items() if v.startswith('@')}
 for u,v in [('2.RealPrime','2.3'),('4.Restrict','4.1'),('9.Profile','9.13'),('18.SplitKernel','18.Slots'),('Q.Abel','Q.Rigidity')]:
  assert u in data[v] and u in prior['Target']
 assert 'Q.Abel' in prior['Q1'] and '25.Cone' not in prior['Q.Abel']
 print('Reviewed',len(scope),'ranges outside primary proof steps on',len(covered),'source lines.')
if __name__=='__main__':
 test_scope()
 print(Counter(a for a,b,c in scope.values()))
