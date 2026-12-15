"""For each goal count which combinations really call each premise, use and source.
Flags are parallel bit vectors, one bit per route configuration. They are not probabilities.
"""
from routes import *
from functools import lru_cache
count=1<<len(names)
universe=(1<<count)-1
new_edges={keyedge(c.add,c.caller):c for c in changes}
old_uses={j:c for c in changes for j in c.remove}
assert len(old_uses)==sum(len(c.remove)for c in changes)
assert not new_edges.keys()&old_uses.keys()
def periodic(i):
 n=1<<i
 return ((universe//((1<<(2*n))-1))*((1<<n)-1))<<n
switch={s:periodic(i) for i,s in enumerate(names)}
def settings(m):return [u for i,u in enumerate(names)if m&(1<<i)]
def edge_mask(j):
 if j in new_edges:return switch[new_edges[j].route]
 if j in old_uses:return universe^switch[old_uses[j].route]
 return universe
whole={k:list(q)for k,q in data.items()}
for c in changes:whole[c.caller].append(c.add)
top=kahn(whole)
assert len(top)==len(whole)
allkeys={k:'step' for k in order}
allkeys.update({keyedge(j,k):'application'for k,v in whole.items() for j in v})
allkeys.update({u:'printed' if u in useids else 'additional'for u in byuse})
allkeys.update({u:'entry' for u in bitems})
@lru_cache(None)
def masks(k):
 a=defaultdict(int);a[k]=universe
 for u in reversed(top):
  if not a[u]:continue
  for j in whole[u]:
   e=keyedge(j,u)
   a[e]=a[u]&edge_mask(e)
   a[j]|=a[e]
  for i in active[u]:
   a[i]=a[u]&edge_mask(i)
   entry=byuse[i][-1]
   if entry in bitems:a[entry]|=a[i]
 return dict(a)
def need(goal,origin):
 if origin not in allkeys:raise ValueError('Unknown input '+origin)
 return masks(goal).get(origin,0)
def obstructions(goal,drop=(),repaired=False):
 fail=set.union(*(newissues.values() if repaired else [t[0] for t in direct.values()]))
 fail.update(drop)
 fail.update(set.union(*(t[1] for t in direct.values())))
 return {u:r for u in fail if (r:=need(goal,u))}
def remaining(d):
 r=universe
 for f in d.values():r&=~f
 return r
popcount=getattr(int,'bit_count',lambda x:bin(x).count('1'))
preference=sorted(range(count),key=popcount)
@lru_cache(None)
def first(r):
 if not r:return None
 bits=r.to_bytes((count+7)//8,'little')
 return next(i for i in preference if bits[i//8]&(1<<(i%8)))
def show(k,dropped,repaired,strict=False):
 fail=obstructions(k,set(dropped)|(literal if strict else set()),repaired)
 free=remaining(fail)
 print(k,popcount(free),'of',count,'combinations avoid every tested blocker.')
 for u in sorted(set(dropped)|set(fail),key=natural):print('  ',u,popcount(need(k,u)),'of',count)
 best=first(free)
 if best is not None:
  s=settings(best)
  r=Route(s)
  assert not r.why(k,set(dropped)|(literal if strict else set()),repaired)
  print('One choice with fewest substitutions of groups',','.join(s)or'original')
 else:
  print('No such combination among these routes.')
 return free
def export_exposure():
 qs=('25.Cone','Pair.R','Pair.S','Q1','Q2','Target')
 tsv('RouteExposure','Origin|Kind|'+'|'.join(qs)+'|Combinations',
     ((u,kind,*[popcount(need(k,u))for k in qs],count)for u,kind in allkeys.items()))
 def rows():
  for k in goals:
   for mode,repaired,strict in [('mathematics',False,False),('math and locators',False,True),('assessed repairs',True,False),('repairs and locators',True,True)]:
    effects=obstructions(k,literal if strict else (),repaired)
    left=remaining(effects)
    z=first(left)
    yield k,mode,count,popcount(left),(' '.join(settings(z))or 'original')if z!=None else 'none',ids(effects)
 tsv('RouteSummary','Step|Test|Combinations|Combinations with no tested blocker|Smallest example by groups|Origins seen in any combination',rows())
def test_exposure():
 # Independent explicit traversal for each concrete combination. Check the full set
 # of upstream steps and retained citations against the bit-vector calculation.
 for k in ('Target','Pair.R','Pair.S','Q1','Q2'):
  a=masks(k)
  assert a[k]==universe
  assert all(bool(need(k,u)&1)==(k in impact(u))for u in list(data)+list(byuse))
  assert not need(k,'9.Unrestricted')
  if k in ('Q1','Q2'):assert remaining(obstructions(k,literal))==universe
  else:
   assert need(k,'10.4')==universe^switch['strip']
   assert need(k,'7.459.c1.1')==universe^switch['criterion']
   assert need(k,'M/Nar')==universe
   assert need(k,'10.Strip')==universe
   assert remaining(obstructions(k,literal))==switch['strip']&switch['criterion']
 assert need('Q1','X.Q.Connected')==switch['field']&~switch['density']
 assert need('Q1','X.Q.Totaro')==switch['field']
 assert need('Q1','Q/arXiv-alg-geom-9701006')==universe
 assert need('Q1','Q.214.c2.1')==universe^switch['duality']
 assert need('Pair.R','S.CutCover')==0 and need('Pair.S','S.CutCover')==switch['cut']
 assert need('25.Cone','19.Rank')==universe and need('25.Cone','19.ZeroTrace')==switch['trace']
 alt=Route(names)
 # Independent algorithm. Here a bit names an input, not a choice.
 # Cache unconditional parts of a direct traversal, stopping at every
 # caller that has two possible lists of direct premises.
 slots={k:1<<i for i,k in enumerate(allkeys)}
 sites={c.caller:1<<names.index(c.route) for c in changes}
 assert len(sites)==len(changes)
 @lru_cache(None)
 def part(start,changed):
  seen=set()
  used=0
  queue=[start]
  frontier=set()
  while queue:
   k=queue.pop()
   if k in seen:continue
   seen.add(k)
   used|=slots[k]
   branch=changed and k==start
   for j in (alt.g[k] if branch else data[k]):
    used|=slots[keyedge(j,k)]
    if j in sites:frontier.add(j)
    else:queue.append(j)
   for j in (alt.calls[k] if branch else active[k]):
    used|=slots[j]
    v=byuse[j][-1]
    if v in bitems:used|=slots[v]
  return used,tuple(sorted(frontier))
 # Each full traversal below expands exactly the intervening sites it
 # actually encounters. Group equal expected masks for a bitwise comparison.
 sample=('25.Cone','Target','Pair.R','Pair.S','Q1','Q2')
 for goal in sample:
  groups=defaultdict(int)
  for u,m in masks(goal).items():groups[m]|=slots[u]
  for idx in range(count):
   visited=set()
   pending=[goal]
   actual=0
   while pending:
    k=pending.pop()
    if k in visited:continue
    visited.add(k)
    u,v=part(k,bool(sites.get(k,0)&idx))
    actual|=u
    pending.extend(v)
   bit=1<<idx
   expected=0
   for mask,inputs in groups.items():
    if mask&bit:expected|=inputs
   assert actual==expected,(idx,goal,[k for k,b in slots.items() if (actual^expected)&b])
 print('Compared reachability for each of',count,'choices on',', '.join(sample),'by independent traversals.')
