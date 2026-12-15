"""Check the propagation and local discharge of explicitly named hypotheses.
A proof judgment may be conditional even when all its arguments are sound.
This is a finite dependency check, not a formal derivation of its mathematical labels.
"""
if __name__=='__main__':
 import argparse,os
 from pathlib import Path
 root=argparse.ArgumentParser(add_help=False)
 root.add_argument('--root')
 provided=root.parse_known_args()[0].root
 if provided:os.environ['ROOT']=str(Path(provided).resolve())
from exposure import *
from typing import NamedTuple
class Scope(NamedTuple):
 origin:set
 expected:set
 statement:str
 explanation:str
class Closure(NamedTuple):
 kind:str
 proofs:tuple
 stronger:tuple
 site:str
 reason:str
scope={};rules_at=defaultdict(dict)
# Each file declares assumptions and every point at which they cease to be needed.
for file in sorted((BASE/'assumptions').glob('*.txt')):
 h=None
 for tag,second,third,site,note in entries(file,5):
  if tag.startswith('@'):
   h=tag[1:]
   assert h and ' 'not in h and h not in scope,h
   roots=set(second.split()); rest=set(third.split())
   assert roots and not roots&rest and roots|rest<=set(top) and site and note,(file,h,roots,rest-set(top))
   scope[h]=Scope(roots,roots|rest,site,note)
   continue
  assert h and tag and second in {'via','under','local','restriction','contradiction','case','given'} and note,(file,tag,second)
  supplied=tuple(u for u in third.split() if not u.startswith('@'))
  inherited=tuple(u[1:]for u in third.split() if u.startswith('@'))
  assert len(set(supplied))==len(supplied) and len(set(inherited))==len(inherited)
  assert set(supplied)<=set(data) and (second!='via' or supplied) and (second!='under' or inherited)
  for k in tag.split():
   assert k in data and h not in rules_at[k] and k not in scope[h].expected,(h,k)
   assert site or supplied or inherited or second=='restriction',(h,k)
   rules_at[k][h]=Closure(second,supplied,inherited,refnumber(k,site)if site else location(k),note)
# Bit r of an integer is one exactly for the r-th combination of replacements.
gates={};flow={};at={k:{} for k in top}
def carry(origin,stops,graph,ordering,enabled=edge_mask,all_bits=universe):
 active={};ends={};used={}
 for k in ordering:
  b=all_bits if k in origin else 0
  for u in graph[k]:
   z=active.get(u,0)&enabled(keyedge(u,k))
   if z:used[u,k]=z;b|=z
  if b:
   if k in stops:ends[k]=b
   else:active[k]=b
 return active,ends,used
for h,q in scope.items():
 stops={k for k in rules_at if h in rules_at[k]}
 a,b,c=carry(q.origin,stops,whole,top)
 assert a.keys()==q.expected and b.keys()==stops,(h,'unexpected',ids(a.keys()-q.expected),'missing',ids(q.expected-a.keys()),'unused',stops-b.keys())
 for k,x in a.items():at[k][h]=x
 for k,x in b.items():gates[h,k]=x
 for (u,k),x in c.items():flow[h,u,k]=x
# Look for an actual route to the provider avoiding unresolved assumptions.
# Restricting only the type of the provider itself can miss a circular application.
def available(w,k,req,blocked,graph,index,enabled=edge_mask,ordered=top):
 if w==k or index[w]>=index[k]:return 0
 here={k:req}
 for n in range(index[k],index[w],-1):
  v=ordered[n]
  t=here.get(v,0)
  if not t:continue
  for u in graph[v]:
   if index[u]<index[w]:continue
   b=t&enabled(keyedge(u,v))&~blocked.get(u,0)
   if b:here[u]=here.get(u,0)|b
 return here.get(w,0)
idx={k:i for i,k in enumerate(top)}
# Publication check. Each named supplier must be available as an explicit
# premise on all routes that use the discharge. Reachability alone can
# connect proofs whose conclusions do not transmit this particular fact.
def supplier_check(h,k,w,required,graph=whole,enabled=edge_mask):
 if w not in graph[k] or required&~enabled(keyedge(w,k)):
  raise AssertionError(('supplier needs its own application',h,k,w))
for (h,k),bits in gates.items():
 for w in rules_at[k][h].proofs:supplier_check(h,k,w,bits)
def close_at(k,obligations,requirements,active,ordered=top,graph=whole,enabled=edge_mask):
 # A local contradiction can use its own temporary assumption. Resolve all
 # positive applications inside that branch before closing the contradiction.
 positive={h:requirements[h]for h,d in obligations.items() if d.kind not in ('contradiction','case')}
 later={h:requirements[h] for h in obligations if h not in positive}
 phases={};round_id=0
 positions=idx if ordered is top else {v:n for n,v in enumerate(ordered)}
 while positive or later:
  round_id+=1
  batch=positive if positive else later
  bad={}
  if positive:
   for v,s in active.items():
    for h,b in positive.items():
     if h in s:bad[v]=bad.get(v,0)|(s[h]&b)
  newly={}
  for h,b in batch.items():
   d=obligations[h];r=b
   for via in d.stronger:r&=active[k].get(via,0)
   for w in d.proofs:
    r&=available(w,k,r,bad,graph,positions,enabled,ordered)
   if r:newly[h]=r
  if not newly:
   return phases,batch.copy()
  for h,b in newly.items():
   phases[h,round_id]=b
   batch[h]&=~b
   if not batch[h]:del batch[h]
 return phases,{}
phases={}
for k,obligations in rules_at.items():
 rounds,stuck=close_at(k,obligations,{h:gates[h,k]for h in obligations},at)
 assert not stuck,(k,'missing or circular discharge',[(h,popcount(r),first(r),obligations[h].proofs,obligations[h].stronger)for h,r in stuck.items()])
 for (h,n),r in rounds.items():phases[h,k,n]=r
for h,k in gates:
 x=0
 for (v,t,p),b in phases.items():
  if v==h and t==k:assert not x&b;x|=b
 assert x==gates[h,k]
final_goals=('25.Bound','25.Hull','25.Cone','25.7','25.8','Pair.R','Pair.S','Q1','Target')
def labels(k):
 return ' '.join(sorted(at[k])),' '.join(sorted(rules_at.get(k,{})))
def original(k):
 return (' '.join(sorted(h for h,b in at[k].items() if b&1)),
         ' '.join(sorted(h for h in rules_at.get(k,{}) if gates[h,k]&1)))
def annotated():
 for t in arguments():
  u,k=t[1:3];c=set(original(u)[0].split())
  d=c&set(original(k)[1].split())
  assert c-d<=set(original(k)[0].split())
  yield (*t,' '.join(sorted(c-d)),' '.join(sorted(d)))
def shadow(h,k):
 # Test the scope failure without changing other decisions.
 q=scope[h]
 stops={u for v,u in gates if v==h and u!=k}
 a,_,_=carry(q.origin,stops,whole,top)
 return {t:a[t]&~at[t].get(h,0) for t in top if t in a and a[t]&~at[t].get(h,0)}
def missing():
 return {k for k in top if nodes[k][0]=='conditional' and not at[k]}
def summary():
 print('Named hypotheses',len(scope),'step memberships',sum(map(len,at.values())),'uses',len(flow),'discharges',len(gates))
 print('Conditional steps not assigned',len(missing()),ids(missing()))
 for k in final_goals:
  if at[k]:print(k,'still assumes',*at[k])
def report_scope(h):
 assert h in scope,h
 q=scope[h]
 print(h,q.statement,'\nStarts at',ids(q.origin),'\nCarried by',ids(q.expected))
 for k in top:
  if (h,k)in gates:
   v=rules_at[k][h]
   print('  ',k,v.kind,*v.proofs,*('@'+t for t in v.stronger),popcount(gates[h,k]),v.site,v.reason)
def assumption_graph():
 # P needs Q if an application supplies Q as its stronger assumption or
 # its provider is still conditional on Q. Discharged reductio assumptions
 # are deliberately not claims of positive availability of P.
 graph={h:set() for h in scope}
 evidence=defaultdict(list)
 for k,actions in rules_at.items():
  for h,d in actions.items():
   if d.kind in ('case','contradiction'):continue
   for z in d.stronger:
    evidence[h,z].append((k,'assumption',z,gates[h,k]))
   for u in d.proofs:
    for z,b in at[u].items():
     r=b&gates[h,k]
     if r:evidence[h,z].append((k,'step',u,r))
 for h,z in evidence:graph[h].add(z)
 return graph,evidence
requirements,certificate=assumption_graph()
def acyclic_requirements(graph):
 cycles=scc(graph)
 assert not cycles,('cyclic assumption supply',cycles)
 return tuple(TopologicalSorter(graph).static_order())
# Sort ties explicitly for table reproducibility, independent of set order.
acyclic_requirements(requirements)
assignment_order=tuple(TopologicalSorter({h:sorted(q) for h,q in sorted(requirements.items())}).static_order())
horder={h:n+1 for n,h in enumerate(assignment_order)}
assert all(horder[z]<horder[h]for h,z in certificate)
# Extract concrete paths independently by a breadth-first walk, forward from
# each provider. At the same time check route masks for every actual edge.
from collections import deque
step_users=reverse(whole)
def provider_paths(h,k,n,r):
 d=rules_at[k][h];blocked=defaultdict(int)
 if d.kind not in ('case','contradiction'):
  for (j,u,p),b in phases.items():
   if k==u and p>=n and rules_at[u][j].kind not in ('case','contradiction'):
    for v in scope[j].expected:
     blocked[v]|=at[v][j]&b
 for w in d.proofs:
  seen=defaultdict(int)
  queue=deque([(w,r,[w])])
  covered=0
  while queue:
   v,b,path=queue.popleft()
   b&=~(blocked[v]|covered|seen[v])
   if not b:continue
   seen[v]|=b
   if v==k:
    assert len(path)>1
    covered|=b
    yield w,b,path
    if covered==r:break
    continue
   for u in step_users[v]:
    if idx[u]>idx[k]:continue
    z=b&edge_mask(keyedge(v,u))
    if z:queue.append((u,z,path+[u]))
  assert covered==r,('incomplete evidence path',w,k,h,n,popcount(r^covered))
def provider_rows():
 for (h,k,n),r in phases.items():
  d=rules_at[k][h]
  for w,b,path in provider_paths(h,k,n,r):
   yield h,k,n,w,len(path)-1,popcount(b),count,int(bool(b&1)),int(bool(b&(1<<(count-1)))),' > '.join(path),d.site
# A missing justification at k and a continued interpretation as an
# implication are different interventions. Compute both, retaining the
# exact choice dependence on the audience of every downstream step.
def withdrawal(h,k):
 mask=gates[h,k]
 bad={k:mask}
 for u in top[idx[k]+1:]:
  z=0
  for v in whole[u]:
   if v in bad:z|=bad[v]&edge_mask(keyedge(v,u))
  if z:bad[u]=z
 return bad
def witness_exports():
 tsv('ConditionEdges','Premise still required|Premise supplied|First rank|Second rank|At|Provider type|Provider|Choices|Out of',
     ((z,h,horder[z],horder[h],k,mode,w,popcount(b),count)for (h,z),records in certificate.items() for k,mode,w,b in records))
 tsv('EvidencePaths','Hypothesis|At|Round|Evidence|Distance|Choices|Out of|Original|All changes|Independent path|Lines',provider_rows())
 def rows():
  for h,k in gates:
   zs=withdrawal(h,k)
   yield h,k,popcount(gates[h,k]),count,ids(t for t,b in zs.items()if b&1),ids(t for t,b in zs.items()if b&(1<<(count-1))),ids(zs),*(popcount(zs.get(t,0))for t in final_goals)
 tsv('DischargeImpact','Hypothesis|Unsupported use at|Choices requiring it|Out of|Review on original|Review with all changes|Review on any choice|'+'|'.join(final_goals),rows())
def scope_status(k):
 assert k in at
 print(k,'named hypotheses on some route',labels(k)[0] or 'none','| discharged here',labels(k)[1] or 'none')
def independent_tests():
 # Recreate propagation one application at a time on every bit of every
 # configuration. EvidencePaths is obtained without calling available().
 proofs=Counter()
 for h,k,n,w,dist,number,total,orig,alt,path,site in provider_rows():
  assert dist==1 and number>=1,(h,k,w,path)
  proofs[h,k,n,w]+=number
  # Simulate losing just one selected direct application. In particular,
  # alternate longer paths are still present in the graph.
  mask=gates[h,k]
  omit=mask&-mask
  try:supplier_check(h,k,w,mask,enabled=lambda x:edge_mask(x)&~omit if x==keyedge(w,k)else edge_mask(x))
  except AssertionError:pass
  else:raise AssertionError(('missed loss of direct supplier',h,k,w))
 for (h,k,n),r in phases.items():
  assert all(proofs[h,k,n,w]==popcount(r) for w in rules_at[k][h].proofs)
 # Recompute reachability in the opposite direction from each selected
 # goal, including a step on some but not all configurations.
 for h,k in gates:
  bad=withdrawal(h,k)
  for t in final_goals:
   assert bad.get(t,0)==need(t,k)&gates[h,k],(h,k,t)
  if gates[h,k]&1:assert {v for v,b in bad.items() if b&1}==impact(k)
  else:assert not any(b&1 for b in bad.values())
  for v,b in shadow(h,k).items():assert b&~bad[v]==0
 mock={h:set(q)for h,q in requirements.items()}
 for h,z in certificate:
  mock[z].add(h)
  try:acyclic_requirements(mock)
  except AssertionError:pass
  else:raise AssertionError(('undetected supply cycle',h,z))
  mock[z].remove(h)
 assert mock==requirements
 assert not at['7.1'] and 'Down' in at['7.20'] and 'Bad' in at['7.Supremum']
 assert 'SmoothCone' in at['Q2'] and 'SmoothCone' not in at['Q1']
 assert 'FieldNorm' in at['23.Trace'] and 'FieldNorm' not in at['23.3']
 assert 'HorizontalZero' in at['16.RankThree'] and 'HorizontalZero' not in at['16.3']
 assert 'Target' in withdrawal('FieldNorm','23.Divergence')
 assert 'Target' not in withdrawal('SmoothCone','Pair.S')
 assert 'Target' not in withdrawal('GenericCone','R.Terminal')
 assert withdrawal('AxialNormal','19.Normal')['Target']==switch['trace']
 assert not gates['AxialNormal','19.Normal']&1
 assert all(phase>1 for hyp,k,phase in phases if hyp=='GenericCone' and k=='R.Terminal')
 print('Checked',len(certificate),'positive hypothesis dependencies,',len(proofs),'provider requirements and each single discharge failure.')
def export_assumptions():
 witness_exports()
 tsv('Assumptions','Hypothesis|Introduced at|Carried by|Closed at|Used as a condition by|Statement|Introduction',
     ((h,ids(q.origin),ids(q.expected),ids(k for v,k in gates if v==h),ids(k for k,g in rules_at.items() for d in g.values() if h in d.stronger),q.statement,q.explanation)for h,q in scope.items()))
 tsv('AssumedAt','Step|Numbered|Explicitly conditional|Carried on at least one route|Closed here|Carried on original route|Carried on all routes|Carried with all changes|Source lines|Local qualification',
     ((k,'yes' if k in IX else 'no','yes' if check(k)[0]=='conditional' else 'no',*labels(k),' '.join(h for h,r in at[k].items() if r&1),' '.join(h for h,r in at[k].items() if r==universe),' '.join(h for h,r in at[k].items() if r&(1<<(count-1))),location(k),notes[k]) for k in top))
 def rows():
  for (h,u,k),r in flow.items():
   e=keyedge(u,k)
   site,why=(reg[k]+'.'+new_edges[e].line,new_edges[e].reason)if e in new_edges else(useSite(u,k),use(u,k)[2])
   yield h,u,k,e,('closed' if (h,k)in gates else 'carried'),popcount(r),count,site,why
 tsv('UsesOfAssumptions','Hypothesis|From|Caller|Application|Action|Choices where the use needs this hypothesis|Choices|Site|Justification for the application',rows())
 def closures():
  for k in top:
   for h,d in rules_at.get(k,{}).items():
    g=gates[h,k];f=shadow(h,k)
    st=' '.join(str(n)+'/'+str(popcount(r))for (w,t,n),r in phases.items() if w==h and t==k)
    yield h,k,d.kind,ids(u for u in whole[k]if (h,u,k)in flow),d.site,' '.join(d.proofs),' '.join(d.stronger),d.reason,popcount(g),count,st,ids(f),' '.join(t for t in final_goals if t in f)
 tsv('Discharges','Hypothesis|Closed at|How|Uses entering here|Lines|Prerequisites used|Other hypothesis required|Reason|Choices requiring discharge|Choices|Round/choices|If left open with later scope boundaries unchanged|Selected conclusions reached on some choice',closures())
def test_assumptions():
 assert not missing(),ids(missing())
 independent_tests()
 assert all(not at[k]for k in final_goals)
 for h in scope:
  for u in scope[h].origin:assert at[u][h]==universe
 for k in top:
  for u in whole[k]:
   e=keyedge(u,k)
   if check(u)[0]=='conditional':
    b=0
    for h in at[u]:b|=flow.get((h,u,k),0)
    assert b==edge_mask(e),('untyped application',e,popcount(edge_mask(e)^b))
   for h,r in at[u].items():assert flow.get((h,u,k),0)==r&edge_mask(e)
 # A and B are unrelated predecessors. A proves Q under P and B proves P
 # under Q. A topological order A,B,C does not validate this discharge at C.
 graph={'A':[],'B':[],'C':['A','B']}; t=['A','B','C']
 opens={'A':{'P':3},'B':{'Q':3},'C':{}}
 def proof(x):return Closure('via',(x,) if x else (),(),'','')
 def run(x,y,enabled=lambda e:3):return close_at('C',{'P':proof(x),'Q':proof(y)},{'P':3,'Q':3},opens,t,graph,enabled)
 assert run('B','A')[1]=={'P':3,'Q':3}
 assert run('A','')[1]=={'P':3}
 assert run('B','')[0]=={('Q',1):3,('P',2):3}
 assert run('B','',lambda e:1 if e=='B>C' else 3)[1]=={'P':2}
 assert run('C','')[1]=={'P':3}
 print('Checked',len(scope),'named hypotheses and',len(gates),'discharges including the circular-assumption tests.')
if __name__=='__main__':
 import argparse
 a=argparse.ArgumentParser(description=__doc__,parents=[root])
 a.add_argument('--step');a.add_argument('--withdraw',nargs=2,metavar=('HYPOTHESIS','STEP'))
 a.add_argument('--show');a.add_argument('--open',nargs=2,metavar=('HYPOTHESIS','STEP'));a.add_argument('--test',action='store_true')
 b=a.parse_args()
 if b.step:
  if b.step not in data:raise SystemExit('Unknown step')
  scope_status(b.step)
  for h,d in rules_at.get(b.step,{}).items():
   print(h,d.kind,*d.proofs,*('@'+z for z in d.stronger),d.site,d.reason)
 elif b.withdraw:
  h,k=b.withdraw
  if (h,k)not in gates:raise SystemExit('Unknown discharge')
  failure=withdrawal(h,k)
  print('If this use cannot be justified, the following steps require review on some route',ids(failure))
  for t in final_goals:print(t,popcount(failure.get(t,0)),'of',count)
 elif b.show:report_scope(b.show)
 elif b.open:
  h,k=b.open
  if (h,k)not in gates:raise SystemExit('Unknown discharge')
  z=shadow(h,k)
  print('If the hypothesis remains live at this call, keeping subsequent explicit discharges:',ids(z))
  for t in final_goals:
   if t in z:print(t,popcount(z[t]),'combinations')
 else:summary()
 if b.test:test_assumptions()
