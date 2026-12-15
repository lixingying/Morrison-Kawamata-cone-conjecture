"""Separate access to a cited source from the accuracy of the citation and its logical effect."""
from audit import *
from exposure import need,count,popcount
kinds={'paper','text','indexed','project','author','parallel','indirect','correction','additional'}
limited={'indexed','author','parallel','indirect','correction'}
defaults={};overrides={}
suffixes={name.split('/',1)[1] for name in bitems}
for mode,keys,why in entries(Path('access.txt'),3):
 assert mode in kinds and why
 for key in keys.split():
  if key in byuse:
   assert key not in overrides,key
   overrides[key]=mode,why
  elif key=='arXiv-*':
   for name in suffixes:
    if name.startswith('arXiv-'):defaults[name]=mode,why
  else:
   assert key in suffixes and key not in defaults,key
   defaults[key]=mode,why
assert set(defaults)==suffixes,(suffixes-set(defaults))
def access(u):
 if u in overrides:return overrides[u]
 key=byuse[u][-1]
 if key in bitems:return defaults[key.split('/',1)[1]]
 assert u in implicit,u
 return 'additional','An auxiliary input located at the specific linked statement or derivation. The cited source for this check may be a textbook or a restatement. No first-publication attribution is inferred.'
def matchflags(u):
 _,fit,role,_,_,_,key=byuse[u]
 mode,_=access(u);f=[]
 if u in useids:
  m=ci(useids[u])[2]
  if m!='exact':f.append('citation '+m)
  if bi(key)[0]!='exact':f.append('entry '+bi(key)[0])
 if fit in ('detail','repair','false','open'):f.append('application '+fit)
 if mode in limited:f.append('access '+mode)
 return f
def real_use(u):
 return byuse[u][2]=='proof'
def selected(k):
 return {u for j in prior[k]|{k} for u in active[j]}
# Distinguish holding back a bibliography entry in one volume from
# holding back the same work across all the texts and added arguments.
works=defaultdict(set)
usedworks=defaultdict(set)
for u,v in byuse.items():
 if v[-1] in bitems:works[v[-1].split('/',1)[1]].add(u)
for w,occurrences in entries(Path('works.txt'),2):
 for u in occurrences.split():
  assert u in byuse and u not in works[w],(u,w)
  works[w].add(u)
for w,t in works.items():
 for u in t:usedworks[u].add(w)
assert set(usedworks)==set(byuse),set(byuse)-set(usedworks)
assert all(access(u)[0]!='additional' for u in byuse)
assert suffixes<=set(works)
goallist=('25.Cone','Pair.R','Pair.S','Q1','Q2','Target')
def sweep(goal,items):
 m=0
 for u in items:m|=need(goal,u)
 return m
def by_access(served):
 if set(served)-kinds:raise ValueError('Unknown source access category '+str(sorted(set(served)-kinds)))
 return {u for u in byuse if real_use(u) and access(u)[0] in served}
def by_work(keys):
 if set(keys)-works.keys():raise ValueError('Unknown work key '+str(sorted(set(keys)-works.keys())))
 return {u for key in keys for u in works[key]if real_use(u)}
def work_rows():
 for w,uses in sorted(works.items()):
  entries={n for n in bitems if n.endswith('/'+w)}
  proof={u for u in uses if real_use(u)}
  seen=set().union(*(impact(u) for u in proof))
  yield w,ids(entries),ids(uses),ids(proof),len(proof),len(seen),len(set(IX)&seen),ids(set(goallist)&seen),*[popcount(sweep(g,proof))for g in goallist],count
def work_routes():
 from exposure import literal,remaining,obstructions,first,settings
 for k in goallist:
  for tag,refused in [('wrong locators',set()),('plus indirect',{'indirect'}),('plus indirect and indexed',{'indirect','indexed'}),('all qualified access',limited)]:
   failed=obstructions(k,literal|by_access(refused))
   avoid=remaining(failed)
   example=first(avoid)
   yield k,tag,count,popcount(avoid),'none'if example is None else (' '.join(settings(example))or'original'),ids(u for u in failed if popcount(failed[u])==count),ids(failed)
def test_work():
 from exposure import Route,names,universe,literal,settings,first,obstructions,remaining
 from collections import Counter
 assert 'X.1.Negativity' in works['KM'] and 'X.Q.Minimal' in works['KM']
 assert {'X.1.Abundance','X.Q.NefK'}<=works['MatsukiCorrection']
 assert {'X.25.Model','X.Q.Target'}<=works['arXiv-2609.03305']
 assert not by_work(['DualRay','LastGradient'])
 assert sweep('25.Cone',works['Nar'])==universe
 assert sweep('25.Cone',works['KM']) not in (0,universe)
 assert not sweep('Q2',works['Nar'])
 for k in goallist:
  removed=literal|by_access({'indirect'})
  free=remaining(obstructions(k,removed))
  simple={'sign'} if k in ('Q1','Q2') else {'fixed','sign','cofactor','band','criterion','strip'}
  if k in ('Pair.R','Pair.S'):simple.add('residue')
  assert popcount(free)==count>>len(simple)
  assert set(settings(first(free)))==simple
  harder=removed|by_access({'indexed'})
  tougher=simple if k in ('Q1','Q2')else simple|{'flag','sobolev','regularity'}
  few=remaining(obstructions(k,harder))
  assert popcount(few)==count>>len(tougher)
  assert set(settings(first(few)))==tougher
  assert not Route(tougher).why(k,harder)
  for v in tougher:assert Route(tougher-{v}).why(k,harder),(k,v)
  checkroute=Route(simple)
  assert not checkroute.why(k,removed)
  for v in simple:assert Route(simple-{v}).why(k,removed),(k,v)
  for route,idx in [(Route(()),0),(Route(names),count-1),(checkroute,first(free))]:
   applied=set().union(*(set(route.calls[j])for j in route.prerequisites(k)|{k}))
   for w,items in works.items():assert bool((sweep(k,items)>>idx)&1)==bool(applied&items),(k,w,idx)
 print('Tested',len(works),'cross-document source groups and indirect-use withdrawals.')
def access_table():
 for u,k,site,src,key,printed_loc,role,acc,fit,loc,why,url,bstat in exts():
  mode,note=access(u)
  yield u,k,site,key,role,acc,fit,mode,loc,url,note,why,ids(usedworks[u])
def issue_table():
 for u,k,site,src,key,printed_loc,role,acc,fit,loc,why,url,bstat in exts():
  flags=matchflags(u)
  if not flags:continue
  seen=impact(u)
  mode,note=access(u)
  yield u,k,key,site,role,', '.join(flags),len(seen),len(seen&set(IX)),ids(seen&set(IX)),ids(seen&{'25.Cone','25.7','Pair.R','Pair.S','Q1','Q2','Target'}),*[popcount((need(h,u))) for h in ('25.Cone','Pair.R','Pair.S','Target')],loc,why,note,url
def coverage():
 for k in order:
  applied=selected(k)
  limiteduses={u for u in applied if access(u)[0] in limited}
  locators={u for u in applied if u in useids and ci(useids[u])[2] not in ('exact','variant')}
  wrong={u for u in locators if ci(useids[u])[2] in ('wrong','unverified')}
  indirect={u for u in limiteduses if access(u)[0]=='indirect'}
  added={u for u in applied if u in implicit}
  extra={u for u in applied if byuse[u][1]=='detail'}
  yield k,len(applied),len(applied-added),len(added),len(locators),ids(locators),ids(wrong),len(limiteduses),ids(limiteduses),len(indirect),ids(indirect),ids(extra)
def export_access():
 tsv('SourceAccess','Use|Step|Lines|Work|Role|Locator accuracy|Applicability|Access|Checked statement|Source used|Scope of access|Reason for application|Work groups',access_table())
 tsv('WorkGroups','Work|Bibliography records|All uses|Proof uses|Proof use count|Reach in original|Numbered results reached|Goals reached|'+'|'.join(goallist)+'|Combinations',work_rows())
 tsv('SourceWithdrawal','Step|Excluded in addition to mathematical defects|Choices|Choices remaining|One minimal selection|Individually unavoidable|Any exposure',work_routes())
 tsv('SourceIssues','Use|Step|Work|Lines|Role|Reason for inclusion|Reach if use withdrawn|Numbered results|Numbered results reached|Selected goals reached|25.Cone of '+str(count)+'|Pair.R of '+str(count)+'|Pair.S of '+str(count)+'|Target of '+str(count)+'|Checked statement|Reason for application|Scope of access|Source used',issue_table())
 tsv('SourceReach','Step|Proof uses|Printed|Additional|Inaccurate or imprecise|Locator flags|Wrong or unverified|Qualified access|Qualified access uses|Indirect|Indirect uses|Added mathematical detail',coverage())
def test_access():
 test_work()
 assert len(list(access_table()))==len(byuse)
 assert {u for u in byuse if u in useids and ci(useids[u])[2]=='wrong'}=={'9.154.c3.1','7.459.c1.1'}
 assert all((access(u)[0] in kinds) and (access(u)[0]!='additional' or u in implicit)for u in byuse)
 for k in ('25.Cone','Pair.R','Pair.S','Q1','Q2','Target'):
  assert {u for u in byuse if k in impact(u)}==selected(k)
  assert all(real_use(u)for u in selected(k))
  assert all(bool(need(k,u)&1)==(u in selected(k))for u in byuse)
 assert '7.459.c1.1'in selected('25.Cone') and '9.154.c3.1'not in selected('25.Cone')
 assert 'R.192.c1.1'not in selected('Target') and 'Q.128.c1.1'in selected('Q1')
 assert 'Q.128.c2.1'not in selected('Q1')
 print('Source roles, access qualifications and exposure checked on six conclusions.')
if __name__=='__main__':
 test_access()
 print('Printed',Counter(access(k)[0]for k in useids))
 print('Additional',Counter(access(k)[0]for k in implicit))
 print('Issues of all types',len(list(issue_table())))
 for t in coverage():
  if t[0] in ('25.Cone','Target','Q2','Pair.R','Pair.S'):print(*t[:5],*t[6:8],*t[9:11])
