"""Second mathematical reading, citations and propagation.
All substantive decisions are in the human-readable text files.
"""
from proof import *
complete()
from itertools import groupby
if not __debug__: raise RuntimeError('Run Python without -O')
roles_ok={'holds','detail','conditional','repair','open','false','pending'}
unresolved={'open','false'}
# A first-pass repair never becomes an unqualified success in the frozen proof.
flags={'9.Unrestricted':'false'}
flags.update({k:v for k,(v,t) in local.items() if v in unresolved|{'repair'}})
nodes={};edges={};srefs=defaultdict(list);fresh={}
def within(k,line):
 return any(x<=line<=y for c,x,y,t in span[k])
def refnumber(k,site):
 assert site,(k,'no location')
 for ch in site.split(','):
  points=list(map(int,ch.split('-')))
  assert len(points) in [1,2] and points[0]<=points[-1] and all(within(k,i) for i in range(points[0],points[-1]+1)),(k,site,location(k))
 return ','.join(reg[k]+'.'+t for t in site.split(','))
def keyedge(j,k):return j+'>'+k
for e in refs:
 if e['use'] in ('argument','part','proof','correction'):
  srefs[e['target'],e['owner']].append(e)
for p in sorted(Path('review').glob('*.txt')):
 current=None
 for a,status,site,reason in entries(p,4):
  assert status in roles_ok-{'pending'} and reason,(p,a,status,reason)
  if a.startswith('<'):
   j=a[1:].strip();k=current
   assert k and j in data[k] and (j,k) not in edges,(j,k,p)
   assert site or srefs[j,k],(j,k,'need use site for implicit edge')
   edges[j,k]=(status,refnumber(k,site) if site else '',reason)
  else:
   k=current=a
   assert k in data and k not in nodes,(k,p)
   nodes[k]=status,refnumber(k,site) if site else location(k),reason
for k in nodes:
 assert all((j,k) in edges for j in data[k]),(k,'missing applications',set(data[k])-{j for j,v in edges if v==k})
def check(k):
 return nodes.get(k,('pending','',''))
def use(j,k):
 return edges.get((j,k),('pending','',''))
def printed(k):
 return flags.get(k,local.get(k,('',))[0])
def origins(j,k):
 return ' '.join(dict.fromkeys(locus(e['c'],e['i'])for e in srefs[j,k]))
def useSite(j,k):
 if use(j,k)[1]:return use(j,k)[1]
 return origins(j,k) or location(k)
def group(s,t):
 return sorted(s,key=lambda k: (ind.get(k,len(order)+1),natural(k)))
def ids(s):return ' '.join(group(set(s),None))
def fromfiles(d,n):
 for p in sorted(Path(d).glob('*.txt')):
  yield from entries(p,n)
# Bibliography identity and individual uses are distinct questions.
bitems={v['key']:v for v in bib.values()}
useids={e['key']:e for e in ext}
bib_log={};cit_log={};implicit={}
accuracy={'exact','variant','imprecise','wrong','unverified','pending'}
cite_roles={'proof','statement','comparison','history','parallel','method','alternative','definition','notice','pending'}
for z,match,source,edition,why in fromfiles('biblio',5):
 for name in z.split():
  assert name in bitems and name not in bib_log and match in accuracy-{'pending'},(name,match)
  assert source and why and edition,name
  bib_log[name]=(match,source,edition,why)
def bi(name):return bib_log.get(name,('pending','','',''))
for z,who,role,match,fit,where,reason,link in fromfiles('literature',8):
 for ident in z.split():
  assert ident in useids and ident not in cit_log,ident
  assert role in cite_roles-{'pending'} and match in accuracy-{'pending'},(ident,role,match)
  assert fit in roles_ok|{'context','independent'}-{'pending'} and fit!='pending',(ident,fit)
  u=who or useids[ident]['owner']
  assert u in data or u==useids[ident]['owner'],(ident,u)
  assert (role=='proof')==(fit not in {'context','independent'}),(ident,role,fit)
  assert role!='proof'or u in data,(ident,u)
  assert where and reason and (link or bi(useids[ident]['v']+'/'+useids[ident]['ref'])[1]),ident
  cit_log[ident]=(u,role,match,fit,where,reason,link)
for ident,k,site,name,fit,where,reason,url in fromfiles('implicit',8):
 assert ident.startswith('X.') and ident not in implicit and k in data and name and reason and where and url,ident
 assert fit in (roles_ok-{'pending'})|{'independent','context'},(ident,fit)
 implicit[ident]=(k,refnumber(k,site),name,fit,where,reason,url)
def ci(e):
 return cit_log.get(e['key'],(e['owner'],'pending','pending','pending','','',''))
byowner=defaultdict(list);bybook=defaultdict(list);byuse={};active=defaultdict(list)
for e in ext:
 k,role,match,fit,loc,why,link=ci(e)
 name=e['v']+'/'+e['ref']
 ident=e['key']
 byowner[k].append(ident);bybook[name].append(ident)
 byuse[ident]=(k,fit,role,loc,why,link or bi(name)[1],name)
 if role in ('proof','pending') and k in data: active[k].append(ident)
for ident,(k,site,name,fit,loc,why,url) in implicit.items():
 role='comparison' if fit in ('independent','context') else 'proof'
 byowner[k].append(ident);byuse[ident]=(k,fit,role,loc,why,url,name)
 if name in bitems:bybook[name].append(ident)
 if role=='proof':active[k].append(ident)
# No repeated work if a use is printed several times. Each printed occurrence keeps its own status.
problems={};fixed={};outstanding={};srcIssues={};approvals={}
direct={};newissues={}
for k in order:
 issues=set();todo=set();repaired=set();issues_books=set()
 for ident,v in [(k,check(k)[0])]+[(keyedge(j,k),use(j,k)[0]) for j in data[k]]+[(e,byuse[e][1])for e in active[k]]:
  if v=='pending':todo.add(ident)
  if v in unresolved:issues.add(ident)
  if v=='repair':repaired.add(ident)
 if k in flags:
  issues.add(k)
  if check(k)[0]=='repair':repaired.add(k)
 for key in byowner[k]:
  if key in useids:
   e=useids[key];m=ci(e)[2];name=byuse[key][-1]
   if m not in ('exact','variant'):issues_books.add(key)
   if bi(name)[0] not in ('exact','variant'):issues_books.add(name)
 direct[k]=issues|repaired,todo,issues_books
 newissues[k]=issues-repaired
 problems[k]=set.union(issues,repaired,*(problems[j] for j in data[k]))
 fixed[k]=set.union(issues-repaired,*(fixed[j]for j in data[k]))
 outstanding[k]=set.union(todo,*(outstanding[j]for j in data[k]))
 srcIssues[k]=set.union(issues_books,*(srcIssues[j]for j in data[k]))
def global_status(k,allow=False):
 issues=fixed[k] if allow else problems[k]
 if issues:
  if issues & (newissues[k] if allow else direct[k][0]):
   if k in issues:
    return check(k)[0] if check(k)[0] in unresolved else flags.get(k,'repair')
   return 'application defect'
  return 'blocked'
 if outstanding[k]:return 'pending' if direct[k][1] else 'waiting'
 return 'reconstructed with changes' if problems[k] else 'reconstructed'
def stems(k):
 if k in data:return [k]
 if k in byuse:
  owner=byuse[k][0]
  return [owner] if k in active[owner] else []
 if k in bitems:
  return sorted({j for i in bybook[k] for j in stems(i)},key=ind.get)
 if '>'in k:
  j,u=k.split('>',1)
  if j in data.get(u,[]):return[u]
 raise ValueError('No such proof step, application, use or entry '+k)
def impact(k):
 s=set(stems(k))
 return s.union(*(later[v] for v in s))
def path(u,v):
 a=[h for j in stems(u) if (h:=chain(out,j,v))]
 if not a:return []
 return ([] if u in data else [u])+min(a,key=len)
def status_line(k):
 return (ind[k],ids(data[k]),ids(out[k]),len(prior[k]),len(later[k]),check(k)[0],global_status(k),global_status(k,True),ids(problems[k]),ids(fixed[k]),len(outstanding[k]),len(srcIssues[k]))
status_columns='Topological index|Direct prerequisites|Direct dependents|Earlier steps required|Downstream steps|Second local reading|Frozen proof|With recorded repairs|Frozen defects|Remaining defects|Unchecked proof items|Source issues and pending checks'
def arguments():
 for k in order:
  for j in sorted(data[k],key=ind.get):
   key=keyedge(j,k)
   raw=srefs[j,k]
   scope=','.join(sorted(set(e['use']for e in raw))) or 'implicit'
   status,site,why=use(j,k)
   yield key,j,k,ind[j],ind[k],scope,' '.join(e['key']for e in raw),useSite(j,k),status,why,global_status(j),global_status(k)
def exts():
 for e in ext:
  k,role,m,fit,loc,why,link=ci(e)
  name=e['v']+'/'+e['ref']
  yield (e['key'],k,locus(e['c'],e['i']),srcs[e['c']],name,e['detail'],role,m,fit,loc,why,link or bi(name)[1],bi(name)[0])
 for ident,(k,site,name,fit,loc,why,url) in implicit.items():
  yield (ident,k,site,srcs[reg[k]],name,'',byuse[ident][2],'unprinted',fit,loc,why,url,'added')
def record_table():
 for e in refs:
  yield e['key'],e['owner'],locus(e['c'],e['i']),e['kind'],e['ref'],locus(e['to_c'],e['to_i']),e['number'] or e['printed'],e['use'],e['target'],e['why'],reassign.get(e['key'],['',''])[1]
def sections():
 for c,rows in lines.items():
  for k,items in groupby(range(1,len(rows)+1),key=lambda i:own[c,i]):
   l=list(items)
   yield c,srcs[c],l[0],l[-1],k,'primary'
  for k in order:
   for cc,x,y,ty in span[k]:
    if ty=='added' and c==cc:yield c,srcs[c],x,y,k,'supplement'
def save():
 from obligations import original,labels,annotated,export_assumptions
 hypoth='|Named premises retained|Named premises discharged|Retained on some route|Discharged on some route'
 Path('results').mkdir(exist_ok=True)
 tsv('Claims','Number|Type|Chapter source|Statement lines|Printed page|Local check|'+status_columns+hypoth,
     ((k,m['kind'],m['source']+'.tex',str(m['start'])+'-'+str(m['end']),m['page'],local[k][0],*status_line(k),*original(k),*labels(k)) for k,m in IX.items()))
 tsv('ProofSteps','ID|Title|Type|Source|Lines|Qualification|First pass|'+status_columns+'|Evidence lines|Independent check|External uses|Unchecked here|Open or corrected here'+hypoth,
     ((k,titles[k],roles[k],srcs[reg[k]],location(k),notes[k],printed(k),*status_line(k),check(k)[1],check(k)[2],ids(byowner[k]),ids(direct[k][1]),ids(direct[k][0]),*original(k),*labels(k)) for k in order))
 tsv('Dependencies','Application|Prerequisite|Dependent|From index|To index|Use|Reference keys|Application lines|Hypotheses checked|Evidence|Prerequisite status|Dependent status|Named premises retained|Named premises discharged',annotated())
 tsv('References','Reference|Caller|Source line|Command|Label|Label line|Printed owner|Role|Actual target|Reason for interpretation|Change of caller',record_table())
 tsv('Sections','Text|Path|First line|Last line|Owner|Type',sections())
 tsv('ExternalUses','Use|Owner|Lines|File|Reference|Printed locator|Role|Citation accuracy|Mathematical fit|Checked locator|Reason|Verification source|Bibliography status',exts())
 tsv('Bibliography','Reference|Location|File|Printed entry|Printed URL|Uses|Identity check|Verification source|Edition|Comment',
     ((name,locus(b['c'],b['i']),srcs[b['c']],b['entry'],b['url'],ids(bybook[name]),*bi(name)) for name,b in bitems.items()))
 tsv('Impact','Issue|From|Consequences including direct step|Affected steps',
     ((u,ids(stems(u)),len(impact(u)),ids(impact(u))) for u in group(set.union(*problems.values()),None)))
 from branches import write_branch
 write_branch()
 from alternates import put_alternates
 put_alternates()
 from routes import export_routes
 export_routes()
 from exposure import export_exposure
 export_exposure()
 from access import export_access
 export_access()
 from formalbridge import export_formal
 export_formal()
 from scope import export_scope
 export_scope()
 from linkrecord import export_links
 export_links()
 from side import export_side
 export_side()
 export_assumptions()
