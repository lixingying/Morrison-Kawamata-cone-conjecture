"""Frozen source ranges and proposed mathematical imports.
Edges are stated independently of the LaTeX link inventory.
"""
from scan import *
from graphlib import TopologicalSorter, CycleError
from heapq import heapify,heappop,heappush
local={a:(b,c.replace(r'$\sqrt3/2$','√3/2').replace('$P$','P')) for a,b,c in list(csv.reader(text('local.tsv').splitlines(), delimiter='\t'))[1:]}
assert set(local)==set(IX)
notes={};titles={};roles={};own={};span=defaultdict(list);reg={};data={};extras=set()
def splitnumbers(s):
 return (0,int(s)) if s.isdecimal() else (1,s)
def natural(s):return tuple(map(splitnumbers,re.findall(r'\d+|\D+',s)))
def pages(c):
 f=Path('nodes')/((c.zfill(2) if c.isdigit() else c)+'.txt')
 marks=[]
 if f.exists():
  for k,num,req,t,n in entries(f,5):
   assert re.fullmatch(r'@?[\w.-]+',k),k
   for q in num.split(','):
    if q.startswith('='):
     x,y=(map(int,q[1:].split('-')) if '-' in q else (int(q[1:]),int(q[1:])))
     assert 1<=x<=y<=len(lines[c]),(c,q)
     span[k].append((c,x,y,'added'))
     extras.add(k)
    else:
     marks.append((int(q),k))
   if k in data:
    assert not (req or t or n),k
    continue
   if k.startswith('@'):
    assert not (t or req or n),k
    continue
   assert not (k[0].isdigit() and k.split('.')[-1].isdigit() and k not in IX),k
   d=req.split()
   assert len(set(d))==len(d) and k not in d,(k,d)
   data[k]=d
   notes[k]=n
   reg[k]=c
   titles[k]=t or local[k][1]
   roles[k]=IX[k]['kind'] if k in IX else 'Added argument' if k in extras else 'Unnumbered'
 if not marks:
  marks=[(1,'@pending')]
 marks.sort()
 assert marks[0][0]==1,c
 for (x,k),(y,h) in zip(marks,marks[1:]+[(len(lines[c])+1,None)]):
  assert 1<=x<y<=len(lines[c])+1,(c,k,x,h,y)
  span[k].append((c,x,y-1,'source'))
  for i in range(x,y):own[c,i]=k
 for k,m in IX.items():
  if doc(k)!=c or marks[0][1]=='@pending':continue
  for i in range(m['start'],m['end']+1):assert own[c,i]==k,(c,k,i,own[c,i])
for c in srcs:pages(c)
assert len(own)==sum(map(len,lines.values()))
def location(k):
 return ' '.join(f'{c}.{x}'+(f'-{y}' if y>x else '')+('+' if t=='added' else '')for c,x,y,t in sorted(span[k]))
missing=sorted({j for k in data for j in data[k] if j not in data},key=natural)
keylist=list(data)
def sortkey(k):
 c=reg.get(k)
 return ((list(srcs).index(c) if c else -1),span[k][0][1] if span[k]else 0,natural(k))
def scc(d):
 visit={};stack=[];active=set();low={};comp=[]
 def push(k):
  visit[k]=low[k]=len(visit)
  active.add(k);stack.append(k)
  for j in d.get(k,[]):
   if j not in visit:
    push(j)
    low[k]=min(low[k],low[j])
   elif j in active:low[k]=min(low[k],visit[j])
  if low[k]==visit[k]:
   a=[]
   while True:
    z=stack.pop();active.remove(z);a.append(z)
    if z==k:break
   if len(a)>1 or k in d.get(k,[]):comp.append(sorted(a,key=natural))
 for k in d:
  if k not in visit:push(k)
 return comp
def reverse(d):
 b=defaultdict(list)
 for k in d:
  b[k]
  for j in d[k]:b[j].append(k)
 return b
def kahn(d):
 out=reverse(d)
 deg={k:len(d.get(k,()))for k in out}
 q=[(sortkey(k),k)for k in deg if not deg[k]];heapify(q)
 a=[]
 while q:
  k=heappop(q)[1];a.append(k)
  for j in out[k]:
   deg[j]-=1
   if not deg[j]:heappush(q,(sortkey(j),j))
 return a
def closure(d,order):
 result={}
 for k in order:
  result[k]=set(d.get(k,())).union(*(result[j] for j in d.get(k,())))
 return result
order=kahn(data)
out=reverse(data)
components=scc(data)
if components:
 print('Cycle components',components)
 for group in components:
  for k in group:print(k,'<-',*set(data[k]).intersection(group))
 raise ValueError('Cycle')
ind={k:i for i,k in enumerate(order,1)}
assert set(ind)==set(TopologicalSorter(data).static_order())==set(out)
prior=closure(data,order);later=closure(out,order[::-1])
assert all({k for k in ind if j in prior[k]}==later[j]for j in ind)
def chain(d,u,v):
 todo=[(u,[])];seen={u}
 for k,path in todo:
  if k==v:return path+[k]
  for j in d.get(k,[]):
   if j not in seen:
    todo.append((j,path+[k]))
    seen.add(j)
 return []
rules={}
for f in sorted(Path('rules').glob('*.txt')):
 for ids,kind,dest,note in entries(f,4):
  for key in ids.split():
   assert key not in rules and note,(key,f)
   rules[key]=(kind,dest,note)
assert set(rules)<={e['key']for e in refs},set(rules)-{e['key']for e in refs}
reassign={}
for ids,k,note in entries('owners.txt',3):
 assert k in data and note,k
 for key in ids.split():
  assert key not in reassign
  reassign[key]=(k,note)
assert set(reassign)<={e['key'] for e in refs+ext}
def source(e):
 k=own[e['c'],e['i']]
 if e['key']in reassign:
  k,reason=reassign[e['key']]
  assert any(c==e['c'] and x<=e['i']<=y for c,x,y,t in span[k]),(e,k)
 return k
def inspect(e):
 k=source(e)
 j=own[e['to_c'],e['to_i']]
 dest=j;why='';kind=''
 key=e['key']
 if key in rules:
  kind,z,why=rules[key]
  if z:dest=z
  assert kind in ('argument','part','hypothesis','notation','context','recall','proof','local','alternative','roadmap','correction','same','unresolved'),(key,kind)
  if kind in ('argument','part','proof','correction'):assert dest in data.get(k,[]),(key,k,dest)
  if kind=='recall':assert dest in prior.get(k,set()),(key,k,dest)
 elif '@pending'in(k,j):kind='unmapped'
 elif k in ['@guide','@cover','@roadmap','@front','@contents','@preview','@context','@bib','@review']:
  kind='roadmap'
 elif k==j and (e['i']>=e['to_i'] or (e['number']==k and e['to_i']==IX[k]['start'])):kind='same'
 elif j in data.get(k,[]):kind='argument'
 elif j in prior.get(k,set()):kind='transitive?'
 elif j==k:kind='forward?'
 else:kind='other?'
 return k,j,kind,dest,why
for e in refs:
 e['owner'],e['printed'],e['use'],e['target'],e['why']=inspect(e)
for e in ext:e['owner']=source(e)
def report():
 print('Files assigned',len(srcs)-sum(own[c,1]=='@pending'for c in srcs),'of',len(srcs),'lines',len(own)-sum(v=='@pending'for v in own.values()))
 print('Steps',len(data),'numbered',len(set(data)&set(IX)),'arcs',sum(map(len,data.values())),'missing',missing)
 print('Internal references',Counter(e['use'] for e in refs))
def show(ids,which='review'):
 for e in refs:
  if ids and '*'not in ids and e['c'] not in ids and e['owner']not in ids:continue
  if which=='review' and not e['use'].endswith('?'):continue
  if which=='mapped' and e['use']=='unmapped':continue
  if which=='forward' and (list(srcs).index(e['c']),e['i'])>=(list(srcs).index(e['to_c']),e['to_i']):continue
  print(e['key'],e['owner'],e['use'],e['target'],e['ref'],e['to_c'],e['to_i'],e['why'])
def complete():
 assert not missing and '@pending'not in own.values() and set(IX)<=set(data)
 assert not [e['key'] for e in refs if e['use'].endswith('?')or e['use']=='unmapped']
 assert all(not (i==j or ind[i]>ind[j]) for j in data for i in data[j])
 assert set(order)==set(data)
if __name__=='__main__':
 job=sys.argv[1] if sys.argv[1:]else 'report'
 if job=='report':
  report();show(sys.argv[2:])
 elif job in ('all','mapped','review','forward'):show(sys.argv[2:],job)
 elif job=='check':complete();report()
 elif job=='order':
  for k in order:print(ind[k],k,' '.join(data.get(k,[])))
 elif job=='impact':
  for k in sys.argv[2:]:print(k,len(later[k]),*(j for j in order if j in later[k]))
 elif job=='why':print(' -> '.join(chain(out,*sys.argv[2:4]))or 'No path')
 elif job=='parts':
  for k in keylist:
   if sys.argv[2:]and reg[k]not in sys.argv[2:]:continue
   print(k,location(k),titles[k],' '.join(data[k]))
