"""A separately specified proof of the one-line case, with no use of Lemma 10.4."""
from audit import *
joint={'9.154.c3.1':'9.Unrestricted','10.Strip>10.4':'10.4'}
def groups(xs):return {joint.get(x,x)for x in xs}
# Both marks of one defect must have the same users.
for a,b in joint.items():
 assert impact(a)==impact(b) and impact(a)
ALT='10.Direct';DEST='10.One'
evidence='The full-strip contradiction proves exactly the one-line conclusion under its given hypotheses. The original use of Lemma 10.4 is replaced as a whole. Lines 231–247 supply the strip argument and line 250 supplies the stronger input on the entire strip. See the checks for 10.Balls and 10.Direct.'
g={k:list(jj) for k,jj in data.items()}
g[DEST]=[ALT]
bo=kahn(g)
assert set(bo)==set(data) and not scc(g)
TopologicalSorter(g).prepare()
bup=closure(g,bo)
bout=reverse(g)
bdown=closure(bout,reversed(bo))
assert ALT in bup[DEST]
for k in ('10.1','24.2','25.Cone','Pair.R','Pair.S','Target'):
 assert ALT in bup[k] and not bup[k].intersection({'10.4','10.Support'})
 assert {'10.Balls','4.1','10.Net','10.Strip','10.Period'}<=bup[k]
def affected(key):
 if '>' in key:
  a,b=key.split('>',1)
  if a in g.get(b,[]):return {b}|bdown[b]
  if a in data.get(b,[]):return set()
  raise ValueError(key)
 s=set(stems(key))
 return s.union(*(bdown[k]for k in s))
def flow(allow=False):
 bad={};todo={}
 for k in bo:
  if k==DEST:
   bad[k]=set(bad[ALT])
   todo[k]=set(todo[ALT])
  else:
   bad[k]=set.union(newissues[k] if allow else direct[k][0],*(bad[j]for j in g[k]))
   todo[k]=set.union(direct[k][1],*(todo[j]for j in g[k]))
 return bad,todo
bissues,btodo=flow()
bopen,_=flow(True)
def test_branch():
 assert not path('10.4',ALT) and not path('10.Support',ALT)
 assert affected('10.4')=={'10.4'}
 assert affected('10.Strip>10.4')=={'10.4'}
 assert not affected('10.4>10.One')
 assert '25.Cone' in affected('10.Strip')
 assert '25.Cone' in affected('10.Balls')
 assert '25.Cone' in affected(ALT+'>'+DEST)
 for k in bo:
  start={k}
  for u in bo:
   if start.intersection(g[u]):start.add(u)
  assert start==affected(k)
  if k not in later[DEST]|{DEST}:
   assert bissues[k]==problems[k] and bopen[k]==fixed[k] and btodo[k]==outstanding[k]
 for name in set.union(*bissues.values()):
  assert affected(name)=={k for k in bo if name in bissues[k]}
 assert not bissues[DEST] and not btodo[DEST]
 assert '10.4' in problems[DEST] and '10.4' not in bissues[DEST]
def write_branch():
 tsv('DirectRoute','Step|Original prerequisites|Alternative prerequisites|Original defects|Alternative defects|Alternative after other repairs|Checks pending on alternative|Depends on 10.4|Depends on full strip|Replacement proof',
     ((k,ids(data[k]),ids(g[k]),ids(problems[k]),ids(bissues[k]),ids(bopen[k]),len(btodo[k]),'yes' if '10.4' in bup[k] else 'no','yes' if '10.Strip' in bup[k] else 'no',evidence if k==DEST else '')for k in bo if k in later[DEST]|{DEST,ALT,'10.Strip','10.Balls','10.4','10.Support'}))
 tsv('IssueGroups','Issue|Recorded findings|Affected steps including origin|Numbered items including origin|Affected steps',
     ((base,ids(v for v in set.union(*problems.values()) if joint.get(v,v)==base),len(impact(base)),len(impact(base)&set(IX)),ids(impact(base)))for base in sorted(groups(set.union(*problems.values())),key=natural)))
def query(k):
 print('Replacement proof.',evidence)
 print('Target',k,'has',len(bup[k]),'transitive prerequisites with the replacement,',len(btodo[k]),'unchecked items')
 print('Issues in original proof',ids(problems[k]) or 'none')
 print('Issues on direct route',ids(bissues[k]) or 'none')
 print('Issues on direct route after other assessed changes',ids(bopen[k]) or 'none')
 print('Uses Lemma 10.4', '10.4' in bup[k], '| uses full strip', '10.Strip' in bup[k])
 print('Shortest path from alternative', ' -> '.join(chain(bout,ALT,k)) or 'none')
