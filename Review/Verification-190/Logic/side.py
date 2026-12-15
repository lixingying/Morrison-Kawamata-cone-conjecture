"""Look backwards from the four conclusions and review everything outside the union."""
from exposure import *
assessment_goals=('25.7','Pair.R','Pair.S','Target')
live={k for k in data if any(need(t,k) for t in assessment_goals)}
outside=set(data)-live
side={}
for ks,kind,ts,note in entries(Path('side.txt'),4):
 assert kind in ('alternative','test','parts','repeated','separate','context','rejected')
 assert note and ts and set(ts.split())<=live,(ks,'unrelated',ts)
 for k in ks.split():
  assert k in outside and k not in side,k
  side[k]=kind,ts,note
assert set(side)==outside,(outside-set(side),set(side)-outside)
pointers=defaultdict(list)
for r in refs:
 k=own[r['to_c'],r['to_i']]
 if k in outside and r['owner'] in live:
  pointers[k].append(r)
def outside_rows():
 for k in group(outside,None):
  kind,ts,note=side[k]
  yield k,location(k),titles[k],global_status(k),kind,ts,' '.join(r['key']for r in pointers[k]),ids(d for d in order if k in data[d]),note
def outside_uses():
 for k in group(outside,None):
  for r in pointers[k]:
   yield r['key'],r['owner'],k,r['use'],r['target'],r['why']
def export_side():
 tsv('SideResults','Step|Lines|Title|Frozen status|Role|Related steps in the four derivations|References from these derivations|Direct users|Finding',outside_rows())
 tsv('SideReferences','Reference|Caller on a main route|Destination by line|Role|Actual object|Check',outside_uses())

def test_side():
 # Every registered variant is acyclic even with all additional edges included.
 traverse=set(assessment_goals)
 for k in reversed(top):
  if k in traverse:traverse.update(whole[k])
 assert traverse==live
 assert not any(j in outside for k in live for j in whole[k])
 assert set(k for k in outside if k in IX)==set('1.5 1.6 6.3 7.21 9.10 10.1 11.5 16.3 17.1 17.2 17.3 17.4 18.1 18.2 21.2 25.8 R8 S1 S9 S10 S11'.split())
 for key,u,k,why,v,note in outside_uses():
  assert why in ('local','hypothesis','part','proof'),key
  assert note,key
  if why in ('proof','part'):assert v in data[u] and v in live,(key,u,v)
 assert {'10.1','25.8'}<=outside and {'10.1','25.8'}<=impact('10.4')
 assert not live&impact('9.Unrestricted')
 assert '17.Three' in prior['20.11'] and '17.Four' not in prior['20.11']
 assert '17.Four' in prior['24.Four'] and '17.Three' not in prior['24.Four']
 print('Reviewed',len(outside),'steps outside the four conclusions and',len(list(outside_uses())),'pointers from their proofs.')
if __name__=='__main__':
 test_side()
 print(Counter(a for a,b,c in side.values()))
 print(Counter(x[3]for x in outside_uses()))
 print('Affected outside',ids(impact('10.4') & outside))
