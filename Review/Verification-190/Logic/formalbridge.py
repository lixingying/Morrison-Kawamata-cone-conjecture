"""Compare the two compiler reports with separately recorded geometric obligations."""
from audit import *
import csv
def read_formal(name):
 with (Path('formal')/name).open(encoding='utf-8') as f:
  values=list(csv.reader(f,delimiter='\t'))
 assert values[0][:2]==['Source','Declaration']
 d={u:(s,t) for s,u,t in values[1:]}
 assert len(d)==len(values)-1
 return d
axioms=read_formal('Checks.tsv')
types=read_formal('Types.tsv')
linked={}
for src,shortlist,steps,role,why in entries(Path('formal/roles.txt'),5):
 assert role in ('application','intermediate','auxiliary') and why
 assert set(steps.split())<=set(data),steps
 for n in shortlist.split():
  key=src+'.'+n
  assert key in types and key not in linked,key
  assert types[key][0]==src+'.lean'==axioms[key][0],key
  assert types[key][1].startswith('@'+key+' :') or types[key][1].startswith(key+' :'),key
  linked[key]=(role,steps,why)
assert set(linked)==set(types)==set(axioms),(set(types)-set(linked))
def formal_rows():
 for key,(s,t) in types.items():
  role,steps,why=linked[key]
  yield s,key,role,steps,why,t,axioms[key][1]
def export_formal():
 tsv('LeanScope','Source|Declaration|Use in comparison|Related steps|Geometric obligations and scope|Compiler type with parameters|Reported axioms',formal_rows())
def test_formal():
 assert len(axioms)==70
 for key,(s,t) in axioms.items():
  assert set(t.split(', '))<={'propext','Classical.choice','Quot.sound'},key
 assert 'Limits' in types['ScaleSelection.Family.uniform'][1]
 assert 'Step' in types['DualRay.Gauge.bounded_of_step'][1]
 assert 'Witness' in types['FourthLength.period_estimates'][1]
 assert 'Persistent' in types['GeodesicMaximal.whole_segment'][1]
 assert 'Estimates' in types['LastDirection.energies'][1]
 assert 'Comparison' in types['Specialization.Comparison.lift_of_types'][1]
 print('Matched',len(axioms),'recorded compiler types and axiom lists to the mathematical comparison. Run formal/recheck.py to recompile.')
if __name__=='__main__':
 test_formal()
 print(Counter(a for a,_,_ in linked.values()))
