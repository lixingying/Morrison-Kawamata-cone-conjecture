#!/usr/bin/env python3
"""Replay the input inventory, propagation and graph tests from a frozen source tree."""
import argparse,os,sys
from pathlib import Path
if __name__!='__main__':raise ImportError('Use audit.py as a library')
if not __debug__:sys.exit('Use Python without -O to enable all checks.')
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--root',help='path to the Threefold-Cone-Argument directory')
ap.add_argument('--save',action='store_true',help='regenerate TSV tables in results')
ap.add_argument('--verified',action='store_true',help='require all records and no surviving defects anywhere after repairs')
ap.add_argument('--require-records',action='store_true',help='require a disposition for each registered step, use and source')
ap.add_argument('--require-clear',metavar='STEP',help='fail for mathematical blockers affecting this step in the frozen argument')
ap.add_argument('--allow-repairs',action='store_true',help='use the recorded mathematical repairs with --require-clear')
ap.add_argument('--check-tables',action='store_true',help='compare the published tables with a fresh computation')
ap.add_argument('--why',metavar='CLAIM',help='trace known defects and count outstanding checks')
ap.add_argument('--inspect',metavar='CLAIM',help='show each use and the evidence at this step')
ap.add_argument('--fail',metavar='ID',help='compute the impact of a hypothetical failure without changing a file')
ap.add_argument('--path',nargs=2,metavar=('FROM','TO'),help='find one shortest dependency path')
ap.add_argument('--order',action='store_true',help='print the topological order')
ap.add_argument('--pending',action='store_true',help='list the next proof steps needing a second reading')
ap.add_argument('--test',action='store_true',help='run cycle and dependency regression tests')
ap.add_argument('--direct',metavar='STEP',help='compare the one-line proof without Lemma 10.4, with an optional --fail simulation')
ap.add_argument('--independent14',metavar='STEP',help='use the independent Chapter 14 proofs, with optional --fail')
args=ap.parse_args()
if args.allow_repairs and not args.require_clear:ap.error('--allow-repairs requires --require-clear')
if args.require_clear and (args.direct or args.independent14 or args.fail):ap.error('--require-clear is for the baseline graph only')
if args.independent14 and args.direct:ap.error('Select one alternative proof at a time.')
if args.root:os.environ['ROOT']=str(Path(args.root).resolve())
from audit import *
from branches import test_branch,query,affected
from alternates import test_alternates,query14,effect14
def must(k):
 if k not in data:sys.exit('Unknown step '+k)
def summary():
 report()
 print('Second reading',len(nodes),'of',len(data),'steps and',len(edges),'of',sum(map(len,data.values())),'applications')
 print('Source records',len(bib_log),'of',len(bib),'and printed uses',len(cit_log),'of',len(ext),'+',len(implicit),'unprinted inputs')
 for allow in (False,True):
  print(('With recorded repairs' if allow else 'Frozen proof'),dict(Counter(global_status(k,allow) for k in order)))
 print('This checks the registration and propagation. The mathematics is in the written evidence.')
def tests():
 from routes import test_routes
 test_routes()
 from exposure import test_exposure
 test_exposure()
 from obligations import test_assumptions
 test_assumptions()
 # The formal scale calculation is conditional on geometric comparisons.
 assert {'7.17','7.19','7.15'}<=prior['7.ScaleUniform']
 assert {'7.ScaleUniform','7.Supremum','7.16'}<=prior['7.ScaleBad']
 assert not {'7.1','7.18','7.20'}&prior['7.ScaleBad']
 assert not {'7.11','7.Triangulation'}&prior['7.MoveSupport']
 assert {'7.Comparison','7.Shrink','7.2'}<=prior['7.MoveSupport']
 assert '7.Extension' not in prior['7.Bootstrap']
 from access import test_access
 test_access()
 from formalbridge import test_formal
 test_formal()
 from scope import test_scope
 test_scope()
 from linkrecord import test_links
 test_links()
 from side import test_side
 test_side()
 test_branch()
 test_alternates()
 # Check for an actual return path before and after intentionally introducing one.
 for example in [{'A':['A']},{'C':['B'],'B':['A'],'A':['C']}]:
  assert len(kahn(example))<len(example) and scc(example)
  try:TopologicalSorter(example).prepare()
  except CycleError:pass
  else:raise AssertionError('missed cycle')
 g={k:list(l)for k,l in data.items()}
 assert path('1.Degree','Pair.R')
 g['1.Degree'].append('Pair.R')
 assert len(kahn(g))<len(g) and 'Pair.R'in set(sum(scc(g),[]))
 assert not path('9.Unrestricted','25.Cone')
 # The periodic proof replays selected arguments, without a compact approximation of the quotient.
 assert not path('14.1','16.1') and path('14.Energy','16.1')
 assert not path('16.3','16.1') and path('16.Compact','16.1')
 assert '19.Degree' in impact('16.Coclosed') and '16.1' not in impact('16.Coclosed')
 assert not path('19.Bump','16.Coclosed') and not path('16.RankThree','19.Bump')
 assert impact('16.RankThree') == {'16.RankThree'}
 assert impact('16.HodgeThree') == {'16.HodgeThree','16.3'}
 assert '15.1' in impact('17.Tests') and '15.1' not in impact('17.1')
 assert not path('16.1','15.1') and not path('15.1','16.1')
 # In the sweep, a statement with both clauses and its restricted uses have separate proofs.
 assert {'17.2','17.3','17.4','17.Three','20.11','24.Angle','25.Cone'} <= impact('17.Cup')
 assert not {'17.Four','24.Four','19.Degree','15.1'}.intersection(impact('17.Cup'))
 assert {'17.Four','24.Four'}<=impact('17.Complex') and '17.Three' not in impact('17.Complex')
 assert {'17.Three','17.Four','17.4'}<=impact('17.Diff')
 assert '19.Degree' in impact('17.Coordinate') and '19.Degree' not in impact('17.Diff')
 # The last-length test is specific to the compact specialization. Both proofs use first variation.
 assert impact('18.WeightTest')=={'18.WeightTest'}
 assert impact('18.Last')=={'18.Last','18.1','18.2'}
 assert {'18.1','18.6','25.Cone'} <= impact('18.4')
 # Separate the unrestricted variation and the local inverse from the vertical implication.
 assert {'18.1','18.6','20.5','21.3','24.Flat','25.Cone'} <= impact('18.Variation')
 assert {'20.5','21.3','24.Flat'} <= impact('18.Inverse')
 assert not path('18.4','20.5')
 assert not {'18.5','20.Product'}.intersection(impact('18.4'))
 assert {'18.1','18.6','19.Rank'}<=impact('18.Center')
 assert '18.5' not in impact('18.Center') and '18.1' not in impact('18.Matrix')
 assert '20.Product' in impact('18.Read') and '18.6' in impact('18.Collar')
 # On the two-dimensional transverse space, test the two different period hypotheses separately.
 assert {'19.Ambient','19.Hodge','19.Rank','19.1','20.Line'} <= impact('19.Bump')
 assert '19.2' not in impact('19.Bump') and '19.Circle' not in impact('19.Bump')
 assert {'19.2','19.Orbit','19.1'} <= impact('19.Circle')
 assert not {'19.Bump','19.Rank','19.Hodge','20.Line'}.intersection(impact('19.Circle'))
 assert not {'19.Hodge','19.ZeroTrace','19.2'}.intersection(impact('18.6'))
 assert {'19.3','19.Normal','19.1'} <= impact('18.6')
 assert not path('19.Surface','19.Flux') and not path('19.Degree','19.Surface')
 # Three uses of continuous charts and the two different minimum assumptions.
 assert not {'11.5','12.1','13.5','20.11'}.intersection(prior['20.4'])
 assert {'20.Rank','20.Travel','20.Regular','20.Uniform','20.Capacity'} <= prior['20.4']
 assert {'20.5','20.10','20.6','20.1'} <= impact('20.4')
 assert not {'20.9','21.1','24.Flat'}.intersection(impact('20.4'))
 assert not {'20.5','20.6','20.7','20.8','20.BasisCost'}.intersection(prior['20.10'])
 assert {'20.6','20.7','20.8','20.1'} <= impact('20.BasisCost')
 assert not path('20.11','20.1') and not path('20.1','20.11')
 assert '20.Zero' in prior['20.1'] and '17.Three' in prior['20.11']
 assert not path('25.Cone','Q1') and path('25.Cone','Target')
 assert not path('25.Cone','R1') and not path('25.Cone','S3')
 assert not path('S1','S2') and not path('R6','S2')
 # Specializing a map, numerical classes, an inequality, or a matched system.
 assert {'S.Valuation','S.Spread','S.Projection','S.Graph'} <= prior['S4']
 assert 'S4' not in prior['S5'] and 'S5' not in prior['S4']
 assert not {'S6','S7','R3','R4','S.Mark'}.intersection(prior['S5'])
 assert {'S.Positive','S.Double','S.Algebra','S.Proj','S.Descent','S6'} <= prior['S7']
 assert {'S.Mark','S.Avoid','S.Lift','S4','S5','S.ChamberModel'} <= prior['S8']
 assert not {'S9','S1','S12','S.Finite','S.Inject','S.Extend','S.Galois'}.intersection(prior['S8'])
 assert {'S8','S9','S.Finite','S.Inject','S.Galois','S.Index','S.Types','S.Extend'} <= prior['S1']
 assert not {'S2','S10','S11','S12','S.Cover','S.FiniteByCover','R6'}.intersection(prior['S1'])
 assert {'S.Compare','S.Lift','S.Interval','1.Fixed'} <= prior['S10']
 assert not {'S8','S9','S1','S2','S.Avoid','S4'}.intersection(prior['S10'])
 assert {'S10','S.Equality','1.Differential'} <= prior['S11']
 assert {'S12','S.Cover','S.Chambers','S8','S.Open','1.Good3','S.Restriction'} <= prior['S2']
 assert not {'S.FiniteChains','S.OverBase','S.CutCover','S.Cut','S.FibreTest'}.intersection(prior['S2'])
 assert impact('S.FibreTest') == {'S.FibreTest'}
 assert {'S.FiniteChains','S.OverBase','S.Cut','S.Cover'} <= prior['S.CutCover']
 assert {'S1','S.Restriction','S.Chambers','S2','R1','R6'}.isdisjoint(prior['S.CutCover'])
 assert not {'S.CutCover','S.Cut','S.OverBase','S.FiniteChains'}.intersection(impact('S.346.c1.1'))
 assert 'S.CutCover' in impact('X.S.Length') and 'Pair.S' not in impact('X.S.Length')
 assert not {'S1','S9','S10','S11','S.Finite','S.FiniteByCover','S.Formal','S.Types','S.Inject','S.Translates','R6','R.Moduli','R2'}.intersection(prior['S2'])
 assert {'S1','S.Formal'} <= impact('S/Sz') and not {'S2','S3','Pair.S'}.intersection(impact('S/Sz'))
 assert {'S2','S3','S1','Pair.S'} <= impact('S.Avoid') and 'Pair.R' not in impact('S.Avoid')
 assert {'R.Factor','R.Index','R.Terminalize','R.Smoothing','R9','S13','S2','R.Divisorial','R.Flip','R.High'} <= prior['S3']
 assert not {'S1','R2','R1','R6','R.Terminal','R.Klt','R.Boundary'}.intersection(prior['S3'])
 assert 'S3' not in impact('10.4') and {'Pair.S','Pair.R'} <= impact('10.4')
 # The existence theorem, the lifting over a given family and the two separation arguments.
 assert not {'R2','S2','R6','S1'}.intersection(impact('R.Arc'))
 assert {'Pair.R','Pair.S'} <= impact('R.Arc')
 assert not {'R2','S2','R6','S1'}.intersection(impact('R.Smoothing'))
 assert {'R2','R6','S1','S2'} <= impact('R3')
 assert impact('R.TargetTest') == {'R.TargetTest'}
 assert impact('R.Residue') == {'R.Residue'}
 assert {'R2','R6','S1','S2'} <= impact('R.Inversion')
 assert impact('R/KMod') == impact('R.Moduli') == {'R.Moduli'}
 assert 'R6' in impact('R.Separate') and not {'S1','S2'}.intersection(impact('R.Separate'))
 # Keep the numerical inequality separate from its cone consequence.
 assert {'R3','R4','R5','R.Compare'} <= prior['R.PrimeBound']
 assert not {'R6','R7','R8','R.Converse','R.Optimize','R.Compact','R.Equivalence','R.Smoothing'}.intersection(prior['R.PrimeBound'])
 assert {'R.PrimeBound','R.Converse','R.Forward','R6','R7'} <= prior['R2']
 assert {'R.Uniform','R7','R.Lower'} <= prior['R.Compact']
 assert not {'R.Limits','R.Minimize','R.Strict','R.Optimize','R.Converse'}.intersection(prior['R.Compact'])
 assert not path('R.Converse','R.Forward') and not path('R.Forward','R.Converse')
 assert not path('R6','R9') and not path('R.Terminal','R9')
 assert {'R.Fixed','R.Connected','R.Siegel','R.Lifts','R.Descend'} <= prior['R9']
 assert {'R.Factor','R.Index','R.Terminalize','R.Smoothing','R9','R2','R.Divisorial','R.Flip','R.High'} <= prior['R1']
 assert 'R1' not in impact('10.4') and 'Pair.R' in impact('10.4')
 assert not path('R.Moduli','Pair.R') and not path('R.Density','R9')
 # The cylinder and compact proofs use different inputs to the same local identity.
 assert {'21.Cover','21.Measures'} <= prior['21.4']
 assert '21.Cover' in prior['21.Edges'] and '21.Measures' not in prior['21.Edges']
 assert not path('21.Measures','21.Cover')
 assert {'21.Axial','21.Plane','21.Field','21.Norm','23.Trace'} <= prior['21.1']
 assert not {'20.1','20.2','20.4','20.5','20.9','22.4','23.Field','23.Plane','23.Weight'}.intersection(prior['21.1'])
 assert not path('23.3','21.1') and not path('21.1','23.3')
 assert path('23.Local','21.1') and path('23.Local','23.3')
 # The calibrated line, the Poisson multiplier and the norm of the angular field.
 assert '9.Log' in prior['22.4'] and '9.12' not in prior['22.4']
 assert {'22.Marked','22.Face','22.Values','22.Axis','22.Capacity'} <= prior['22.4']
 assert not {'20.11','20.1','23.2','23.Field'}.intersection(prior['22.4'])
 assert '22.4' not in prior['23.Estimate'] and '22.4' in prior['23.Capacity']
 assert {'23.Margins','23.Capacity','23.Bound'} <= prior['23.2'].intersection(prior['23.3'])
 assert {'20.11','23.Solve','23.Weight','23.Plane'} <= prior['23.2']
 assert not {'20.11','23.Solve','23.2','23.Weight','23.Plane','23.Trace'}.intersection(prior['23.3'])
 assert not {'23.Area','23.Field','23.3','23.Trace'}.intersection(prior['23.2'])
 assert not {'23.2','23.3','23.Field','22.4'}.intersection(prior['23.Trace'])
 assert {'23.Area','23.Field','23.LinePart','23.PlanePart'} <= prior['23.3']
 assert {'23.2','23.3','23.Trace','23.Divergence'} <= prior['23.1']
 assert not path('23.Bounded','23.1')
 assert path('10.4','24.2') and not path('10.4','10.Direct')
 assert {'10.4','10.One'} <= prior['24.Six']
 assert not {'24.Five','24.Angle','24.Triangle','24.Four'}.intersection(impact('10.One'))
 assert {'23.1','21.1'} <= prior['24.Angle']
 assert not {'20.4','21.1','21.3','23.1','22.4','17.Four'}.intersection(prior['24.Triangle'])
 assert {'20.Travel','20.LocalVar','20.Polygon','24.Edges'} <= prior['24.Triangle']
 assert {'24.Align','24.Average','24.Selection','24.Uniform','24.Sign','10.Bump'} <= prior['24.Period']
 assert {'24.Six','24.Five','24.Four','24.Angle','24.Triangle','24.Period'} <= prior['24.2']
 # Keep the choice of continuous scale and the agreement probability independent of detection.
 assert {'9.13','25.Chart','25.1'}<=prior['25.2']
 assert not {'24.2','25.3','25.Continuity','25.Detection'}.intersection(prior['25.2'])
 assert not {'24.2','25.2','25.Detection','25.4'}.intersection(prior['25.3'])
 assert {'24.2','25.2','25.3','25.Detection','8.2'}<=prior['25.4']
 # The two independent natural identifications and both estimates on the compact complement.
 assert {'25.Base','25.Smooth','25.Home'} <= prior['25.Wall']
 assert not {'25.Home','25.Wall','25.Distance'}.intersection(prior['25.Second'])
 assert '25.Second' not in impact('M/arXiv-1404.0445')
 assert '25.Second' in impact('M/arXiv-2408.10747')
 assert '25.Wall' in impact('M/arXiv-1404.0445')
 assert '25.Wall' not in impact('M/arXiv-2408.10747')
 assert '25.Upper' in prior['25.Close'] and '25.Jumps' not in prior['25.Close']
 assert {'25.Close','25.Jumps','25.Continuity'}<=prior['25.Distance']
 assert not {'25.5','25.4','25.Sign'}.intersection(prior['25.Distance'])
 assert {'25.Ample','25.Distance','25.Resolution','25.Sign','25.Pullback'}<=prior['25.6']
 # The effectivity assertion is separate from the bound. The converse is not used in finiteness.
 assert not {'2.10','1.Good3','25.Cone','25.Target'}.intersection(prior['25.Hull'])
 assert {'1.Bound','25.Bound','25.C'}<=prior['25.Hull']
 assert {'25.Hull','2.10','1.Good3'}<=prior['25.Cone']
 assert {'25.Cone','25.Fixed','25.Moving','25.Faces','Q.Real'}<=prior['25.7']
 assert not {'25.Fixed','25.Faces','25.Moving','Q.Real','25.Target','25.7'}.intersection(prior['25.Cone'])
 assert impact('25.Converse')=={'25.Converse'}
 assert {'25.Lattices','25.Substitute','25.Balls'}<=prior['25.8']
 assert {'25.Bound','25.Push'}<=prior['25.Compare'] and '25.8' not in prior['25.Compare']
 assert '25.Compare' not in prior['25.8'] and '25.Cone' not in prior['25.Compare']
 assert 'S2' not in impact('R6') and 'Pair.R' in impact('R6')
 # Question 1.5. An implication is distinct from substituting its geometric hypothesis.
 assert {'Q.Positive','Q.Aug','Q.ByCone','Q.Compare','Q.Strict','Q7','Q.Moving'} <= prior['Q1']
 assert not {'10.4','25.Cone','25.7','25.Hull','Q.Finite','Q.Real','Q2','S2','R1','R9'}.intersection(prior['Q1'])
 assert {'Q1','R9','Q.Finite','Q.ByCone'}<=prior['Q2']
 assert not {'25.Cone','10.4','Q.Real','S2','R1'}.intersection(prior['Q2'])
 assert {'25.Cone','Q.Real','Q2','25.Fixed','10.4'}<=prior['Target']
 assert not {'Q.Singular','25.7','Q.UnconditionalReal','R1','S3'}.intersection(prior['Target'])
 assert not {'Q.Finite','Q.Aug','Q.ByCone','25.Faces','Q.Real','25.Cone'}.intersection(prior['Q.Positive'])
 assert {'Q.Fibres','Q.Torsor','Q.Nonvanish','Q.Rigidity','Q6','Q.Minimal'}<=prior['Q7']
 assert 'Q.One' not in prior['Q7'] and 'Q7' not in prior['Q.One']
 assert 'Q.Nonelliptic' not in prior['Q.One'] and 'Q.Degree' not in prior['Q.FibreSpan']
 assert impact('Q.128.c2.1')==set() and 'Target' in impact('Q.128.c1.1')
 assert {'25.Fixed','25.Model','25.Constituent'}<=prior['Q.Real']
 assert impact('Q.Galois')=={'Q.Galois'} and impact('Q.Dual')=={'Q.Dual'}
 assert 'Q.Positive' not in prior['Q.Singular'] and 'Q.ByCone' in prior['Q.Singular']
 # Independent reconstruction of all effects.
 for u in data:
  reach={u}
  for k in order:
   if reach.intersection(data[k]):reach.add(k)
  assert reach==impact(u)
  for j in data[u]:
   assert impact(keyedge(j,u))==reach and j not in reach
   assert ind[j]<ind[u]
 assert dict(zip(order,range(1,len(order)+1)))==ind
 for book in bitems:
  assert impact(book)==set().union(*(impact(k)for k in bybook[book]))
 for u in set().union(*problems.values()):assert impact(u)=={k for k in order if u in problems[k]}
 assert len(useids)==len(ext)==len(set(byuse)-set(implicit))
 assert sum(y-x+1 for c,f,x,y,k,t in sections() if t=='primary')==len(own)
 assert all(len(data[k])==len(set(data[k])) for k in data)
 print('Passed cycle injections, all origin and application failure tests, bibliography propagation, branch checks and line coverage.')
if args.test:tests()
if args.save:save()
if args.check_tables:
 import tempfile
 with tempfile.TemporaryDirectory() as b:
  os.chdir(b)
  try:
   save()
   for p in Path('results').glob('*.tsv'):
    assert (BASE/p).read_bytes()==p.read_bytes(),('stale table',p)
  finally:os.chdir(BASE)
 print('All exported tables match.')
if args.independent14:
 must(args.independent14);query14(args.independent14)
if args.direct:
 must(args.direct);query(args.direct)
if args.fail:
 try:a=effect14(args.fail) if args.independent14 else affected(args.fail) if args.direct else impact(args.fail)
 except ValueError as e:sys.exit(str(e))
 print('Failure at',args.fail,'affects',len(a),'steps, including',len(a & set(IX)),'numbered assertions.')
 print(ids(a) or 'No registered dependency.')
if args.path:
 u,k=args.path;must(k)
 try:print(' -> '.join(path(u,k))or'No registered path.')
 except ValueError as e:sys.exit(str(e))
if args.order:
 for k in order:print(ind[k],k,global_status(k),titles[k],'<-',ids(data[k]))
if args.why or args.inspect:
 k=args.why or args.inspect;must(k)
 from obligations import scope_status,original
 scope_status(k)
 print(k,titles[k],srcs[reg[k]],location(k))
 print('Frozen proof',global_status(k),'| with recorded repairs',global_status(k,True))
 print(len(outstanding[k]),'outstanding proof checks,',len(srcIssues[k]),'source issues or pending checks')
 print(len(prior[k]),'prerequisites in total,',len(later[k]),'downstream steps')
 for u in sorted(problems[k],key=natural):
  print(' -> '.join(path(u,k)),('(repair recorded)' if u not in fixed[k] else '(unresolved)'))
 if args.inspect:
  print(notes[k],*check(k))
  from obligations import rules_at
  for h,d in rules_at.get(k,{}).items():
   if h in original(k)[1].split():
    print('  discharge',h,d.kind,*d.proofs,*('@'+q for q in d.stronger),d.site,d.reason)
  for j in sorted(data[k],key=ind.get):print('  <-',j,global_status(j),useSite(j,k),use(j,k)[0],use(j,k)[2])
  for u in byowner[k]:print('  book',u,*byuse[u][1:])
  print('Direct dependents',ids(out[k]))
if args.pending:
 for k in order:
  if k not in nodes:
   print(ind[k],k,titles[k],'<-',ids(j for j in data[k] if j not in nodes))
if not any([args.independent14,args.direct,args.fail,args.path,args.why,args.order,args.pending,args.inspect]):summary()
if args.require_clear:
 k=args.require_clear;must(k)
 from obligations import original
 print('Further named hypotheses of this implication',original(k)[0] or 'none')
 defects=fixed[k] if args.allow_repairs else problems[k]
 print(k,global_status(k,args.allow_repairs),'under its stated premises.',len(srcIssues[k]),'source flags, counted separately.')
 if outstanding[k] or defects:sys.exit('Mathematical blockers or outstanding records affecting '+k+' = '+ids(outstanding[k]|defects))
 print('No registered mathematical blockers for this implication. This is not a proof certificate.')
if args.verified or args.require_records:
 from obligations import missing,at,final_goals
 assert not missing() and not any(at[k] for k in final_goals)
 assert not set(data)-set(nodes) and len(edges)==sum(map(len,data.values()))
 assert not set(useids)-set(cit_log) and not set(bitems)-set(bib_log)
 assert not any(outstanding.values())
 print('Each registered step, dependency, citation and bibliography entry has a disposition. Defects and imprecise citations can remain.')
if args.verified:
 if any(fixed.values()):sys.exit('Surviving mathematical defects after repairs = '+ids(set.union(*fixed.values())))
 assert all(t[0] not in ('unverified','pending')for t in bib_log.values())
 assert all(t[2] not in ('unverified','pending')for t in cit_log.values())
 print('Every registered check has a disposition with no remaining proof defects. This does not certify mathematical correctness.')
