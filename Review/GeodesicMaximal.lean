import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real

/-!
# A maximal estimate for a family of contractions

We formalize the probability argument used to control a metric property
on the entire segment from an initial point to a fixed target. The metric
input is persistence on a relative interval, stated explicitly below.
-/

noncomputable section
namespace GeodesicMaximal
open Set Filter MeasureTheory Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : X → X} {w : ℝ} {g : X → ℝ}

/-- The geometric contraction enters as an upper bound on the pushed
measure, discounted by a constant weight. -/
structure Step (μ : Measure X) (F : X → X) (w : ℝ) : Prop where
  pos : 0 < w
  le : w ≤ 1
  meas : Measurable F
  push : ENNReal.ofReal w • μ.map F ≤ μ

omit [IsProbabilityMeasure μ] in
theorem Step.comp (S : Step μ F w) (hg : Integrable g μ) :
    Integrable (fun x => w * g (F x)) μ := by
  have h : Integrable g (μ.map F) :=
    (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr S.pos)
      ENNReal.ofReal_ne_top).mp (hg.mono_measure S.push)
  exact (h.comp_measurable S.meas).const_mul w

omit [IsProbabilityMeasure μ] in
theorem Step.bound (S : Step μ F w) (hg : Integrable g μ)
    (gm : Measurable g) (hn : ∀ x, 0 ≤ g x) :
    ∫ x, w * g (F x) ∂μ ≤ ∫ x, g x ∂μ := by
  have h := integral_mono_measure S.push
    (Eventually.of_forall (fun x => hn x)) hg
  rw [integral_smul_measure, ENNReal.toReal_ofReal S.pos.le,
    integral_map S.meas.aemeasurable gm.aestronglyMeasurable, smul_eq_mul] at h
  rw [integral_const_mul]
  exact h

/-- Largest nonnegative discounted partial sum up to a finite horizon. -/
def best (F : X → X) (w : ℝ) (g : X → ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun x => max 0 (g x + w * best F w g n (F x))

omit [MeasurableSpace X] in
theorem nonneg (n : ℕ) (x : X) : 0 ≤ best F w g n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

omit [MeasurableSpace X] in
theorem increase (hw : 0 ≤ w) (n : ℕ) (x : X) :
    best F w g n x ≤ best F w g (n+1) x := by
  induction n generalizing x with
  | zero => exact nonneg 1 x
  | succ n ih =>
    simp only [best]
    exact max_le_max le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih (F x)) hw))

theorem regular (S : Step μ F w) (gm : Measurable g) (gi : Integrable g μ) (n : ℕ) :
    Measurable (best F w g n) ∧ Integrable (best F w g n) μ := by
  induction n with
  | zero => exact ⟨measurable_const, integrable_const 0⟩
  | succ n ih =>
    exact ⟨measurable_const.max (gm.add (measurable_const.mul (ih.1.comp S.meas))),
      (integrable_const 0).sup (gi.add (S.comp ih.2))⟩

/-- The basic discrete weak type estimate. The proof integrates a single
pointwise inequality with zero outside the positive maximum set. -/
theorem discrete (S : Step μ F w) {B : Set X} (hB : MeasurableSet B)
    (a : ℝ) (n : ℕ) :
    let f := B.indicator (fun _ => (1 : ℝ))
    let D := {x | 0 < best F w (fun z => f z - a) n x}
    a * μ.real D ≤ μ.real B := by
  intro f D
  let u := fun z => f z - a
  let Z := best F w u n
  have fm : Measurable f := measurable_const.indicator hB
  have fi : Integrable f μ := (integrable_const _).indicator hB
  obtain ⟨zm,zi⟩ := regular S (g := u) (fm.sub measurable_const)
    (fi.sub (integrable_const _)) n
  have zz : ∀ x, 0 ≤ Z x := nonneg n
  have hD : MeasurableSet D := measurableSet_lt measurable_const zm
  have hpoint : (fun x => Z x + D.indicator (fun _ => a) x) ≤
      (fun x => f x + w * Z (F x)) := by
    intro x
    dsimp only
    by_cases hx : x ∈ D
    · have hp : 0 < Z x := hx
      have hk : Z x ≤ max 0 (f x - a + w * Z (F x)) := increase S.pos.le n x
      have he := (le_max_iff.mp hk).resolve_left (not_le.mpr hp)
      rw [indicator_of_mem hx]
      linarith
    · have hp : ¬ 0 < Z x := hx
      have hf : 0 ≤ f x := indicator_nonneg (fun _ _ => zero_le_one) _
      rw [indicator_of_notMem hx, add_zero]
      exact (le_of_not_gt hp).trans (add_nonneg hf (mul_nonneg S.pos.le (zz _)))
  have hi := integral_mono (zi.add ((integrable_const a).indicator hD))
    (fi.add (S.comp zi)) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_add zi ((integrable_const a).indicator hD),
      integral_add fi (S.comp zi),integral_indicator_const a hD, smul_eq_mul] at hi
  have hf : ∫ x, f x ∂μ = μ.real B := by
    unfold f
    rw [integral_indicator_const 1 hB, smul_eq_mul,mul_one]
  have hh := S.bound zi zm zz
  linarith only [hi,hf,hh]

omit [MeasurableSpace X] in
theorem partial_sum (hw : 0 ≤ w) (n : ℕ) (x : X) :
    ∑ j ∈ Finset.range n, w^j * g (F^[j] x) ≤ best F w g n x := by
  induction n generalizing x with
  | zero => simp [best]
  | succ n ih =>
    rw [best, Finset.sum_range_succ']
    apply le_trans _ (le_max_right 0 _)
    simp only [Function.iterate_succ_apply, pow_succ', Function.iterate_zero_apply,
      pow_zero, one_mul, mul_assoc, ← Finset.mul_sum]
    rw [add_comm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih (F x)) hw)

omit [MeasurableSpace X] in
theorem positive_of_block {a W : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (ha : 0 ≤ a) {B : Set X} {m k u : ℕ} (hW : W ≤ w ^ m)
    (hku : k + u ≤ m) (hsize : ↑(k + u) * a < (u : ℝ) * W)
    {x : X} (hhit : ∀ j < u, F^[k + j] x ∈ B) :
    0 < best F w (fun z => B.indicator (fun _ => (1 : ℝ)) z - a) m x := by
  let f := B.indicator (fun _ => (1 : ℝ))
  let val := fun j : ℕ => w ^ j * (f (F^[j] x) - a)
  have hcost (j : ℕ) : w ^ j * a ≤ a :=
    mul_le_of_le_one_left ha (pow_le_one₀ hw hw')
  have h1 : ∑ _j ∈ Finset.range k, -a ≤ ∑ j ∈ Finset.range k, val j := by
    apply Finset.sum_le_sum
    intro j _
    have hn : 0 ≤ f (F^[j] x) := indicator_nonneg (fun _ _ => zero_le_one) _
    unfold val
    linarith only [hcost j, mul_nonneg (pow_nonneg hw j) hn]
  have h2 : ∑ _j ∈ Finset.range u, (W-a) ≤ ∑ j ∈ Finset.range u, val (k+j) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hb := hW.trans (pow_le_pow_of_le_one hw hw'
      ((Nat.add_le_add_left hj'.le k).trans hku))
    have he : f (F^[k + j] x) = 1 := indicator_of_mem (hhit j hj') _
    unfold val
    rw [he]
    linarith only [hcost (k+j), hb]
  have h3 : 0 < ∑ j ∈ Finset.range (k+u), val j := by
    rw [Finset.sum_range_add]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add] at h1 h2 hsize
    linarith only [h1,h2,hsize]
  have hm : Monotone (fun j => best F w (fun z => f z - a) j x) :=
    monotone_nat_of_le_succ (fun j => increase hw j x)
  exact (h3.trans_le (partial_sum (F := F) (g := fun z => f z - a) hw (k + u) x)).trans_le (hm hku)

/-- The interval [c,e) occupies a fixed fraction of the initial interval
[0,e). The fraction is measured in the time coordinate of the contraction,
rescaled so the longest allowed time is one. -/
def Persistent (F : ℕ → X → X) (B : Set X) (W a : ℝ) (x : X) : Prop :=
  ∃ c e : ℝ, 0 ≤ c ∧ c ≤ e ∧ e ≤ 1 ∧ e * a < (e-c) * W ∧
    ∀ᶠ m : ℕ in atTop, ∀ j : ℕ, c * m ≤ (j : ℝ) → (j : ℝ) < e * m →
      (F m)^[j] x ∈ B

variable {maps : ℕ → X → X} {weights : ℕ → ℝ}
  {a W : ℝ} {B : Set X}

omit [IsProbabilityMeasure μ] in
theorem grids (S : ∀ m, Step μ (maps m) (weights m))
    (hw : ∀ m, W ≤ weights m ^ m) (hW : 0 < W) (ha : 0 < a)
    {x : X} (hp : Persistent maps B W a x) :
    ∀ᶠ m in atTop,
      0 < best (maps m) (weights m) (fun z => B.indicator (fun _ => (1 : ℝ)) z - a) m x := by
  obtain ⟨c,e,hc,hce,he,hgap,hp'⟩ := hp
  have hz := sub_pos.mpr hgap
  have hm : ∀ᶠ m : ℕ in atTop, (W+a) / ((e-c)*W-e*a) < (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hm,hp'] with m hsize hhit
  let k := ⌈c * (m : ℝ)⌉₊
  let n := ⌈e * (m : ℝ)⌉₊
  have hkn : k ≤ n := Nat.ceil_le.mpr
    ((mul_le_mul_of_nonneg_right hce (Nat.cast_nonneg m)).trans (Nat.le_ceil _))
  have hnm : n ≤ m := Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg m) he)
  have hkn' : k + (n-k) = n := Nat.add_sub_of_le hkn
  have hlt : ↑(k + (n-k)) * a < ((n-k : ℕ) : ℝ) * W := by
    rw [hkn', Nat.cast_sub hkn]
    have he0 := hc.trans hce
    have hu : ↑k < c*m+1 := Nat.ceil_lt_add_one (by positivity)
    have hv : ↑n < e*m+1 := Nat.ceil_lt_add_one (by positivity)
    have hlo : e*m ≤ (n : ℝ) := Nat.le_ceil _
    linarith only [(div_lt_iff₀ hz).mp hsize,mul_lt_mul_of_pos_right hu hW,
      mul_lt_mul_of_pos_right hv ha,mul_le_mul_of_nonneg_right hlo hW.le]
  apply positive_of_block (S m).pos.le (S m).le ha.le (hw m) (hkn'.trans_le hnm) hlt
  intro j hj
  apply hhit (k+j)
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  · have hsmall : k+j < n := (Nat.add_lt_add_left hj k).trans_eq hkn'
    exact lt_of_not_ge (fun h => (not_le.mpr hsmall) (Nat.ceil_le.mpr h))

/-- A set eventually detected on every grid inherits the same probability
bound. This argument uses increasing unions and allows arbitrary sets. -/
theorem limit_bound {A : Set X} {D : ℕ → Set X} {b : ℝ}
    (hb : 0 ≤ b) (hD : ∀ n, μ.real (D n) ≤ b)
    (he : ∀ x ∈ A, ∀ᶠ n in atTop, x ∈ D n) : μ.real A ≤ b := by
  let V := fun m => {x | ∀ n ≥ m, x ∈ D n}
  have hm : Monotone V := fun _ _ h _ hx n hn => hx n (h.trans hn)
  have hi : A ⊆ ⋃ m, V m := by
    intro x hx
    obtain ⟨k,hk⟩ := eventually_atTop.mp (he x hx)
    exact mem_iUnion.mpr ⟨k,hk⟩
  apply ENNReal.toReal_le_of_le_ofReal hb
  apply le_trans (measure_mono hi)
  rw [hm.measure_iUnion]
  refine iSup_le ?_
  intro m
  have hsub : V m ⊆ D m := fun _ hx => hx m le_rfl
  apply le_trans (measure_mono hsub)
  rw [← ofReal_measureReal (μ := μ) (s := D m)]
  exact ENNReal.ofReal_le_ofReal (hD m)

/-- Weak estimate for every set of starting points with a persistent hit.
Neither invertibility nor measure preservation is required of each step. -/
theorem maximal (S : ∀ m, Step μ (maps m) (weights m))
    (hw : ∀ m, W ≤ weights m ^ m) (hW : 0 < W) (ha : 0 < a)
    (hB : MeasurableSet B) {A : Set X}
    (h : ∀ x ∈ A, Persistent maps B W a x) :
    μ.real A ≤ μ.real B / a := by
  let D := fun m => {x |
    0 < best (maps m) (weights m) (fun z => B.indicator (fun _ => (1 : ℝ)) z - a) m x}
  apply limit_bound (D := D) (by positivity)
  · intro n
    exact (le_div_iff₀' ha).mpr (discrete (S n) hB a n)
  · exact fun x hx => grids S hw hW ha (h x hx)

/-- The second coordinate is the initial point, the first is the target.
The two half-segment estimates use the same hitting set with swapped inputs.
All maps and weights may depend on the target. -/
theorem whole_segment {D : Set (X × X)} (hD : MeasurableSet D)
    (hB : MeasurableSet B) (hW : 0 < W) (ha : 0 < a)
    (h : ∀ y : X, ∃ (F : ℕ → X → X) (w : ℕ → ℝ),
      (∀ m, Step μ (F m) (w m)) ∧ (∀ m, W ≤ w m ^ m) ∧
        ∀ x, (y,x) ∈ D → Persistent F B W a x) :
    (μ.prod μ).real (D ∪ Prod.swap ⁻¹' D) ≤ 2 * (μ.real B / a) := by
  have hp : (μ.prod μ).real D ≤ μ.real B / a := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    rw [Measure.prod_apply hD]
    calc
      _ ≤ ∫⁻ _x, ENNReal.ofReal (μ.real B / a) ∂μ := by
        apply lintegral_mono
        intro y
        obtain ⟨F,w,S,hw,hits⟩ := h y
        have ht := maximal (A := Prod.mk y ⁻¹' D) S hw hW ha hB hits
        change μ (Prod.mk y ⁻¹' D) ≤ ENNReal.ofReal (μ.real B / a)
        rw [← ofReal_measureReal (μ := μ) (s := Prod.mk y ⁻¹' D)]
        exact ENNReal.ofReal_le_ofReal ht
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have heq : (μ.prod μ).real (Prod.swap ⁻¹' D) = (μ.prod μ).real D := by
    rw [Measure.real_def,← Measure.map_apply measurable_swap hD,Measure.prod_swap,
      Measure.real_def]
  refine (measureReal_union_le _ _).trans ?_
  rw [heq, two_mul]
  exact add_le_add hp hp

end GeodesicMaximal
end

#print axioms GeodesicMaximal.Step.bound
#print axioms GeodesicMaximal.discrete
#print axioms GeodesicMaximal.partial_sum
#print axioms GeodesicMaximal.positive_of_block
#print axioms GeodesicMaximal.grids
#print axioms GeodesicMaximal.limit_bound
#print axioms GeodesicMaximal.maximal
#print axioms GeodesicMaximal.whole_segment
