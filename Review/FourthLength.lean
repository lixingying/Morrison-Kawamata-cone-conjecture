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
# Scales and classes in a six-dimensional collapse

The hypotheses on balls state both parts of volume comparison. The translation
from the smooth geometric applications to these data is outside this file.
-/

noncomputable section
namespace FourthLength
open MeasureTheory Set Metric

/-- A pair of points at distance at least L provides a distant center for each x. -/
theorem far_center {X : Type*} [PseudoMetricSpace X] {L : ℝ} {p q : X}
    (hpq : L ≤ dist p q) (x : X) : ∃ y : X, L ≤ 2 * dist x y := by
  by_cases h : L ≤ 2 * dist x p
  · exact ⟨p,h⟩
  refine ⟨q, ?_⟩
  have h' := dist_triangle p x q
  rw [dist_comm p x] at h'
  linarith

/-- Six-dimensional volume ratio comparison and the Euclidean ball bound.
The constant W is the volume of the Euclidean unit ball. -/
structure BallBounds {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (W : ℝ) : Prop where
  positive : 0 < W
  relative : ∀ y : X, ∀ r s : ℝ, 0 < r → r ≤ s →
    (r / s) ^ 6 * μ.real (ball y s) ≤ μ.real (ball y r)
  absolute : ∀ x : X, ∀ r : ℝ, 0 < r → μ.real (ball x r) ≤ W * r ^ 6

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {W L : ℝ}

theorem shell_factor {s d : ℝ} (hs : 0 < s) (h : s < d) (hL : 0 < L)
    (hfar : L ≤ 2 * d) : 1 - ((d-s)/(d+s))^6 ≤ 24 * s / L := by
  have hd : 0 < d := hs.trans h
  have hds : 0 < d+s := by positivity
  have ht : -2 ≤ (d-s)/(d+s)-1 := by
    have h0 : 0 ≤ (d-s)/(d+s) := div_nonneg (by linarith) hds.le
    linarith
  have hb := one_add_mul_le_pow ht 6
  rw [add_sub_cancel] at hb
  norm_num at hb
  calc
    _ ≤ 6 * (1 - (d-s)/(d+s)) := by linarith
    _ = 12 * s / (d+s) := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ hds hL]
      nlinarith [mul_le_mul_of_nonneg_left hfar hs.le]

/-- The ball lies in an annulus about y, even when x is close to a diameter endpoint. -/
theorem BallBounds.linear (H : BallBounds μ W) {p q : X} (hpq : L ≤ dist p q)
    (hL : 0 < L) {x : X} {s : ℝ} (hs : 0 < s) :
    μ.real (ball x s) * L ≤ 24 * s * μ.real univ := by
  obtain ⟨y, hfar⟩ := far_center hpq x
  let d := dist x y
  change L ≤ 2 * d at hfar
  have hd : 0 < d := by linarith
  have hV : 0 ≤ μ.real univ := measureReal_nonneg
  have hall : μ.real (ball x s) ≤ μ.real univ := measureReal_mono (subset_univ _)
  by_cases h : s < d
  · have hsub : ball x s ⊆ ball y (d+s) \ ball y (d-s) := by
      intro z hz
      rw [mem_ball] at hz
      refine ⟨?_,?_⟩
      · rw [mem_ball]
        exact (dist_triangle z x y).trans_lt (by unfold d; linarith)
      · rw [mem_ball]
        have hd' := dist_triangle x z y
        rw [dist_comm x z] at hd'
        unfold d
        linarith
    have hsum := measureReal_mono (μ := μ) hsub
    rw [measureReal_sdiff (ball_subset_ball (by linarith)) measurableSet_ball] at hsum
    have hbg := H.relative y (d-s) (d+s) (by linarith) (by linarith)
    rw [← le_div_iff₀ hL]
    calc
      _ ≤ (1 - ((d-s)/(d+s))^6) * μ.real (ball y (d+s)) := by linarith
      _ ≤ (24*s/L) * μ.real (ball y (d+s)) :=
        mul_le_mul_of_nonneg_right (shell_factor hs h hL hfar) measureReal_nonneg
      _ ≤ (24*s/L) * μ.real univ :=
        mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ μ.real univ * L := mul_le_mul_of_nonneg_right hall hL.le
      _ ≤ μ.real univ * (24*s) := mul_le_mul_of_nonneg_left (by linarith) hV
      _ = _ := mul_comm _ _

end FourthLength
end

noncomputable section
namespace FourthLength
open MeasureTheory Set Metric

theorem interpolate {B W V s L : ℝ} (hB : 0 ≤ B) (hs : 0 < s) (hL : 0 < L)
    (habs : B ≤ W * s^6) (hlin : B * L ≤ 24 * s * V) :
    (B / s ^ 4) ^ 5 * L ^ 2 ≤ W ^ 3 * (24 * V) ^ 2 := by
  have h := mul_le_mul (pow_le_pow_left₀ hB habs 3)
    (pow_le_pow_left₀ (mul_nonneg hB hL.le) hlin 2)
    (sq_nonneg _) (pow_nonneg (hB.trans habs) _)
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  convert h using 1 <;> ring

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {W L : ℝ}

/-- The uniform estimate for square-zero tests in arbitrary distance units s.
R is the radius in these units. The exponent 1/5 appears after a tenth root. -/
theorem BallBounds.tenth (H : BallBounds μ W) {p q : X} (hpq : L ≤ dist p q)
    (hL : 0 < L) {x : X} {s R : ℝ} (hs : 0 < s) (hR : 0 < R) :
    (Real.sqrt (μ.real (ball x (R*s))) / s^2) ^ 10 * L^2 ≤
      R^20 * W^3 * (24 * μ.real univ)^2 := by
  have hr := mul_pos hR hs
  let B := μ.real (ball x (R*s))
  have hB : 0 ≤ B := measureReal_nonneg
  have h := interpolate hB hr hL (H.absolute x _ hr) (H.linear hpq hL hr)
  calc
    _ = R^20 * ((B / (R*s)^4)^5 * L^2) := by
      rw [div_pow, show 10 = 2 * 5 from rfl, pow_mul (Real.sqrt _), Real.sq_sqrt hB]
      field_simp
      ring
    _ ≤ R^20 * (W^3 * (24 * μ.real univ)^2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- A bound on any positive pairing supported on a ball. -/
theorem BallBounds.period (H : BallBounds μ W) {p q : X} (hpq : L ≤ dist p q)
    (hL : 0 < L) {x : X} {s τ C : ℝ} (hs : 0 < s) (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hchart : τ * s ^ 4 ≤ C * μ.real (ball x s)) :
    τ ^ 5 * L ^ 2 ≤ C ^ 5 * W ^ 3 * (24 * μ.real univ) ^ 2 := by
  have h := interpolate measureReal_nonneg hs hL (H.absolute x _ hs) (H.linear hpq hL hs)
  have h0 : τ ≤ C * (μ.real (ball x s) / s ^ 4) := by
    rwa [← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (C * (μ.real (ball x s) / s ^ 4)) ^ 5 * L ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ h0 _) (sq_nonneg _)
    _ = C^5 * ((μ.real (ball x s) / s ^ 4)^5 * L^2) := by ring
    _ ≤ C^5 * (W^3 * (24 * μ.real univ)^2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end FourthLength
end

noncomputable section
namespace FourthLength
open MeasureTheory Set Filter Topology Metric

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {W L : ℝ}

omit [OpensMeasurableSpace X] [IsFiniteMeasure μ] in
/-- Relative comparison at the diameter obtained from larger open balls. -/
theorem BallBounds.at_diameter (H : BallBounds μ W) (hmax : ∀ x y : X, dist x y ≤ L)
    (x : X) {s : ℝ} (hs : 0 < s) (hsL : s ≤ L) :
    (s/L)^6 * μ.real univ ≤ μ.real (ball x s) := by
  have hL := hs.trans_le hsL
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] L) (𝓝 L) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  apply le_of_tendsto (((tendsto_const_nhds.div hr hL.ne').pow 6).mul tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin] with r hr'
  change L < r at hr'
  have h := H.relative x s r hs (hsL.trans hr'.le)
  have hu : ball x r = univ := Set.eq_univ_of_forall fun y => (hmax y x).trans_lt hr'
  rw [hu] at h
  exact h

def Witness (τ B s E : ℝ) : Prop := B ≤ 2 * E * τ * s^4 ∧ E * τ * s^4 ≤ 2 * B

/-- The lower bound controls the wall limit. The upper bound controls diameter. -/
theorem BallBounds.two_bounds (H : BallBounds μ W) (hmax : ∀ x y : X, dist x y ≤ L)
    {p q : X} (hpq : L ≤ dist p q) {s E τ : ℝ}
    (hs : 0 < s) (hsL : s ≤ L) (hE : 0 < E) (hτ : 0 ≤ τ)
    {x : X} (hw : Witness τ (μ.real (ball x s)) s E) :
    μ.real univ * s^2 / (2 * E * L^6) ≤ τ ∧
      τ^5 * L^2 ≤ (2 / E)^5 * W^3 * (24 * μ.real univ)^2 := by
  have hL := hs.trans_le hsL
  constructor
  · have h := (H.at_diameter hmax x hs hsL).trans hw.1
    apply (mul_le_mul_iff_left₀ (show 0 < 2 * E * s ^ 4 from by positivity)).mp
    convert h using 1 <;> field_simp
  · apply H.period hpq hL (x := x) hs hτ (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hE]
    linarith [hw.2]

end FourthLength
end

noncomputable section
namespace FourthLength
open Filter Topology

/-- The normalized minimum in degree three, in a ball of volume B and units R. -/
def third (m R B : ℝ) : ℝ := m * R^3 / Real.sqrt B

theorem third_sq {m R B : ℝ} (hB : 0 < B) :
    third m R B ^ 2 = m^2 * R^6 / B := by
  unfold third
  rw [div_pow, Real.sq_sqrt hB.le]
  ring

/-- One separated length d suffices for the degree-three test. -/
theorem separated {m R B d C : ℝ} (hR : 0 < R) (hB : 0 < B)
    (hd : 0 < d) (hC : 0 < C) (hv : B ≤ C * R^5 * d) :
    m^2 / C * (R / d) ≤ third m R B ^ 2 := by
  rw [third_sq hB]
  calc
    _ = m^2 * R^6 / (C * R^5 * d) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hB hv

/-- At a transition after the first three lengths the sharper estimate
keeps a factor d/R on the left even if R itself tends to zero. -/
theorem angular {m R B d e f C : ℝ} (hR : 0 < R) (hB : 0 < B)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hC : 0 < C)
    (hde : e ≤ d) (hef : f ≤ e) (hv : B ≤ C * R^3 * d * e * f) :
    m^2 / C * (R / d) ≤ m^2 / C * (R*d / (e*f)) ∧
    m^2 / C * (R*d / (e*f)) ≤ (d / R * third m R B)^2 := by
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ hd (by positivity)]
    calc
      _ ≤ R * (d * d) := by gcongr; exact hef.trans hde
      _ = _ := by ring
  · rw [mul_pow, third_sq hB]
    calc
      _ = (d / R)^2 * (m^2 * R^6 / (C * R^3 * d * e * f)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) hB hv) (sq_nonneg _)

/-- Quantitative decay of the product of the last two lengths when the
fourth length separates from the fifth. -/
theorem product_gap {L a b d e f M : ℝ} (hL : 0 < L) (hd : 0 < d)
    (he : 0 < e) (hf : 0 < f) (ha : d ≤ a) (hb : d ≤ b) (hef : f ≤ e)
    (hv : L * a * b * d * e * f ≤ M) :
    L^2 * (e*f)^5 * (d/e)^6 ≤ M^2 := by
  have h₀ : 0 < a := hd.trans_le ha
  have h₁ : 0 < b := hd.trans_le hb
  calc
    _ = (L * d * d * d * e * f)^2 * (f/e)^3 := by field_simp
    _ ≤ (L * d * d * d * e * f)^2 * 1 := by
      have hfe : f/e ≤ 1 := (div_le_one he).mpr hef
      exact mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hfe) (sq_nonneg _)
    _ ≤ M^2 := by
      rw [mul_one]
      exact pow_le_pow_left₀ (by positivity) (le_trans (by gcongr) hv) _

end FourthLength
end

noncomputable section
namespace FourthLength
open Filter Topology

theorem angular_limit {m R B d e f : ℕ → ℝ} {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c)
    (hp : ∀ i, 0 < R i ∧ 0 < B i ∧ 0 < d i ∧ 0 < e i ∧ 0 < f i ∧ c ≤ m i)
    (ho : ∀ i, e i ≤ d i ∧ f i ≤ e i)
    (hv : ∀ i, B i ≤ C * R i ^ 3 * d i * e i * f i)
    (hsep : Tendsto (fun i => R i / d i) atTop atTop) :
    Tendsto (fun i => d i / R i * third (m i) (R i) (B i)) atTop atTop := by
  refine tendsto_atTop.mpr fun a => ?_
  have hdiv := hsep.const_mul_atTop (show 0 < c^2/C from by positivity)
  filter_upwards [tendsto_atTop.mp hdiv (a^2)] with i hi
  obtain ⟨hR,hB,hd,he,hf,hm⟩ := hp i
  have hem := hc.trans_le hm
  have hm' : c^2 / C * (R i / d i) ≤ m i ^ 2 / C * (R i / d i) := by gcongr
  obtain ⟨h1,h2⟩ := angular (m := m i) hR hB hd he hf hC (ho i).1 (ho i).2 (hv i)
  have hsq := ((hi.trans hm').trans h1).trans h2
  have hnonneg : 0 ≤ d i / R i * third (m i) (R i) (B i) := by
    unfold third
    positivity
  exact le_of_sq_le_sq hsq hnonneg

theorem diameter_control {τ η L K : ℝ} (hη : 0 < η) (ht : η ≤ τ)
    (h : τ^5 * L^2 ≤ K) : L^2 ≤ K / η^5 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact le_trans (by gcongr) h

theorem period_vanishes {τ L : ℕ → ℝ} {K : ℝ} (ht : ∀ i, 0 ≤ τ i)
    (hb : ∀ᶠ i in atTop, τ i ^ 5 * L i ^ 2 ≤ K)
    (hL : Tendsto L atTop atTop) : Tendsto τ atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun i => ha.trans_le (ht i)
  · intro a ha
    have h₂ := (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp hL
    filter_upwards [hb,h₂.eventually (eventually_gt_atTop (K / a^5))] with i hi hi'
    by_contra! h
    exact hi'.not_ge (diameter_control ha h hi)

end FourthLength
end

noncomputable section
namespace FourthLength
open MeasureTheory Set Metric

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {B : Type*}

/-- A chart may be missing. The set of pairs must exclude every missing chart. -/
def Agree (f : X → Option B) (S : Set (X × X)) : Prop :=
  ∀ x y, (x,y) ∈ S → ∃ b, f x = some b ∧ f y = some b

def patch (f : X → Option B) (b : B) : Set X := {x | f x = some b}

/-- The independent-pair law sees a single label with large probability.
There is no countability assumption on the labels. -/
theorem large_patch {f : X → Option B} {S : Set (X × X)}
    (hS : MeasurableSet S) (h : Agree f S)
    {a : ℝ} (ha : 0 ≤ a) (hpair : a < (μ.prod μ).real S) :
    ∃ b, a < μ.real (patch f b) := by
  by_contra! hbad
  apply not_le.mpr hpair
  apply ENNReal.toReal_le_of_le_ofReal ha
  rw [Measure.prod_apply hS]
  calc
    _ ≤ ∫⁻ _x, ENNReal.ofReal a ∂μ := by
      apply lintegral_mono
      intro x
      have hx : μ.real (Prod.mk x ⁻¹' S) ≤ a := by
        by_cases he : (Prod.mk x ⁻¹' S).Nonempty
        · obtain ⟨y,hy⟩ := he
          obtain ⟨b,hb,_⟩ := h x y hy
          refine (measureReal_mono ?_).trans (hbad b)
          intro z hz
          obtain ⟨c,hc,hz'⟩ := h x z hz
          have : b = c := Option.some.inj (hb.symm.trans hc)
          exact this.symm ▸ hz'
        · rw [Set.not_nonempty_iff_eq_empty.mp he, measureReal_empty]
          exact ha
      change μ (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal a
      rw [← ofReal_measureReal (μ := μ) (s := Prod.mk x ⁻¹' S)]
      exact ENNReal.ofReal_le_ofReal hx
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- A joint law dominated by a multiple of the product law suffices.
The two numbers a and D allow an arbitrarily small trimming loss. -/
theorem trimmed_patch {f : X → Option B} {S : Set (X × X)}
    {ν : Measure (X × X)} [IsProbabilityMeasure ν]
    (hS : MeasurableSet S) (h : Agree f S)
    {a D : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hpair : D * a < ν.real S) (hdom : ν.real S ≤ D * (μ.prod μ).real S) :
    ∃ b, a < μ.real (patch f b) := by
  apply large_patch hS h ha
  by_contra! hle
  exact hpair.not_ge (hdom.trans (mul_le_mul_of_nonneg_left hle hD))

/-- Two majority patches have a common center, also for different label sets. -/
theorem common_center {A : Type*} {f : X → Option B} {g : X → Option A}
    {a : B} {b : A} (hb : MeasurableSet (patch g b))
    (h : 1 < μ.real (patch f a) + μ.real (patch g b)) :
    ∃ x, f x = some a ∧ g x = some b := by
  by_contra! hno
  have hdis : Disjoint (patch f a) (patch g b) := by
    rw [Set.disjoint_left]
    exact fun {x} ha hb' => hno x ha hb'
  rw [← measureReal_union hdis hb] at h
  exact h.not_ge measureReal_le_one

theorem unique_patch {f : X → Option B} {a b : B}
    (hb : MeasurableSet (patch f b))
    (ha : 1/2 < μ.real (patch f a)) (hb' : 1/2 < μ.real (patch f b)) : a = b := by
  obtain ⟨_,hx,hy⟩ := common_center hb (μ := μ) (f := f) (a := a) (by linarith)
  exact Option.some.inj (hx.symm.trans hy)

end FourthLength
end

noncomputable section
namespace FourthLength
open MeasureTheory Set Filter Topology

section
variable {X : Type*} [MeasurableSpace X] {B : Type*} [Inhabited B]

open Classical in
/-- The default value is irrelevant once a majority is known. -/
def leader (μ : Measure X) (f : X → Option B) : B :=
  if h : ∃ b, 1/2 < μ.real (patch f b) then h.choose else default

theorem leader_spec {μ : Measure X} [IsProbabilityMeasure μ] {f : X → Option B}
    (hm : ∀ b, MeasurableSet (patch f b)) {a : ℝ} (ha : 1/2 ≤ a)
    (h : ∃ b, a < μ.real (patch f b)) :
    a < μ.real (patch f (leader μ f)) := by
  obtain ⟨b,hb⟩ := h
  have hex : ∃ b, 1/2 < μ.real (patch f b) := ⟨b,ha.trans_lt hb⟩
  unfold leader
  rw [dif_pos hex, unique_patch (hm b) hex.choose_spec (ha.trans_lt hb)]
  exact hb
end

variable {X B : ℕ → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, Inhabited (B i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, X i → Option (B i))

/-- For each target probability below one, at a sufficiently small fixed trim
the trimmed law puts more than D times that target on agreement pairs.
Only domination on the particular set S is needed. -/
def TrimmedAgreement : Prop :=
  ∀ a : ℝ, 1/2 ≤ a → a < 1 → ∀ᶠ i in atTop,
    ∃ (ν : Measure (X i × X i)) (S : Set (X i × X i)) (D : ℝ),
      IsProbabilityMeasure ν ∧ MeasurableSet S ∧ Agree (f i) S ∧ 0 ≤ D ∧
      D*a < ν.real S ∧ ν.real S ≤ D * ((μ i).prod (μ i)).real S

variable {μ f}

theorem leader_large (hm : ∀ i b, MeasurableSet (patch (f i) b))
    (ht : TrimmedAgreement μ f) {a : ℝ} (ha : 1/2 ≤ a) (ha' : a < 1) :
    ∀ᶠ i in atTop, a < (μ i).real (patch (f i) (leader (μ i) (f i))) := by
  filter_upwards [ht a ha ha'] with i hi
  obtain ⟨ν,S,D,hν,hS,h,hD,hpair,hdom⟩ := hi
  exact leader_spec (hm i) ha (trimmed_patch hS h (by linarith) hD hpair hdom)

theorem negligible_complement (hm : ∀ i b, MeasurableSet (patch (f i) b))
    (ht : TrimmedAgreement μ f) :
    Tendsto (fun i => (μ i).real (patch (f i) (leader (μ i) (f i)))ᶜ)
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le measureReal_nonneg
  · intro a ha
    filter_upwards [leader_large hm ht (le_max_left (1/2) (1-a))
      (max_lt (by norm_num) (by linarith))] with i hi
    rw [measureReal_compl (hm i _), probReal_univ]
    linarith [le_max_right (1/2 : ℝ) (1-a)]

end FourthLength
end

noncomputable section
namespace FourthLength
open MeasureTheory Set Filter Topology

/-- A quantitative choice of the fixed trimming parameter in dimension six. -/
theorem trim_fraction {a : ℝ} (ha : 1/2 ≤ a) (ha' : a < 1) :
    ∃ d : ℝ, 0 < d ∧ d < 1/10 ∧ 1 / (1-2*d)^6 * a < 1 := by
  let d := (1-a)/24
  have hd : 0 < d := by unfold d; linarith
  have hd' : d < 1/10 := by unfold d; linarith
  refine ⟨d,hd,hd',?_⟩
  have hp : 0 < 1 - 2*d := by linarith
  have h := one_add_mul_le_pow (show -2 ≤ -(2*d) by linarith) 6
  rw [← sub_eq_add_neg] at h
  norm_num at h
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  unfold d at *
  linarith

variable {X B : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {f : ∀ i, X i → Option (B i)}

/-- A joint density estimate is used for each fixed trim, before sending
the trim to zero. -/
theorem trimmed_agreement
    (h : ∀ d : ℝ, 0 < d → d < 1/10 →
      ∃ (ν : ∀ i, Measure (X i × X i)) (S : ∀ i, Set (X i × X i)),
        (∀ i, IsProbabilityMeasure (ν i)) ∧ (∀ i, MeasurableSet (S i)) ∧
        (∀ i, Agree (f i) (S i)) ∧
        (∀ i, (ν i).real (S i) ≤ 1 / (1-2*d)^6 * ((μ i).prod (μ i)).real (S i)) ∧
        Tendsto (fun i => (ν i).real (S i)) atTop (𝓝 1)) :
    TrimmedAgreement μ f := by
  intro a ha ha'
  obtain ⟨d,hd,hd',had⟩ := trim_fraction ha ha'
  obtain ⟨ν,S,hν,hS,hf,hdom,ht⟩ := h d hd hd'
  filter_upwards [ht.eventually_const_lt had] with i hi
  exact ⟨ν i,S i,1 / (1-2*d)^6,hν i,hS i,hf i,by positivity,hi,hdom i⟩

end FourthLength
end

noncomputable section
namespace FourthLength
open MeasureTheory Set Filter Topology Metric

variable {X B : ℕ → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, Inhabited (B i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, X i → Option (B i))

/-- A subsequential choice principle. A single witness after passing to the
subsequence suffices. The label may be chosen along with the witness. -/
def Avoids (G : ∀ i, X i → B i → Prop) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ Z : ∀ j, Set (X (φ j)),
    Tendsto (fun j => (μ (φ j)).real (Z j)) atTop (𝓝 0) →
    ∃ j x b, x ∉ Z j ∧ f (φ j) x = some b ∧ G (φ j) x b

variable {μ f}

/-- Avoid just the complement of the majority. No lower bound for
the proportion of good witnesses enters this implication. -/
theorem detect (hm : ∀ i b, MeasurableSet (patch (f i) b))
    (ht : TrimmedAgreement μ f) {G : ∀ i, X i → B i → Prop} (hG : Avoids μ f G) :
    ∀ᶠ i in atTop, ∃ x, f i x = some (leader (μ i) (f i)) ∧
      G i x (leader (μ i) (f i)) := by
  by_contra hn
  obtain ⟨φ,hφ,hfail⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  let Z : ∀ j, Set (X (φ j)) :=
    fun j => (patch (f (φ j)) (leader (μ (φ j)) (f (φ j))))ᶜ
  have hz : Tendsto (fun j => (μ (φ j)).real (Z j)) atTop (𝓝 0) :=
    (negligible_complement hm ht).comp hφ.tendsto_atTop
  obtain ⟨j,x,b,hx,hb,hbx⟩ := hG φ hφ Z hz
  have hx' : f (φ j) x = some (leader (μ (φ j)) (f (φ j))) := not_not.mp hx
  rw [Option.some.inj (hb.symm.trans hx')] at hbx
  exact hfail j ⟨x,hx',hbx⟩

end FourthLength
end

noncomputable section
namespace FourthLength
open MeasureTheory Set Filter Topology Metric

variable {X B : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)}
    {f : ∀ i, X i → Option (B i)}

theorem witness_of_limit {τ B s : ℕ → ℝ} {E : ℝ} (hE : 0 < E)
    (hB : ∀ᶠ i in atTop, 0 < B i)
    (h : Tendsto (fun i => s i ^ 4 * τ i / B i) atTop (𝓝 (1 / E))) :
    ∀ᶠ i in atTop, Witness (τ i) (B i) (s i) E := by
  have h1 : 1 / (2 * E) < 1 / E := by field_simp; norm_num
  have h2 : 1 / E < 2 / E := (div_lt_div_iff_of_pos_right hE).mpr (by norm_num)
  filter_upwards [hB,(tendsto_order.mp h).1 _ h1,(tendsto_order.mp h).2 _ h2]
    with i hi hlo hhi
  rw [div_lt_div_iff₀ (by positivity) hi] at hlo
  rw [div_lt_div_iff₀ hi hE] at hhi
  constructor <;> linarith

/-- Detection from a limit on centers that can avoid each prescribed negligible set.
The relevant normalized pairings need not converge at random centers. -/
theorem avoids_of_limit {τ : ∀ i, B i → ℝ} {v : ∀ i, X i → ℝ} {s : ℕ → ℝ}
    {E : ℝ} (hE : 0 < E)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ Z : ∀ j, Set (X (φ j)),
      Tendsto (fun j => (μ (φ j)).real (Z j)) atTop (𝓝 0) →
      ∃ (ψ : ℕ → ℕ) (x : ∀ k, X (φ (ψ k))) (b : ∀ k, B (φ (ψ k))),
        StrictMono ψ ∧
        (∀ᶠ k in atTop, x k ∉ Z (ψ k) ∧ f (φ (ψ k)) (x k) = some (b k) ∧
          0 < v (φ (ψ k)) (x k)) ∧
        Tendsto (fun k => s (φ (ψ k)) ^ 4 * τ (φ (ψ k)) (b k) / v (φ (ψ k)) (x k))
          atTop (𝓝 (1 / E))) :
    Avoids μ f (fun i x b => Witness (τ i b) (v i x) (s i) E) := by
  intro φ hφ Z hz
  obtain ⟨ψ,x,b,_,hx,hr⟩ := h φ hφ Z hz
  obtain ⟨k,⟨hk,hb,_⟩,hw⟩ := (hx.and (witness_of_limit hE
    (hx.mono fun _ hi => hi.2.2) hr)).exists
  exact ⟨ψ k,x k,b k,hk,hb,hw⟩

end FourthLength
end

noncomputable section
namespace FourthLength
open MeasureTheory Set Filter Topology Metric

section
variable {X B : ℕ → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, Inhabited (B i)]
    [∀ i, PseudoMetricSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    {μ ν : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsFiniteMeasure (ν i)] {f : ∀ i, X i → Option (B i)}
    {τ : ∀ i, B i → ℝ} {s L : ℕ → ℝ} {E W V : ℝ}

/-- μ is used for probabilities and ν for actual volumes. Realizing μ as
normalized ν is not needed once the two selection hypotheses are given. -/
theorem period_estimates (hE : 0 < E) (hm : ∀ i b, MeasurableSet (patch (f i) b))
    (ht : TrimmedAgreement μ f)
    (hw : Avoids μ f (fun i x b => Witness (τ i b) ((ν i).real (ball x (s i))) (s i) E))
    (hH : ∀ i, BallBounds (ν i) W) (hV : ∀ i, (ν i).real univ = V)
    (hd : ∀ i, (∀ x y : X i, dist x y ≤ L i) ∧ ∃ p q : X i, L i ≤ dist p q)
    (hs : ∀ᶠ i in atTop, 0 < s i ∧ s i ≤ L i) (hτ : ∀ i b, 0 ≤ τ i b) :
    ∀ᶠ i in atTop, ∃ b,
      9/10 < (μ i).real (patch (f i) b) ∧
      (∀ c, 1/2 < (μ i).real (patch (f i) c) → c = b) ∧
      V * s i ^ 2 / (2 * E * L i ^ 6) ≤ τ i b ∧
      (τ i b)^5 * L i ^ 2 ≤ (2 / E)^5 * W^3 * (24 * V)^2 := by
  filter_upwards [detect hm ht hw, hs, leader_large hm ht (a := 9/10)
    (by norm_num) (by norm_num)] with i hw' hs' hi
  obtain ⟨x,_,hx⟩ := hw'
  obtain ⟨hd',p,q,hpq⟩ := hd i
  have h := (hH i).two_bounds hd' hpq hs'.1 hs'.2 hE (hτ _ _) hx
  rw [hV i] at h
  exact ⟨leader (μ i) (f i), hi, fun _ hc =>
    unique_patch (hm i _) hc (lt_trans (by norm_num) hi), h⟩
end

/-- A common positive length and finite positive diameter at a wall
prevent the evaluation of a fixed signed class from vanishing. -/
theorem positive_limit {s L τ : ℕ → ℝ} {E V a d t : ℝ}
    (hE : 0 < E) (hV : 0 < V) (ha : 0 < a) (hd : 0 < d)
    (hs : Tendsto s atTop (𝓝 a)) (hL : Tendsto L atTop (𝓝 d))
    (hτ : Tendsto τ atTop (𝓝 t))
    (hb : ∀ᶠ i in atTop, V * s i ^ 2 / (2 * E * L i ^ 6) ≤ τ i) : 0 < t := by
  have h := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.mul (hs.pow 2)).div
      (tendsto_const_nhds.mul (hL.pow 6)) (by positivity)) hτ hb
  exact lt_of_lt_of_le (by positivity) h

/-- Equality up to sign in a vector space with two positive evaluations
at the same point is equality. -/
theorem sign_at_wall {A : Type*} [AddCommGroup A] (p : A →+ ℝ)
    {x y : A} (hx : 0 < p x) (hy : 0 < p y) (h : x = y ∨ x = -y) : x = y := by
  rcases h with h|h
  · exact h
  rw [h, map_neg] at hx
  linarith

end FourthLength
end

/- Kernel dependencies. -/
#print axioms FourthLength.BallBounds.linear
#print axioms FourthLength.BallBounds.tenth
#print axioms FourthLength.BallBounds.at_diameter
#print axioms FourthLength.BallBounds.two_bounds
#print axioms FourthLength.separated
#print axioms FourthLength.angular
#print axioms FourthLength.angular_limit
#print axioms FourthLength.product_gap
#print axioms FourthLength.large_patch
#print axioms FourthLength.common_center
#print axioms FourthLength.leader_large
#print axioms FourthLength.negligible_complement
#print axioms FourthLength.trimmed_agreement
#print axioms FourthLength.detect
#print axioms FourthLength.avoids_of_limit
#print axioms FourthLength.period_estimates
#print axioms FourthLength.positive_limit
#print axioms FourthLength.sign_at_wall
#print axioms FourthLength.diameter_control
#print axioms FourthLength.period_vanishes
