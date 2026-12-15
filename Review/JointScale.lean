import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Gluing at two scales and choosing a common ball in Chapter 7

The outer radius is one. The functions M and E take an unscaled centre
and radius. The positive number H is the unweighted value of one of
the two terms in the maximum. This file proves the selection and its
consequences at larger and smaller radii. It also passes from the
two-radius estimate to (7.17) and rules out unit error in Proposition
7.20. The geometric comparisons, outward decay and the construction
giving the two-radius estimate remain inputs from Chapter 7.
-/

noncomputable section
namespace JointScale

variable {X : Type*} [PseudoMetricSpace X] {x y z : X}
variable {M E : X → ℝ → ℝ} {g e r H : ℝ}

/-- The radius can increase at a fixed centre throughout this domain. -/
def Outer (x y : X) (r : ℝ) : Prop :=
  dist x y < 64 ∧ 0 < r ∧ r ≤ 1

/-- The second term in the maximum requires a margin for recentering. -/
def Inner (x y : X) (r : ℝ) : Prop := dist x y + 8 * r ≤ 8

def err (E : X → ℝ → ℝ) (g : ℝ) (y : X) (r : ℝ) :=
  r ^ 2 * (E y r / r ^ 3) ^ g⁻¹

def Term (x : X) (M E : X → ℝ → ℝ) (g : ℝ) (y : X) (r H : ℝ) : Prop :=
  Outer x y r ∧ (H = M y r ∨ Inner x y r ∧ H = err E g y r)

def Selected (x : X) (M E : X → ℝ → ℝ) (g e : ℝ) (y : X) (r H : ℝ) : Prop :=
  Term x M E g y r H ∧ 0 < H ∧
    ∀ z t V, Term x M E g z t V → t ^ e * V ≤ 2 * (r ^ e * H)

/-- One can decrease the prescribed loss while keeping the error exponent. -/
theorem exponent {a : ℝ} (ha : 0 < a) (hg : 0 < g) (hg' : g < 1) :
    ∃ e : ℝ, 0 < e ∧ e ≤ a ∧ 1 < 3 - (2 + e) * g := by
  refine ⟨min a (1 - g), lt_min ha (by linarith), min_le_left _ _, ?_⟩
  have h := mul_le_mul_of_nonneg_right (min_le_right a (1 - g)) hg.le
  nlinarith [sq_nonneg (1 - g)]

/-- This bound also handles zero data at arbitrarily small radii. -/
theorem size {K : ℝ} (hg : 0 < g)
    (hM : M y r ≤ K * r ^ 2) (hE : E y r ≤ K * r ^ 3) (hn : 0 ≤ E y r)
    (ht : Term x M E g y r H) :
    H ≤ max K (K ^ g⁻¹) * r ^ 2 := by
  have hr := ht.1.2.1
  rcases ht.2 with h | ⟨_,h⟩
  · rw [h]
    exact hM.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [h, err, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (Real.rpow_le_rpow (div_nonneg hn (by positivity))
    ((div_le_iff₀ (by positivity : 0 < r ^ 3)).2 hE) (by positivity : 0 ≤ g⁻¹)).trans
    (le_max_right _ _)

/-- No compactness or attainment assumption on either function is used. -/
theorem choose {K T : ℝ} (he : 0 < e) (hT : 0 ≤ T)
    (bound : ∀ z t V, Term x M E g z t V → V ≤ K * t ^ 2)
    (bad : ∃ z t V, Term x M E g z t V ∧ 2 * T < t ^ e * V) :
    ∃ y r H, Selected x M E g e y r H ∧ T < r ^ e * H := by
  let S := {s : ℝ | ∃ z t V, Term x M E g z t V ∧ t ^ e * V = s}
  have hb : BddAbove S := by
    refine ⟨max K 0, ?_⟩
    rintro _ ⟨z,t,V,ht,rfl⟩
    have ht0 := ht.1.2.1
    have ht1 := ht.1.2.2
    have hk : 0 ≤ max K 0 := le_max_right _ _
    have hV : V ≤ max K 0 := calc
      V ≤ K * t ^ 2 := bound z t V ht
      _ ≤ max K 0 * t ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max K 0 := mul_le_of_le_one_right hk (by nlinarith)
    exact (mul_le_mul_of_nonneg_left hV (Real.rpow_nonneg ht0.le _)).trans
      (mul_le_of_le_one_left hk (Real.rpow_le_one ht0.le ht1 he.le))
  obtain ⟨z,t,V,ht,hbad⟩ := bad
  have hm : t ^ e * V ∈ S := ⟨z,t,V,ht,rfl⟩
  have hh := hbad.trans_le (le_csSup hb hm)
  obtain ⟨_,⟨y,r,H,hy,rfl⟩,h⟩ := exists_lt_of_lt_csSup
    (Set.nonempty_of_mem hm) (show sSup S / 2 < sSup S by linarith)
  have hpos : 0 < H := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hy.1.2.1.le e) hn]
  refine ⟨y,r,H,⟨hy,hpos,?_⟩, by linarith⟩
  intro w u A hu
  have hw : u ^ e * A ≤ sSup S := le_csSup hb ⟨w,u,A,hu,rfl⟩
  linarith

/-- The larger scale remains within the original unit. -/
theorem expand (s : Selected x M E g e y r H) {a : ℝ}
    (ha : 0 < a) (hin : a * r ≤ 1) :
    M y (a*r) / H ≤ 2 * a ^ (-e) := by
  have hr := s.1.1.2.1
  have hH := s.2.1
  have hm := s.2.2 y (a*r) (M y (a*r))
    ⟨⟨s.1.1.1, by positivity, hin⟩, Or.inl rfl⟩
  rw [Real.mul_rpow ha.le hr.le] at hm
  rw [Real.rpow_neg ha.le, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ hH (by positivity)]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hr e)
  linarith

/-- Use the comparison at the outer centre when the radius exceeds one. -/
theorem beyond {j A B D : ℝ} (s : Selected x M E g e y r H)
    (he : 0 < e) (hj : 0 < j) (hA : 0 ≤ A)
    (hb : j * B < r ^ e * H) (hc : D ≤ A * B) :
    D / H ≤ A / j := by
  have hh := s.2.1
  have hs := Real.rpow_le_one s.1.1.2.1.le s.1.1.2.2 he.le
  have h := hb.trans_le (mul_le_of_le_one_left hh.le hs)
  rw [div_le_div_iff₀ hh hj]
  nlinarith [mul_le_mul_of_nonneg_right hc hj.le, mul_le_mul_of_nonneg_left h.le hA]

omit [PseudoMetricSpace X] in
/-- Reweighting removes the exponent 1/g without taking logarithms of zero. -/
theorem power (hr : 0 < r) (hg : 0 < g) (hn : 0 ≤ E y r) :
    (r ^ e * err E g y r) ^ g = E y r / r ^ (3 - (2+e)*g) := by
  unfold err
  rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_inv_rpow (by positivity) hg.ne']
  have hp : r ^ e * r ^ 2 = r ^ ((2:ℝ) + e) := by
    rw [Real.rpow_add hr, show (2:ℝ) = ↑(2:ℕ) by norm_num, Real.rpow_natCast, mul_comm]
  rw [hp, ← Real.rpow_mul hr.le, Real.rpow_sub hr,
    show (3:ℝ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
  field_simp

/-- Shrinking by a factor at most one half allows every centre in the
four-ball, with the same selected value H. -/
theorem shrink (s : Selected x M E g e y r H) (hg : 0 < g)
    (low : M y r < H)
    (hn : ∀ w t, Outer x w t → 0 ≤ E w t)
    {u : ℝ} (hz : dist y z < 4 * r) (hu : 0 < u) (hu' : u ≤ 1/2) :
    E z (u*r) ≤ 2 ^ g * u ^ (3 - (2+e)*g) * E y r := by
  have hr := s.1.1.2.1
  obtain ⟨hinner, hh⟩ := s.1.2.resolve_left (ne_of_gt low)
  have hz' : Inner x z (u*r) := by
    unfold Inner at *
    nlinarith [dist_triangle x y z, mul_le_mul_of_nonneg_right hu' hr.le]
  have hout : Outer x z (u*r) := by
    unfold Inner at hz'
    refine ⟨by nlinarith, by positivity, ?_⟩
    nlinarith [dist_nonneg (x := x) (y := z)]
  have h := s.2.2 z (u*r) (err E g z (u*r)) ⟨hout, Or.inr ⟨hz',rfl⟩⟩
  rw [hh] at h
  have ht : 0 ≤ err E g z (u*r) := by
    unfold err
    have hs := hn z _ hout
    positivity
  have hp := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hout.2.1.le _) ht) h hg.le
  have ht2 : 0 ≤ r ^ e * err E g y r := by rw [← hh]; exact mul_nonneg (by positivity) s.2.1.le
  rw [power hout.2.1 hg (hn z _ hout), Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht2,
      power hr hg (hn y r s.1.1), Real.mul_rpow hu.le hr.le] at hp
  exact (div_le_iff₀ (by positivity)).mp hp |>.trans_eq (by field_simp)

/-- The normalized error is positive on the selected inner ball.
The multiplier converting the tested class β/H to the class with unit
error stays bounded even when the normalized error tends to zero. -/
theorem normalize {K : ℝ} (s : Selected x M E g e y r H) (hg : 0 < g) (hg' : g < 1)
    (low : M y r < H) (hn : 0 ≤ E y r) (he : E y r ≤ K * r ^ 3) :
    let b := E y r / r ^ 3
    0 < b ∧ H / (r ^ 2 * b) = b ^ (g⁻¹ - 1) ∧ b ^ (g⁻¹ - 1) ≤ K ^ (g⁻¹ - 1) := by
  have hr := s.1.1.2.1
  obtain ⟨_, hh⟩ := s.1.2.resolve_left (ne_of_gt low)
  unfold err at hh
  let b := E y r / r ^ 3
  have hb : 0 < b := by
    have h0 : 0 ≤ b := div_nonneg hn (by positivity)
    refine h0.lt_of_ne ?_
    intro h
    have hi : 0 < g⁻¹ := by positivity
    change H = r ^ 2 * b ^ g⁻¹ at hh
    rw [← h, Real.zero_rpow hi.ne', mul_zero] at hh
    exact s.2.1.ne hh.symm
  have hbk : b ≤ K := (div_le_iff₀ (by positivity : 0 < r ^ 3)).2 he
  refine ⟨hb, ?_, Real.rpow_le_rpow hb.le hbk (sub_nonneg.mpr (one_le_inv₀ hg |>.mpr hg'.le))⟩
  change H / (r ^ 2 * b) = b ^ (g⁻¹ - 1)
  change H = r ^ 2 * b ^ g⁻¹ at hh
  rw [hh, Real.rpow_sub hb, Real.rpow_one]
  field_simp

/-- Translating a bound for the joint supremum back into both estimates. -/
theorem readout {B : ℝ} (hg : 0 < g) (hn : 0 ≤ E x 1)
    (h : ∀ z t V, Term x M E g z t V → t ^ e * V ≤ B) :
    (∀ z t, Outer x z t → M z t ≤ t ^ (-e) * B) ∧ E x 1 ≤ B ^ g := by
  constructor
  · intro z t ht
    have hm := h z t (M z t) ⟨ht,Or.inl rfl⟩
    rw [Real.rpow_neg ht.2.1.le, inv_mul_eq_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos ht.2.1 e)).mpr (by rwa [mul_comm])
  have hp := h x 1 (err E g x 1) ⟨by simp [Outer],Or.inr ⟨by simp [Inner], rfl⟩⟩
  simp only [err, Real.one_rpow, one_mul, one_pow, div_one] at hp
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hn _) hp hg.le
  rwa [Real.rpow_inv_rpow hn hg.ne'] at hh

open Filter Topology

/-- The geometric estimate before the two small radii are sent to zero.
The range of h may depend on t. The constants C and L may not. -/
def GluingBound (A C L : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
    A ≤ C * (D (L*h) / h + D (9*t))

/-- For fixed t first take h = u m / L with m tending to infinity.
Only after removing h do we let t = u n / 9 tend to zero. -/
theorem twoScale {A C L b : ℝ} {D : ℝ → ℝ} {u : ℕ → ℝ}
    (hL : 0 < L) (estimate : GluingBound A C L D)
    (hu : Tendsto u atTop (𝓝[>] 0))
    (hd : Tendsto (fun m => D (u m) / u m) atTop (𝓝 b)) :
    A ≤ C * (L*b) := by
  obtain ⟨hzero, hpos⟩ := tendsto_nhdsWithin_iff.mp hu
  have rescale (c : ℝ) (hc : 0 < c) :
      Tendsto (fun n => u n / c) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hzero.div_const c, ?_⟩
    exact hpos.mono fun n hn => div_pos hn hc
  have inner : ∀ᶠ t in 𝓝[>] (0 : ℝ), A ≤ C * (L*b + D (9*t)) := by
    refine estimate.mono fun t ht => ?_
    apply ge_of_tendsto (((hd.const_mul L).add_const (D (9*t))).const_mul C)
    refine ((rescale L hL).eventually ht).mono fun m hm => ?_
    simpa only [mul_div_cancel₀ _ hL.ne', div_div_eq_mul_div, mul_div_assoc',
      mul_comm (D (u m)) L] using hm
  have hz : Tendsto (fun n => D (u n)) atTop (𝓝 0) := by
    have h := hd.mul hzero
    rw [mul_zero] at h
    exact h.congr' (hpos.mono fun n hn => div_mul_cancel₀ _ (ne_of_gt hn))
  have h := (hz.const_add (L*b)).const_mul C
  rw [add_zero] at h
  apply ge_of_tendsto h
  refine ((rescale 9 (by norm_num)).eventually inner).mono fun n hn => ?_
  simpa only [mul_div_cancel₀ _ (by norm_num : (9 : ℝ) ≠ 0)] using hn

/-- The lower bound and finiteness assumptions ensure a sequence
realizing the real liminf in (7.17). -/
theorem gluingLiminf {A C L : ℝ} {D : ℝ → ℝ}
    (hL : 0 < L) (estimate : GluingBound A C L D)
    (finite : IsCoboundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) (fun u => D u / u))
    (lower : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) (fun u => D u / u)) :
    A ≤ C * (L * liminf (fun u => D u / u) (𝓝[>] (0 : ℝ))) := by
  obtain ⟨u, hd, hu⟩ := exists_seq_tendsto_liminf finite lower
  exact twoScale hL estimate hu hd

/-- The power bound near zero from Proposition 7.20 contradicts
the unit normalization, with no uniform choice of h as t varies. -/
theorem excludeUnitError {C L K p : ℝ} {D : ℝ → ℝ}
    (hL : 0 < L) (estimate : GluingBound 1 C L D) (hp : 1 < p)
    (powerBound : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 ≤ D u ∧ D u ≤ K * u ^ p) :
    False := by
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨hzero, hpos⟩ := tendsto_nhdsWithin_iff.mp hu
  have hi := (hzero.rpow_const_nhds_zero (sub_pos.mpr hp)).const_mul K
  rw [mul_zero] at hi
  have hd : Tendsto (fun n => D (u n) / u n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
    · exact (hpos.and (hu.eventually powerBound)).mono fun n hn =>
        div_nonneg hn.2.1 (le_of_lt hn.1)
    · refine (hpos.and (hu.eventually powerBound)).mono fun n hn => ?_
      change D (u n) / u n ≤ K * u n ^ (p - 1)
      rw [Real.rpow_sub_one (ne_of_gt hn.1), ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hn.2.2 (le_of_lt hn.1)
  have h := twoScale hL estimate hu hd
  norm_num at h

#print axioms exponent
#print axioms size
#print axioms choose
#print axioms expand
#print axioms beyond
#print axioms power
#print axioms shrink
#print axioms normalize
#print axioms readout
#print axioms twoScale
#print axioms gluingLiminf
#print axioms excludeUnitError

end JointScale
end
