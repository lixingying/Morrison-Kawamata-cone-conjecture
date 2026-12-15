import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Scales for the distance from exact forms

This file proves the real-variable and metric implications used in the decay
argument. The estimates on a single range of scales are hypotheses. In
particular the file makes no assumptions implicit about convergence of
manifolds, or about the existence of primitives on the limits.
-/

noncomputable section
namespace ScaleSelection

open Set

/-- Radii are divided by the initial radius. One may take the function
`θ r` to be the volume ratio at `r/A` in these units. -/
structure Ratios (θ : ℝ → ℝ) : Prop where
  nn : ∀ r, 0 < r → 0 ≤ θ r
  le : ∀ r, 0 < r → θ r ≤ 1
  mono : AntitoneOn θ (Ioi 0)

/-- The sum of the ratios at consecutive radii. -/
def budget (θ : ℝ → ℝ) (a : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.range a, θ (2 ^ k * r)

theorem Ratios.bounds {θ : ℝ → ℝ} (R : Ratios θ) (a : ℕ) {r : ℝ} (hr : 0 < r) :
    0 ≤ budget θ a r ∧ budget θ a r ≤ a := by
  refine ⟨Finset.sum_nonneg (fun k _ => R.nn _ (by positivity)), ?_⟩
  calc
    _ ≤ ∑ _k ∈ Finset.range a, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => R.le _ (by positivity)
    _ = _ := by simp

theorem budget_diff (θ : ℝ → ℝ) (a : ℕ) (r : ℝ) :
    budget θ a r - budget θ a (2 * r) = θ r - θ (2 ^ a * r) := by
  have h := (Finset.sum_range_succ (fun k => θ (2 ^ k * r)) a).symm.trans
    (Finset.sum_range_succ' (fun k => θ (2 ^ k * r)) a)
  simp only [pow_add, pow_one, pow_zero, one_mul, mul_assoc] at h
  unfold budget
  linarith only [h]

/-- Each step by at least a factor of two pays for one whole drop.
There is no disjointness condition on the intervals of comparison. -/
theorem Ratios.drop {θ : ℝ → ℝ} (R : Ratios θ) (a : ℕ) {r s : ℝ}
    (hr : 0 < r) (hrs : 2 * r ≤ s) :
    0 ≤ θ r - θ (2 ^ a * r) ∧
      θ r - θ (2 ^ a * r) ≤ budget θ a r - budget θ a s := by
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hrs
  constructor
  · have h : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
    exact sub_nonneg.mpr (R.mono hr (show 0 < 2 ^ a * r by positivity) (by nlinarith))
  · rw [← budget_diff]
    apply sub_le_sub_left
    exact Finset.sum_le_sum fun k _ =>
      R.mono (show 0 < 2 ^ k * (2 * r) by positivity)
        (show 0 < 2 ^ k * s by positivity)
        (mul_le_mul_of_nonneg_left hrs (by positivity))

end ScaleSelection
end

noncomputable section
namespace ScaleSelection

open Real

/-- The short comparison can be used at every radius. The long
comparison is required only when the drop is small. The two larger
radii need not coincide. -/
structure Comparisons (N θ : ℝ → ℝ) (a : ℕ) (e L η U : ℝ) : Prop where
  ratios : Ratios θ
  nn : ∀ r, 0 < r → 0 ≤ N r
  e0 : 0 ≤ e
  hl : 1 ≤ L
  hη : 0 < η
  hu : 1 ≤ U
  short : ∀ r, 0 < r → r < 1 →
    ∃ s, 2 * r ≤ s ∧ s ≤ U * r ∧ N r ≤ L * N s
  long : ∀ r, 0 < r → r < 1 → θ r - θ (2 ^ a * r) ≤ η →
    ∃ s, 2 * r ≤ s ∧ s ≤ U * r ∧ N r ≤ (s / r) ^ e * N s

variable {N θ : ℝ → ℝ} {a : ℕ} {e L η U : ℝ}

theorem Comparisons.step (H : Comparisons N θ a e L η U)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ s, 2 * r ≤ s ∧ s ≤ U * r ∧
      r ^ e * N r ≤ exp (log L / η * (budget θ a r - budget θ a s)) * (s ^ e * N s) := by
  have hκ := div_nonneg (log_nonneg H.hl) H.hη.le
  by_cases h : θ r - θ (2 ^ a * r) ≤ η
  · obtain ⟨s, h1, h2, h3⟩ := H.long r hr hr' h
    have hs : 0 < s := by linarith
    obtain ⟨hd, hd'⟩ := H.ratios.drop a hr h1
    refine ⟨s, h1, h2, ?_⟩
    calc
      _ ≤ r ^ e * ((s / r) ^ e * N s) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos hr _).le
      _ = s ^ e * N s := by
        rw [← mul_assoc, ← Real.mul_rpow hr.le (by positivity),
          mul_div_cancel₀ _ hr.ne']
      _ ≤ _ := le_mul_of_one_le_left
        (mul_nonneg (Real.rpow_pos_of_pos hs _).le (H.nn s hs))
        (Real.one_le_exp_iff.mpr (mul_nonneg hκ (hd.trans hd')))
  · obtain ⟨s, h1, h2, h3⟩ := H.short r hr hr'
    have hs : 0 < s := by linarith
    have hd := (lt_of_not_ge h).le.trans (H.ratios.drop a hr h1).2
    have hL : L ≤ exp (log L / η * (budget θ a r - budget θ a s)) := by
      calc
        L = exp (log L / η * η) := by
          rw [div_mul_cancel₀ _ H.hη.ne', exp_log (by linarith [H.hl])]
        _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hκ)
    refine ⟨s, h1, h2, ?_⟩
    calc
      _ ≤ r ^ e * (L * N s) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos hr _).le
      _ = L * (r ^ e * N s) := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul hL
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr.le (by linarith) H.e0) (H.nn s hs))
        (mul_nonneg (Real.rpow_pos_of_pos hr _).le (H.nn s hs)) (exp_pos _).le

def loss (a : ℕ) (L η : ℝ) : ℝ := exp (log L / η * a)

/-- Growth into the smaller scales, with an explicit uniform constant. -/
theorem Comparisons.inward (H : Comparisons N θ a e L η U) {M : ℝ} (hm : 0 ≤ M)
    (hlarge : ∀ s : ℝ, 1 ≤ s → s ≤ U → N s ≤ M)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ U) :
    r ^ e * N r ≤ loss a L η * (U ^ e * M) := by
  have hκ := div_nonneg (log_nonneg H.hl) H.hη.le
  have hu : 0 < U := by linarith [H.hu]
  have hT := mul_nonneg (Real.rpow_pos_of_pos hu e).le hm
  have aux : ∀ n : ℕ, ∀ s : ℝ, 0 < s → s ≤ U → 1 ≤ 2 ^ n * s →
      s ^ e * N s ≤ exp (log L / η * budget θ a s) * (U ^ e * M) := by
    have finish : ∀ s : ℝ, 0 < s → s ≤ U → 1 ≤ s →
        s ^ e * N s ≤ exp (log L / η * budget θ a s) * (U ^ e * M) := by
      intro s hs hsU hs1
      exact le_trans (mul_le_mul (rpow_le_rpow hs.le hsU H.e0) (hlarge s hs1 hsU)
        (H.nn _ hs) (rpow_pos_of_pos hu _).le)
        (le_mul_of_one_le_left hT
          (one_le_exp_iff.mpr (mul_nonneg hκ (H.ratios.bounds a hs).1)))
    intro n
    induction n with
    | zero =>
      intro s hs hsU h
      exact finish s hs hsU (by simpa using h)
    | succ n ih =>
      intro s hs hsU h
      by_cases h1 : 1 ≤ s
      · exact finish s hs hsU h1
      obtain ⟨t, hst, ht, hn⟩ := H.step hs (lt_of_not_ge h1)
      have htu : t ≤ U := ht.trans (mul_le_of_le_one_right hu.le (lt_of_not_ge h1).le)
      have hbt : 1 ≤ 2 ^ n * t := by
        rw [pow_succ, mul_assoc] at h
        exact le_trans h (mul_le_mul_of_nonneg_left hst (by positivity))
      apply hn.trans
      calc
        _ ≤ exp (log L / η * (budget θ a s - budget θ a t)) *
            (exp (log L / η * budget θ a t) * (U ^ e * M)) :=
          mul_le_mul_of_nonneg_left (ih t (by linarith) htu hbt) (exp_pos _).le
        _ = _ := by rw [← mul_assoc, ← exp_add, ← mul_add, sub_add_cancel]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 1 ≤ 2 ^ n * r := by
    by_cases h : 1 ≤ r
    · exact ⟨0, by simpa using h⟩
    obtain ⟨n, _, h2⟩ := exists_nat_pow_near ((le_div_iff₀ hr).mpr
      (show 1 * r ≤ (1 : ℝ) by linarith)) (show (1 : ℝ) < 2 by norm_num)
    exact ⟨n+1, ((div_lt_iff₀ hr).mp h2).le⟩
  exact (aux n r hr hr' hn).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (H.ratios.bounds a hr).2 hκ)) hT)
end ScaleSelection
end

noncomputable section
namespace ScaleSelection
variable {X : Type*} [PseudoMetricSpace X]

/-- The smaller errors stay under control in a neighborhood. The
constant four is immaterial. Radii in this definition are unscaled. -/
def Controlled (E : X → ℝ → ℝ) (p : ℝ) (y : X) (r : ℝ) : Prop :=
  ∀ z : X, dist y z < 16 * r → ∀ s : ℝ, 0 < s → s ≤ r / 2 →
    E z s / s ^ p ≤ 4 * (E y r / r ^ p)

theorem smaller_admissible {x y z : X} {r s : ℝ}
    (hy : dist x y + 32 * r ≤ 32)
    (hz : dist y z < 16 * r) (hs : s ≤ r / 2) :
    dist x z + 32 * s ≤ 32 := by
  linarith only [dist_triangle x y z, hy, hz, hs]

/-- One may keep the full normalized error at the original ball.
The selected center cannot move more than 32 initial radii. -/
theorem choose_ball (x : X) (E : X → ℝ → ℝ) {C p : ℝ}
    (hp : p < 3) (hc : 0 < C)
    (hsize : ∀ y r, dist x y < 32 → 0 < r → r ≤ 1 → E y r ≤ C * r ^ 3)
    (hb : 0 < E x 1) :
    ∃ y r, dist x y + 32 * r ≤ 32 ∧ 0 < r ∧ r ≤ 1 ∧
      E x 1 ≤ E y r / r ^ p ∧ Controlled E p y r := by
  let D := {v : ℝ | ∃ y r, dist x y + 32 * r ≤ 32 ∧ 0 < r ∧ r ≤ 1 ∧
    E x 1 ≤ v ∧ E y r / r ^ p = v}
  have hmem : E x 1 ∈ D := ⟨x, 1, by simp, by norm_num, le_rfl, le_rfl, by simp⟩
  have hbd : BddAbove D := by
    refine ⟨C, ?_⟩
    rintro v ⟨y, r, hy, hr, hr', _, rfl⟩
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hr p)]
    have hh : r ^ (3 : ℕ) ≤ r ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hr hr' hp.le
    exact (hsize y r (by linarith) hr hr').trans (mul_le_mul_of_nonneg_left hh hc.le)
  have hpos := hb.trans_le (le_csSup hbd hmem)
  obtain ⟨v, ⟨y, r, hy, hr, hr', hv, he⟩, hlt⟩ := exists_lt_of_lt_csSup
    (Set.nonempty_of_mem hmem) (show sSup D / 2 < sSup D by linarith)
  refine ⟨y, r, hy, hr, hr', he.symm ▸ hv, ?_⟩
  intro z hz s hs hs'
  by_contra! h
  have hz' := smaller_admissible hy hz hs'
  have hold : E z s / s ^ p ∈ D := by
    refine ⟨z, s, hz', hs, by linarith, ?_, rfl⟩
    linarith
  linarith [le_csSup hbd hold]
end ScaleSelection
end

noncomputable section
namespace ScaleSelection

/-- Choice for every exponent strictly below one. -/
theorem exponents {g : ℝ} (h0 : 0 < g) (h1 : g < 1) :
    ∃ p e : ℝ, 1 < p ∧ p < 2 ∧ 0 < e ∧ p < 3 - (2 + e) * g := by
  refine ⟨1 + (1 - g) / 2, (1 - g) / 2, by linarith, by linarith,
    by linarith, ?_⟩
  nlinarith [sq_nonneg (1 - g)]

/-- Real interpolation, including the case of zero data. -/
theorem interpolate {b r g p e C D m : ℝ}
    (h0 : 0 < g) (h1 : g < 1) (hp : p ≤ 3 - (2 + e) * g)
    (hr : 0 < r) (hr1 : r ≤ 1) (hb : 0 ≤ b)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hm : 0 ≤ m)
    (hsize : b ≤ C * r ^ 3) (hdata : b * r ^ e ≤ D * m * r) :
    b / r ^ p ≤ (C ^ (1 - g) * D ^ g) * m ^ g := by
  have he : 0 < (r ^ e : ℝ) := Real.rpow_pos_of_pos hr _
  have hx : b ≤ D * m * r ^ ((1 : ℝ) - e) := by
    rw [Real.rpow_sub hr, Real.rpow_one, ← mul_div_assoc, le_div_iff₀ he]
    exact hdata
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hr _)]
  calc
    b = b ^ (1 - g) * b ^ g := by
      rw [← Real.rpow_add_of_nonneg hb (by linarith) h0.le, sub_add_cancel,
        Real.rpow_one]
    _ ≤ (C * r ^ 3) ^ (1 - g) * (D * m * r ^ ((1 : ℝ) - e)) ^ g := by
      exact mul_le_mul (Real.rpow_le_rpow hb hsize (by linarith))
        (Real.rpow_le_rpow hb hx h0.le) (Real.rpow_nonneg hb _)
        (Real.rpow_nonneg (hb.trans hsize) _)
    _ = C ^ (1 - g) * D ^ g * m ^ g * r ^ (3 - (2 + e) * g) := by
      rw [Real.mul_rpow hc (by positivity),
        Real.mul_rpow (mul_nonneg hd hm) (by positivity), Real.mul_rpow hd hm,
        ← Real.rpow_natCast_mul hr.le, ← Real.rpow_mul hr.le,
        show 3 - (2 + e) * g = (↑(3 : ℕ)) * (1 - g) + (1 - e) * g by
          push_cast; ring, Real.rpow_add hr]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr hr1 hp) (by positivity)

end ScaleSelection
end

noncomputable section
namespace ScaleSelection

variable {X : Type*} [PseudoMetricSpace X]

def coefficient (C H B : ℝ) (a : ℕ) (L η U e g : ℝ) : ℝ :=
  C ^ (1 - g) * (H * (loss a L η * (U ^ e * B))) ^ g

/-- The bound for a unit ball. Its right hand side is independent of
the center and the functions. Inputs include the two outward comparisons
and the detection of a controlled ball at some larger scale. -/
theorem holder (x : X) (E N θ : X → ℝ → ℝ)
    {C H B m : ℝ} {a : ℕ} {L η U e g p : ℝ}
    (hg : 0 < g) (hg1 : g < 1) (hp : p ≤ 3 - (2 + e) * g) (hp3 : p < 3)
    (hc : 0 < C) (hh : 0 ≤ H) (hb : 0 ≤ B) (hm : 0 ≤ m)
    (hsize : ∀ y r, dist x y < 32 → 0 < r → r ≤ 1 → E y r ≤ C * r ^ 3)
    (hcmp : ∀ y, dist x y < 32 → Comparisons (N y) (θ y) a e L η U)
    (hterm : ∀ y t, dist x y < 32 → 1 ≤ t → t ≤ U → N y t ≤ B * m)
    (hdet : ∀ y r, dist x y + 32 * r ≤ 32 → 0 < r → r ≤ 1 → Controlled E p y r →
      ∃ t, r ≤ t ∧ t ≤ U * r ∧ E y r ≤ H * r * N y t) :
    E x 1 ≤ coefficient C H B a L η U e g * m ^ g := by
  have hu : 0 < U := lt_of_lt_of_le (by norm_num)
    (hcmp x (by simp)).hu
  have hl : 0 < loss a L η := Real.exp_pos _
  by_cases hx : E x 1 ≤ 0
  · exact hx.trans (by unfold coefficient; positivity)
  obtain ⟨y, r, hball, hr, hr', hmax, hgood⟩ :=
    choose_ball x E hp3 hc hsize (not_le.mp hx)
  obtain ⟨t, hrt, htr, hE⟩ := hdet y r hball hr hr' hgood
  have hxy : dist x y < 32 := by linarith
  have hty := hr.trans_le hrt
  have htu := htr.trans (mul_le_of_le_one_right hu.le hr')
  have hc' := hcmp y hxy
  have hN := hc'.inward (mul_nonneg hb hm) (fun s => hterm y s hxy) hty htu
  have hpow : r ^ e * N y t ≤ loss a L η * (U ^ e * (B * m)) :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr.le hrt hc'.e0)
      (hc'.nn _ hty)).trans hN
  have hpos := lt_of_lt_of_le (not_le.mp hx) hmax
  have her := (lt_div_iff₀ (Real.rpow_pos_of_pos hr _)).mp hpos
  rw [zero_mul] at her
  unfold coefficient
  apply hmax.trans
  apply interpolate hg hg1 hp hr hr' her.le hc.le (by positivity) hm
    (hsize y r hxy hr hr')
  calc
    _ ≤ H * r * N y t * r ^ e :=
      mul_le_mul_of_nonneg_right hE (Real.rpow_pos_of_pos hr e).le
    _ = H * r * (r ^ e * N y t) := by ring
    _ ≤ H * r * (loss a L η * (U ^ e * (B * m))) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

end ScaleSelection
end

noncomputable section
namespace ScaleSelection

open Filter Topology
variable {I : Type*}

/-- A compactness contradiction at each fixed outer dyadic multiple
gives a single finite range of multiples. The index type may include
the choice of center, radius, and of which quantity is normalized.
Here index k represents a radius larger by a factor of 2^(k+1). -/
theorem finite_range (level : I → ℕ) (inner : I → ℝ) (outer : I → ℕ → ℝ)
    (hn : ∀ i k, 0 ≤ outer i k)
    (hseq : ∀ u : ℕ → I, (∀ n, n ≤ level (u n)) → (∀ n, 0 < inner (u n)) →
      (∀ k, Tendsto (fun n => outer (u n) k / inner (u n)) atTop (𝓝 0)) → False) :
    ∃ L : ℕ, 0 < L ∧ ∀ i, L ≤ level i → ∃ k < L, inner i ≤ L * outer i k := by
  by_contra! h
  have bad (n : ℕ) := h (n+1) (Nat.succ_pos _)
  choose u hu ht using bad
  have hp : ∀ n, 0 < inner (u n) := fun n =>
    lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) (hn _ _)) (ht n 0 (Nat.succ_pos _))
  refine hseq u (fun n => Nat.le_of_succ_le (hu n)) hp ?_
  intro k
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (hn _ _) (hp n).le)
    _ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [eventually_ge_atTop k] with n hnk
  rw [div_le_div_iff₀ (hp n) (by positivity)]
  have := ht n k (Nat.lt_succ_of_le hnk)
  rw [Nat.cast_add, Nat.cast_one] at this
  rw [one_mul, mul_comm]
  exact this.le

/-- Uniform near-cone comparison from the sequential form.
A decrease in radius on the left or an increase on the right
can only increase the drop. -/
theorem small_drop (level : I → ℕ) (drop : I → ℕ → ℝ) (good : I → Prop)
    (hn : ∀ i a, 0 ≤ drop i a) (hm : ∀ i, Monotone (drop i))
    (hseq : ∀ u : ℕ → I, (∀ n, n ≤ level (u n)) →
      (∀ k, Tendsto (fun n => drop (u n) k) atTop (𝓝 0)) →
      ∃ n, good (u n)) :
    ∃ a : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ i, a ≤ level i → drop i a ≤ η → good i := by
  by_contra! h
  have bad (n : ℕ) := h n (1 / (n + 1 : ℝ)) (by positivity)
  choose u hu ht hx using bad
  have hz (k : ℕ) : Tendsto (fun n => drop (u n) k) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => hn _ _)
      _ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [eventually_ge_atTop k] with n hnk
    exact (hm _ hnk).trans (ht n)
  obtain ⟨n, hg⟩ := hseq u hu hz
  exact hx n hg

end ScaleSelection
end

noncomputable section
namespace ScaleSelection

open Filter Topology

/-- Decay of the maximum of the local L² norms. The bound only uses
one fixed contraction t. H n is the maximum at radius r₀ t^n. -/
theorem decay (H : ℕ → ℝ) {r t p K D M : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hM : 0 ≤ M) (hk : 0 ≤ K)
    (h0 : H 0 ≤ M * r ^ p)
    (hs : K * t ^ 2 ≤ t ^ p / 2) (hd : 2 * D ≤ M * t ^ p)
    (hh : ∀ n : ℕ, H (n+1) ≤ K * t ^ 2 * H n + D * (r * t ^ n) ^ p) :
    ∀ n : ℕ, H n ≤ M * (r * t ^ n) ^ p := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have ha : 0 < ((r * t ^ n) ^ p : ℝ) := by positivity
    apply (hh n).trans
    calc
      _ ≤ t ^ p / 2 * (M * (r * t ^ n) ^ p) +
            M * t ^ p / 2 * (r * t ^ n) ^ p :=
        add_le_add (le_trans (mul_le_mul_of_nonneg_left ih (by positivity))
          (mul_le_mul_of_nonneg_right hs (by positivity)))
          (mul_le_mul_of_nonneg_right (by linarith only [hd]) ha.le)
      _ = _ := by
        rw [pow_succ, ← mul_assoc r, Real.mul_rpow (by positivity : 0 ≤ r * t ^ n) ht.le]
        ring

/-- The square of the norm has exponent exceeding two. -/
theorem mass_ratio {p M : ℝ} (hp : 1 < p) :
    Tendsto (fun r : ℝ => (M * r ^ p) ^ 2 / r ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h : 0 < p * (↑(2 : ℕ)) - (↑(2 : ℕ)) := by
    push_cast; linarith
  have hh := ((Real.continuous_rpow_const h.le).tendsto (0 : ℝ)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [Real.zero_rpow h.ne'] at hh
  have hm := hh.const_mul (M ^ 2)
  rw [mul_zero] at hm
  apply hm.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [Real.rpow_sub hr, Real.rpow_mul_natCast hr.le, Real.rpow_natCast,
    mul_pow, mul_div_assoc]

end ScaleSelection
end

noncomputable section
namespace ScaleSelection

open Filter Set Topology
variable {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)]

/-- The metric space, center, functions and measurements can all vary
with i. Distances and both measurements use the initial radius as unit.
M i k is the initial measurement with threshold number k, where
increasing the number weakens the constraints on the tests. -/
structure Family (X : ℕ → Type*) [∀ i, PseudoMetricSpace (X i)] where
  x : ∀ i, X i
  E : ∀ i, X i → ℝ → ℝ
  N : ∀ i, X i → ℝ → ℝ
  θ : ∀ i, X i → ℝ → ℝ
  M : ℕ → ℕ → ℝ
  ratios : ∀ i y, Ratios (θ i y)
  nn : ∀ i y r, 0 < r → 0 ≤ N i y r
  m0 : ∀ i k, 0 ≤ M i k
  mono : ∀ i, Monotone (M i)
  size : ∃ C : ℝ, 0 < C ∧ ∀ i y r, dist (x i) y < 32 →
    0 < r → r ≤ 1 → E i y r ≤ C * r ^ 3
  terminal : ∀ U : ℝ, 1 ≤ U → ∃ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    ∀ i, k ≤ i → ∀ y t, dist (x i) y < 32 → 1 ≤ t → t ≤ U → N i y t ≤ B * M i k

namespace Family

variable (F : Family X)

structure Ball where
  i : ℕ
  y : X i
  r : ℝ
  near : dist (F.x i) y < 32
  pos : 0 < r
  le : r ≤ 1

def ratioDrop (b : F.Ball) (a : ℕ) : ℝ :=
  F.θ b.i b.y (b.r / 2 ^ a) - F.θ b.i b.y (2 ^ a * b.r)

def outer (b : F.Ball) (k : ℕ) : ℝ :=
  F.N b.i b.y (2 ^ (k+1) * b.r)

def normalization (p : ℝ) (b : F.Ball) (v : ℝ) : Prop :=
  v = F.N b.i b.y b.r ∨
    (Controlled (F.E b.i) p b.y b.r ∧ v = F.E b.i b.y b.r / b.r)

open scoped Classical in
def test (p : ℝ) (b : F.Ball) : ℝ :=
  if Controlled (F.E b.i) p b.y b.r then
    max (F.N b.i b.y b.r) (F.E b.i b.y b.r / b.r)
  else F.N b.i b.y b.r

/-- Two geometric hypotheses. First, the scaled tests cannot all
converge to zero after either one of the indicated normalizations.
Second, comparison at a cone has a constant independent of the number
of dyadic steps, taken fixed before passing to a subsequence. -/
structure Limits : Prop where
  detect : ∀ p : ℝ, 1 < p → p < 2 →
    ∀ u : ℕ → F.Ball, (∀ n, n ≤ (u n).i) →
      ∀ v : ℕ → ℝ, (∀ n, 0 < v n ∧ F.normalization p (u n) (v n)) →
      (∀ k, Tendsto (fun n => F.outer (u n) k / v n) atTop (𝓝 0)) → False
  cone : ∃ K : ℝ, 1 ≤ K ∧ ∀ m : ℕ, 1 ≤ m →
    ∀ u : ℕ → F.Ball, (∀ n, n ≤ (u n).i) →
      (∀ k, Tendsto (fun n => F.ratioDrop (u n) k) atTop (𝓝 0)) →
      ∃ n, F.N (u n).i (u n).y (u n).r ≤
        K * F.N (u n).i (u n).y (2 ^ m * (u n).r)

theorem test_spec (p : ℝ) (b : F.Ball) : F.normalization p b (F.test p b) ∧
    F.N b.i b.y b.r ≤ F.test p b ∧
    (Controlled (F.E b.i) p b.y b.r → F.E b.i b.y b.r / b.r ≤ F.test p b) := by
  unfold normalization test
  split
  next h =>
    refine ⟨?_, le_max_left _ _, fun _ => le_max_right _ _⟩
    rcases le_total (F.E b.i b.y b.r / b.r) (F.N b.i b.y b.r) with h1 | h1
    · exact Or.inl (max_eq_left h1)
    · exact Or.inr ⟨h, max_eq_right h1⟩
  next h => exact ⟨Or.inl rfl, le_rfl, (fun hf => False.elim (h hf))⟩

end Family
end ScaleSelection
end

noncomputable section
namespace ScaleSelection
open Filter Set Topology

theorem choose_step {K e : ℝ} (hk : 1 ≤ K) (he : 0 < e) :
    ∃ m : ℕ, 1 ≤ m ∧ K ≤ ((2 : ℝ) ^ m) ^ e := by
  obtain ⟨n, _, hn⟩ := exists_nat_pow_near hk
    (Real.one_lt_rpow (show (1 : ℝ) < 2 by norm_num) he)
  refine ⟨n+1, Nat.succ_pos _, ?_⟩
  rw [← Real.rpow_mul_natCast (by norm_num), mul_comm, Real.rpow_natCast_mul (by norm_num)]
    at hn
  exact hn.le

namespace Family

variable {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)]
  (F : Family X)

theorem growing (b : F.Ball) : Monotone (F.ratioDrop b) := by
  intro k l h
  have hr := b.pos
  have hkl := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) h
  apply sub_le_sub
  · apply (F.ratios b.i b.y).mono (show 0 < b.r / 2 ^ l by positivity)
      (show 0 < b.r / 2 ^ k by positivity)
    exact div_le_div_of_nonneg_left hr.le (by positivity) hkl
  · apply (F.ratios b.i b.y).mono (show 0 < 2 ^ k * b.r by positivity)
      (show 0 < 2 ^ l * b.r by positivity)
    exact mul_le_mul_of_nonneg_right hkl hr.le

def shifted (a : ℕ) (i : ℕ) (y : X i) (r : ℝ) :=
  F.θ i y (r / 2 ^ a)

theorem shifted_ratios (a i : ℕ) (y : X i) : Ratios (F.shifted a i y) where
  nn := fun r hr => (F.ratios i y).nn _ (by positivity : 0 < r / 2 ^ a)
  le := fun r hr => (F.ratios i y).le _ (by positivity : 0 < r / 2 ^ a)
  mono := by
    intro r hr s hs hrs
    change 0 < r at hr
    change 0 < s at hs
    exact (F.ratios i y).mono (show 0 < r / 2 ^ a by positivity)
      (show 0 < s / 2 ^ a by positivity)
      (div_le_div_of_nonneg_right hrs (by positivity))

theorem shift_drop (a : ℕ) (b : F.Ball) : F.ratioDrop b a =
    F.shifted a b.i b.y b.r - F.shifted a b.i b.y (2 ^ (a + a) * b.r) := by
  unfold ratioDrop shifted
  rw [pow_add]
  congr 2
  field_simp

theorem window (H : F.Limits) {p : ℝ} (hp : 1 < p) (hp' : p < 2) :
    ∃ L : ℕ, 0 < L ∧ ∀ b : F.Ball, L ≤ b.i →
      ∃ k < L, F.test p b ≤ L * F.outer b k := by
  apply finite_range Ball.i (F.test p) F.outer
  · exact fun b k => F.nn _ _ _ (show 0 < 2 ^ (k+1) * b.r from
      mul_pos (by positivity) b.pos)
  · intro u hu hv
    exact H.detect p hp hp' u hu _ fun n => ⟨hv n, (F.test_spec p _).1⟩

theorem close_scales (H : F.Limits) {e : ℝ} (he : 0 < e) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ a : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ b : F.Ball,
      a ≤ b.i → F.ratioDrop b a ≤ η →
      F.N b.i b.y b.r ≤ ((2 : ℝ) ^ m) ^ e * F.N b.i b.y (2 ^ m * b.r) := by
  obtain ⟨K, hk, hh⟩ := H.cone
  obtain ⟨m, hm, hK⟩ := choose_step hk he
  refine ⟨m, hm, ?_⟩
  apply small_drop Ball.i F.ratioDrop
  · intro b k
    have h := F.growing b (Nat.zero_le k)
    simpa only [ratioDrop, pow_zero, div_one, one_mul, sub_self] using h
  · exact F.growing
  · intro u hu hd
    obtain ⟨n, hn⟩ := hh m hm u hu hd
    exact ⟨n, hn.trans (mul_le_mul_of_nonneg_right hK
      (F.nn _ _ _ (mul_pos (by positivity) (u n).pos)))⟩

end Family
end ScaleSelection
end

noncomputable section
namespace ScaleSelection
namespace Family

variable {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] (F : Family X)

/-- One threshold and one constant for all sufficiently late members.
No comparison at a moving dyadic jump is assumed. -/
theorem uniform (H : F.Limits) {g : ℝ} (hg : 0 < g) (hg' : g < 1) :
    ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, k ≤ i →
      F.E i (F.x i) 1 ≤ C * (F.M i k) ^ g := by
  obtain ⟨p, e, hp, hp', he, he'⟩ := exponents hg hg'
  obtain ⟨L, hL, hw⟩ := F.window H hp hp'
  obtain ⟨m, hm, a, η, hη, hd⟩ := F.close_scales H he
  let U := (2 : ℝ) ^ (L + m)
  have hu : 1 ≤ U := one_le_pow₀ (by norm_num)
  have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L from hL)
  obtain ⟨k₀, B, hb, ht⟩ := F.terminal U hu
  obtain ⟨C₀, hc, hs⟩ := F.size
  let k := k₀ + L + a
  have hk0 : k₀ ≤ k := by dsimp [k]; omega
  have hkL : L ≤ k := by dsimp [k]; omega
  have hka : a ≤ k := by dsimp [k]; omega
  let C := coefficient C₀ L B (a+a) L η U e g
  refine ⟨k, max C 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro i hi
  have uL : (2 : ℝ) ^ L ≤ U := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right L m)
  have um : (2 : ℝ) ^ m ≤ U := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left m L)
  have hcmp (y : X i) (hy : dist (F.x i) y < 32) :
      Comparisons (F.N i y) (F.shifted a i y) (a+a) e L η U := by
    refine ⟨F.shifted_ratios a i y, F.nn i y, he.le, h1, hη, hu, ?_, ?_⟩
    · intro r hr hr'
      let b : F.Ball := ⟨i, y, r, hy, hr, hr'.le⟩
      obtain ⟨l, hl, hl'⟩ := hw b (hkL.trans hi)
      have ht1 : (2 : ℝ) ≤ 2 ^ (l+1) := by
        simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
          (show 1 ≤ l + 1 from Nat.succ_pos _)
      have ht2 := (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
        (show l + 1 ≤ L from hl)).trans uL
      exact ⟨2 ^ (l+1) * r, mul_le_mul_of_nonneg_right ht1 hr.le,
        mul_le_mul_of_nonneg_right ht2 hr.le, (F.test_spec p b).2.1.trans hl'⟩
    · intro r hr hr' hdrop
      let b : F.Ball := ⟨i, y, r, hy, hr, hr'.le⟩
      have ht1 : (2 : ℝ) ≤ 2 ^ m := by
        simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hm
      refine ⟨2 ^ m * r, mul_le_mul_of_nonneg_right ht1 hr.le,
        mul_le_mul_of_nonneg_right um hr.le, ?_⟩
      rw [mul_div_cancel_right₀ _ hr.ne']
      exact hd b (hka.trans hi) ((F.shift_drop a b).le.trans hdrop)
  have hterm (y : X i) (t : ℝ) (hy : dist (F.x i) y < 32) (ht' : 1 ≤ t) (hu' : t ≤ U) :
      F.N i y t ≤ B * F.M i k :=
    (ht i (hk0.trans hi) y t hy ht' hu').trans
      (mul_le_mul_of_nonneg_left (F.mono i hk0) hb)
  have hdet (y : X i) (r : ℝ) (hy : dist (F.x i) y + 32 * r ≤ 32)
      (hr : 0 < r) (hr' : r ≤ 1) (hctrl : Controlled (F.E i) p y r) :
      ∃ t, r ≤ t ∧ t ≤ U * r ∧ F.E i y r ≤ (L : ℝ) * r * F.N i y t := by
    let b : F.Ball := ⟨i, y, r, by linarith, hr, hr'⟩
    obtain ⟨l, hl, hl'⟩ := hw b (hkL.trans hi)
    have ht2 := (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
      (show l+1 ≤ L from hl)).trans uL
    refine ⟨2 ^ (l+1) * r, le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num)),
      mul_le_mul_of_nonneg_right ht2 hr.le, ?_⟩
    rw [mul_right_comm]
    exact (div_le_iff₀ hr).mp (((F.test_spec p b).2.2 hctrl).trans hl')
  exact (holder (F.x i) (F.E i) (F.N i) (F.shifted a i) hg hg' he'.le
    (by linarith) hc (Nat.cast_nonneg L) hb (F.m0 i k) (hs i) hcmp hterm hdet).trans
    (mul_le_mul_of_nonneg_right (le_max_left C _) (Real.rpow_nonneg (F.m0 i k) _))

end Family
end ScaleSelection
end

noncomputable section
namespace ScaleSelection
open Filter Topology

/-- The centered comparison points toward smaller radii. This is
applied after taking the upper limit over the smooth index. -/
theorem centered (a : ℕ → ℝ) {K C q : ℝ}
    (hzero : 0 ≤ a 0) (hk : 0 ≤ K) (hq : 0 ≤ q) (hsmall : K * q < 1)
    (hstep : ∀ j, a j ≤ K * a (j+1)) (hsize : ∀ j, a j ≤ C * q ^ j) :
    a 0 = 0 := by
  have hiter (j : ℕ) : a 0 ≤ K ^ j * a j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (hstep j) (by positivity))
  have hu (j : ℕ) : a 0 ≤ C * (K * q) ^ j := by
    apply (hiter j).trans
    rw [mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hsize j) (by positivity)
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg hk hq) hsmall).const_mul C
  rw [mul_zero] at hh
  exact le_antisymm (ge_of_tendsto hh (Eventually.of_forall hu)) hzero

/-- On a sequence produced by the maximal bad density selection the
moving thresholds may tend to zero. The fixed threshold produced by
the uniform estimate still works. -/
theorem Family.no_bad {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)]
    (F : Family X) (H : F.Limits)
    (hp : ∀ i, 0 < F.E i (F.x i) 1)
    (hsmall : ∀ i, F.M i i ≤ (F.E i (F.x i) 1) ^ 2 / (i + 1 : ℝ)) :
    False := by
  obtain ⟨k, C, hc, hu⟩ :=
    F.uniform H (g := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
  let i := max n k
  have hik : k ≤ i := le_max_right _ _
  have hi : C ^ 2 < (i : ℝ) + 1 := by
    have hni : (n : ℝ) ≤ i := by exact_mod_cast (show n ≤ i from le_max_left _ _)
    linarith
  have hu' := hu i hik
  rw [← Real.sqrt_eq_rpow] at hu'
  have hsq := pow_le_pow_left₀ (hp i).le hu' 2
  rw [mul_pow, Real.sq_sqrt (F.m0 i k)] at hsq
  have hb := (F.mono i hik).trans (hsmall i)
  apply lt_irrefl ((F.E i (F.x i) 1) ^ 2)
  apply lt_of_le_of_lt hsq
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (sq_nonneg C))
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm _ ((F.E i (F.x i) 1) ^ 2)]
  exact mul_lt_mul_of_pos_left hi (pow_pos (hp i) _)

end ScaleSelection
end

noncomputable section
namespace ScaleSelection
open Filter Topology

/-- A comparison over a fixed jump suffices on either dyadic ray. The outer
filter is the integer scale. Within each fixed scale the smooth approximation
index can be taken arbitrarily late. No simultaneous estimates on an
infinite set of scales at a fixed smooth index are required. -/
theorem dyadic_tail (H : ℕ → ℕ → ℝ) {K C q : ℝ}
    (hn : ∀ i k, 0 ≤ H i k) (hk : 0 ≤ K) (hq : 0 ≤ q) (hq' : q < 1)
    (hsize : ∀ᶠ k in atTop, ∀ᶠ i in atTop, H i k ≤ C * q ^ k)
    (hstep : ∀ m : ℕ, 0 < m → ∀ᶠ k in atTop, ∀ᶠ i in atTop,
       H i k ≤ K * H i (k + m)) :
    ∀ᶠ k in atTop, Tendsto (fun i => H i k) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul K
  rw [mul_zero] at ht
  obtain ⟨m, hm, hm'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists
  obtain ⟨k₀, hboth⟩ := eventually_atTop.1 (hsize.and (hstep m hm))
  filter_upwards [eventually_ge_atTop k₀] with k h
  have hi (l : ℕ) : ∀ᶠ i in atTop, H i k ≤ K ^ l * H i (k + m * l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      filter_upwards [ih, (hboth (k + m * l) (h.trans (Nat.le_add_right _ _))).2]
        with i h₁ h₂
      rw [Nat.mul_succ, ← Nat.add_assoc, pow_succ, mul_assoc]
      exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg hk (pow_nonneg hq m)) hm').const_mul (C * q ^ k)
  rw [mul_zero] at hz
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨l, hl⟩ := (hz.eventually (gt_mem_nhds he)).exists
  filter_upwards [hi l, (hboth (k + m * l) (h.trans (Nat.le_add_right _ _))).1]
    with i h₁ h₂
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hn i k)]
  refine lt_of_le_of_lt (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))) ?_
  rw [pow_add, pow_mul]
  rw [mul_pow] at hl
  convert hl using 1
  ring

end ScaleSelection
end

/- Kernel dependencies. -/
#print axioms ScaleSelection.budget_diff
#print axioms ScaleSelection.Ratios.drop
#print axioms ScaleSelection.Comparisons.inward
#print axioms ScaleSelection.choose_ball
#print axioms ScaleSelection.exponents
#print axioms ScaleSelection.interpolate
#print axioms ScaleSelection.holder
#print axioms ScaleSelection.finite_range
#print axioms ScaleSelection.small_drop
#print axioms ScaleSelection.decay
#print axioms ScaleSelection.mass_ratio
#print axioms ScaleSelection.Family.window
#print axioms ScaleSelection.Family.close_scales
#print axioms ScaleSelection.Family.uniform
#print axioms ScaleSelection.centered
#print axioms ScaleSelection.dyadic_tail
#print axioms ScaleSelection.Family.no_bad
