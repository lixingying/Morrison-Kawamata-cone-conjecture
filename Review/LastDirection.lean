import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two heat times in the last direction

The logarithm of the unweighted energy is e. The function p is the
logarithm of the projected energy at time t/c, including this change of
time in its derivative. The hypotheses below are real-variable estimates.
The harmonic-coordinate, capacity and heat-kernel assertions are separate.
-/

noncomputable section
namespace LastDirection
open Set Filter MeasureTheory Topology

/-- The coefficient of the squared mixed term is fixed before restricting
the range of times. -/
def coeff (C : ℝ) := 1 + C ^ 2

/-- Absorb the errors using one common integrable majorant h. Here i and l
stand for the square roots of I and L. The square of d bounds the cost of
the fixed rows at a larger time. -/
theorem absorb {C B m i l d e' p' m' h : ℝ}
    (hB : 1 + C ^ 2 ≤ B) (small : 2 * B * m ≤ 1 / 4)
    (hd : d ^ 2 ≤ h) (he : 2 * l ^ 2 - h ≤ e')
    (hp : p' ≤ h + C * i * l)
    (hm : 2 * i ^ 2 - 2 * m * l ^ 2 - C * d * l - h ≤ m') :
    p' - e' / 2 - B * m' + l ^ 2 / 4 + B * i ^ 2 ≤
      (B + 2 + (B * C) ^ 2) * h := by
  have hb : 0 ≤ B := by linarith only [hB, sq_nonneg C]
  have hh := (sq_nonneg d).trans hd
  linarith only [he, hp, mul_le_mul_of_nonneg_left hm hb,
    mul_le_mul_of_nonneg_right small (sq_nonneg l),
    mul_le_mul_of_nonneg_right hB (sq_nonneg i),
    mul_le_mul_of_nonneg_left hd (sq_nonneg (B * C)),
    sq_nonneg (C * i - l / 2), sq_nonneg (B * C * d - l / 2),
    hh, sq_nonneg i]

/-- Derivatives are only required on the punctured interval. In particular
there is no assumption of finite variation of e or p at zero. -/
structure Estimates (e p m h : ℝ → ℝ) (C T : ℝ) : Prop where
  time : 0 < T
  cost : IntegrableOn h (Ioc 0 T)
  vanish : Tendsto m (𝓝[>] 0) (𝓝 0)
  nonneg : ∀ t ∈ Ioc 0 T, 0 ≤ m t
  compare : ∀ t ∈ Ioc 0 T, p t ≤ e t + C
  upper : ∀ t ∈ Ioc 0 T, e t ≤ C
  bounds : ∀ t ∈ Ioc 0 T, ∃ e' p' m' i l d : ℝ,
    HasDerivAt e e' t ∧ HasDerivAt p p' t ∧ HasDerivAt m m' t ∧
    d ^ 2 ≤ h t ∧ 2 * l ^ 2 - h t ≤ e' ∧
    p' ≤ h t + C * i * l ∧
    2 * i ^ 2 - 2 * m t * l ^ 2 - C * d * l - h t ≤ m'

def barrier (e p m : ℝ → ℝ) (C t : ℝ) :=
  p t - e t / 2 - coeff C * m t

def loss (C : ℝ) := coeff C + 2 + (coeff C * C) ^ 2

variable {e p m h : ℝ → ℝ} {C T : ℝ}

theorem Estimates.majorize (H : Estimates e p m h C T)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (hsmall : 2 * coeff C * m t ≤ 1 / 4) :
    HasDerivAt (barrier e p m C) (deriv (barrier e p m C) t) t ∧
    deriv (barrier e p m C) t ≤ loss C * h t := by
  obtain ⟨e',p',m',i,l,d,he,hp,hm,hd,hle,hlp,hlm⟩ := H.bounds _ ht
  have hb : HasDerivAt (barrier e p m C) (p' - e' / 2 - coeff C * m') t :=
    (hp.sub (he.div_const 2)).sub (hm.const_mul _)
  rw [hb.deriv]
  refine ⟨hb, ?_⟩
  have hv := absorb (C := C) (B := coeff C) le_rfl hsmall hd hle hlp hlm
  have hz : 0 ≤ coeff C := by unfold coeff; positivity
  unfold loss
  linarith only [hv, sq_nonneg l, mul_nonneg hz (sq_nonneg i)]

/-- A one-sided comparison with an integrable function on (0,T]. Only use
the fundamental theorem of calculus on closed intervals away from zero. -/
theorem endpoint {f g : ℝ → ℝ} {r : ℝ} (_hr : 0 < r)
    (hg : IntegrableOn g (Ioc 0 r))
    (hb : ∀ s ∈ Ioc 0 r, HasDerivAt f (deriv f s) s ∧ deriv f s ≤ g s) :
    ∃ a : ℝ, ∀ t ∈ Ioc 0 r, a ≤ f t := by
  refine ⟨f r - ∫ s in Ioc 0 r, ‖g s‖, ?_⟩
  intro t ht
  have incl : Icc t r ⊆ Ioc 0 r := fun s hs => ⟨ht.1.trans_le hs.1, hs.2⟩
  have hc : ContinuousOn f (Icc t r) :=
    fun s hs => (hb s (incl hs)).1.continuousAt.continuousWithinAt
  have hn : IntegrableOn (fun s => ‖g s‖) (Ioc 0 r) := hg.norm
  have hv := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g' := deriv f) ht.2 hc
    (fun s hs => (hb s (incl (Ioo_subset_Icc_self hs))).1.hasDerivWithinAt)
    (hn.mono_set incl)
    (fun s hs => (hb s (incl (Ioo_subset_Icc_self hs))).2.trans (by rw [Real.norm_eq_abs]; exact le_abs_self _))
  rw [intervalIntegral.integral_of_le ht.2] at hv
  have hsub : Ioc t r ⊆ Ioc 0 r := fun s hs => ⟨ht.1.trans hs.1, hs.2⟩
  have hmono := setIntegral_mono_set (s := Ioc t r) (t := Ioc 0 r) hn
    (Eventually.of_forall (fun s => norm_nonneg (g s)))
    (Eventually.of_forall (fun _ hs => hsub hs))
  exact sub_le_comm.mp (hv.trans hmono)

/-- Both log energies and the logarithm of their ratio are bounded below. -/
theorem Estimates.lower (H : Estimates e p m h C T) :
    ∃ b : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), b ≤ e t ∧ b ≤ p t ∧ b ≤ p t - e t := by
  have ht : Tendsto (fun t => 2 * coeff C * m t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using H.vanish.const_mul (2 * coeff C)
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 * coeff C * m t ≤ 1 / 4 ∧ t < T :=
    (ht.eventually (ge_mem_nhds (by norm_num))).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds H.time))
  obtain ⟨r,hr,hgood⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  have incl : Ioc 0 r ⊆ Ioc 0 T := fun s hs => ⟨hs.1,(hgood hs).2.le⟩
  obtain ⟨a,ha⟩ := endpoint (f := barrier e p m C) (g := fun t => loss C * h t)
    hr ((H.cost.mono_set incl).const_mul _) (fun _ hs => H.majorize (incl hs) (hgood hs).1)
  refine ⟨min (2 * (a-C)) (min (2*a-C) (a-C/2)), ?_⟩
  filter_upwards [mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨r,hr,Subset.rfl⟩] with t ht
  have h1 := ha _ ht
  unfold barrier at h1
  have h2 := H.compare _ (incl ht)
  have h3 := H.upper _ (incl ht)
  have h4 := mul_nonneg (show 0 ≤ coeff C by unfold coeff; positivity) (H.nonneg _ (incl ht))
  exact ⟨(min_le_left _ _).trans (by linarith only [h1,h2,h4]),
    (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith only [h1,h2,h4])),
    (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith only [h1,h3,h4]))⟩

/-- The scale relation between the two energies is only needed as an
upper bound. θ is evaluated at the projected heat scale. -/
theorem energies {E P θ : ℝ → ℝ}
    (H : Estimates (fun t => Real.log (E t)) (fun t => Real.log (P t)) m h C T)
    (pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < E t ∧ 0 < P t ∧ 0 < θ t)
    (scale : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Real.log (P t) ≤ Real.log (E t) + C + 2 * Real.log (θ t)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), b ≤ E t ∧ b ≤ P t ∧ b ≤ θ t := by
  obtain ⟨a,ha⟩ := H.lower
  refine ⟨Real.exp (min a ((a-C)/2)), Real.exp_pos _, ?_⟩
  filter_upwards [ha,pos,scale] with t h₁ h₂ h₃
  have hθ : (a-C)/2 ≤ Real.log (θ t) := by linarith only [h₁.2.2, h₃]
  exact ⟨(Real.exp_le_exp.mpr ((min_le_left _ _).trans h₁.1)).trans_eq (Real.exp_log h₂.1),
    (Real.exp_le_exp.mpr ((min_le_left _ _).trans h₁.2.1)).trans_eq (Real.exp_log h₂.2.1),
    (Real.exp_le_exp.mpr ((min_le_right _ _).trans hθ)).trans_eq (Real.exp_log h₂.2.2)⟩

/-- A constant strictly below the sharp threshold is allowed. The parameter
s is fixed before taking time to zero. The constant K will be B*C/(2*s). -/
theorem sharp_absorb {C B m i l d e' p' m' h s K : ℝ}
    (hB : B = C ^ 2 / 8) (hs : s ≤ 1) (hs' : 0 < s) (hK : 2 * s * K = B * C)
    (small : C ^ 2 * m ≤ 4 - 16 * s ^ 2)
    (hd : d ^ 2 ≤ h) (he : 2 * l ^ 2 - h ≤ e')
    (hp : p' ≤ h + C * i * l)
    (hm : 2 * i ^ 2 - 2 * m * l ^ 2 - C * d * l - h ≤ m') :
    p' - (1 - s ^ 2) * e' - B * m' + s ^ 2 * l ^ 2 ≤ (B + 2 + K ^ 2) * h := by
  have hb : 0 ≤ B := by rw [hB]; positivity
  have hh := (sq_nonneg d).trans hd
  have ha : 0 ≤ 1 - s ^ 2 := by nlinarith
  have cross : C * i * l ≤ 2 * B * i ^ 2 + l ^ 2 := by
    rw [hB]
    linarith only [sq_nonneg (C * i / 2 - l)]
  have drift : B * C * d * l ≤ s ^ 2 * l ^ 2 + K ^ 2 * h := by
    rw [← hK]
    linarith only [sq_nonneg (s * l - K * d), mul_le_mul_of_nonneg_left hd (sq_nonneg K)]
  have low : 2 * B * m * l ^ 2 ≤ (1 - 4 * s ^ 2) * l ^ 2 := by
    rw [hB]
    linarith only [mul_le_mul_of_nonneg_right small (sq_nonneg l)]
  linarith only [cross,drift,low, hp, mul_le_mul_of_nonneg_left he ha,
    mul_le_mul_of_nonneg_left hm hb, mul_nonneg (sq_nonneg s) hh]

def sharpBarrier (e p m : ℝ → ℝ) (C s t : ℝ) :=
  p t - (1-s^2) * e t - C^2/8 * m t

/-- Here e and p are upper-bounded logarithms as above. The mixed ratio m
need only obey a strict uniform gap below the threshold near zero. -/
theorem sharp_lower
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (htime : 0 < T)
    (hcost : IntegrableOn h (Ioc 0 T))
    (hgap : ∀ᶠ t in 𝓝[>] (0 : ℝ), C ^ 2 * m t ≤ 4 - 16 * s ^ 2)
    (hpos : ∀ t ∈ Ioc 0 T, 0 ≤ m t)
    (hcmp : ∀ t ∈ Ioc 0 T, p t ≤ e t + C)
    (hup : ∀ t ∈ Ioc 0 T, e t ≤ C)
    (hbds : ∀ t ∈ Ioc 0 T, ∃ e' p' m' i l d : ℝ,
      HasDerivAt e e' t ∧ HasDerivAt p p' t ∧ HasDerivAt m m' t ∧
      d ^ 2 ≤ h t ∧ 2 * l ^ 2 - h t ≤ e' ∧
      p' ≤ h t + C * i * l ∧
      2 * i ^ 2 - 2 * m t * l ^ 2 - C * d * l - h t ≤ m') :
    ∃ b : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), b ≤ e t ∧ b ≤ p t ∧ b ≤ p t - e t := by
  let B := C ^ 2 / 8
  let K := B * C / (2 * s)
  let g := fun t => (B + 2 + K ^ 2) * h t
  have hk : 2 * s * K = B * C := by
    dsimp only [K]
    exact mul_div_cancel₀ _ (by positivity)
  have he := hgap.and (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds htime))
  obtain ⟨r,hr,hgood⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  have incl : Ioc 0 r ⊆ Ioc 0 T := fun _ hx => ⟨hx.1,(hgood hx).2.le⟩
  have hh (t : ℝ) (ht : t ∈ Ioc 0 r) :
      HasDerivAt (sharpBarrier e p m C s) (deriv (sharpBarrier e p m C s) t) t ∧
        deriv (sharpBarrier e p m C s) t ≤ g t := by
    obtain ⟨e',p',m',i,l,d,he',hp,hm,hd,hle,hlp,hlm⟩ := hbds t (incl ht)
    have hb : HasDerivAt (sharpBarrier e p m C s) (p' - (1-s^2)*e' - B*m') t :=
      (hp.sub (he'.const_mul _)).sub (hm.const_mul _)
    rw [hb.deriv]
    refine ⟨hb, ?_⟩
    have hv := sharp_absorb rfl hs' hs hk (hgood ht).1 hd hle hlp hlm
    exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg s) (sq_nonneg l))).trans hv
  obtain ⟨a,ha⟩ := endpoint hr ((hcost.mono_set incl).const_mul _) hh
  let e₀ := (a-C)/s^2
  let v₀ := a-s^2*C
  refine ⟨min e₀ (min (e₀+v₀) v₀), ?_⟩
  filter_upwards [mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨r,hr,Subset.rfl⟩] with t ht
  have h1 := ha _ ht
  unfold sharpBarrier at h1
  have h2 := mul_nonneg (show 0 ≤ C ^ 2 / 8 by positivity) (hpos _ (incl ht))
  have h3 : e₀ ≤ e t := (div_le_iff₀ (by positivity : 0 < s ^ 2)).mpr
    (by linarith only [h1,h2,hcmp _ (incl ht)])
  have h4 : v₀ ≤ p t - e t := by
    dsimp [v₀]
    linarith only [h1,h2,mul_le_mul_of_nonneg_left (hup _ (incl ht)) (sq_nonneg s)]
  exact ⟨(min_le_left _ _).trans h3,
    (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith only [h3,h4])),
    (min_le_right _ _).trans ((min_le_right _ _).trans h4)⟩

/-- At the threshold C = 2 and m = 1 take both energies equal to t, and
zero cost. All three scalar differential bounds hold with equality, yet
the logarithm of the energy has no finite lower bound at zero. -/
theorem equality_example :
    (∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ (1 : ℝ) ∧ (2 : ℝ)^2 * 1 = 4 ∧
      Real.log t ≤ Real.log t + 2 ∧ Real.log t ≤ 2 ∧
      ∃ e' p' m' i l d : ℝ,
        HasDerivAt Real.log e' t ∧ HasDerivAt Real.log p' t ∧
        HasDerivAt (fun _ : ℝ => (1 : ℝ)) m' t ∧
        d ^ 2 = 0 ∧ 2 * l ^ 2 - 0 = e' ∧
        p' = 0 + 2 * i * l ∧ 2 * i ^ 2 - 2 * 1 * l ^ 2 - 2 * d * l - 0 = m') ∧
      ¬ ∃ b : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), b ≤ Real.log t := by
  constructor
  · intro t ht
    have hl := Real.log_le_sub_one_of_pos ht.1
    have hd := Real.hasDerivAt_log ht.1.ne'
    let l := Real.sqrt (t⁻¹ / 2)
    have hs : l ^ 2 = t⁻¹ / 2 := Real.sq_sqrt (by have := ht.1; positivity)
    exact ⟨by norm_num, by norm_num, by linarith, by linarith only [hl,ht.2],
      _,_,_,l,l,0,hd,hd,hasDerivAt_const _ _,by norm_num,
      by linarith only [hs], by linarith only [hs], by ring⟩
  · rintro ⟨b,hb⟩
    obtain ⟨t,h₁,h₂⟩ := (hb.and (Real.tendsto_log_nhdsGT_zero.eventually
      (eventually_lt_atBot b))).exists
    exact (not_lt.mpr h₁) h₂

end LastDirection
end

#print axioms LastDirection.absorb
#print axioms LastDirection.Estimates.majorize
#print axioms LastDirection.endpoint
#print axioms LastDirection.Estimates.lower
#print axioms LastDirection.energies
#print axioms LastDirection.sharp_absorb
#print axioms LastDirection.sharp_lower
#print axioms LastDirection.equality_example
