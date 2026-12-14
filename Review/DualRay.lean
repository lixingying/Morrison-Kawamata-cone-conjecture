/-
The dual ray criterion for bounded lattice minima
Formal proof in Lean 4.32.2, December 2026

Read Gauge, Gauge.Assignment and Gauge.CompactUpTo for the assumptions.
Start with Gauge.bounded_of_one_superlevel or Gauge.bounded_of_step.
The hypotheses referring to algebraic geometry are outside this file.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The normalized dual picture

The principal theorem in this directory concerns a real cone with a normalized
parametrization by the rays of its open dual. We derive this parametrization below from a homogeneous function.
The geometric hypotheses on divisors are outside the scope of this file.
-/

open Set Filter Topology Metric
noncomputable section
namespace DualRay

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

abbrev Form (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ

/-- A small positive parameter in an arbitrary neighborhood of zero. -/
lemma small_pos {p : ℝ → Prop} (hp : ∀ᶠ t in 𝓝 0, p t) : ∃ t, 0 < t ∧ p t := by
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨t, ht, hlt⟩ := exists_between hε
  exact ⟨t, ht, H (by simpa [Real.dist_eq, abs_of_pos ht] using hlt)⟩

lemma compact_positive {X : Type*} [TopologicalSpace X] {K : Set X} {p : X → ℝ}
    (hK : IsCompact K) (hc : ContinuousOn p K) (hp : ∀ x ∈ K, 0 < p x) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ K, a ≤ p x := by
  by_cases h : K.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn h hc
    exact ⟨p x, hp x hx, fun _ hy => hmin hy⟩
  · exact ⟨1, one_pos, fun x hx => False.elim (h ⟨x, hx⟩)⟩

/-- We retain the origin. Positivity of one form implies pointedness. -/
structure Cone (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  C : Set V
  closed : IsClosed C
  zero : (0 : V) ∈ C
  add : ∀ {x y}, x ∈ C → y ∈ C → x + y ∈ C
  smul : ∀ {r : ℝ} {x}, 0 ≤ r → x ∈ C → r • x ∈ C

namespace Cone

variable (A : Cone V)
def NN (p : Form V) : Prop := ∀ v ∈ A.C, 0 ≤ p v
def Pos (p : Form V) : Prop := ∀ v ∈ A.C, v ≠ 0 → 0 < p v
def face (p : Form V) : Set V := {v | v ∈ A.C ∧ p v = 0}

omit [FiniteDimensional ℝ V] in
theorem pos_nn {p : Form V} (hp : A.Pos p) : A.NN p := by
  intro v hv
  by_cases h : v = 0
  · simp [h]
  · exact (hp v hv h).le

omit [FiniteDimensional ℝ V] in
theorem nn_pos_interior {p : Form V} (hp : A.NN p) (hne : p ≠ 0)
    {x : V} (hx : x ∈ interior A.C) : 0 < p x := by
  by_contra! h
  have hl (v : V) : p v ≤ 0 := by
    have hc : Tendsto (fun t : ℝ => x - t • v) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (fun t : ℝ => x - t • v) by fun_prop).continuousAt (x := 0) |>.tendsto
    obtain ⟨t, ht, hmem⟩ := small_pos (hc.eventually (mem_interior_iff_mem_nhds.mp hx))
    have hh := hp _ hmem
    rw [map_sub, map_smul, smul_eq_mul] at hh
    exact nonpos_of_mul_nonpos_right (by linarith : t * p v ≤ 0) ht
  apply hne
  ext v
  have hv := hl (-v)
  rw [map_neg] at hv
  exact le_antisymm (hl v) (neg_nonpos.mp hv)

theorem unit_compact : IsCompact (sphere (0 : V) 1 ∩ A.C) :=
  (isCompact_sphere _ _).inter_right A.closed

omit [FiniteDimensional ℝ V] in
theorem normalized_mem {x : V} (hx : x ∈ A.C) (hn : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ sphere (0 : V) 1 ∩ A.C := by
  refine ⟨mem_sphere_zero_iff_norm.mpr ?_, A.smul (by positivity) hx⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem coercive {p : Form V} (hp : A.Pos p) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ A.C, a * ‖x‖ ≤ p x := by
  obtain ⟨a, ha, hu⟩ := compact_positive A.unit_compact p.continuous.continuousOn
    (fun x hx => hp _ hx.2 (by
      have h := mem_sphere_zero_iff_norm.mp hx.1
      rintro rfl
      simp at h))
  refine ⟨a, ha, fun x hx => ?_⟩
  by_cases hn : x = 0
  · simp [hn]
  have h := hu _ (A.normalized_mem hx hn)
  rw [map_smul, smul_eq_mul, le_inv_mul_iff₀ (norm_pos_iff.mpr hn), mul_comm] at h
  exact h

theorem pos_open : IsOpen {p : Form V | A.Pos p} := by
  rw [Metric.isOpen_iff]
  intro p hp
  obtain ⟨a, ha, hb⟩ := A.coercive hp
  refine ⟨a, ha, ?_⟩
  intro q hq x hx hn
  have hlt : ‖p - q‖ < a := by simpa [dist_eq_norm, norm_sub_rev] using (show dist q p < a from hq)
  have hl := lt_of_le_of_lt ((p - q).le_opNorm x)
    (mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hn))
  rw [sub_apply, Real.norm_eq_abs] at hl
  linarith [le_abs_self (p x - q x), hb x hx]

theorem sublevel {p : Form V} (hp : A.Pos p) (R : ℝ) :
    IsCompact {x | x ∈ A.C ∧ p x ≤ R} := by
  obtain ⟨a, ha, hb⟩ := A.coercive hp
  apply (isCompact_closedBall (0 : V) (R/a)).of_isClosed_subset
  · exact A.closed.inter (isClosed_le p.continuous continuous_const)
  · intro x hx
    rw [mem_closedBall_zero_iff, le_div_iff₀ ha, mul_comm]
    exact (hb _ hx.1).trans hx.2

end Cone

/-- Only strict supporting inequalities and the parametrization of positive
dual rays are used. This allows walls at which a second derivative is absent.
The closure condition excludes the boundary of the *primal* cone, even when a
sequence of parameters exits M. -/
structure Frame (V M : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] where
  A : Cone V
  x : M → V
  y : M → Form V
  pick : Form V → M
  interior_x : closure (range x) ⊆ interior A.C
  cx : Continuous x
  cy : Continuous y
  positive : ∀ P, A.Pos (y P)
  unit : ∀ P, y P (x P) = 1
  strict : ∀ {P Q}, P ≠ Q → 1 < y P (x Q)
  rays : ∀ z, A.Pos z → ∃ m : ℝ, 0 < m ∧ z = m • y (pick z)
  cont : ∀ z, A.Pos z → ContinuousAt pick z

variable {M : Type*} [TopologicalSpace M]
namespace Frame

variable (F : Frame V M)

omit [FiniteDimensional ℝ V] in
lemma interior (P : M) : F.x P ∈ _root_.interior F.A.C :=
  F.interior_x (subset_closure (mem_range_self P))

omit [FiniteDimensional ℝ V] in
lemma mem (P : M) : F.x P ∈ F.A.C := interior_subset (F.interior P)

omit [FiniteDimensional ℝ V] in
lemma one_le (P Q : M) : 1 ≤ F.y P (F.x Q) := by
  rcases eq_or_ne P Q with rfl | h
  · exact (F.unit _).ge
  · exact (F.strict h).le

omit [FiniteDimensional ℝ V] in
lemma ray_unique {P Q : M} {s : ℝ} (hs : 0 < s) (h : F.y P = s • F.y Q) :
    P = Q := by
  by_contra hn
  have h₁ := F.unit P
  have h₂ := F.strict hn
  rw [h, smul_apply, smul_eq_mul] at h₁
  rw [h, smul_apply, F.unit, smul_eq_mul, mul_one] at h₂
  nlinarith [F.strict (Ne.symm hn)]

omit [FiniteDimensional ℝ V] in
lemma pick_y (P : M) : F.pick (F.y P) = P := by
  obtain ⟨m, hm, he⟩ := F.rays _ (F.positive P)
  exact (F.ray_unique hm he).symm

omit [FiniteDimensional ℝ V] in
lemma repr {z : Form V} (hz : F.A.Pos z) :
    0 < z (F.x (F.pick z)) ∧ z = z (F.x (F.pick z)) • F.y (F.pick z) := by
  obtain ⟨m, hm, he⟩ := F.rays _ hz
  have hv : z (F.x (F.pick z)) = m := by
    calc
      _ = (m • F.y (F.pick z)) (F.x (F.pick z)) := congrArg (fun f : Form V => f _) he
      _ = _ := by rw [smul_apply, F.unit, smul_eq_mul, mul_one]
  rw [hv]
  exact ⟨hm, he⟩

omit [FiniteDimensional ℝ V] in
lemma strict_min {z : Form V} (hz : F.A.Pos z) {P : M} (h : F.pick z ≠ P) :
    z (F.x (F.pick z)) < z (F.x P) := by
  obtain ⟨m, hm, he⟩ := F.rays _ hz
  have h₁ := congrArg (fun f : Form V => f (F.x (F.pick z))) he
  have h₂ := congrArg (fun f : Form V => f (F.x P)) he
  rw [h₁, h₂, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, F.unit]
  exact mul_lt_mul_of_pos_left (F.strict h) hm

lemma lower_bound {p z : Form V} (hp : F.A.Pos p) (hz : F.A.NN z) (hn : z ≠ 0) (R : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ P, p (F.x P) ≤ R → a ≤ z (F.x P) := by
  let K := {x | x ∈ F.A.C ∧ p x ≤ R} ∩ closure (range F.x)
  have hk : IsCompact K := (F.A.sublevel hp R).inter_right isClosed_closure
  obtain ⟨a, ha, hb⟩ := compact_positive hk z.continuous.continuousOn
    (fun _ hx => F.A.nn_pos_interior hz hn (F.interior_x hx.2))
  exact ⟨a, ha, fun P h => hb _ ⟨⟨F.mem P, h⟩, subset_closure (mem_range_self P)⟩⟩

end Frame
end DualRay
end

/-!
# Reaching a level on a dual ray

There are two barriers. Integrality prevents a contact with b = B at or before
the target level. The closure of the normalization in the interior of the
primal cone prevents a premature exit through the dual boundary.
-/

open Set Filter Topology Metric
noncomputable section
namespace DualRay

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable {M : Type*} [TopologicalSpace M]

/-- The nonzero test points in the lattice, including those on the boundary. -/
def tests (A : Cone V) (L : Submodule ℤ V) : Set V :=
  {v | v ∈ A.C ∧ v ∈ L ∧ v ≠ 0}

def IntegralOn (L : Submodule ℤ V) (a : Form V) : Prop :=
  ∀ v ∈ L, ∃ n : ℤ, a v = (n : ℝ)

omit [FiniteDimensional ℝ V] in
lemma IntegralOn.gap {L : Submodule ℤ V} {a : Form V} (ha : IntegralOn L a)
    {v : V} (hv : v ∈ L) (he : a v < 1) : a v ≤ 0 := by
  obtain ⟨n, hn⟩ := ha _ hv
  rw [hn] at he ⊢
  have h : n < 1 := by exact_mod_cast he
  have h' : n ≤ 0 := by omega
  exact_mod_cast h'

/-- High-minimum data for a single cutoff and a single positive target level.
The assignment is only required to have the stated properties above the cutoff.
No equivariance assumption occurs here. -/
structure Data (F : Frame V M) (L : Submodule ℤ V) where
  b : M → ℝ
  cb : Continuous b
  bound : ∀ P, ∀ v ∈ tests F.A L, b P ≤ F.y P v
  attained : ∀ P, ∃ v ∈ tests F.A L, F.y P v = b P
  a : M → Form V
  B₀ : ℝ
  B : ℝ
  K : ℝ
  η : ℝ
  big : B₀ < B
  bp : 0 < B
  kp : 0 < K
  ep : 0 < η
  small : K * η * B < 1
  positive : ∀ P, B₀ < b P → 0 < a P (F.x P)
  loc : ∀ P, B₀ < b P → ∀ᶠ Q in 𝓝 P, a Q = a P
  integral : ∀ P, B₀ < b P → IntegralOn L (a P)
  dom : ∀ P, B₀ < b P → ∀ v ∈ F.A.C, a P v ≤ K * a P (F.x P) * F.y P v

variable {F : Frame V M} {L : Submodule ℤ V}

namespace Data

variable (H : Data F L)

def low (P : M) : Prop := H.B < H.b P ∧ H.a P (F.x P) < H.η
def level (P : M) : Prop := H.B < H.b P ∧ H.a P (F.x P) = H.η

omit [FiniteDimensional ℝ V] in
lemma high_near {P : M} (h : H.B < H.b P) :
    ∀ᶠ Q in 𝓝 P, H.B < H.b Q ∧ H.a Q = H.a P :=
  (continuousAt_const.eventually_lt H.cb.continuousAt h).and (H.loc _ (H.big.trans h))

omit [FiniteDimensional ℝ V] in
lemma barrier {Q : M} (hB : H.b Q = H.B) (ht : H.a Q (F.x Q) ≤ H.η) :
    ∃ E ∈ tests F.A L, F.y Q E = H.B ∧ H.a Q E ≤ 0 := by
  obtain ⟨E, he, hy⟩ := H.attained Q
  have hh : H.B₀ < H.b Q := hB.symm ▸ H.big
  have hd := H.dom Q hh E he.1
  rw [hy, hB] at hd
  have h := hd.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht H.kp.le) H.bp.le)
  exact ⟨E, he, hy.trans hB, (H.integral Q hh).gap he.2.1 (h.trans_lt H.small)⟩

omit [FiniteDimensional ℝ V] in
/-- The local assignment extends to any limit of points along which it is
constant, as long as the limit remains above the initial cutoff. -/
lemma loc_limit {X : Type*} [TopologicalSpace X] {q : X → M} (hq : Continuous q)
    {a : Form V} {s : Set X} (hs : ∀ t ∈ s, H.B < H.b (q t) ∧ H.a (q t) = a)
    {u : X} (hu : u ∈ closure s) : H.B ≤ H.b (q u) ∧ H.a (q u) = a := by
  have h : H.B ≤ H.b (q u) :=
    closure_minimal (fun i hi => (hs i hi).1.le)
      (isClosed_le continuous_const (H.cb.comp hq)) hu
  have hh := hq.continuousAt.tendsto.eventually (H.loc (q u) (H.big.trans_le h))
  obtain ⟨i, hi, he⟩ := ((mem_closure_iff_frequently.mp hu).and_eventually hh).exists
  exact ⟨h, he.symm.trans (hs i hi).2⟩

omit [FiniteDimensional ℝ V] in
/-- A connected family satisfying the barrier cannot leave the patch below
the target level without hitting that level first. -/
theorem continuation {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {q : X → M} (hq : Continuous q) {a : Form V} (i : X)
    (hi : H.low (q i)) (ha : H.a (q i) = a)
    (hbar : ∀ u, H.b (q u) = H.B → H.a (q u) = a → a (F.x (q u)) ≤ H.η → False)
    (hn : ∀ u, H.level (q u) → H.a (q u) = a → False) :
    ∀ u, H.B < H.b (q u) ∧ H.a (q u) = a ∧ a (F.x (q u)) < H.η := by
  let s := {u | H.B < H.b (q u) ∧ H.a (q u) = a ∧ a (F.x (q u)) < H.η}
  have hc : Continuous (fun t => a (F.x (q t))) := a.continuous.comp (F.cx.comp hq)
  have hopen : IsOpen s := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hut := hq.continuousAt.tendsto.eventually (H.high_near ht.1)
    have hlt := hc.continuousAt.eventually_lt continuousAt_const ht.2.2
    exact (hut.and hlt).mono (fun _ hh => ⟨hh.1.1, hh.1.2.trans ht.2.1, hh.2⟩)
  have hclosed : IsClosed s := by
    apply isClosed_of_closure_subset
    intro t ht
    obtain ⟨h₁, h₂⟩ := H.loc_limit hq (fun u hu => ⟨hu.1, hu.2.1⟩) ht
    have h₃ : a (F.x (q t)) ≤ H.η :=
      closure_minimal (fun u hu => hu.2.2.le) (isClosed_le hc continuous_const) ht
    have hb : H.B < H.b (q t) := lt_of_le_of_ne h₁ (fun he => hbar t he.symm h₂ h₃)
    have ht' := lt_of_le_of_ne h₃ (fun he => hn t ⟨hb, by rw [h₂, he]⟩ h₂)
    exact ⟨hb, h₂, ht'⟩
  have hsu := IsClopen.eq_univ (s := s) ⟨hclosed, hopen⟩
    ⟨i, hi.1, ha, by rw [← ha]; exact hi.2⟩
  intro u
  show u ∈ s
  rw [hsu]
  exact mem_univ _

end Data

/-- Maximize the direction on a compact section. This gives the first exit
time, including a nonzero contact direction and the open interval of dual
positivity, without a differentiability assertion about the dual minimum. -/
theorem boundary_time {A : Cone V} {p a : Form V} (hp : A.Pos p)
    {x : V} (hx : x ∈ A.C) (hu : p x = 1) (ha : 0 < a x) :
    ∃ T : ℝ, 0 < T ∧ A.NN (p - T • a) ∧
      (∃ D ∈ A.C, 0 < a D ∧ (p - T • a) D = 0) ∧
      ∀ t : ℝ, 0 ≤ t → t < T → A.Pos (p - t • a) := by
  let K := {v | v ∈ A.C ∧ p v = 1}
  have hk : IsCompact K := (A.sublevel hp 1).of_isClosed_subset
    (A.closed.inter (isClosed_eq p.continuous continuous_const)) (fun _ h => ⟨h.1, h.2.le⟩)
  obtain ⟨D, hd, hm⟩ := hk.exists_isMaxOn ⟨x, hx, hu⟩ a.continuous.continuousOn
  have hD : 0 < a D := ha.trans_le (hm ⟨hx, hu⟩)
  have hb (v : V) (hv : v ∈ A.C) (hn : v ≠ 0) : a v ≤ p v * a D := by
    have hh := hp v hv hn
    have hx' : (p v)⁻¹ • v ∈ K :=
      ⟨A.smul (inv_pos.mpr hh).le hv, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hh.ne']⟩
    have hh' : a ((p v)⁻¹ • v) ≤ a D := hm hx'
    rwa [map_smul, smul_eq_mul, inv_mul_le_iff₀ hh] at hh'
  refine ⟨(a D)⁻¹, inv_pos.mpr hD, ?_, ⟨D, hd.1, hD, ?_⟩, ?_⟩
  · intro v hv
    by_cases hn : v = 0
    · simp [hn]
    rw [sub_apply, smul_apply, smul_eq_mul, sub_nonneg, inv_mul_le_iff₀ hD, mul_comm]
    exact hb v hv hn
  · rw [sub_apply, smul_apply, smul_eq_mul, hd.2, inv_mul_cancel₀ hD.ne', sub_self]
  · intro t ht₀ ht v hv hn
    rw [sub_apply, smul_apply, smul_eq_mul, sub_pos]
    have hv' := hp v hv hn
    have ht' : t * a D < 1 := (lt_div_iff₀ hD).mp (by rwa [one_div])
    calc
        t * a v ≤ t * (p v * a D) := mul_le_mul_of_nonneg_left (hb _ hv hn) ht₀
        _ = (t * a D) * p v := by ring
        _ < p v := (mul_lt_mul_of_pos_right ht' hv').trans_eq (one_mul _)

namespace Data
variable (H : Data F L)

omit [FiniteDimensional ℝ V] in
lemma ray_no_contact {P Q : M} (hp : H.low P) {t m : ℝ} (ht : 0 ≤ t)
    (hm : m ≤ 1) (h : F.y P - t • H.a P = m • F.y Q)
    (hb : H.b Q = H.B) (he : H.a Q = H.a P)
    (hl : H.a P (F.x Q) ≤ H.η) : False := by
  obtain ⟨E, hE, h₁, h₂⟩ := H.barrier hb (he.symm ▸ hl)
  rw [he] at h₂
  have hh := congrArg (fun z : Form V => z E) h
  simp only [sub_apply, smul_apply, smul_eq_mul, h₁] at hh
  have he' : H.B < F.y P E := hp.1.trans_le (H.bound _ E hE)
  linarith [mul_le_of_le_one_left H.bp.le hm, mul_nonpos_of_nonneg_of_nonpos ht h₂]

omit [FiniteDimensional ℝ V] in
lemma ray_bounds {P Q : M} (hp : H.low P) {t m : ℝ} (ht : 0 ≤ t)
    (hm : 0 < m) (h : F.y P - t • H.a P = m • F.y Q) :
    m ≤ 1 ∧ F.y P (F.x Q) = m + t * H.a P (F.x Q) := by
  have he := congrArg (fun z : Form V => z (F.x P)) h
  have he' := congrArg (fun z : Form V => z (F.x Q)) h
  simp only [sub_apply, smul_apply, smul_eq_mul, F.unit, mul_one] at he he'
  have hh : 0 < H.a P (F.x P) := H.positive _ (H.big.trans hp.1)
  exact ⟨by linarith [mul_nonneg ht hh.le, mul_le_mul_of_nonneg_left (F.one_le Q P) hm.le],
    by linarith⟩

omit [FiniteDimensional ℝ V] in
lemma ray_upper {P Q : M} {t m T : ℝ} (h : F.y P - t • H.a P = m • F.y Q)
    (hb : H.B < H.b Q) (he : H.a Q = H.a P) (hl : H.a P (F.x Q) < H.η)
    {D : V} (hd : D ∈ F.A.C) (hdp : 0 < H.a P D) (hd0 : (F.y P - T • H.a P) D = 0)
    (hm : 0 < m) : m ≤ H.K * H.η * (T - t) := by
  have hz := congrArg (fun z : Form V => z D) h
  simp only [sub_apply, smul_apply, smul_eq_mul] at hz hd0
  have hdom := H.dom _ (H.big.trans hb) _ hd
  rw [he] at hdom
  have hdom' := hdom.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl.le H.kp.le) (F.A.pos_nn (F.positive _) D hd))
  apply le_of_mul_le_mul_right _ hdp
  calc
    m * H.a P D ≤ m * (H.K * H.η * F.y Q D) := mul_le_mul_of_nonneg_left hdom' hm.le
    _ = H.K * H.η * (m * F.y Q D) := by ring
    _ = H.K * H.η * ((T - t) * H.a P D) := by rw [← hz, sub_mul, sub_eq_zero.mp hd0]
    _ = _ := by ring

/-- If the assignment stayed below its target right up to the boundary,
the nonzero boundary form would be too small on a fixed compact section. -/
lemma no_exit {P : M} (hp : H.low P) {T : ℝ} (hT : 0 < T)
    (hnn : F.A.NN (F.y P - T • H.a P)) (hn : F.y P - T • H.a P ≠ 0)
    {D : V} (hd : D ∈ F.A.C) (hdp : 0 < H.a P D) (hd0 : (F.y P - T • H.a P) D = 0)
    (stay : ∀ t : ℝ, 0 ≤ t → t < T → ∃ (Q : M) (m : ℝ),
      0 < m ∧ F.y P - t • H.a P = m • F.y Q ∧ H.B < H.b Q ∧
      H.a Q = H.a P ∧ H.a P (F.x Q) < H.η) : False := by
  obtain ⟨δ, hd', hmin⟩ := F.lower_bound (F.positive P) hnn hn (1 + T * H.η)
  obtain ⟨ε, he, hε⟩ := exists_pos_mul_lt hd' (H.K * H.η)
  let t := T - min ε T
  have h₁ : 0 ≤ t := sub_nonneg.mpr (min_le_right _ _)
  have h₂ : t < T := sub_lt_self _ (lt_min he hT)
  obtain ⟨Q, m, hm, h, hb, ha, hl⟩ := stay t h₁ h₂
  obtain ⟨hm', hy⟩ := H.ray_bounds hp h₁ hm h
  have hq : 0 < H.a P (F.x Q) := ha ▸ H.positive _ (H.big.trans hb)
  have hq' : F.y P (F.x Q) ≤ 1 + T * H.η := by
    rw [hy]
    exact add_le_add hm' (mul_le_mul h₂.le hl.le hq.le hT.le)
  have hδ := hmin Q hq'
  rw [sub_apply, smul_apply, smul_eq_mul, hy] at hδ
  have hδ' : δ ≤ m := by linarith [mul_le_mul_of_nonneg_right h₂.le hq.le]
  have hu := H.ray_upper h hb ha hl hd hdp hd0 hm
  have hε' : T - t ≤ ε := by unfold t; linarith [min_le_left ε T]
  exact hε.not_ge (hδ'.trans (hu.trans (mul_le_mul_of_nonneg_left hε' (mul_pos H.kp H.ep).le)))

/-- The positive ray relation joining a start to its reached point. -/
def Join (P Q : M) : Prop :=
  H.level Q ∧ H.a Q = H.a P ∧ ∃ t m : ℝ, 0 ≤ t ∧ 0 < m ∧ m ≤ 1 ∧
    F.y P - t • H.a P = m • F.y Q

theorem reach {P : M} (hp : H.low P) (hn : ∀ T : ℝ, 0 < T → F.y P ≠ T • H.a P) :
    ∃ Q, H.Join P Q := by
  obtain ⟨T, ht, hnn, ⟨D, hd, hdp, hd0⟩, hpos⟩ :=
    boundary_time (F.positive P) (F.mem P) (F.unit P) (H.positive _ (H.big.trans hp.1))
  let I := Ico (0 : ℝ) T
  let z (t : I) := F.y P - (t : ℝ) • H.a P
  let q (t : I) := F.pick (z t)
  have hq : Continuous q := by
    have hc : Continuous z := by unfold z; fun_prop
    exact continuous_iff_continuousAt.mpr (fun t =>
      (F.cont (z t) (hpos _ t.2.1 t.2.2)).comp (f := z) hc.continuousAt)
  have hr (t : I) : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ z t = m • F.y (q t) := by
    obtain ⟨m, hm, he⟩ := F.rays (z t) (hpos _ t.2.1 t.2.2)
    exact ⟨m, hm, (H.ray_bounds hp t.2.1 hm he).1, he⟩
  let i : I := ⟨0, le_rfl, ht⟩
  have hi : q i = P := by simp [q, i, z, F.pick_y]
  haveI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ico
  by_contra hex
  have stay := H.continuation hq (a := H.a P) i (by rwa [hi]) (by rw [hi])
    (by
      intro t hb he hl
      obtain ⟨m, _, hl', h⟩ := hr t
      exact H.ray_no_contact hp t.2.1 hl' h hb he hl)
    (by
      intro t hq' he
      obtain ⟨m, hm, hl', h⟩ := hr t
      exact hex ⟨q t, hq', he, t.val, m, t.2.1, hm, hl', h⟩)
  apply H.no_exit hp ht hnn (sub_ne_zero.mpr (hn T ht)) hd hdp hd0
  intro t h₁ h₂
  let j : I := ⟨t, h₁, h₂⟩
  obtain ⟨m, hm, _, h⟩ := hr j
  exact ⟨q j, m, hm, h, stay j⟩

/-- Perturb the starting point if the boundary functional would vanish.
The existence of a second point supplies a nonparallel direction. -/
lemma perturb {P W : M} (hp : H.low P) (hw : P ≠ W) {R : ℝ} (hr : R < H.b P) :
    ∃ Q, H.low Q ∧ R < H.b Q ∧ ∀ T : ℝ, 0 < T → F.y Q ≠ T • H.a Q := by
  by_cases h : ∀ T : ℝ, 0 < T → F.y P ≠ T • H.a P
  · exact ⟨P, hp, hr, h⟩
  push Not at h
  obtain ⟨T, hT, he⟩ := h
  let z (t : ℝ) := F.y P + t • F.y W
  have hc : Tendsto z (𝓝 0) (𝓝 (F.y P)) := by
    simpa [z] using (show Continuous z by unfold z; fun_prop).continuousAt (x := 0) |>.tendsto
  have pz := hc.eventually (F.A.pos_open.mem_nhds (F.positive P))
  have pq : Tendsto (F.pick ∘ z) (𝓝 0) (𝓝 P) := by
    simpa [F.pick_y] using (F.cont _ (F.positive P)).tendsto.comp hc
  have nh : ∀ᶠ Q in 𝓝 P, H.a Q = H.a P ∧ H.B < H.b Q ∧ R < H.b Q ∧
      H.a P (F.x Q) < H.η := by
    have hp₁ := H.high_near hp.1
    have hp₂ := continuousAt_const.eventually_lt H.cb.continuousAt hr
    have hp₃ := ((H.a P).continuous.comp F.cx).continuousAt.eventually_lt continuousAt_const hp.2
    exact (hp₁.and (hp₂.and hp₃)).mono fun _ hh => ⟨hh.1.2, hh.1.1, hh.2⟩
  obtain ⟨t, ht, hz, ha, hb, hr', hl⟩ := small_pos (pz.and (pq.eventually nh))
  let Q := F.pick (z t)
  change H.a Q = _ at ha
  refine ⟨Q, ⟨hb, by rw [ha]; exact hl⟩, hr', ?_⟩
  intro s hs he'
  rw [ha] at he'
  have hf : F.y P = (T / s) • F.y Q := by
    rw [he', smul_smul, div_mul_cancel₀ _ hs.ne', he]
  have hPQ := F.ray_unique (div_pos hT hs) hf
  obtain ⟨m, _, hm⟩ := F.rays (z t) hz
  change F.y P + t • F.y W = m • F.y Q at hm
  rw [← hPQ] at hm
  have hP := congrArg (fun b : Form V => b (F.x P)) hm
  have hW := congrArg (fun b : Form V => b (F.x W)) hm
  simp only [add_apply, smul_apply, smul_eq_mul, F.unit, mul_one] at hP hW
  have h₁ : 1 + t < m := by nlinarith [F.strict (Ne.symm hw)]
  nlinarith [F.strict hw]

end Data
end DualRay
end

/-!
# Lattice estimates

We work with an actual discrete full lattice, including the construction of a
finite congruence invariant for linear maps. No arithmetic property of the
span of a contact face is assumed.
-/

open Set Filter Topology Metric
noncomputable section
namespace DualRay

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

open Module

namespace Grid

variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]

abbrev Index := Fin (finrank ℤ L)
def base : Basis (Index L) ℝ V :=
  (Module.finBasis ℤ L).ofZLatticeBasis ℝ L

lemma span_base : Submodule.span ℤ (range (base L)) = L :=
  (Module.finBasis ℤ L).ofZLatticeBasis_span ℝ L

lemma base_mem (i : Index L) : base L i ∈ L := by
  have h : base L i ∈ Submodule.span ℤ (range (base L)) :=
    Submodule.mem_span_of_mem (mem_range_self i)
  rwa [span_base] at h

omit [IsZLattice ℝ L] [FiniteDimensional ℝ V] [NormedSpace ℝ V] in
lemma finite_part {K : Set V} (hK : IsCompact K) : (K ∩ (L : Set V)).Finite := by
  have hd : IsDiscrete (L : Set V) := isDiscrete_iff_discreteTopology.mpr inferInstance
  have hc : IsClosed (L : Set V) := AddSubgroup.isClosed_of_discrete (H := L.toAddSubgroup)
  exact (hK.inter_right hc).finite (hd.mono inter_subset_right)

def roundDown (v : V) : V := ZSpan.floor (base L) v

lemma round_mem (v : V) : roundDown L v ∈ L := by
  have hh := (ZSpan.floor (base L) v).property
  exact (span_base L).le hh

def radius : ℝ := ∑ i, ‖base L i‖

lemma round_bound (v : V) : ‖v - roundDown L v‖ ≤ radius L :=
  ZSpan.norm_fract_le (base L) v

lemma scaled_near {x : V} {P : V → Prop} (hp : ∀ᶠ w in 𝓝 x, P w) :
    ∃ (r : ℝ) (v : V), 0 < r ∧ v ∈ L ∧ P (r • v) := by
  obtain ⟨ε, he, h⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨r, hr, hr'⟩ := exists_pos_mul_lt he (radius L)
  let v := roundDown L (r⁻¹ • x)
  refine ⟨r, v, hr, round_mem L _, h ?_⟩
  rw [dist_comm, dist_eq_norm]
  have heq : x - r • v = r • (r⁻¹ • x - v) := by
    rw [smul_sub, smul_inv_smul₀ hr.ne']
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_comm]
  exact (mul_le_mul_of_nonneg_right (round_bound L _) hr.le).trans_lt hr'

lemma finite_integral (R : ℝ) :
    {z : Form V | IntegralOn L z ∧ ‖z‖ ≤ R}.Finite := by
  let U (i : Index L) := (fun n : ℤ => (n : ℝ)) ''
    Icc (-⌈R * ‖base L i‖⌉) ⌈R * ‖base L i‖⌉
  have hu : (univ.pi U).Finite := Set.Finite.pi (fun _ => (finite_Icc _ _).image _)
  let ev (z : Form V) (i : Index L) := z (base L i)
  apply Set.Finite.of_injOn (f := ev) _ _ hu
  · intro z hz i _
    obtain ⟨n, he⟩ := hz.1 _ (base_mem L i)
    have h : |(n : ℝ)| ≤ R * ‖base L i‖ := by
      rw [← he, ← Real.norm_eq_abs]
      exact (z.le_opNorm _).trans (mul_le_mul_of_nonneg_right hz.2 (norm_nonneg _))
    have h' : |n| ≤ ⌈R * ‖base L i‖⌉ := by
      exact_mod_cast h.trans (Int.le_ceil _)
    exact ⟨n, abs_le.mp h', he.symm⟩
  · intro z _ w _ he
    have h : z.toLinearMap = w.toLinearMap := (base L).ext (fun i => congrFun he i)
    ext v
    exact LinearMap.congr_fun h v

/-- A bounded representative of a lattice vector modulo q. -/
def rem (q : ℕ) (v : V) := v - (q : ℝ) • roundDown L ((q : ℝ)⁻¹ • v)

lemma rem_mem {q : ℕ} (hq : 0 < (q : ℝ)) {v : V} (hv : v ∈ L) :
    rem L q v ∈ closedBall (0 : V) ((q : ℝ) * radius L) ∩ (L : Set V) := by
  constructor
  · rw [mem_closedBall_zero_iff]
    have h : rem L q v = (q : ℝ) • ((q : ℝ)⁻¹ • v - roundDown L ((q : ℝ)⁻¹ • v)) := by
      rw [smul_sub, smul_inv_smul₀ hq.ne']; rfl
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos hq]
    exact mul_le_mul_of_nonneg_left (round_bound L _) hq.le
  · unfold rem
    rw [Nat.cast_smul_eq_nsmul]
    exact L.sub_mem hv (L.toAddSubgroup.nsmul_mem (round_mem L _) _)

def code (q : ℕ) (g : V ≃L[ℝ] V) (i : Index L) := rem L q (g (base L i))

lemma finite_codes {q : ℕ} (hq : 0 < (q : ℝ)) :
    (code L q '' {g : V ≃L[ℝ] V | ∀ v ∈ L, g v ∈ L}).Finite := by
  let U (_i : Index L) := closedBall (0 : V) ((q : ℝ) * radius L) ∩ (L : Set V)
  have hu : (univ.pi U).Finite := Set.Finite.pi (fun _ => finite_part L (isCompact_closedBall _ _))
  apply hu.subset
  rintro _ ⟨g, hg, rfl⟩ i _
  exact rem_mem L hq (hg _ (base_mem L i))

lemma congruent {q : ℕ} (hq : 0 < (q : ℝ)) {f g : V ≃L[ℝ] V} (he : code L q f = code L q g)
    {v : V} (hv : v ∈ L) : (q : ℝ)⁻¹ • (g v - f v) ∈ L := by
  have hh (i : Index L) : (q : ℝ)⁻¹ • (g (base L i) - f (base L i)) ∈ L := by
    have hw := congrFun he i
    unfold code rem at hw
    let u := roundDown L ((q : ℝ)⁻¹ • g (base L i))
    let w := roundDown L ((q : ℝ)⁻¹ • f (base L i))
    have hw' : g (base L i) - f (base L i) = (q : ℝ) • (u - w) := by
      rw [smul_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp hw.symm
    rw [hw', inv_smul_smul₀ hq.ne']
    exact L.sub_mem (round_mem L _) (round_mem L _)
  have hspan := (span_base L).ge hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hspan
  simp only [map_sum, map_zsmul, ← Finset.sum_sub_distrib, ← smul_sub, Finset.smul_sum]
  apply L.sum_mem
  intro i _
  rw [smul_comm]
  exact L.smul_mem _ (hh i)

end Grid

namespace Cone

variable (A : Cone V) {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]

lemma interior_of_tests {S : Set V} (hs : IsClosed S)
    (h : ∀ v ∈ A.C, v ∈ L → ∀ r : ℝ, 0 < r → r • v ∈ S)
    {x : V} (hx : x ∈ interior A.C) : x ∈ S := by
  by_contra hn
  have he : ∀ᶠ v in 𝓝 x, v ∈ A.C ∧ v ∉ S :=
    Filter.Eventually.and (mem_interior_iff_mem_nhds.mp hx) (hs.isOpen_compl.mem_nhds hn)
  obtain ⟨r, v, hr, hv, hc, hh⟩ := Grid.scaled_near L he
  have hv' := A.smul (inv_pos.mpr hr).le hc
  rw [inv_smul_smul₀ hr.ne'] at hv'
  exact hh (h v hv' hv _ hr)

omit [FiniteDimensional ℝ V] in
lemma interior_add {x v : V} (hx : x ∈ interior A.C) (hv : v ∈ A.C) :
    x + v ∈ interior A.C := by
  have ht : Tendsto (fun w : V => w - v) (𝓝 (x + v)) (𝓝 x) := by
    simpa using (show Continuous (fun w : V => w - v) by fun_prop).continuousAt (x := x+v) |>.tendsto
  apply mem_interior_iff_mem_nhds.mpr
  exact (ht.eventually (mem_interior_iff_mem_nhds.mp hx)).mono fun w hw =>
    by show w ∈ A.C; simpa using A.add hw hv

lemma nn_of_tests {a : Form V} (ha : ∀ E ∈ tests A L, 0 < a E)
    {x : V} (hx : x ∈ interior A.C) : A.NN a := by
  have h (w : V) (hw : w ∈ interior A.C) : 0 ≤ a w := by
    apply A.interior_of_tests (L := L) (isClosed_le continuous_const a.continuous) _ hw
    intro v hv hl r hr
    change 0 ≤ a (r • v)
    by_cases hn : v = 0
    · simp [hn]
    · rw [map_smul, smul_eq_mul]
      exact (mul_pos hr (ha v ⟨hv, hl, hn⟩)).le
  intro v hv
  by_contra! hn
  obtain ⟨t, ht, hl⟩ := exists_pos_mul_lt (neg_pos.mpr hn) (a x)
  have hh := h _ (A.interior_add hx (A.smul (inv_pos.mpr ht).le hv))
  rw [map_add, map_smul, smul_eq_mul] at hh
  have hn' := mul_nonneg ht.le hh
  rw [mul_add, mul_inv_cancel_left₀ ht.ne'] at hn'
  linarith

lemma fixed_of_grid {g : V ≃L[ℝ] V} (h : ∀ v ∈ A.C, v ∈ L → g v = v)
    {x : V} (hx : x ∈ interior A.C) : ∀ v, g v = v := by
  have hi (w : V) (hw : w ∈ interior A.C) : g w = w := by
    apply A.interior_of_tests (L := L) (isClosed_eq g.continuous continuous_id) _ hw
    intro v hv hl r _
    change g (r • v) = r • v
    rw [map_smul, h _ hv hl]
  intro v
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).continuousAt (x := 0) |>.tendsto
  obtain ⟨t, hp, hh⟩ := small_pos (ht.eventually (isOpen_interior.mem_nhds hx))
  have he := hi _ hh
  rw [map_add, hi _ hx, map_smul, add_right_inj] at he
  exact smul_right_injective V hp.ne' he

end Cone
end DualRay
end

/-!
# An unused direction in the rational hyperplane

If the contact face spanned the whole kernel, project the basis of the
ambient lattice to this kernel, clearing denominators. Adding one suitable
element of the face to each projected basis vector puts it in the face.
Rounding all the coefficients in this basis then gives a nonzero lattice
point in the face. This replaces any rationality assumption on the face.
-/

open Set Filter Topology Metric
noncomputable section
namespace DualRay

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace Cone
variable (A : Cone V)

def cut (a : Form V) : Cone V where
  C := A.face a
  closed := A.closed.inter (isClosed_eq a.continuous continuous_const)
  zero := ⟨A.zero, map_zero a⟩
  add := fun h k => ⟨A.add h.1 k.1, by rw [map_add, h.2, k.2, add_zero]⟩
  smul := fun h k => ⟨A.smul h k.1, by rw [map_smul, k.2, smul_zero]⟩

omit [FiniteDimensional ℝ V] in
lemma decompose {v : V} (h : v ∈ Submodule.span ℝ A.C) :
    ∃ w ∈ A.C, w + v ∈ A.C := by
  induction h using Submodule.span_induction with
  | mem v hv => exact ⟨0, A.zero, by rwa [zero_add]⟩
  | zero => exact ⟨0, A.zero, by rw [zero_add]; exact A.zero⟩
  | add v u _ _ hv hu =>
    obtain ⟨w, h₁, h₂⟩ := hv
    obtain ⟨z, k₁, k₂⟩ := hu
    exact ⟨w+z, A.add h₁ k₁, by rw [add_add_add_comm]; exact A.add h₂ k₂⟩
  | smul r v _ hv =>
    obtain ⟨w, h₁, h₂⟩ := hv
    rcases le_total 0 r with hp | hn
    · exact ⟨r • w, A.smul hp h₁, by rw [← smul_add]; exact A.smul hp h₂⟩
    · refine ⟨(-r) • (w+v), A.smul (neg_nonneg.mpr hn) h₂, ?_⟩
      rw [smul_add, add_assoc, neg_smul r v, neg_add_cancel, add_zero]
      exact A.smul (neg_nonneg.mpr hn) h₁

omit [FiniteDimensional ℝ V] in
lemma seg {w v : V} (hw : w ∈ A.C) (hv : w + v ∈ A.C)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : w + s • v ∈ A.C := by
  have he : w + s • v = (1-s) • w + s • (w+v) := by module
  rw [he]
  exact A.add (A.smul (sub_nonneg.mpr hs') hw) (A.smul hs hv)

omit [FiniteDimensional ℝ V] in
lemma sum_mem {ι : Type*} [Fintype ι] {w : ι → V} (hw : ∀ i, w i ∈ A.C) :
    ∑ i, w i ∈ A.C := by
  classical
  suffices h : ∀ s : Finset ι, ∑ i ∈ s, w i ∈ A.C from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using A.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact A.add (hw i) ih

variable {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]

/-- Rounding in the ambient lattice after a linear map to a subspace.
Only integer preservation and the action on the cone itself are needed. -/
lemma rounded_point {J : V →ₗ[ℝ] V} (hJL : ∀ v ∈ L, J v ∈ L)
    (hSpan : ∀ v, J v ∈ Submodule.span ℝ A.C)
    {c : ℝ} (hc : 0 < c) (hFix : ∀ w ∈ A.C, J w = c • w)
    {D : V} (hd : D ∈ A.C) (hn : D ≠ 0) {p : Form V} (hp : A.Pos p) :
    ∃ w ∈ A.C, w ∈ L ∧ w ≠ 0 := by
  let e := Grid.base L
  choose w hw hw' using fun i => A.decompose (hSpan (e i))
  let x := D + ∑ i, w i
  have hx : x ∈ A.C := A.add hd (A.sum_mem hw)
  let r (i : Grid.Index L) := (e.repr (c⁻¹ • x)) i
  let n (i : Grid.Index L) := ⌈r i⌉
  let d (i : Grid.Index L) := (n i : ℝ) - r i
  let v := ∑ i, (n i : ℝ) • e i
  have hv : v ∈ L := L.sum_mem fun i _ => by
    rw [Int.cast_smul_eq_zsmul]
    exact L.smul_mem _ (Grid.base_mem L i)
  let y := ∑ i, (w i + d i • J (e i))
  have hy : y ∈ A.C := by
    apply A.sum_mem
    intro i
    exact A.seg (hw i) (hw' i) (sub_nonneg.mpr (Int.le_ceil (r i)))
      (sub_le_iff_le_add.mpr (by rw [add_comm]; exact (Int.ceil_lt_add_one (r i)).le))
  have hr : ∑ i, r i • e i = c⁻¹ • x := e.sum_repr _
  have he : J v = D + y := by
    have he' : ∑ i, d i • J (e i) = J (v - c⁻¹ • x) := by
      rw [← hr]
      unfold d v
      simp only [sub_smul, Finset.sum_sub_distrib, map_sub, map_sum, map_smul]
    unfold y
    rw [Finset.sum_add_distrib, he', ← add_assoc]
    change J v = x + J (v - c⁻¹ • x)
    rw [map_sub, map_smul, hFix x hx, inv_smul_smul₀ hc.ne', add_sub_cancel]
  refine ⟨J v, he.symm ▸ A.add hd hy, hJL _ hv, ?_⟩
  have hpos : 0 < p (J v) := by
    rw [he, map_add]
    exact add_pos_of_pos_of_nonneg (hp _ hd hn) (A.pos_nn hp _ hy)
  rintro heq
  simp [heq] at hpos

theorem extra_direction {a p : Form V} (hi : IntegralOn L a)
    (ha : ∀ E ∈ tests A L, 0 < a E) {x : V} (hx : x ∈ tests A L)
    {D : V} (hd : D ∈ A.face a) (hn : D ≠ 0) (hp : A.Pos p) :
    ∃ (v : V) (l : Form V), a v = 0 ∧ (∀ w ∈ A.face a, l w = 0) ∧ 0 < l v := by
  let J : V →ₗ[ℝ] V := a x • LinearMap.id - a.toLinearMap.smulRight x
  have hJ (v : V) : J v = a x • v - a v • x := rfl
  have hJL (v : V) (hv : v ∈ L) : J v ∈ L := by
    obtain ⟨m, hm⟩ := hi x hx.2.1
    obtain ⟨n, hn'⟩ := hi v hv
    rw [hJ, hm, hn', Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact L.sub_mem (L.smul_mem _ hv) (L.smul_mem _ hx.2.1)
  have hFix (w : V) (hw : w ∈ A.face a) : J w = a x • w := by
    rw [hJ, hw.2, zero_smul, sub_zero]
  have hj (v : V) : a (J v) = 0 := by
    rw [hJ, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  let W := Submodule.span ℝ (A.face a)
  have he : ∃ v, J v ∉ W := by
    by_contra! hall
    have hp' : (A.cut a).Pos p := fun v hv hv' => hp v hv.1 hv'
    obtain ⟨w, hw, h₁, h₂⟩ :=
      (A.cut a).rounded_point hJL hall (ha x hx) hFix hd hn hp'
    exact (ha _ ⟨hw.1, h₁, h₂⟩).ne hw.2.symm
  obtain ⟨v, hv⟩ := he
  obtain ⟨b, hb, hb'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  let l : Form V := LinearMap.toContinuousLinearMap b
  have hl (w : V) (hw : w ∈ A.face a) : l w = 0 := by
    have hmem : b w ∈ W.map b := ⟨w, Submodule.mem_span_of_mem hw, rfl⟩
    rw [hb'] at hmem
    exact (Submodule.mem_bot ℝ).mp hmem
  rcases lt_or_gt_of_ne hb with h | h
  · refine ⟨J v, -l, hj _, ?_, ?_⟩
    · intro w hw
      rw [neg_apply, hl w hw, neg_zero]
    · rw [neg_apply]
      exact neg_pos.mpr h
  · exact ⟨J v, l, hj _, hl, h⟩

end Cone
end DualRay
end

/-!
# A maximum on the normalized slice

The slice can be specified just by a local inclusion. The crossing proof uses
strict supporting inequalities at two points and the intermediate value theorem.
-/

open Set Filter Topology Metric
noncomputable section
namespace DualRay

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable {M : Type*} [TopologicalSpace M]

/-- A two-parameter crossing, using only continuity and signs on the initial axis. -/
lemma crossing {f : ℝ → ℝ → ℝ} {η : ℝ} {G : ℝ → ℝ → Prop}
    (patch : ∀ᶠ w : ℝ × ℝ in 𝓝 (0, 0), G w.1 w.2)
    (hc : ∀ s t, G s t → ContinuousAt (fun r => f r t) s)
    (hv : ∀ s, G s 0 → ContinuousAt (f s) 0)
    (sign : ∀ s, G s 0 → s ≠ 0 → s * f s 0 < s * η) :
    ∃ s t, 0 < t ∧ G s t ∧ f s t = η := by
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.mp patch
  obtain ⟨a, ha, ha'⟩ := exists_between hε
  have box (s : ℝ) (hs : s ∈ Icc (-a) a) (t : ℝ) (ht : dist t 0 < ε) : G s t := by
    have hsa : |s| ≤ a := abs_le.mpr hs
    apply H (y := (s, t))
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using hsa.trans_lt ha', ht⟩
  have hr := box a (right_mem_Icc.mpr (by linarith)) 0 (by simpa)
  have hl := box (-a) (left_mem_Icc.mpr (by linarith)) 0 (by simpa)
  have hr' : f a 0 < η := lt_of_mul_lt_mul_left (sign _ hr ha.ne') ha.le
  have hl' : η < f (-a) 0 := by
    have hh := sign _ hl (ne_of_lt (neg_neg_of_pos ha))
    nlinarith
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), f a t < η ∧ η < f (-a) t ∧ dist t 0 < ε := by
    exact ((hv a hr).eventually_lt continuousAt_const hr').and
      ((continuousAt_const.eventually_lt (hv (-a) hl) hl').and (Metric.ball_mem_nhds 0 hε))
  obtain ⟨t, hp, hrt, hlt, he⟩ := small_pos ht
  have hc' : ContinuousOn (fun r => f r t) (Icc (-a) a) :=
    fun s hs => (hc s t (box s hs t he)).continuousWithinAt
  obtain ⟨s, hs, hh⟩ := intermediate_value_Icc' (by linarith : -a ≤ a) hc' ⟨hrt.le, hlt.le⟩
  exact ⟨s, t, hp, box s hs t he, hh⟩

namespace Frame

variable (F : Frame V M)

omit [FiniteDimensional ℝ V] in
theorem axis_sign {P : M} {a : Form V} (ha : 0 < a (F.x P))
    {D : V} (hd : 0 < F.y P D) (had : a D = 0)
    {s : ℝ} (hs : F.A.Pos (F.y P + s • a)) (hs' : s ≠ 0) :
    s * a (F.x (F.pick (F.y P + s • a))) < s * a (F.x P) := by
  have hn : F.pick (F.y P + s • a) ≠ P := by
    intro he
    obtain ⟨m, _, h⟩ := F.rays _ hs
    rw [he] at h
    have h₁ := congrArg (fun f : Form V => f D) h
    simp only [add_apply, smul_apply, smul_eq_mul, had, mul_zero, add_zero] at h₁
    have hm : m = 1 := mul_right_cancel₀ hd.ne' (by rw [one_mul, ← h₁] : m * F.y P D = 1 * F.y P D)
    have h₂ := congrArg (fun f : Form V => f (F.x P)) h
    simp only [add_apply, smul_apply, smul_eq_mul, hm, one_mul, add_eq_left] at h₂
    exact (mul_ne_zero hs' ha.ne') h₂
  have hmin := F.strict_min hs hn
  rw [add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, F.unit] at hmin
  linarith [F.one_le P (F.pick (F.y P + s • a))]

/-- Proportionality of two forms on a contact face, using D as base point. -/
def SameFace (A : Cone V) (a : Form V) (D : V) (p y : Form V) : Prop :=
  ∀ w ∈ A.face a, y w * p D = y D * p w

/-- A nonempty compact slice with the indicated local freedom is impossible. -/
theorem no_compact_slice {S : Set M} (hS : IsCompact S) (hs : S.Nonempty)
    {a p : Form V} {D : V} (hd : D ∈ F.A.face a) (hn : D ≠ 0)
    {v : V} (hva : a v = 0) {l : Form V} (hl : ∀ w ∈ F.A.face a, l w = 0)
    (hlv : 0 < l v) {η : ℝ} (he : 0 < η)
    (level : ∀ P ∈ S, a (F.x P) = η)
    (same : ∀ P ∈ S, SameFace F.A a D p (F.y P))
    (patch : ∀ P ∈ S, ∀ᶠ Q in 𝓝 P,
      a (F.x Q) = η → SameFace F.A a D p (F.y Q) → Q ∈ S) : False := by
  have pos (P : M) : 0 < F.y P D := F.positive P D hd.1 hn
  let R (P : M) := F.y P v / F.y P D
  have hR : Continuous R := (F.cy.clm_apply continuous_const).div
    (F.cy.clm_apply continuous_const) (fun P => (pos P).ne')
  obtain ⟨P, hP, hmax⟩ := hS.exists_isMaxOn hs hR.continuousOn
  let z (s t : ℝ) := F.y P + s • a + t • l
  let f (s t : ℝ) := a (F.x (F.pick (z s t)))
  let G (s t : ℝ) := F.A.Pos (z s t) ∧
    (f s t = η → SameFace F.A a D p (F.y (F.pick (z s t))) → F.pick (z s t) ∈ S)
  have hG : ∀ᶠ w : ℝ × ℝ in 𝓝 (0, 0), G w.1 w.2 := by
    have hz : Tendsto (fun w : ℝ × ℝ => z w.1 w.2) (𝓝 (0, 0)) (𝓝 (F.y P)) := by
      have h : Continuous (fun w : ℝ × ℝ => z w.1 w.2) := by unfold z; fun_prop
      simpa [z] using (h.continuousAt (x := (0, 0))).tendsto
    have hq : Tendsto (fun w : ℝ × ℝ => F.pick (z w.1 w.2)) (𝓝 (0, 0)) (𝓝 P) := by
      simpa [Function.comp_def, F.pick_y] using (F.cont _ (F.positive P)).tendsto.comp hz
    exact (hz.eventually (F.A.pos_open.mem_nhds (F.positive P))).and
      (hq.eventually (patch P hP))
  have hrow (s t : ℝ) (h : G s t) : ContinuousAt (fun r => f r t) s := by
    have hc : Continuous (fun r => z r t) := by unfold z; fun_prop
    exact a.continuous.continuousAt.comp (F.cx.continuousAt.comp
      ((F.cont _ h.1).comp (f := fun r => z r t) (hc.continuousAt (x := s))))
  have hcol (s : ℝ) (h : G s 0) : ContinuousAt (f s) 0 := by
    have hc : Continuous (z s) := by unfold z; fun_prop
    exact a.continuous.continuousAt.comp (F.cx.continuousAt.comp
      ((F.cont _ h.1).comp hc.continuousAt))
  have hsign (s : ℝ) (h : G s 0) (h' : s ≠ 0) : s * f s 0 < s * η := by
    have hpos : F.A.Pos (F.y P + s • a) := by simpa [z] using h.1
    have hp : 0 < a (F.x P) := (level P hP).symm ▸ he
    simpa [f, z, level P hP] using F.axis_sign hp (pos P) hd.2 hpos h'
  obtain ⟨s, t, ht, hgood, hf⟩ := crossing hG hrow hcol hsign
  let Q := F.pick (z s t)
  obtain ⟨m, hm, hrepr⟩ := F.rays _ hgood.1
  have hw (w : V) (h : w ∈ F.A.face a) : m * F.y Q w = F.y P w := by
    have H := congrArg (fun b : Form V => b w) hrepr.symm
    simpa only [z, Q, add_apply, smul_apply, smul_eq_mul, h.2, hl w h, mul_zero, add_zero] using H
  have hd' := hw _ hd
  have hsame : SameFace F.A a D p (F.y Q) := by
    intro w h
    apply mul_left_cancel₀ hm.ne'
    rw [← mul_assoc, ← mul_assoc, hw w h, hd']
    exact same P hP w h
  have hv : m * F.y Q v = F.y P v + t * l v := by
    have H := congrArg (fun b : Form V => b v) hrepr.symm
    simpa only [z, Q, add_apply, smul_apply, smul_eq_mul, hva, mul_zero, add_zero] using H
  have hlt : R P < R Q := by
    apply (div_lt_div_iff₀ (pos P) (pos Q)).mpr
    apply lt_of_mul_lt_mul_left _ hm.le
    calc
      m * (F.y P v * F.y Q D) = F.y P v * F.y P D := by rw [mul_left_comm, hd']
      _ < (F.y P v + t * l v) * F.y P D :=
        mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (mul_pos ht hlv)) (pos P)
      _ = m * (F.y Q v * F.y P D) := by rw [← hv, mul_assoc]
  exact hlt.not_ge (hmax (hgood.2 hf hsame))

end Frame
end DualRay
end

/-!
# Extending a face estimate and controlling transported forms

The constant in the auxiliary norm may depend on the individual
transformation. Only the norm of that transformation in this adapted norm
needs to be uniform. Compactness controls transport of integral forms even
in the absence of any equivariance of their assignment.
-/

open Set Filter Topology Metric
noncomputable section
namespace DualRay

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable {M : Type*} [TopologicalSpace M]

namespace Cone
variable (A : Cone V)

omit [FiniteDimensional ℝ V] in
lemma nn_closed : IsClosed {p | A.NN p} := by
  have he : {p | A.NN p} = ⋂ v ∈ A.C, {p : Form V | 0 ≤ p v} := by
    ext p
    simp [NN]
  rw [he]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_id.clm_apply continuous_const)

lemma extend_bound {a p b : Form V} (ha : A.NN a) (hp : A.Pos p) {l : ℝ} (hl : 1 < l)
    (hface : ∀ v ∈ A.face a, v ≠ 0 → b v < l * p v) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ v ∈ A.C, b v ≤ l * p v + m * a v := by
  let K := {v | v ∈ A.C ∧ p v = 1} ∩ {v | l ≤ b v}
  have hk : IsCompact K := by
    apply IsCompact.inter_right _ (isClosed_le continuous_const b.continuous)
    exact (A.sublevel hp 1).of_isClosed_subset
      (A.closed.inter (isClosed_eq p.continuous continuous_const)) (fun _ h => ⟨h.1, h.2.le⟩)
  have hpos (v : V) (hv : v ∈ K) : 0 < a v := by
    apply lt_of_le_of_ne (ha v hv.1.1)
    intro h
    have hv' : v ≠ 0 := by
      intro he
      have := hv.1.2
      simp [he] at this
    have hh := hface v ⟨hv.1.1, h.symm⟩ hv'
    rw [hv.1.2, mul_one] at hh
    exact hh.not_ge hv.2
  obtain ⟨ε, he, hlow⟩ := compact_positive hk a.continuous.continuousOn hpos
  obtain ⟨R, hr⟩ := hk.exists_bound_of_continuousOn b.continuous.continuousOn
  let m := |R| / ε
  have hm : 0 ≤ m := div_nonneg (abs_nonneg _) he.le
  have hh (v : V) (hv : v ∈ A.C) (hv' : p v = 1) : b v ≤ l + m * a v := by
    by_cases h : l ≤ b v
    · have hk' : v ∈ K := ⟨⟨hv, hv'⟩, h⟩
      calc
        _ ≤ ‖b v‖ := le_abs_self _
        _ ≤ |R| := (hr v hk').trans (le_abs_self R)
        _ = m * ε := (div_mul_cancel₀ _ he.ne').symm
        _ ≤ m * a v := mul_le_mul_of_nonneg_left (hlow _ hk') hm
        _ ≤ _ := le_add_of_nonneg_left (by linarith)
    · exact (le_of_not_ge h).trans (le_add_of_nonneg_right (mul_nonneg hm (ha _ hv)))
  refine ⟨m, hm, ?_⟩
  intro x hx
  by_cases hn : x = 0
  · simp [hn]
  have h₁ := hp x hx hn
  have he' := hh _ (A.smul (inv_pos.mpr h₁).le hx)
    (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h₁.ne'])
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_le_iff₀ h₁, mul_add,
      mul_left_comm (p x) m, mul_inv_cancel_left₀ h₁.ne', mul_comm (p x)] at he'
  exact he'

lemma adapt {h : V ≃L[ℝ] V} {a p : Form V} (ha : A.NN a) (hp : A.Pos p)
    (hinv : ∀ v, a (h v) = a v) {l : ℝ} (hl : 1 < l)
    (hface : ∀ v ∈ A.face a, v ≠ 0 → p (h v) < l * p v) :
    ∃ z : Form V, A.Pos z ∧ ∀ v ∈ A.C, z (h v) ≤ l * z v := by
  obtain ⟨m, hm, hb⟩ := A.extend_bound (b := p.comp h.toContinuousLinearMap) ha hp hl hface
  let c := m / (l - 1)
  have hc : 0 ≤ c := div_nonneg hm (sub_pos.mpr hl).le
  have hce : c * (l-1) = m := div_mul_cancel₀ _ (sub_pos.mpr hl).ne'
  refine ⟨p + c • a, ?_, ?_⟩
  · intro v hv hn
    rw [add_apply, smul_apply, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (hp _ hv hn) (mul_nonneg hc (ha _ hv))
  · intro v hv
    have hh : p (h v) ≤ l * p v + m * a v := hb _ hv
    rw [add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hinv]
    linarith [congrArg (fun r : ℝ => r * a v) hce]

end Cone

namespace Frame

variable (F : Frame V M) {K : Set M}

/-- Uniform versions of the two strict inequalities on a compact
family of unit points and their derivatives. -/
lemma compact_bounds (hk : IsCompact K) :
    ∃ c : ℝ, 1 ≤ c ∧
      (∀ P ∈ K, ∀ v ∈ F.A.C, ‖v‖ ≤ c * F.y P v) ∧
      (∀ P ∈ K, ‖F.y P‖ ≤ c) := by
  let U := sphere (0 : V) 1 ∩ F.A.C
  let f (u : M × V) := F.y u.1 u.2
  have hf : Continuous f := (F.cy.comp continuous_fst).clm_apply continuous_snd
  have hpos (u : M × V) (hu : u ∈ K ×ˢ U) : 0 < f u := by
    apply F.positive _ _ hu.2.2
    have hn := mem_sphere_zero_iff_norm.mp hu.2.1
    intro h
    simp [h] at hn
  obtain ⟨ε, he, hl⟩ := compact_positive (hk.prod F.A.unit_compact) hf.continuousOn hpos
  obtain ⟨R, hr⟩ := hk.exists_bound_of_continuousOn F.cy.continuousOn
  let c := max 1 (max ε⁻¹ R)
  have h₁ : ε⁻¹ ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₂ : R ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨c, le_max_left _ _, ?_, fun P hp => (hr _ hp).trans h₂⟩
  intro P hp v hv
  by_cases hn : v = 0
  · simp [hn]
  have hh : ε ≤ F.y P (‖v‖⁻¹ • v) := hl (P, ‖v‖⁻¹ • v) ⟨hp, F.A.normalized_mem hv hn⟩
  rw [map_smul, smul_eq_mul, le_inv_mul_iff₀ (norm_pos_iff.mpr hn), mul_comm] at hh
  exact ((le_inv_mul_iff₀ he).mpr hh).trans
    (mul_le_mul_of_nonneg_right h₁ (F.positive _ _ hv hn).le)

lemma compare (hk : IsCompact K) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ P ∈ K, ∀ Q ∈ K, ∀ v ∈ F.A.C, F.y P v ≤ c * F.y Q v := by
  obtain ⟨r, hr, hl, hu⟩ := F.compact_bounds hk
  refine ⟨r*r, one_le_mul_of_one_le_of_one_le hr hr, ?_⟩
  intro P hp Q hq v hv
  calc
    _ ≤ ‖F.y P v‖ := le_abs_self _
    _ ≤ ‖F.y P‖ * ‖v‖ := (F.y P).le_opNorm _
    _ ≤ r * (r * F.y Q v) := mul_le_mul (hu _ hp) (hl _ hq _ hv) (norm_nonneg _) (by linarith)
    _ = _ := (mul_assoc _ _ _).symm

lemma dual_bound (hk : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ P ∈ K, ∀ z, F.A.NN z → c * ‖z‖ ≤ z (F.x P) := by
  let U := sphere (0 : Form V) 1 ∩ {z | F.A.NN z}
  let f (u : M × Form V) := u.2 (F.x u.1)
  have hf : Continuous f := continuous_snd.clm_apply (F.cx.comp continuous_fst)
  have hpos (u : M × Form V) (hu : u ∈ K ×ˢ U) : 0 < f u := by
    apply F.A.nn_pos_interior hu.2.2 _ (F.interior _)
    have hn := mem_sphere_zero_iff_norm.mp hu.2.1
    intro h
    simp [h] at hn
  have hu : IsCompact U := (isCompact_sphere _ _).inter_right F.A.nn_closed
  obtain ⟨c, hc, hl⟩ := compact_positive (hk.prod hu) hf.continuousOn hpos
  refine ⟨c, hc, ?_⟩
  intro P hp z hz
  by_cases hn : z = 0
  · simp [hn]
  have hzn : ‖z‖⁻¹ • z ∈ U := by
    refine ⟨mem_sphere_zero_iff_norm.mpr ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖z‖⁻¹),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
    · intro v hv
      rw [smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (hz _ hv)
  have hh : c ≤ (‖z‖⁻¹ • z) (F.x P) := hl (P, _) ⟨hp, hzn⟩
  rwa [smul_apply, smul_eq_mul, le_inv_mul_iff₀ (norm_pos_iff.mpr hn), mul_comm] at hh

end Frame

/-- A change of marking of one normalized pair. An action on all of M is
unnecessary. -/
structure Marks (F : Frame V M) (L : Submodule ℤ V) (P Q : M) (g : V ≃L[ℝ] V) : Prop where
  cone : ∀ v ∈ F.A.C, g v ∈ F.A.C
  inv_cone : ∀ v ∈ F.A.C, g.symm v ∈ F.A.C
  grid : ∀ v ∈ L, g v ∈ L
  inv_grid : ∀ v ∈ L, g.symm v ∈ L
  point : g (F.x P) = F.x Q
  deriv : ∀ v, F.y Q (g v) = F.y P v

def move (g : V ≃L[ℝ] V) (a : Form V) : Form V :=
  a.comp g.symm.toContinuousLinearMap

omit [FiniteDimensional ℝ V] in
lemma move_apply (g : V ≃L[ℝ] V) (a : Form V) (v : V) : move g a (g v) = a v := by
  change a (g.symm (g v)) = _
  rw [g.symm_apply_apply]

variable {F : Frame V M} {L : Submodule ℤ V} {K : Set M}

namespace Data
variable (H : Data F L)
def Cover (K : Set M) : Prop :=
  ∀ P, H.level P → ∃ g : V ≃L[ℝ] V, ∃ Q ∈ K, Marks F L P Q g
def labels (K : Set M) : Set (Form V) :=
  {d | ∃ (P Q : M) (g : V ≃L[ℝ] V), H.level P ∧ Q ∈ K ∧ Marks F L P Q g ∧ move g (H.a P) = d}

lemma finite_labels [DiscreteTopology L] [IsZLattice ℝ L] (hk : IsCompact K) :
    (H.labels K).Finite := by
  obtain ⟨c, hc, hl⟩ := F.dual_bound hk
  obtain ⟨r, hr, _, hu⟩ := F.compact_bounds hk
  let t := H.K * H.η
  have ht : 0 < t := mul_pos H.kp H.ep
  apply (Grid.finite_integral L (t*r + (t - H.η)/c)).subset
  rintro _ ⟨P, Q, g, hP, hQ, hg, rfl⟩
  have hB := H.big.trans hP.1
  refine ⟨fun v hv => H.integral _ hB _ (hg.inv_grid v hv), ?_⟩
  let z := t • F.y Q - move g (H.a P)
  have hz : F.A.NN z := by
    intro v hv
    change 0 ≤ t * F.y Q v - H.a P (g.symm v)
    have hh := H.dom P hB _ (hg.inv_cone v hv)
    rw [hP.2, ← hg.deriv (g.symm v), g.apply_symm_apply] at hh
    exact sub_nonneg.mpr hh
  have he : z (F.x Q) = t - H.η := by
    unfold z
    rw [sub_apply, smul_apply, smul_eq_mul, F.unit, mul_one, ← hg.point, move_apply, hP.2]
  have h₁ : ‖z‖ ≤ (t-H.η)/c := by
    rw [le_div_iff₀ hc, mul_comm, ← he]
    exact hl _ hQ _ hz
  have h₂ : ‖t • F.y Q‖ ≤ t * r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hu Q hQ) ht.le
  have he' : move g (H.a P) = t • F.y Q - z := (sub_sub_cancel _ _).symm
  rw [he']
  exact (norm_sub_le _ _).trans (add_le_add h₂ h₁)

end Data
end DualRay
end

/-!
# An integral difference operator

A strict contraction in a norm that depends on the matrix is nilpotent on
the lattice. If the matrix preserves an integral functional strictly positive
on all cone tests it must be the identity. We implement the norm estimate
directly on positive decompositions and the unipotent argument by finite
differences, without eigenvalues or Jordan normal forms.
-/

open Set Filter Topology Metric
noncomputable section
namespace DualRay

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

open Function

/-- An infinite sequence coming back above a fixed floor arbitrarily late
cannot have all its late differences bounded above by a negative constant. -/
lemma increments {u : ℕ → ℝ} (hu : ∀ k, ∃ n, k ≤ n ∧ -1 < u n)
    {δ : ℝ} (hd : 0 < δ) (k : ℕ) :
    ∃ n, k ≤ n ∧ -δ < u (n+1) - u n := by
  by_contra! h
  have hb (m : ℕ) : u (k + m) ≤ u k - m * δ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ, Nat.cast_succ]
      linarith [h (k + m) (Nat.le_add_right _ _)]
  obtain ⟨m, hm⟩ := exists_nat_gt ((u k + 1) / δ)
  rw [div_lt_iff₀ hd] at hm
  obtain ⟨n, hn, hh⟩ := hu (k+m)
  have hk : k ≤ n := le_trans (Nat.le_add_right _ _) hn
  have hm' : (m : ℝ) ≤ ↑(n-k) := by exact_mod_cast (by omega : m ≤ n-k)
  have h' := hb (n-k)
  rw [Nat.add_sub_of_le hk] at h'
  linarith [mul_le_mul_of_nonneg_right hm' hd.le]

/-- The difference is divided by the congruence modulus. -/
def dif (h : V ≃L[ℝ] V) (q : ℝ) (x : V) := q⁻¹ • (h x - x)

namespace Cone

variable (A : Cone V) {L : Submodule ℤ V} {h : V ≃L[ℝ] V} {q : ℝ}

def Returns (h : V ≃L[ℝ] V) (v : V) : Prop :=
  ∀ p : Form V, A.NN p → ∀ ε : ℝ, 0 < ε → ∀ k : ℕ,
    ∃ n, k ≤ n ∧ -ε < p ((⇑h)^[n] v)

omit [FiniteDimensional ℝ V] in
lemma returns_mem (hc : ∀ x ∈ A.C, h x ∈ A.C) {x : V} (hx : x ∈ A.C) : A.Returns h x := by
  intro p hp ε he k
  have hi : (⇑h)^[k] x ∈ A.C := by
    induction k with
    | zero => exact hx
    | succ n ih => rw [iterate_succ_apply']; exact hc _ ih
  exact ⟨k, le_rfl, (neg_neg_of_pos he).trans_le (hp _ hi)⟩

omit [FiniteDimensional ℝ V] in
lemma returns_dif (hq : 0 < q) {v : V} (hv : A.Returns h v) : A.Returns h (dif h q v) := by
  intro p hp ε he k
  let u (n : ℕ) := p ((⇑h)^[n] v)
  have hu : ∀ k : ℕ, ∃ n, k ≤ n ∧ -1 < u n := hv p hp 1 one_pos
  obtain ⟨n, hn, he'⟩ := increments hu (mul_pos hq he) k
  have hc : Function.Commute (⇑h) (dif h q) := by
    intro w
    simp only [dif, map_smul, map_sub]
  refine ⟨n, hn, ?_⟩
  rw [hc.iterate_left n v]
  unfold dif
  rw [map_smul, smul_eq_mul, map_sub, lt_inv_mul_iff₀ hq, mul_neg]
  unfold u at he'
  rwa [iterate_succ_apply'] at he'

omit [FiniteDimensional ℝ V] in
lemma returns_fixed {v : V} (hv : A.Returns h v) (hf : h v = v) : v ∈ A.C := by
  by_contra hn
  have hconv : Convex ℝ A.C := fun _ hw _ hz _ _ ha hb _ => A.add (A.smul ha hw) (A.smul hb hz)
  obtain ⟨p, u, h₁, h₂⟩ := geometric_hahn_banach_point_closed hconv A.closed hn
  have hu : u < 0 := (h₂ 0 A.zero).trans_eq (map_zero _)
  have hp : A.NN p := by
    intro w hw
    by_contra! he
    obtain ⟨t, ht, hl⟩ := exists_pos_mul_lt (neg_pos.mpr he) (-u)
    have h' := h₂ _ (A.smul (inv_pos.mpr ht).le hw)
    rw [map_smul, smul_eq_mul, lt_inv_mul_iff₀ ht] at h'
    linarith
  obtain ⟨n, _, he⟩ := hv _ hp _ (neg_pos.mpr (h₁.trans hu)) 0
  rw [iterate_fixed hf, neg_neg] at he
  exact (lt_irrefl _ he)

omit [FiniteDimensional ℝ V] in
lemma undo_dif {a : Form V} (hp : ∀ E ∈ tests A L, 0 < a E) (ha : ∀ x, a (h x) = a x)
    (hq : 0 < q) (hl : ∀ v ∈ L, dif h q v ∈ L)
    {x : V} (hb : A.Returns h x) (hx : x ∈ L) (hx' : a x = 0)
    {n : ℕ} (hn : (dif h q)^[n] x = 0) : x = 0 := by
  induction n generalizing x with
  | zero => exact hn
  | succ n ih =>
    rw [iterate_succ_apply] at hn
    have h₀ : a (dif h q x) = 0 := by simp [dif, ha]
    have h₁ := ih (A.returns_dif hq hb) (hl _ hx) h₀ hn
    have h₂ : h x = x := by
      unfold dif at h₁
      exact sub_eq_zero.mp ((smul_eq_zero.mp h₁).resolve_left (inv_ne_zero hq.ne'))
    by_contra hn'
    exact (hp x ⟨A.returns_fixed hb h₂, hx, hn'⟩).ne hx'.symm

variable [DiscreteTopology L]

lemma threshold (L : Submodule ℤ V) [DiscreteTopology L] {z : Form V} (hz : A.Pos z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ A.C, ∀ y ∈ A.C, x - y ∈ L →
      z x + z y < ε → x - y = 0 := by
  have hd : IsDiscrete (L : Set V) := isDiscrete_iff_discreteTopology.mpr inferInstance
  obtain ⟨U, hU, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd 0 L.zero_mem
  have hu : (0 : V) ∈ U := (show (0 : V) ∈ U ∩ ↑L by rw [he]; rfl).1
  obtain ⟨δ, hd', hball⟩ := Metric.isOpen_iff.mp hU 0 hu
  obtain ⟨c, hc, hw⟩ := A.coercive hz
  refine ⟨c * δ, mul_pos hc hd', ?_⟩
  intro x hx y hy hxy hlt
  have h : ‖x - y‖ < δ := by
    apply lt_of_mul_lt_mul_left _ hc.le
    calc
      _ ≤ c * (‖x‖ + ‖y‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hc.le
      _ = _ := mul_add c _ _
      _ ≤ z x + z y := add_le_add (hw _ hx) (hw _ hy)
      _ < _ := hlt
  have h' : x - y ∈ U ∩ ↑L := ⟨hball (by simpa [Metric.mem_ball] using h), hxy⟩
  rwa [he, mem_singleton_iff] at h'

omit [FiniteDimensional ℝ V] [DiscreteTopology L] in
lemma shrink {z : Form V} (hc : ∀ x ∈ A.C, h x ∈ A.C) (hq : 0 < q)
    {l : ℝ} (hz : ∀ x ∈ A.C, z (h x) ≤ l * z x)
    {x y : V} (hx : x ∈ A.C) (hy : y ∈ A.C) :
    ∃ u ∈ A.C, ∃ v ∈ A.C, dif h q (x-y) = u-v ∧
      z u + z v ≤ ((l+1)/q) * (z x + z y) := by
  refine ⟨q⁻¹ • (h x+y), A.smul (inv_pos.mpr hq).le (A.add (hc x hx) hy),
    q⁻¹ • (h y+x), A.smul (inv_pos.mpr hq).le (A.add (hc y hy) hx), ?_, ?_⟩
  · unfold dif
    rw [map_sub, ← smul_sub]
    congr 1
    abel
  · rw [map_smul, map_smul, map_add, map_add, smul_eq_mul, smul_eq_mul, ← mul_add,
      div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [hz _ hx, hz _ hy]) (inv_pos.mpr hq).le

lemma nilpotent_on_grid (hc : ∀ x ∈ A.C, h x ∈ A.C)
    (hq : 0 < q) (hl : ∀ v ∈ L, dif h q v ∈ L)
    {z : Form V} (hp : A.Pos z) {l : ℝ} (hl₁ : 1 ≤ l) (hl₂ : l + 1 < q)
    (hz : ∀ x ∈ A.C, z (h x) ≤ l * z x) {w : V} (hw : w ∈ A.C) (hw' : w ∈ L) :
    ∃ n : ℕ, (dif h q)^[n] w = 0 := by
  obtain ⟨ε, he, he'⟩ := A.threshold L hp
  let ρ := (l+1)/q
  have hr : 0 ≤ ρ := (div_pos (by linarith) hq).le
  have hr' : ρ < 1 := (div_lt_one hq).mpr hl₂
  have hrec (n : ℕ) (x y : V) (hx : x ∈ A.C) (hy : y ∈ A.C) (hxy : x-y ∈ L)
      (hs : ρ^n * (z x + z y) < ε) : (dif h q)^[n] (x-y) = 0 := by
    induction n generalizing x y with
    | zero =>
      rw [pow_zero, one_mul] at hs
      exact he' _ hx _ hy hxy hs
    | succ n ih =>
      obtain ⟨u, hu, v, hv, h', hb⟩ := A.shrink hc hq hz hx hy
      rw [iterate_succ_apply, h']
      apply ih _ _ hu hv (h' ▸ hl _ hxy)
      rw [pow_succ, mul_assoc] at hs
      exact (mul_le_mul_of_nonneg_left hb (pow_nonneg hr n)).trans_lt hs
  by_cases hn : w = 0
  · exact ⟨0, hn⟩
  obtain ⟨n, hh⟩ := exists_pow_lt_of_lt_one (div_pos he (hp w hw hn)) hr'
  refine ⟨n, ?_⟩
  have hs := (lt_div_iff₀ (hp w hw hn)).mp hh
  simpa using hrec n w 0 hw A.zero (by simpa) (by simpa)

variable [IsZLattice ℝ L]

lemma rigid {a : Form V} (hp : ∀ E ∈ tests A L, 0 < a E)
    {w : V} (hw : w ∈ interior A.C)
    (ha : ∀ x, a (h x) = a x) (hc : ∀ x ∈ A.C, h x ∈ A.C)
    (hq : 0 < q) (hl : ∀ v ∈ L, dif h q v ∈ L)
    {z : Form V} (hz : A.Pos z) {l : ℝ} (hl₁ : 1 ≤ l) (hl₂ : l + 1 < q)
    (hbound : ∀ x ∈ A.C, z (h x) ≤ l * z x) : ∀ v, h v = v := by
  apply A.fixed_of_grid (L := L) _ hw
  intro v hv hv'
  obtain ⟨n, hn⟩ := A.nilpotent_on_grid hc hq hl hz hl₁ hl₂ hbound hv hv'
  have h₀ : (dif h q)^[n] (dif h q v) = 0 := by
    rw [← iterate_succ_apply, iterate_succ_apply', hn]
    simp [dif]
  have hd := A.undo_dif hp ha hq hl (A.returns_dif hq (A.returns_mem hc hv))
    (hl _ hv') (by simp [dif, ha]) h₀
  exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_left (inv_ne_zero hq.ne'))

end Cone
end DualRay
end

/-!
# Compactness of the slice before passage to the quotient

A transformation that moves a slice point to a fixed compact set is
determined by the transported functional and a fixed congruence class.
Consequently only finitely many transformations are needed.
-/

open Set Filter Topology Metric
noncomputable section
namespace DualRay

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable {M : Type*} [TopologicalSpace M] {F : Frame V M} {L : Submodule ℤ V}
variable {K : Set M} {a p : Form V} {D : V}

namespace Data
variable (H : Data F L)

/-- A single assignment value at one level with the restriction of the derivative
to its contact face held fixed up to positive scale. -/
def slice (a : Form V) (D : V) (p : Form V) : Set M :=
  {P | H.level P ∧ H.a P = a ∧ Frame.SameFace F.A a D p (F.y P)}

omit [FiniteDimensional ℝ V] in
lemma closed_slice (ha : ∀ E ∈ tests F.A L, 0 < a E) :
    IsClosed (H.slice a D p) := by
  apply isClosed_of_closure_subset
  intro P hP
  obtain ⟨hb, he⟩ := H.loc_limit continuous_id (a := a) (s := H.slice a D p)
    (fun Q hQ => ⟨hQ.1.1, hQ.2.1⟩) hP
  change H.B ≤ H.b P at hb
  change H.a P = a at he
  have ht : a (F.x P) = H.η := by
    apply closure_minimal (s := H.slice a D p) _
      (isClosed_eq (a.continuous.comp F.cx) continuous_const) hP
    intro Q hQ
    change a (F.x Q) = H.η
    rw [← hQ.2.1]
    exact hQ.1.2
  have ht' : H.a P (F.x P) = H.η := by rw [he, ht]
  have hl : H.B < H.b P := by
    apply lt_of_le_of_ne hb
    intro hh
    obtain ⟨E, hE, _, h₁⟩ := H.barrier hh.symm ht'.le
    rw [he] at h₁
    exact (ha E hE).not_ge h₁
  refine ⟨⟨hl, ht'⟩, he, ?_⟩
  intro w hw
  have hc₁ : Continuous (fun Q => F.y Q w * p D) :=
    (F.cy.clm_apply continuous_const).mul continuous_const
  have hc₂ : Continuous (fun Q => F.y Q D * p w) :=
    (F.cy.clm_apply continuous_const).mul continuous_const
  exact closure_minimal (s := H.slice a D p) (fun Q hQ => hQ.2.2 w hw)
    (isClosed_eq hc₁ hc₂) hP

omit [FiniteDimensional ℝ V] in
lemma local_slice {P : M} (hP : P ∈ H.slice a D p) :
    ∀ᶠ Q in 𝓝 P, a (F.x Q) = H.η → Frame.SameFace F.A a D p (F.y Q) →
      Q ∈ H.slice a D p := by
  apply (H.high_near hP.1.1).mono
  intro Q hQ ht he
  have hh := hQ.2.trans hP.2.1
  exact ⟨⟨hQ.1, by rw [hh, ht]⟩, hh, he⟩

variable [DiscreteTopology L] [IsZLattice ℝ L]

lemma marks_unique (ha : ∀ E ∈ tests F.A L, 0 < a E) (hp : F.A.Pos p)
    (hd : D ∈ F.A.face a) (hn : D ≠ 0)
    {c : ℝ} (hc : 1 ≤ c) {q : ℕ} (hq : c + 1 + 1 < (q : ℝ))
    {P Q P' Q' : M} {f g : V ≃L[ℝ] V}
    (hf : Marks F L P P' f) (hg : Marks F L Q Q' g)
    (hP : P ∈ H.slice a D p) (hQ : Q ∈ H.slice a D p)
    (hm : move f a = move g a) (hcode : Grid.code L q f = Grid.code L q g)
    (hcmp : ∀ w ∈ F.A.C, F.y P' w ≤ c * F.y Q' w)
    (hord : F.y Q D ≤ F.y P D) : f = g := by
  let h := g.trans f.symm
  have hh (v : V) : h v = f.symm (g v) := rfl
  have h₀ : 0 < (q : ℝ) := by linarith
  have hinv (v : V) : a (h v) = a v := by
    change move f a (g v) = _
    rw [hm, move_apply]
  have hC (v : V) (hv : v ∈ F.A.C) : h v ∈ F.A.C := hf.inv_cone _ (hg.cone v hv)
  have hL (v : V) (hv : v ∈ L) : dif h q v ∈ L := by
    have ht := hf.inv_grid _ (Grid.congruent L h₀ hcode hv)
    rwa [map_smul, map_sub, f.symm_apply_apply] at ht
  have hface (v : V) (hv : v ∈ F.A.face a) (hn' : v ≠ 0) :
      p (h v) < (c+1) * p v := by
    have hv' : h v ∈ F.A.face a := ⟨hC _ hv.1, (hinv v).trans hv.2⟩
    have h₁ := hcmp (g v) (hg.cone _ hv.1)
    rw [hg.deriv] at h₁
    have h₂ : F.y P (h v) ≤ c * F.y Q v := by
      rw [← hf.deriv (h v), hh, f.apply_symm_apply]
      exact h₁
    have h₃ := hp _ hv.1 hn'
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right (by linarith : c < c+1) h₃)
    apply le_of_mul_le_mul_left _ (F.positive P D hd.1 hn)
    calc
      _ = F.y P (h v) * p D := (hP.2.2 _ hv').symm
      _ ≤ (c * F.y Q v) * p D := mul_le_mul_of_nonneg_right h₂ (hp D hd.1 hn).le
      _ = c * (F.y Q D * p v) := by rw [mul_assoc, hQ.2.2 v hv]
      _ ≤ c * (F.y P D * p v) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hord h₃.le) (by linarith)
      _ = _ := by ring
  obtain ⟨z, hz, hb⟩ := F.A.adapt (F.A.nn_of_tests ha (F.interior P)) hp
    hinv (by linarith : 1 < c+1) hface
  have he := F.A.rigid ha (F.interior P) hinv hC h₀ hL hz (by linarith : 1 ≤ c+1) hq hb
  exact ContinuousLinearEquiv.ext (funext fun v => (f.symm_apply_eq.mp (he v)).symm)

def movers (K : Set M) (a : Form V) (D : V) (p : Form V) : Set (V ≃L[ℝ] V) :=
  {g | ∃ P ∈ H.slice a D p, ∃ Q ∈ K, Marks F L P Q g}

lemma finite_movers (hk : IsCompact K) (ha : ∀ E ∈ tests F.A L, 0 < a E)
    (hp : F.A.Pos p) (hd : D ∈ F.A.face a) (hn : D ≠ 0) :
    (H.movers K a D p).Finite := by
  obtain ⟨c, hc, hcmp⟩ := F.compare hk
  obtain ⟨q, hq⟩ := exists_nat_gt (c+1+1)
  have hq' : 0 < (q : ℝ) := by linarith
  have hu := (H.finite_labels hk).prod (Grid.finite_codes L hq')
  apply Set.Finite.of_injOn (f := fun g => (move g a, Grid.code L q g)) _ _ hu
  · rintro g ⟨P, hP, Q, hQ, hg⟩
    exact ⟨⟨P, Q, g, hP.1, hQ, hg, by rw [hP.2.1]⟩, ⟨g, hg.grid, rfl⟩⟩
  · rintro f ⟨P, hP, P', hP', hf⟩ g ⟨Q, hQ, Q', hQ', hg⟩ h
    have he : move f a = move g a := congrArg Prod.fst h
    have he' : Grid.code L q f = Grid.code L q g := congrArg Prod.snd h
    rcases le_total (F.y Q D) (F.y P D) with h₁ | h₁
    · exact H.marks_unique ha hp hd hn hc hq hf hg hP hQ he he' (hcmp _ hP' _ hQ') h₁
    · exact (H.marks_unique ha hp hd hn hc hq hg hf hQ hP he.symm he'.symm
        (hcmp _ hQ' _ hP') h₁).symm

lemma compact_slice (hk : IsCompact K) (hcover : H.Cover K)
    (ha : ∀ E ∈ tests F.A L, 0 < a E) (hp : F.A.Pos p)
    (hd : D ∈ F.A.face a) (hn : D ≠ 0) : IsCompact (H.slice a D p) := by
  let z (g : V ≃L[ℝ] V) (Q : M) := (F.y Q).comp g.toContinuousLinearMap
  let R (g : V ≃L[ℝ] V) := F.pick ∘ z g
  have hc (g) (hg : g ∈ H.movers K a D p) : Continuous (R g) := by
    obtain ⟨P, _, P', _, hh⟩ := hg
    have hz : Continuous (z g) := F.cy.clm_comp continuous_const
    have hpos (Q : M) : F.A.Pos (z g Q) := by
      intro v hv hn'
      exact F.positive Q _ (hh.cone v hv) ((map_ne_zero_iff g g.injective).mpr hn')
    exact continuous_iff_continuousAt.mpr (fun Q =>
      (F.cont _ (hpos Q)).comp (f := z g) hz.continuousAt)
  have hu : IsCompact (⋃ g ∈ H.movers K a D p, R g '' K) :=
    (H.finite_movers hk ha hp hd hn).isCompact_biUnion (fun g hg => hk.image (hc g hg))
  apply hu.of_isClosed_subset (H.closed_slice ha)
  intro P hP
  obtain ⟨g, Q, hQ, hg⟩ := hcover P hP.1
  refine mem_iUnion₂.mpr ⟨g, ⟨P, hP, Q, hQ, hg⟩, Q, hQ, ?_⟩
  have he : z g Q = F.y P := ContinuousLinearMap.ext (hg.deriv)
  change F.pick (z g Q) = P
  rw [he, F.pick_y]

/-- A reached functional strictly positive on all tests is positive on the
whole cone away from the origin. Otherwise a forbidden slice exists. -/
theorem level_positive (hk : IsCompact K) (hcover : H.Cover K)
    {P : M} (hP : H.level P) (ha : ∀ E ∈ tests F.A L, 0 < H.a P E) :
    F.A.Pos (H.a P) := by
  intro D hd hn
  apply lt_of_le_of_ne (F.A.nn_of_tests ha (F.interior P) _ hd)
  intro he
  have hface : D ∈ F.A.face (H.a P) := ⟨hd, he.symm⟩
  obtain ⟨E, hE, _⟩ := H.attained P
  obtain ⟨v, l, hv, hl, hlv⟩ := F.A.extra_direction
    (H.integral _ (H.big.trans hP.1)) ha hE hface hn (F.positive P)
  have hc := H.compact_slice hk hcover ha (F.positive P) hface hn
  have hs : (H.slice (H.a P) D (F.y P)).Nonempty :=
    ⟨P, hP, rfl, fun w _ => mul_comm _ _⟩
  exact F.no_compact_slice hc hs hface hn hv hl hlv H.ep
    (fun Q hQ => by rw [← hQ.2.1]; exact hQ.1.2) (fun _ hQ => hQ.2.2)
    (fun _ hQ => H.local_slice hQ)

end Data
end DualRay
end

/-!
# The dual ray bound

Only one level of the assignment needs to be compact up to changes of
marking to bound the minimum below that level. A separate bound above
the same level then gives the global conclusion.
-/

open Set Filter Topology Metric
noncomputable section
namespace DualRay

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable {M : Type*} [TopologicalSpace M] {F : Frame V M} {L : Submodule ℤ V}
variable {K : Set M} {a d : Form V} {D : V}

namespace Data
variable (H : Data F L)

omit [FiniteDimensional ℝ V] in
lemma eval_start {P Q R : M} {g : V ≃L[ℝ] V} {m t : ℝ}
    (hm : m ≤ 1) (hz : F.y P - t • H.a P = m • F.y Q)
    (hg : Marks F L Q R g) (hd : move g (H.a P) = d)
    {E : V} (hE : E ∈ tests F.A L) {c : ℝ} (hc : ‖F.y R‖ ≤ c) :
    H.b P ≤ c * ‖E‖ + t * d E := by
  have he : g.symm E ∈ tests F.A L :=
    ⟨hg.inv_cone E hE.1, hg.inv_grid E hE.2.1, (map_ne_zero_iff _ g.symm.injective).mpr hE.2.2⟩
  have hh := congrArg (fun y : Form V => y (g.symm E)) hz
  have h₁ : H.a P (g.symm E) = d E := congrArg (fun b : Form V => b E) hd
  have h₂ : F.y Q (g.symm E) = F.y R E := by
    rw [← hg.deriv (g.symm E), g.apply_symm_apply]
  simp only [sub_apply, smul_apply, smul_eq_mul, h₁, h₂] at hh
  have hu : F.y R E ≤ c * ‖E‖ := by
    calc
      _ ≤ ‖F.y R E‖ := le_abs_self _
      _ ≤ _ := (F.y R).le_opNorm E
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have hn := mul_le_of_le_one_left (F.A.pos_nn (F.positive R) E hE.1) hm
  linarith [H.bound P _ he]

omit [FiniteDimensional ℝ V] in
lemma time_bound {P Q R : M} {g : V ≃L[ℝ] V} {m t : ℝ} (ht : 0 ≤ t) (hm : 0 < m)
    (hz : F.y P - t • H.a P = m • F.y Q)
    (hg : Marks F L Q R g) (hd : move g (H.a P) = d)
    {c : ℝ} (hc : 1 ≤ c) (hu : ‖F.y R‖ ≤ c)
    {ε : ℝ} (he : 0 < ε) (hl : ∀ v ∈ F.A.C, ε * ‖v‖ ≤ d v) :
    t ≤ c / ε := by
  have h₁ : 1 ≤ c * ‖g (F.x P)‖ := by
    calc
      _ ≤ F.y Q (F.x P) := F.one_le _ _
      _ = F.y R (g (F.x P)) := (hg.deriv _).symm
      _ ≤ ‖F.y R (g (F.x P))‖ := le_abs_self _
      _ ≤ _ := (F.y R).le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  have h₂ := hl _ (hg.cone _ (F.mem P))
  rw [← hd, move_apply] at h₂
  have hh := congrArg (fun b : Form V => b (F.x P)) hz
  simp only [sub_apply, smul_apply, smul_eq_mul, F.unit] at hh
  have h₃ : t * H.a P (F.x P) ≤ 1 := by
    linarith [mul_nonneg hm.le (le_trans zero_le_one (F.one_le Q P))]
  rw [le_div_iff₀ he]
  have h₄ : ε ≤ c * H.a P (F.x P) := by
    calc
      _ ≤ ε * (c * ‖g (F.x P)‖) := le_mul_of_one_le_right he.le h₁
      _ = c * (ε * ‖g (F.x P)‖) := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by linarith)
  calc
    _ ≤ t * (c * H.a P (F.x P)) := mul_le_mul_of_nonneg_left h₄ ht
    _ = c * (t * H.a P (F.x P)) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_of_le_one_right (by linarith) h₃

variable [DiscreteTopology L] [IsZLattice ℝ L]

lemma positive_label (hk : IsCompact K) (hcover : H.Cover K)
    (hd : d ∈ H.labels K) (hp : ∀ E ∈ tests F.A L, 0 < d E) : F.A.Pos d := by
  obtain ⟨P, _, g, hP, _, hg, rfl⟩ := hd
  have ha (E : V) (hE : E ∈ tests F.A L) : 0 < H.a P E := by
    have he : g E ∈ tests F.A L :=
      ⟨hg.cone E hE.1, hg.grid E hE.2.1, (map_ne_zero_iff _ g.injective).mpr hE.2.2⟩
    rw [← move_apply g]
    exact hp _ he
  have hh := H.level_positive hk hcover hP ha
  intro v hv hn
  exact hh _ (hg.inv_cone v hv) ((map_ne_zero_iff _ g.symm.injective).mpr hn)

lemma single_bound (hk : IsCompact K) (hcover : H.Cover K) (hd : d ∈ H.labels K) :
    ∃ B : ℝ, ∀ (P Q R : M) (g : V ≃L[ℝ] V),
      H.Join P Q → R ∈ K → Marks F L Q R g → move g (H.a P) = d → H.b P ≤ B := by
  obtain ⟨c, hc, _, hu⟩ := F.compact_bounds hk
  by_cases hp : ∀ E ∈ tests F.A L, 0 < d E
  · obtain ⟨ε, he, hl⟩ := F.A.coercive (H.positive_label hk hcover hd hp)
    obtain ⟨P₀, _⟩ := hd
    obtain ⟨E, hE, _⟩ := H.attained P₀
    refine ⟨c * ‖E‖ + (c / ε) * d E, ?_⟩
    rintro P Q R g ⟨_, _, t, m, ht, hm, hm', hz⟩ hr hg hh
    have h₁ := H.time_bound ht hm hz hg hh hc (hu _ hr) he hl
    exact (H.eval_start hm' hz hg hh hE (hu _ hr)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁ (hp _ hE).le))
  · push Not at hp
    obtain ⟨E, hE, hle⟩ := hp
    refine ⟨c * ‖E‖, ?_⟩
    rintro P Q R g ⟨_, _, t, m, ht, _, hm', hz⟩ hr hg hh
    exact (H.eval_start hm' hz hg hh hE (hu _ hr)).trans
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hle))

/-- A uniform bound on all starts below the chosen level. Compactness is
only required on that level. The proof also covers rank one. -/
theorem below (hk : IsCompact K) (hcover : H.Cover K) :
    ∃ B : ℝ, ∀ P, H.low P → H.b P ≤ B := by
  classical
  let J := H.labels K
  have hf : J.Finite := H.finite_labels hk
  haveI : Finite J := Set.finite_coe_iff.mpr hf
  choose C hb using fun i : J => H.single_bound hk hcover i.property
  obtain ⟨R, hr⟩ := (Set.finite_range C).exists_le
  let W := F.pick 0
  refine ⟨max R (H.b W), ?_⟩
  intro P hp
  by_contra! h
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp h
  have hn : P ≠ W := fun he => h₂.ne (congrArg H.b he.symm)
  obtain ⟨U, hu, hR, hne⟩ := H.perturb hp hn h₁
  obtain ⟨Q, hQ⟩ := H.reach hu hne
  obtain ⟨g, S, hs, hg⟩ := hcover Q hQ.1
  have hi : move g (H.a U) ∈ J := ⟨Q, S, g, hQ.1, hs, hg, by rw [hQ.2.1]⟩
  let i : J := ⟨_, hi⟩
  exact hR.not_ge ((hb i U Q S g hQ hs hg rfl).trans (hr _ (mem_range_self i)))

/-- The dual ray criterion. The upper part can be controlled by compactness
up to changes of marking or just by decay of the assignment. -/
theorem bounded (hk : IsCompact K) (hcover : H.Cover K)
    (upper : ∃ R : ℝ, ∀ P, H.B < H.b P → H.η ≤ H.a P (F.x P) → H.b P ≤ R) :
    ∃ R : ℝ, ∀ P, H.b P ≤ R := by
  obtain ⟨R, hr⟩ := H.below hk hcover
  obtain ⟨S, hs⟩ := upper
  refine ⟨max H.B (max R S), fun P => ?_⟩
  rcases le_or_gt (H.b P) H.B with h | h
  · exact le_max_of_le_left h
  apply le_max_of_le_right
  rcases lt_or_ge (H.a P (F.x P)) H.η with ht | ht
  · exact le_max_of_le_left (hr P ⟨h, ht⟩)
  · exact le_max_of_le_right (hs P h ht)

omit [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] in
lemma marking_preserves (P Q : M) {g : V ≃L[ℝ] V} (hg : Marks F L P Q g) :
    H.b P = H.b Q := by
  obtain ⟨E, hE, he⟩ := H.attained P
  obtain ⟨D, hD, hd⟩ := H.attained Q
  have h₁ := H.bound P (g.symm D)
    ⟨hg.inv_cone _ hD.1, hg.inv_grid _ hD.2.1, (map_ne_zero_iff _ g.symm.injective).mpr hD.2.2⟩
  have h₂ := H.bound Q (g E)
    ⟨hg.cone _ hE.1, hg.grid _ hE.2.1, (map_ne_zero_iff _ g.injective).mpr hE.2.2⟩
  rw [← hg.deriv (g.symm D), g.apply_symm_apply, hd] at h₁
  rw [hg.deriv E, he] at h₂
  exact le_antisymm h₁ h₂

/-- The version used by the proposed threefold argument. -/
theorem bounded_of_compact_superlevel (hk : IsCompact K)
    (cover : ∀ P, H.B < H.b P → H.η ≤ H.a P (F.x P) →
      ∃ g : V ≃L[ℝ] V, ∃ Q ∈ K, Marks F L P Q g) :
    ∃ R : ℝ, ∀ P, H.b P ≤ R := by
  apply H.bounded hk (fun P hp => cover _ hp.1 hp.2.ge)
  obtain ⟨r, hr⟩ := hk.exists_bound_of_continuousOn H.cb.continuousOn
  refine ⟨r, fun P hp hη => ?_⟩
  obtain ⟨_, Q, hQ, hg⟩ := cover P hp hη
  rw [H.marking_preserves P Q hg]
  exact (le_abs_self _).trans (hr Q hQ)

end Data
end DualRay
end

/-!
# Constructing the normalized frame

This file derives the dual parametrization from a continuously differentiable
concave homogeneous function and uniqueness of the minimizer. Compactness
of the whole unit hypersurface is neither needed nor assumed.
-/

open Set Filter Topology Metric
noncomputable section
namespace DualRay

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Values outside the cone are arbitrary. The differential is prescribed
only in the interior. The final condition is uniqueness, without existence. -/
structure Gauge (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  A : Cone V
  solid : (interior A.C).Nonempty
  dual : ∃ p, A.Pos p
  u : V → ℝ
  d : V → Form V
  cont : ContinuousOn u A.C
  concave : ConcaveOn ℝ A.C u
  hom : ∀ {x} (_ : x ∈ A.C) {r : ℝ}, 0 ≤ r → u (r • x) = r * u x
  pos : ∀ x ∈ A.C, 0 < u x ↔ x ∈ interior A.C
  deriv : ∀ x ∈ interior A.C, HasFDerivAt u (d x) x
  cd : ContinuousOn d (interior A.C)
  unique : ∀ z, A.Pos z → ∀ x ∈ {v | v ∈ A.C ∧ u v = 1},
    ∀ y ∈ {v | v ∈ A.C ∧ u v = 1},
    IsMinOn z {v | v ∈ A.C ∧ u v = 1} x →
    IsMinOn z {v | v ∈ A.C ∧ u v = 1} y → x = y

namespace Gauge
variable (U : Gauge V)

def X := {v | v ∈ U.A.C ∧ U.u v = 1}
def domain := {v | v ∈ U.X ∧ U.A.Pos (U.d v)}
abbrev Point := ↥U.domain

omit [FiniteDimensional ℝ V] in
lemma X_closed : IsClosed U.X :=
  U.cont.preimage_isClosed_of_isClosed U.A.closed (isClosed_singleton (x := (1 : ℝ)))

omit [FiniteDimensional ℝ V] in
lemma X_inside : U.X ⊆ interior U.A.C := by
  intro x hx
  exact (U.pos _ hx.1).mp (by rw [hx.2]; exact one_pos)

omit [FiniteDimensional ℝ V] in
lemma normalize {x : V} (hx : x ∈ U.A.C) (hu : 0 < U.u x) :
    (U.u x)⁻¹ • x ∈ U.X := by
  refine ⟨U.A.smul (inv_pos.mpr hu).le hx, ?_⟩
  rw [U.hom hx (inv_pos.mpr hu).le, inv_mul_cancel₀ hu.ne']

omit [FiniteDimensional ℝ V] in
lemma X_nonempty : U.X.Nonempty := by
  obtain ⟨x, hx⟩ := U.solid
  have h := interior_subset hx
  exact ⟨_, U.normalize h ((U.pos _ h).mpr hx)⟩

omit [FiniteDimensional ℝ V] in
lemma X_ne {x : V} (hx : x ∈ U.X) : x ≠ 0 := by
  rintro rfl
  have h₀ : U.u 0 = 0 := by simpa using U.hom U.A.zero (le_refl (0 : ℝ))
  exact zero_ne_one (h₀.symm.trans hx.2)

omit [FiniteDimensional ℝ V] in
lemma superadd {x y : V} (hx : x ∈ U.A.C) (hy : y ∈ U.A.C) :
    U.u x + U.u y ≤ U.u (x+y) := by
  have h := U.concave.2 hx hy (show 0 ≤ (1/2 : ℝ) by norm_num)
    (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  rw [← smul_add _ x y, U.hom (U.A.add hx hy) (r := 1/2) (by norm_num), smul_eq_mul, smul_eq_mul] at h
  linarith

omit [FiniteDimensional ℝ V] in
lemma support {x : V} (hx : x ∈ U.X) {v : V} (hv : v ∈ U.A.C) : U.u v ≤ U.d x v := by
  apply ge_of_tendsto (((U.deriv _ (U.X_inside hx)).hasLineDerivAt v).tendsto_slope_zero_right)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [smul_eq_mul, le_inv_mul_iff₀ ht]
  have h := U.superadd hx.1 (U.A.smul ht.le hv)
  rw [U.hom hv ht.le] at h
  linarith

omit [FiniteDimensional ℝ V] in
lemma euler {x : V} (hx : x ∈ U.X) : U.d x x = 1 := by
  have h := ((U.deriv _ (U.X_inside hx)).hasLineDerivAt x).tendsto_slope_zero_right
  apply tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have he : x + t • x = (1+t) • x := by rw [add_smul, one_smul]
  rw [he, U.hom hx.1 (by linarith), hx.2, smul_eq_mul, mul_one, add_sub_cancel_left]
  exact inv_mul_cancel₀ ht.ne'

omit [FiniteDimensional ℝ V] in
lemma support_min {x : V} (hx : x ∈ U.X) : IsMinOn (U.d x) U.X x := by
  intro y hy
  change U.d x x ≤ U.d x y
  rw [U.euler hx, ← hy.2]
  exact U.support hx hy.1

lemma min_exists {z : Form V} (hz : U.A.Pos z) : ∃ x ∈ U.X, IsMinOn z U.X x := by
  obtain ⟨w, hw⟩ := U.X_nonempty
  let K := {v | v ∈ U.A.C ∧ z v ≤ z w} ∩ U.X
  have hk : IsCompact K := (U.A.sublevel hz _).inter_right U.X_closed
  have hw' : w ∈ K := ⟨⟨hw.1, le_rfl⟩, hw⟩
  obtain ⟨x, hx, hm⟩ := hk.exists_isMinOn ⟨w, hw'⟩ z.continuous.continuousOn
  refine ⟨x, hx.2, ?_⟩
  intro y hy
  by_cases he : z y ≤ z w
  · exact hm ⟨⟨hy.1, he⟩, hy⟩
  · exact (show z x ≤ z w from hm hw').trans (le_of_not_ge he)

omit [FiniteDimensional ℝ V] in
lemma normal {x : V} (hx : x ∈ U.X) {z : Form V} (hz : U.A.Pos z)
    (hm : IsMinOn z U.X x) : z = z x • U.d x := by
  have h₀ := hz _ hx.1 (U.X_ne hx)
  have h (v : V) (hv : v ∈ U.A.C) : z x * U.u v ≤ z v := by
    by_cases hpos : 0 < U.u v
    · have hh : z x ≤ z ((U.u v)⁻¹ • v) := hm (U.normalize hv hpos)
      rwa [map_smul, smul_eq_mul, le_inv_mul_iff₀ hpos, mul_comm] at hh
    · exact (mul_nonpos_of_nonneg_of_nonpos h₀.le (le_of_not_gt hpos)).trans (U.A.pos_nn hz _ hv)
  have hlocal : IsLocalMin ((⇑z) - z x • U.u) x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp (U.X_inside hx)] with v hv
    change z x - z x * U.u x ≤ z v - z x * U.u v
    rw [hx.2, mul_one, sub_self, sub_nonneg]
    exact h _ hv
  have hd := z.hasFDerivAt.sub ((U.deriv _ (U.X_inside hx)).const_smul (z x))
  exact sub_eq_zero.mp (hlocal.hasFDerivAt_eq_zero hd)

end Gauge

/-- Neighboring positive dual forms are multiplicatively close on the
whole primal cone. -/
lemma Cone.sandwich {A : Cone V} {p : Form V} (hp : A.Pos p) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ q : Form V in 𝓝 p, ∀ v ∈ A.C, (1-r)*p v ≤ q v ∧ q v ≤ (1+r)*p v := by
  have hp' : A.Pos (r • p) := by
    intro v hv hn
    rw [smul_apply, smul_eq_mul]
    exact mul_pos hr (hp _ hv hn)
  have hu : Tendsto (fun q : Form V => r • p + (q-p)) (𝓝 p) (𝓝 (r • p)) := by
    simpa using (show Continuous (fun q : Form V => r • p + (q-p)) by fun_prop).continuousAt (x := p) |>.tendsto
  have hv : Tendsto (fun q : Form V => r • p - (q-p)) (𝓝 p) (𝓝 (r • p)) := by
    simpa using (show Continuous (fun q : Form V => r • p - (q-p)) by fun_prop).continuousAt (x := p) |>.tendsto
  have hh := A.pos_open.mem_nhds hp'
  filter_upwards [hu.eventually hh, hv.eventually hh] with q h₁ h₂
  intro v hx
  have l := A.pos_nn h₁ v hx
  have u := A.pos_nn h₂ v hx
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul] at l u
  constructor <;> linarith

namespace Gauge
variable (U : Gauge V)

omit [FiniteDimensional ℝ V] in
lemma strict_min {z : Form V} (hz : U.A.Pos z) {x y : V} (hx : x ∈ U.X)
    (hm : IsMinOn z U.X x) (hy : y ∈ U.X) (hne : x ≠ y) : z x < z y := by
  apply lt_of_le_of_ne (hm hy)
  intro he
  exact hne (U.unique z hz _ hx _ hy hm (fun w hw => he.ge.trans (hm hw)))

lemma point_exists {z : Form V} (hz : U.A.Pos z) :
    ∃ P : U.Point, IsMinOn z U.X P.val := by
  obtain ⟨x, hx, hm⟩ := U.min_exists hz
  have he := U.normal hx hz hm
  have hh := hz _ hx.1 (U.X_ne hx)
  have hd : U.A.Pos (U.d x) := by
    intro v hv hn
    have h₁ := hz v hv hn
    have hv' := congrArg (fun b : Form V => b v) he
    simp only [smul_apply, smul_eq_mul] at hv'
    exact pos_of_mul_pos_right (hv'.symm ▸ h₁ : 0 < z x * U.d x v) hh.le
  exact ⟨⟨x, hx, hd⟩, hm⟩

def basepoint : U.Point := (U.point_exists U.dual.choose_spec).choose

open Classical in
def pick (z : Form V) : U.Point :=
  if h : U.A.Pos z then (U.point_exists h).choose else U.basepoint

lemma pick_min {z : Form V} (hz : U.A.Pos z) : IsMinOn z U.X (U.pick z).val := by
  unfold pick
  rw [dif_pos hz]
  exact (U.point_exists hz).choose_spec

lemma pick_cont {z : Form V} (hz : U.A.Pos z) : ContinuousAt U.pick z := by
  let x := (U.pick z).val
  have hx : x ∈ U.X := (U.pick z).property.1
  let K := {v | v ∈ U.A.C ∧ z v ≤ 2 * z x + z x} ∩ U.X
  have hk : IsCompact K := (U.A.sublevel hz _).inter_right U.X_closed
  have hne : ∀ᶠ q : Form V in 𝓝 z, U.A.Pos q ∧ (U.pick q).val ∈ K := by
    filter_upwards [U.A.pos_open.mem_nhds hz, Cone.sandwich hz (by norm_num : (0 : ℝ) < 1/2)]
      with q hq h
    have hq' := (U.pick q).property.1
    have hm : q (U.pick q).val ≤ q x := U.pick_min hq hx
    exact ⟨hq, ⟨hq'.1, by linarith [(h _ hq'.1).1, (h _ hx.1).2]⟩, hq'⟩
  apply tendsto_subtype_rng.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let B := K \ ball x ε
  have hb : IsCompact B := hk.diff isOpen_ball
  let W : Set (Form V × V) := {w | w.1 x < w.1 w.2}
  have hw : IsOpen W := isOpen_lt (continuous_fst.clm_apply continuous_const)
    (continuous_fst.clm_apply continuous_snd)
  have hsub : {z} ×ˢ B ⊆ W := by
    rintro ⟨q, v⟩ ⟨heq, hv⟩
    change q = z at heq
    subst q
    have hv' : x ≠ v := by
      intro h
      exact hv.2 (by rw [← h]; exact mem_ball_self he)
    exact U.strict_min hz hx (U.pick_min hz) hv.1.2 hv'
  obtain ⟨G, H, ho, _, hg, hh, hh'⟩ := generalized_tube_lemma isCompact_singleton hb hw hsub
  filter_upwards [ho.mem_nhds (hg (mem_singleton z)), hne] with q hq h
  show (U.pick q).val ∈ ball x ε
  by_contra hn
  have hlt : q x < q (U.pick q).val := hh' (show (q, (U.pick q).val) ∈ G ×ˢ H from
    ⟨hq, hh ⟨h.2, hn⟩⟩)
  exact hlt.not_ge (U.pick_min h.1 hx)

def frame : Frame V U.Point where
  A := U.A
  x := Subtype.val
  y := fun P => U.d P.val
  pick := U.pick
  interior_x := (closure_minimal (by
    rintro _ ⟨P, rfl⟩
    exact P.property.1) U.X_closed).trans U.X_inside
  cx := continuous_subtype_val
  cy := U.cd.comp_continuous continuous_subtype_val (fun P => U.X_inside P.property.1)
  positive := fun P => P.property.2
  unit := fun P => U.euler P.property.1
  strict := by
    intro P Q h
    have hs := U.strict_min P.property.2 P.property.1 (U.support_min P.property.1)
      Q.property.1 (fun he => h (Subtype.ext he))
    rwa [U.euler P.property.1] at hs
  rays := fun z hz => ⟨z (U.pick z).val, hz _ (U.pick z).property.1.1
    (U.X_ne (U.pick z).property.1), U.normal (U.pick z).property.1 hz (U.pick_min hz)⟩
  cont := fun _ hz => U.pick_cont hz

end Gauge
end DualRay
end

/-!
# The least degree on the nonzero lattice points of a cone

The minimum is attained. Its continuity follows by comparison of positive
forms on the whole cone, including the boundary.
-/

open Set Filter Topology Metric
noncomputable section
namespace DualRay

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable {M : Type*} [TopologicalSpace M]

namespace Frame

variable (F : Frame V M) (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]

def minimum (P : M) := sInf (F.y P '' tests F.A L)

lemma test_exists (P : M) : (tests F.A L).Nonempty := by
  have hx : F.x P ≠ 0 := by
    intro he
    have hh := F.unit P
    simp [he] at hh
  have h : ∀ᶠ v in 𝓝 (F.x P), v ∈ F.A.C ∧ v ≠ 0 :=
    Filter.Eventually.and (mem_interior_iff_mem_nhds.mp (F.interior P)) (eventually_ne_nhds hx)
  obtain ⟨r, v, hr, hv, h₁, h₂⟩ := Grid.scaled_near L h
  have hc := F.A.smul (inv_pos.mpr hr).le h₁
  rw [inv_smul_smul₀ hr.ne'] at hc
  exact ⟨v, hc, hv, fun he => h₂ (by rw [he, smul_zero])⟩

lemma least (P : M) : IsLeast (F.y P '' tests F.A L) (F.minimum L P) := by
  obtain ⟨E, hE⟩ := F.test_exists L P
  let S := {v | v ∈ tests F.A L ∧ F.y P v ≤ F.y P E}
  have hs : S.Finite := by
    apply (Grid.finite_part L (F.A.sublevel (F.positive P) (F.y P E))).subset
    intro v hv
    exact ⟨⟨hv.1.1, hv.2⟩, hv.1.2.1⟩
  obtain ⟨D, hd, hmin⟩ := hs.isCompact.exists_isMinOn ⟨E, hE, le_rfl⟩ (F.y P).continuous.continuousOn
  have h : IsLeast (F.y P '' tests F.A L) (F.y P D) := by
    refine ⟨⟨D, hd.1, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    rcases le_total (F.y P v) (F.y P E) with hh | hh
    · exact hmin ⟨hv, hh⟩
    · exact hd.2.trans hh
  unfold minimum
  rw [h.csInf_eq]
  exact h

lemma attains (P : M) : ∃ E ∈ tests F.A L, F.y P E = F.minimum L P :=
  (F.least L P).1

lemma bound (P : M) (E : V) (he : E ∈ tests F.A L) : F.minimum L P ≤ F.y P E :=
  (F.least L P).2 ⟨E, he, rfl⟩

lemma min_pos (P : M) : 0 < F.minimum L P := by
  obtain ⟨E, hE, h⟩ := F.attains L P
  exact (F.positive _ _ hE.1 hE.2.2).trans_eq h

lemma min_continuous : Continuous (F.minimum L) := by
  rw [continuous_iff_continuousAt]
  intro P
  apply Metric.continuousAt_iff'.mpr
  intro ε he
  obtain ⟨δ, hd, hd'⟩ := exists_pos_mul_lt he (F.minimum L P)
  obtain ⟨r, hr, h₁⟩ := exists_between (lt_min hd one_pos)
  obtain ⟨hr₁, hr₂⟩ := lt_min_iff.mp h₁
  have hr' := (mul_lt_mul_of_pos_left hr₁ (F.min_pos L P)).trans hd'
  filter_upwards [F.cy.continuousAt.tendsto.eventually (Cone.sandwich (F.positive P) hr)] with Q h
  obtain ⟨D, hD, hd₁⟩ := F.attains L P
  obtain ⟨E, hE, he₁⟩ := F.attains L Q
  have h₁ := (F.bound L Q D hD).trans (h D hD.1).2
  have h₂ := (mul_le_mul_of_nonneg_left (F.bound L P E hE) (sub_nonneg.mpr hr₂.le)).trans
    (h E hE.1).1
  rw [hd₁] at h₁
  rw [he₁] at h₂
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Frame
end DualRay
end

/-!
# Dual ray criterion for a concave homogeneous function

The main entry points are 'Gauge.bounded' (compactness at a fixed positive
level plus decay) and 'Gauge.bounded_of_superlevels' (compactness of
superlevels). The latter is the version needed for the threefold argument.
-/

open Set Filter Topology Metric
noncomputable section
namespace DualRay

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace Gauge
variable (U : Gauge V) (L : Submodule ℤ V)

/-- On the unit hypersurface where the differential is strictly positive
on all nonzero vectors in the cone. -/
def b (P : U.Point) : ℝ := sInf (U.d P.val '' tests U.A L)

/-- This need only be assumed of the transformations that actually occur. -/
structure Preserves (g : V ≃L[ℝ] V) : Prop where
  cone : ∀ v, g v ∈ U.A.C ↔ v ∈ U.A.C
  grid : ∀ v, g v ∈ L ↔ v ∈ L
  gauge : ∀ v ∈ U.A.C, U.u (g v) = U.u v

/-- Containment in translates of a compact set. -/
def CompactUpTo (S : Set U.Point) : Prop :=
  ∃ K : Set U.Point, IsCompact K ∧ ∀ P ∈ S, ∃ Q ∈ K, ∃ g : V ≃L[ℝ] V,
    U.Preserves L g ∧ g P.val = Q.val

lemma marks {P Q : U.Point} {g : V ≃L[ℝ] V} (hg : U.Preserves L g) (he : g P.val = Q.val) :
    Marks U.frame L P Q g := by
  have hc (v : V) (hv : v ∈ U.A.C) : g.symm v ∈ U.A.C :=
    (hg.cone _).mp (by simpa using hv)
  have hl (v : V) (hv : v ∈ L) : g.symm v ∈ L :=
    (hg.grid _).mp (by simpa using hv)
  refine ⟨fun v hv => (hg.cone _).mpr hv, hc, fun v hv => (hg.grid _).mpr hv, hl, he, ?_⟩
  let z := move g (U.d P.val)
  have hz : U.A.Pos z := fun v hv hn =>
    P.property.2 _ (hc v hv) ((map_ne_zero_iff _ g.symm.injective).mpr hn)
  have h₁ : z Q.val = 1 := by rw [← he]; exact (move_apply _ _ _).trans (U.euler P.property.1)
  have hmin : IsMinOn z U.X Q.val := by
    intro w hw
    change z Q.val ≤ U.d P.val (g.symm w)
    rw [h₁]
    have hw' := hc w hw.1
    have h₂ := hg.gauge (g.symm w) hw'
    rw [g.apply_symm_apply, hw.2] at h₂
    exact h₂.le.trans (U.support P.property.1 hw')
  have h := U.normal Q.property.1 hz hmin
  rw [h₁, one_smul] at h
  intro v
  change U.d Q.val (g v) = U.d P.val v
  rw [← h]
  exact move_apply _ _ _

/-- Hypotheses imposed only where the lattice minimum exceeds B₀.
No conditions are imposed on the assigned form elsewhere. -/
structure Assignment (a : U.Point → Form V) (B₀ K : ℝ) : Prop where
  kp : 0 < K
  positive : ∀ P, B₀ < U.b L P → 0 < a P P.val
  loc : ∀ P, B₀ < U.b L P → ∀ᶠ Q in 𝓝 P, a Q = a P
  integral : ∀ P, B₀ < U.b L P → IntegralOn L (a P)
  dom : ∀ P, B₀ < U.b L P → ∀ v ∈ U.A.C, a P v ≤ K * a P P.val * U.d P.val v

variable [DiscreteTopology L] [IsZLattice ℝ L]
variable {a : U.Point → Form V} {B₀ K : ℝ}

def highData (h : U.Assignment L a B₀ K) {B η : ℝ}
    (hb : B₀ < B) (hb' : 0 < B) (he : 0 < η) (hs : K * η * B < 1) : Data U.frame L where
  b := U.b L
  cb := U.frame.min_continuous L
  bound := U.frame.bound L
  attained := U.frame.attains L
  a := a
  B₀ := B₀
  B := B
  K := K
  η := η
  big := hb
  bp := hb'
  kp := h.kp
  ep := he
  small := hs
  positive := h.positive
  loc := h.loc
  integral := h.integral
  dom := h.dom

/-- The strengthened statement. One level controls the whole part lying below it. -/
theorem below (h : U.Assignment L a B₀ K) {B η : ℝ}
    (hb : B₀ < B) (hb' : 0 < B) (he : 0 < η) (hs : K * η * B < 1)
    (hc : U.CompactUpTo L {P | B < U.b L P ∧ a P P.val = η}) :
    ∃ R : ℝ, ∀ P, B < U.b L P → a P P.val < η → U.b L P ≤ R := by
  obtain ⟨S, hk, hc'⟩ := hc
  let H := U.highData L h hb hb' he hs
  have hcover : H.Cover S := by
    intro P hp
    obtain ⟨Q, hQ, g, hg, heq⟩ := hc' P hp
    exact ⟨g, Q, hQ, U.marks L hg heq⟩
  obtain ⟨R, hr⟩ := H.below hk hcover
  exact ⟨R, fun P hp ht => hr P ⟨hp, ht⟩⟩

/-- The criterion with one compact equality level and decay of the
assignment along sequences on which the minimum tends to infinity. -/
theorem bounded (h : U.Assignment L a B₀ K) {B η : ℝ}
    (hb : B₀ < B) (hb' : 0 < B) (he : 0 < η) (hs : K * η * B < 1)
    (hc : U.CompactUpTo L {P | B < U.b L P ∧ a P P.val = η})
    (decay : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ P, R < U.b L P → a P P.val < ε) :
    ∃ R : ℝ, ∀ P, U.b L P ≤ R := by
  obtain ⟨S, hu⟩ := U.below L h hb hb' he hs hc
  obtain ⟨T, ht⟩ := decay η he
  refine ⟨max B (max S T), fun P => ?_⟩
  by_contra! hn
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hn
  obtain ⟨h₃, h₄⟩ := max_lt_iff.mp h₂
  exact h₃.not_ge (hu P h₁ (ht P h₄))

/-- A single compact superlevel is enough when its level is sufficiently small. -/
theorem bounded_of_one_superlevel (h : U.Assignment L a B₀ K) {B η : ℝ}
    (hb : B₀ < B) (hb' : 0 < B) (he : 0 < η) (hs : K * η * B < 1)
    (hc : U.CompactUpTo L {P | B < U.b L P ∧ η ≤ a P P.val}) :
    ∃ R : ℝ, ∀ P, U.b L P ≤ R := by
  obtain ⟨S, hk, hc'⟩ := hc
  apply (U.highData L h hb hb' he hs).bounded_of_compact_superlevel hk
  intro P hp ht
  obtain ⟨Q, hQ, g, hg, heq⟩ := hc' P ⟨hp, ht⟩
  exact ⟨g, Q, hQ, U.marks L hg heq⟩

/-- The hypothesis furnished by the geometric compactness argument. -/
theorem bounded_of_superlevels (h : U.Assignment L a B₀ K)
    (hc : ∀ B > B₀, ∀ η > (0 : ℝ),
      U.CompactUpTo L {P | B ≤ U.b L P ∧ η ≤ a P P.val}) :
    ∃ R : ℝ, ∀ P, U.b L P ≤ R := by
  let B := max 1 (B₀+1)
  have hb : B₀ < B := lt_of_lt_of_le (by linarith : B₀ < B₀+1) (le_max_right _ _)
  have hp : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨η, he, hs⟩ := exists_pos_mul_lt (one_pos : (0 : ℝ) < 1) (K * B)
  apply U.bounded_of_one_superlevel L h hb hp he (by linarith)
  obtain ⟨S, hk, hh⟩ := hc B hb η he
  exact ⟨S, hk, fun P hP => hh P ⟨hP.1.le, hP.2⟩⟩

end Gauge
end DualRay
end

/-!
# A geometric substitute for domination

One backward step for each normalized cone direction suffices. Its endpoint
after normalization must belong to the same connected component above the
original cutoff. The cutoff at which the step is available can be larger.
-/

open Set Filter Topology Metric
noncomputable section
namespace DualRay

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace Gauge
variable (U : Gauge V) (L : Submodule ℤ V)
variable {a : U.Point → Form V} {B₀ B₁ ε : ℝ}

/-- The step is in the original vector space. Its endpoint is rescaled to
the unit hypersurface only when testing membership in the component. -/
def Step (B₀ B₁ ε : ℝ) : Prop :=
  ∀ P, B₁ < U.b L P → ∀ v ∈ U.A.C, U.d P.val v = 1 →
    ∃ Q ∈ connectedComponentIn {R | B₀ < U.b L R} P,
      ∃ t : ℝ, 0 < t ∧ P.val - ε • v = t • Q.val

omit [FiniteDimensional ℝ V] in
theorem assignment_of_step (hb : B₀ ≤ B₁) (he : 0 < ε)
    (hstep : U.Step L B₀ B₁ ε)
    (hp : ∀ P, B₀ < U.b L P → 0 < a P P.val)
    (hl : ∀ P, B₀ < U.b L P → ∀ᶠ Q in 𝓝 P, a Q = a P)
    (hi : ∀ P, B₀ < U.b L P → IntegralOn L (a P)) :
    U.Assignment L a B₁ ε⁻¹ := by
  refine ⟨inv_pos.mpr he, fun P hP => hp P (hb.trans_lt hP),
    fun P hP => hl P (hb.trans_lt hP), fun P hP => hi P (hb.trans_lt hP), ?_⟩
  intro P hP v hv
  by_cases hn : v = 0
  · simp [hn]
  have hv' := P.property.2 v hv hn
  let w := (U.d P.val v)⁻¹ • v
  have hw : U.d P.val w = 1 := by
    unfold w
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv'.ne']
  obtain ⟨Q, hQ, t, ht, hh⟩ := hstep P hP w (U.A.smul (inv_pos.mpr hv').le hv) hw
  let H := {R | B₀ < U.b L R}
  let S := connectedComponentIn H P
  have hsub : S ⊆ H := connectedComponentIn_subset _ _
  have hc : IsPreconnected S := isPreconnected_connectedComponentIn
  have heq : a Q = a P := by
    apply hc.induction₂ (fun R T => a T = a R) _ _ _ (mem_connectedComponentIn (hb.trans_lt hP)) hQ
    · exact fun R hR => (hl _ (hsub hR)).filter_mono nhdsWithin_le_nhds
    · exact fun _ _ _ _ _ _ h₁ h₂ => h₂.trans h₁
    · exact fun _ _ _ _ h' => h'.symm
  have hpos : 0 < a P (P.val - ε • w) := by
    rw [hh, map_smul, smul_eq_mul, ← heq]
    exact mul_pos ht (hp Q (hsub hQ))
  unfold w at hpos
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_pos,
    ← lt_inv_mul_iff₀ he, inv_mul_lt_iff₀ hv', mul_comm (U.d P.val v)] at hpos
  exact hpos.le

variable [DiscreteTopology L] [IsZLattice ℝ L]

/-- Final implication used after obtaining a uniform neighborhood and a
compactness result on the positive superlevels of the assigned form. -/
theorem bounded_of_step (hb : B₀ ≤ B₁) (he : 0 < ε)
    (hstep : U.Step L B₀ B₁ ε)
    (hp : ∀ P, B₀ < U.b L P → 0 < a P P.val)
    (hl : ∀ P, B₀ < U.b L P → ∀ᶠ Q in 𝓝 P, a Q = a P)
    (hi : ∀ P, B₀ < U.b L P → IntegralOn L (a P))
    (hc : ∀ B > B₀, ∀ η > (0 : ℝ),
      U.CompactUpTo L {P | B ≤ U.b L P ∧ η ≤ a P P.val}) :
    ∃ R : ℝ, ∀ P, U.b L P ≤ R :=
  U.bounded_of_superlevels L (U.assignment_of_step L hb he hstep hp hl hi)
    (fun B hB => hc B (hb.trans_lt hB))

end Gauge
end DualRay
end

/- Kernel dependencies of the main statements. -/
#print axioms DualRay.Gauge.bounded_of_step
#print axioms DualRay.Gauge.bounded_of_one_superlevel
#print axioms DualRay.Gauge.bounded_of_superlevels
#print axioms DualRay.Gauge.bounded
#print axioms DualRay.Gauge.below
#print axioms DualRay.Data.level_positive
#print axioms DualRay.Cone.extra_direction
#print axioms DualRay.Frame.no_compact_slice
