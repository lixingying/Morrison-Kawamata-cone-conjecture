import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.WellFoundedSet
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Tactic.FunProp

/-!
# A one-sided specialization argument

Finite domination of nonnegative integral degree tuples gives simultaneous
representatives on a polyhedral cone. On the open locus this yields a
cover by a compatible subgroup and a finite-index result. A second
proof of finite index using finitely many polarized types instead gives
a group lift. The specialization inequality and other geometric hypotheses
are inputs.
-/
open Set Filter Topology

noncomputable section
namespace Specialization

/-- A finite set of indices dominates the entire family from below. -/
theorem finite_dominators {ι A : Type*} [Finite ι] (q : A → ι → ℕ) :
    ∃ D : Set A, D.Finite ∧ ∀ a : A, ∃ d ∈ D, q d ≤ q a := by
  let M := {x | Minimal (fun y => y ∈ range q) x}
  have hM : M.Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro x hx y hy hxy hle
    exact hxy (Minimal.eq_of_le hy hx.1 hle)
  have hs : M ⊆ q '' univ := by
    rw [image_univ]
    exact fun _ hx => hx.1
  obtain ⟨D, _, hfin, him⟩ := hM.exists_subset_finite_image_eq hs
  refine ⟨D, hfin, fun a => ?_⟩
  obtain ⟨x, hx, hmin⟩ :=
    (isPWO_of_wellQuasiOrderedLE (range q)).exists_le_minimal (mem_range_self a)
  obtain ⟨d, hd, rfl⟩ := show x ∈ q '' D by rw [him]; exact hmin
  exact ⟨d, hd, hx⟩

variable {V W G K ι : Type*} [Group G] [Group K]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [DistribMulAction G V] [SMulCommClass G ℝ V]
  [DistribMulAction K W] [SMulCommClass K ℝ W] [Fintype ι]

/-- The nonnegative real span of a fixed list, including zero. -/
def cone (v : ι → V) : Set V :=
  {x | ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i • v i = x}

/-- Transport the specialized class back by the specialized group action. -/
def transport (sp : V →ₗ[ℝ] W) (s : G →* K) (g : G) : V →ₗ[ℝ] W :=
  (DistribSMul.toLinearMap ℝ W (s g)⁻¹).comp
    (sp.comp (DistribSMul.toLinearMap ℝ V g))

theorem transport_apply (sp : V →ₗ[ℝ] W) (s : G →* K) (g : G) (x : V) :
    transport sp s g x = (s g)⁻¹ • sp (g • x) := rfl

/-- The group on which specialization is equivariant. -/
def compatible (sp : V →ₗ[ℝ] W) (s : G →* K) : Subgroup G where
  carrier := {g | ∀ x, sp (g • x) = s g • sp x}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh x
    rw [mul_smul, hg, hh, map_mul, mul_smul]
  inv_mem' := by
    intro g hg x
    rw [map_inv, eq_inv_smul_iff, ← hg, smul_inv_smul]

theorem compatible_iff (sp : V →ₗ[ℝ] W) (s : G →* K) (g d : G) :
    g * d⁻¹ ∈ compatible sp s ↔ transport sp s g = transport sp s d := by
  constructor
  · intro h
    ext p
    have hp : sp ((g * d⁻¹) • d • p) = s (g * d⁻¹) • sp (d • p) := h _
    rw [mul_smul, inv_smul_smul, map_mul, map_inv, mul_smul] at hp
    rw [transport_apply, transport_apply, hp, inv_smul_smul]
  · intro h p
    have hh := LinearMap.congr_fun h (d⁻¹ • p)
    rw [transport_apply, transport_apply, smul_inv_smul, inv_smul_eq_iff] at hh
    rw [mul_smul, map_mul, map_inv, mul_smul, hh]

/-- A possibly non-equivariant linear map. The one-sided comparison is
required only on U. No invariance of U is assumed. -/
structure Comparison (sp : V →ₗ[ℝ] W) (s : G →* K) (U : Set V) (C : Set W)
    (ℓ : W →ₗ[ℝ] ℝ) : Prop where
  stable : ∀ k : K, ∀ z ∈ C, k • z ∈ C
  positive : ∀ z ∈ C, z ≠ 0 → 0 < ℓ z
  order : ∀ x ∈ U, ∀ g, transport sp s g x - sp x ∈ C

/-- The only discreteness needed for the degree argument. -/
def IntegralDegrees (sp : V →ₗ[ℝ] W) (s : G →* K) (ℓ : W →ₗ[ℝ] ℝ)
    (v : ι → V) : Prop :=
  ∀ g i, ∃ n : ℕ, ℓ (transport sp s g (v i)) = n

variable {sp : V →ₗ[ℝ] W} {s : G →* K} {U : Set V} {C : Set W}
  {ℓ : W →ₗ[ℝ] ℝ} {v : ι → V}

/-- Pull back the inequality for d g⁻¹ to compare both transports. -/
theorem Comparison.least (A : Comparison sp s U C ℓ) {g : G} {p : V} (hp : g • p ∈ U)
    (d : G) : transport sp s d p - transport sp s g p ∈ C := by
  have hm := A.stable (s g)⁻¹ _ (A.order _ hp (d * g⁻¹))
  rw [smul_sub, transport_apply, map_mul, map_inv, mul_inv_rev, inv_inv, mul_smul,
    mul_smul, inv_smul_smul, inv_smul_smul] at hm
  exact hm

/-- A scalar inequality in the opposite direction forces vector equality. -/
theorem Comparison.equal (A : Comparison sp s U C ℓ) {g d : G} {p : V} (hp : g • p ∈ U)
    (hle : ℓ (transport sp s d p) ≤ ℓ (transport sp s g p)) :
    transport sp s g p = transport sp s d p := by
  by_contra h
  have hn := A.positive _ (A.least hp d) (sub_ne_zero.mpr (Ne.symm h))
  rw [map_sub, sub_pos] at hn
  exact (not_lt.mpr hle) hn

theorem le_on_cone {f h : V →ₗ[ℝ] ℝ} (hle : ∀ i, f (v i) ≤ h (v i))
    {p : V} (hp : p ∈ cone v) : f p ≤ h p := by
  obtain ⟨a, ha, rfl⟩ := hp
  rw [map_sum, map_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hle i) (ha i)

/-- One representative works simultaneously for every admissible
point of the translate. No hypothesis on supports or degree fibres. -/
theorem Comparison.representatives (A : Comparison sp s U C ℓ)
    (hi : IntegralDegrees sp s ℓ v) :
    ∃ D : Set G, D.Finite ∧ ∀ g : G, ∃ d ∈ D,
      ∀ p ∈ cone v, g • p ∈ U → transport sp s g p = transport sp s d p := by
  choose q hq using hi
  obtain ⟨D, hD, hmin⟩ := finite_dominators q
  refine ⟨D, hD, fun g => ?_⟩
  obtain ⟨d, hd, hle⟩ := hmin g
  refine ⟨d, hd, fun p hp hu => A.equal hu ?_⟩
  apply le_on_cone (f := ℓ.comp (transport sp s d)) (h := ℓ.comp (transport sp s g)) _ hp
  intro i
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hq, hq]
  exact Nat.cast_le.mpr (hle i)

/-- On an overlap the two one-sided comparisons give equality. -/
theorem Comparison.on_overlap (A : Comparison sp s U C ℓ) {g : G}
    {p : V} (hp : p ∈ U) (hu : g • p ∈ U) : sp (g • p) = s g • sp p := by
  have hm := A.order p hp g
  have hn : sp p - transport sp s g p ∈ C := by
    simpa [transport_apply] using A.least hu (1 : G)
  apply inv_smul_eq_iff.mp
  change transport sp s g p = sp p
  by_contra h
  have h1 := A.positive _ hm (sub_ne_zero.mpr h)
  have h2 := A.positive _ hn (sub_ne_zero.mpr (Ne.symm h))
  rw [map_sub, sub_pos] at h1 h2
  exact not_lt.mpr h1.le h2

/-- A single-orbit version of the Siegel property. A second application of
Dickson's lemma, now to dual degrees, suffices. -/
theorem finite_hits (f : V →ₗ[ℝ] W) (z : W) (K : Type*) [Group K]
    [DistribMulAction K W] [SMulCommClass K ℝ W]
    (hdeg : ∀ k : K, ∀ i, ∃ n : ℕ, ℓ (k • f (v i)) = n)
    (hsmall : {k : K | ℓ (k • z) ≤ ℓ z}.Finite) :
    {k : K | k • z ∈ f '' cone v}.Finite := by
  choose q hq using hdeg
  obtain ⟨D, hD, hmin⟩ := finite_dominators q
  refine ((hD.prod hsmall).image (fun t : K × K => t.1⁻¹ * t.2)).subset ?_
  intro k hk
  obtain ⟨p, hp, he⟩ := hk
  obtain ⟨d, hd, hle⟩ := hmin k⁻¹
  have hlt : ℓ (d • f p) ≤ ℓ (k⁻¹ • f p) := by
    let dual := fun k : K => ℓ.comp ((DistribSMul.toLinearMap ℝ W k).comp f)
    apply le_on_cone (f := dual d) (h := dual k⁻¹) _ hp
    intro i
    change ℓ (d • f (v i)) ≤ ℓ (k⁻¹ • f (v i))
    rw [hq, hq]
    exact Nat.cast_le.mpr (hle i)
  rw [he, inv_smul_smul, ← mul_smul] at hlt
  exact ⟨(d, d * k), ⟨hd, hlt⟩, inv_mul_cancel_left d k⟩

omit [Module ℝ W] [SMulCommClass K ℝ W] in
/-- If a subgroup covers one orbit using a set with finitely many hits,
it has finite index. -/
theorem index_of_hits (H : Subgroup K) (z : W) {P : Set W}
    (hf : {k : K | k • z ∈ P}.Finite)
    (hc : ∀ k : K, ∃ h ∈ H, (h⁻¹ * k) • z ∈ P) :
    H.FiniteIndex := by
  have hf' : (univ : Set (K ⧸ H)).Finite := by
    refine (hf.image (fun k : K => (↑(k⁻¹) : K ⧸ H))).subset ?_
    intro a _
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨h, hh, hb⟩ := hc b⁻¹
    refine ⟨h⁻¹ * b⁻¹, hb, ?_⟩
    change (↑((h⁻¹ * b⁻¹)⁻¹) : K ⧸ H) = ↑b
    symm
    rw [QuotientGroup.eq, mul_inv_rev, inv_inv, inv_inv, inv_mul_cancel_left]
    exact hh
  haveI : Finite (K ⧸ H) := finite_univ_iff.mp hf'
  exact Subgroup.finiteIndex_of_finite_quotient

omit [SMulCommClass G ℝ V] [SMulCommClass K ℝ W] in
/-- The kernel hypothesis only concerns elements that are both invisible
on the generic vector space and trivial under specialization. -/
theorem compatible_equivalence (hinj : Function.Injective sp)
    (hk : ∀ g : G, s g = 1 → (∀ x : V, g • x = x) → g = 1) :
    ∃ e : compatible sp s ≃* (compatible sp s).map s, ∀ g : compatible sp s, ↑(e g) = s g := by
  let H := compatible sp s
  let f := (s.restrict H).codRestrict (H.map s)
    (fun g => Subgroup.mem_map_of_mem s g.property)
  have hf : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_one]
      intro g hg
      have hg1 : s g = 1 := congrArg Subtype.val hg
      apply Subtype.ext
      apply hk _ hg1
      intro x
      apply hinj
      have h : sp ((g : G) • x) = s g • sp x := g.property _
      rwa [hg1, one_smul] at h
    · rintro ⟨k, h⟩
      obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp h
      exact ⟨⟨g, hg⟩, rfl⟩
  exact ⟨MulEquiv.ofBijective f hf, fun _ => rfl⟩

theorem add_generator {p : V} (hp : p ∈ cone v) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    p + t • v i ∈ cone v := by
  classical
  obtain ⟨a, ha, rfl⟩ := hp
  refine ⟨fun j => a j + if i = j then t else 0,
    fun j => add_nonneg (ha j) (by split <;> simp [ht]), ?_⟩
  simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
  simp

variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V]

theorem perturb {x : V} (hU : IsOpen U) (hx : x ∈ U) (v : V) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • v ∈ U := by
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  have h0 : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact h0 (hU.mem_nhds hx)

/-- Even if the meeting point is on the boundary of the polyhedral cone,
the open test is enough to identify both linear maps. -/
theorem determine {f h : V →ₗ[ℝ] W} {g : G} (hU : IsOpen U)
    (hv : Submodule.span ℝ (range v) = ⊤)
    (he : ∀ p ∈ cone v, g • p ∈ U → f p = h p)
    {p : V} (hp : p ∈ cone v) (hu : g • p ∈ U) : f = h := by
  apply LinearMap.ext_on hv
  rintro _ ⟨i, rfl⟩
  obtain ⟨t, ht, htU⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from
    self_mem_nhdsWithin).and (perturb hU hu (g • v i))).exists
  have hp' : g • (p + t • v i) ∈ U := by rwa [smul_add, smul_comm]
  have hq := he _ (add_generator hp i ht.le) hp'
  rw [map_add, map_add, he p hp hu, map_smul, map_smul] at hq
  exact smul_right_injective W ht.ne' (add_left_cancel hq)

/-- All translates meeting U lie in finitely many right cosets of the
subgroup on which specialization commutes with the action. -/
theorem Comparison.finite_cosets (A : Comparison sp s U C ℓ)
    (hi : IntegralDegrees sp s ℓ v) (hU : IsOpen U)
    (hv : Submodule.span ℝ (range v) = ⊤) :
    ∃ D : Set G, D.Finite ∧ ∀ g : G,
      (∃ p ∈ cone v, g • p ∈ U) → ∃ d ∈ D, g * d⁻¹ ∈ compatible sp s := by
  obtain ⟨D, hD, hh⟩ := A.representatives hi
  refine ⟨D, hD, fun g ⟨p, hp, hu⟩ => ?_⟩
  obtain ⟨d, hd, he⟩ := hh g
  exact ⟨d, hd, (compatible_iff sp s g d).mpr (determine hU hv he hp hu)⟩

/-- If a translate of the open locus meets it, the group element acts
compatibly on the entire ambient space. -/
theorem Comparison.overlap (A : Comparison sp s U C ℓ) (hU : IsOpen U)
    {g : G} {p : V} (hp : p ∈ U) (hu : g • p ∈ U) : g ∈ compatible sp s := by
  intro y
  have ha := (perturb hU hp y).and (perturb hU hu (g • y))
  obtain ⟨t, ht, hb, hc⟩ :=
    ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and ha).exists
  have hd : g • (p + t • y) ∈ U := by rwa [smul_add, smul_comm]
  have he := A.on_overlap hb hd
  rw [smul_add, smul_comm g, map_add, map_add, map_smul sp t, map_smul sp t, smul_add, smul_comm (s g),
      A.on_overlap hp hu] at he
  exact smul_right_injective W ht.ne' (add_left_cancel he)

/-- The cone on the special fibre associated with a generic translate. -/
def piece (sp : V →ₗ[ℝ] W) (v : ι → V) (d : G) : Set W :=
  (sp.comp (DistribSMul.toLinearMap ℝ V d)) '' cone v

/-- On the open set it suffices to use the compatible subgroup. -/
theorem Comparison.cover (A : Comparison sp s U C ℓ)
    (hi : IntegralDegrees sp s ℓ v) (hU : IsOpen U)
    (hv : Submodule.span ℝ (range v) = ⊤)
    (hc : ∀ x ∈ U, ∃ g : G, ∃ p ∈ cone v, g • p = x) :
    ∃ D : Set G, D.Finite ∧ ∀ y ∈ sp '' U, ∃ h ∈ (compatible sp s).map s,
      h⁻¹ • y ∈ ⋃ d ∈ D, piece sp v d := by
  obtain ⟨D, hD, hr⟩ := A.finite_cosets hi hU hv
  refine ⟨D, hD, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨g, p, hp, rfl⟩ := hc x hx
  obtain ⟨d, hd, hh⟩ := hr g ⟨p, hp, hx⟩
  refine ⟨s (g * d⁻¹), Subgroup.mem_map_of_mem s hh,
    mem_iUnion₂.mpr ⟨d, hd, p, hp, ?_⟩⟩
  change sp (d • p) = (s (g * d⁻¹))⁻¹ • sp (g • p)
  rw [eq_inv_smul_iff, ← show sp ((g * d⁻¹) • d • p) = s (g * d⁻¹) • sp (d • p)
    from hh _, mul_smul, inv_smul_smul]

/-- Finite index under the cone-cover assumption. Only one orbit has
to lift, and the low-degree part of that orbit must be proper. -/
theorem Comparison.finite_index (A : Comparison sp s U C ℓ)
    (hU : IsOpen U) (hv : Submodule.span ℝ (range v) = ⊤)
    (hc : ∀ x ∈ U, ∃ g : G, ∃ p ∈ cone v, g • p = x)
    (hdeg : ∀ k : K, ∀ d : G, ∀ i, ∃ n : ℕ, ℓ (k • sp (d • v i)) = n)
    (z : W) (hz : ∀ k : K, k • z ∈ sp '' U)
    (hsmall : {k : K | ℓ (k • z) ≤ ℓ z}.Finite) :
    ((compatible sp s).map s).FiniteIndex := by
  have hi : IntegralDegrees sp s ℓ v := fun g i => hdeg (s g)⁻¹ g i
  obtain ⟨D, hD, hcov⟩ := A.cover hi hU hv hc
  apply index_of_hits _ z (P := ⋃ d ∈ D, piece sp v d)
  · have ha : ∀ d : G, {k : K | k • z ∈ piece sp v d}.Finite := by
      intro d
      exact finite_hits (v := v) (sp.comp (DistribSMul.toLinearMap ℝ V d)) z K
        (fun k i => hdeg k d i) hsmall
    apply (hD.biUnion (fun d _ => ha d)).subset
    intro k hk
    obtain ⟨d, hd, hh⟩ := mem_iUnion₂.mp hk
    exact mem_iUnion₂.mpr ⟨d, hd, hh⟩
  · intro k
    obtain ⟨h, hh, he⟩ := hcov _ (hz k)
    exact ⟨h, hh, by rwa [mul_smul]⟩

/-- An independent finite-index test. A single lifted orbit must have
finitely many types upstairs, and the original stabilizer must be finite.
There is no cone-cover assumption in this statement. -/
theorem Comparison.finite_index_of_types (A : Comparison sp s U C ℓ)
    (hU : IsOpen U) (z : W) (x : K → V)
    (hx : ∀ k, x k ∈ U) (hl : ∀ k, sp (x k) = k • z)
    (hstab : {k : K | k • z = z}.Finite)
    {I : Type*} [Finite I] (τ : K → I)
    (ht : ∀ k r, τ k = τ r → ∃ g : G, g • x r = x k) :
    ((compatible sp s).map s).FiniteIndex := by
  obtain ⟨D, _, hD, hd⟩ := (Set.toFinite (range τ)).exists_subset_finite_image_eq
    (show range τ ⊆ τ '' univ by simp)
  apply index_of_hits _ z (P := (fun r : K => r • z) '' D)
  · refine (hD.image (fun r : K => r • z)).preimage' (f := fun k : K => k • z) ?_
    rintro _ ⟨r, _, rfl⟩
    refine (hstab.image (fun k => r * k)).subset ?_
    intro k hk
    change k • z = r • z at hk
    exact ⟨r⁻¹ * k, show (r⁻¹ * k) • z = z by rw [mul_smul, hk, inv_smul_smul],
      mul_inv_cancel_left r k⟩
  · intro k
    obtain ⟨r, hr, he⟩ := show τ k ∈ τ '' D by rw [hd]; exact mem_range_self k
    obtain ⟨g, hg⟩ := ht k r he.symm
    have hh := A.overlap hU (hx r) (show g • x r ∈ U by rw [hg]; exact hx k)
    have hc : sp (g • x r) = s g • sp (x r) := hh _
    rw [hg, hl, hl] at hc
    exact ⟨s g, Subgroup.mem_map_of_mem s hh, r, hr,
      show r • z = ((s g)⁻¹ * k) • z by rw [mul_smul, hc, inv_smul_smul]⟩

/-- A finite-index subgroup admits a compatible group-theoretic lift.
In geometry the finite-type hypothesis comes from polarized finiteness.
This implication uses neither a polyhedral covering nor integrality of degrees. -/
theorem Comparison.lift_of_types (A : Comparison sp s U C ℓ)
    (hU : IsOpen U) (z : W) (x : K → V)
    (hx : ∀ k, x k ∈ U) (hl : ∀ k, sp (x k) = k • z)
    (hstab : {k : K | k • z = z}.Finite)
    {I : Type*} [Finite I] (τ : K → I)
    (ht : ∀ k r, τ k = τ r → ∃ g : G, g • x r = x k)
    (hinj : Function.Injective sp)
    (hk : ∀ g : G, s g = 1 → (∀ y : V, g • y = y) → g = 1) :
    ∃ H : Subgroup K, H.FiniteIndex ∧ ∃ j : H →* G, Function.Injective j ∧
      (∀ h : H, s (j h) = h) ∧ ∀ h : H, ∀ y : V, sp (j h • y) = (h : K) • sp y := by
  obtain ⟨e, he⟩ := compatible_equivalence hinj hk
  refine ⟨(compatible sp s).map s, A.finite_index_of_types hU z x hx hl hstab τ ht,
    (compatible sp s).subtype.comp e.symm.toMonoidHom,
    (compatible sp s).subtype_injective.comp e.symm.injective, ?_, ?_⟩
  · intro h
    change s (e.symm h) = h
    rw [← he, e.apply_symm_apply]
  · intro h y
    change sp ((e.symm h : G) • y) = (h : K) • sp y
    have heq : s (e.symm h) = h := by rw [← he, e.apply_symm_apply]
    exact (show sp ((e.symm h : G) • y) = s (e.symm h) • sp y from
      (e.symm h).property _).trans (by rw [heq])

end Specialization
end

/- Kernel dependencies of the main statements. -/
#print axioms Specialization.finite_dominators
#print axioms Specialization.Comparison.representatives
#print axioms Specialization.Comparison.finite_cosets
#print axioms Specialization.Comparison.overlap
#print axioms Specialization.Comparison.cover
#print axioms Specialization.finite_hits
#print axioms Specialization.Comparison.finite_index
#print axioms Specialization.Comparison.finite_index_of_types
#print axioms Specialization.Comparison.lift_of_types
