import MoT.S34J1G

/-!
# Pieces 34.J1 and 35.S3b, part H: the clock after a cut

`Tame γ x N T`: what is used of one sample. `N` is the quantum natural clock, `T` its inverse, every disk of the chord has a bubble with a
`Nice` length. `Tame.clock`, `Tame.cut`: the disks which survive the cut at `T u` are the disks of the new chord, with the same perimeter, so the
counts subtract; hence the new clock is `N (T u + t) - u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S34J1

open MoT.Zip MoT.S29N0

variable {γ : ℝ}

/-- One good sample. -/
structure Tame (γ : ℝ) (x : HField × Curve) (N T : ℝ≥0 → ℝ≥0) : Prop where
  chord : ∃ a, Drives a x.2
  mono : StrictMono N
  zero : N 0 = 0
  left : ∀ u, N (T u) = u
  right : ∀ t, T (N t) = t
  clock : natClock γ x = N
  qnt : qnt γ x = T
  lim : ∀ t, Tendsto (clockApp γ x t) (𝓝[>] 0) (𝓝 (N t : ℝ))
  bubble : ∀ U, IsComp (IGBlueprint.H \ range (capOf x.2).η) U → ∃ e b, IsBubble (capOf x.2) e U b
  nice : ∀ e U b, IsBubble (capOf x.2) e U b → Nice γ (bubbleField γ x.1 b)

theorem invR_of {N T : ℝ≥0 → ℝ≥0} (hN : StrictMono N) (h : ∀ u, N (T u) = u) (u : ℝ≥0) : Lev.invR N u = T u := by
  have hs : {t | u < N t} = Ioi (T u) := by
    ext t
    show u < N t ↔ T u < t
    conv_lhs => rw [← h u]
    exact hN.lt_iff_lt
  unfold Lev.invR
  rw [hs]
  exact csInf_Ioi

/-- A disk with a sweep is disconnected at a positive time. -/
theorem bubble_closes {a : Stage} {e : Side} {U : Set ℂ} {b : Sweep} (hb : IsBubble a e U b) :
    0 < closeCap a U ∧ ∃ t, IsComp (IGBlueprint.H \ a.track t) U := by
  have h0 : 0 < closeCap a U := by
    obtain ⟨r, hr, -⟩ := EReal.lt_iff_exists_real_btwn.1 hb.op_lt
    obtain ⟨x, hx⟩ : ∃ x, along e x = r := ⟨-e.sign * r, by unfold along; cases e <;> simp [Side.sign]⟩
    obtain ⟨y, hy⟩ : ∃ y, along e y = r + 1 := ⟨-e.sign * (r + 1), by unfold along; cases e <;> simp [Side.sign]⟩
    have hx' : b.op < (along e x : ℝ) := by rw [hx]; exact hr
    have hlt : along e x < along e y := by rw [hx, hy]; linarith
    have hy' : b.op < (along e y : ℝ) := hx'.trans (EReal.coe_lt_coe_iff.2 hlt)
    exact (zero_le.trans_lt (hb.mono x y hx' hlt)).trans_le (hb.last.1 ⟨y, hy', rfl⟩)
  refine ⟨h0, ?_⟩
  by_contra hne
  have : {t | IsComp (IGBlueprint.H \ a.track t) U} = ∅ := eq_empty_of_forall_notMem fun t ht => hne ⟨t, ht⟩
  unfold closeCap at h0
  rw [this, NNReal.sInf_empty] at h0
  exact lt_irrefl _ h0

section Cut
variable {x : HField × Curve} {N T : ℝ≥0 → ℝ≥0} {s : ℝ≥0}

/-- The disks counted at the capacity time `t`. -/
def counted (γ : ℝ) (x : HField × Curve) (t : ℝ≥0) (ε : ℝ) : Set (Set ℂ) :=
  {U | IsComp (IGBlueprint.H \ range (capOf x.2).η) U ∧ closeCap (capOf x.2) U ≤ t ∧ ε < compPerim γ x.1 U}

theorem cutCount_eq (t : ℝ≥0) (ε : ℝ) : cutCount γ x t ε = (counted γ x t ε).ncard := rfl

theorem Tame.finite (A : Tame γ x N T) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) : (counted γ x t ε).Finite := by
  rcases eq_zero_or_pos (N t) with h0 | h0
  · have ht : t = 0 := A.mono.injective (h0.trans A.zero.symm)
    subst ht
    have : counted γ x 0 ε = ∅ := eq_empty_of_forall_notMem fun U hU => by
      obtain ⟨e, b, hb⟩ := A.bubble U hU.1
      exact (bubble_closes hb).1.not_ge hU.2.1
    rw [this]; exact finite_empty
  · by_contra hinf
    have h1 : ∀ᶠ ε' in 𝓝[>] (0 : ℝ), clockApp γ x t ε' = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hε] with ε' hε'
      have hsub : counted γ x t ε ⊆ counted γ x t ε' := fun U hU => ⟨hU.1, hU.2.1, hε'.2.trans hU.2.2⟩
      have : cutCount γ x t ε' = 0 := by
        rw [cutCount_eq]; exact Set.Infinite.ncard fun hf => hinf (hf.subset hsub)
      unfold clockApp
      rw [this]; simp
    have h2 := tendsto_nhds_unique (A.lim t) (tendsto_const_nhds.congr' (h1.mono fun _ h => h.symm))
    exact h0.ne' (by exact_mod_cast h2)

/-- The disks of the new chord are the surviving disks of the old one. -/
theorem Tame.survive (A : Tame γ x N T) (s : ℝ≥0) {U : Set ℂ} (hU : IsComp (IGBlueprint.H \ range (capOf (cutAt γ x s).2).η) U) :
    IsComp (IGBlueprint.H \ range (capOf x.2).η) ((capOf x.2).unzip s '' U) ∧
      closeCap (capOf x.2) ((capOf x.2).unzip s '' U) = s + closeCap (capOf (cutAt γ x s).2) U ∧
      s < closeCap (capOf x.2) ((capOf x.2).unzip s '' U) ∧
      compPerim γ (cutAt γ x s).1 U = compPerim γ x.1 ((capOf x.2).unzip s '' U) := by
  have ha := capOf_spec A.chord
  have hcc := cut_cut γ (x := x) A.chord s 0
  have hη : (capOf (cutAt γ x s).2).η = (tail (capOf x.2) s).η := hcc.2.1.1
  have hUH : U ⊆ IGBlueprint.H := fun z hz => (comp_sub hU hz).1
  have hUt : IsComp (IGBlueprint.H \ range (tail (capOf x.2) s).η) U := by rwa [← hη]
  have hV := ((continuation ha s).2.2.2.2.2.2 U hUH).1 hUt
  obtain ⟨e, b, hb⟩ := A.bubble _ hV
  obtain ⟨h0, hcl⟩ := bubble_closes hb
  have hrest : (capOf x.2).unzip s '' U ⊆ rest (capOf x.2) s := by
    rintro _ ⟨z, hz, rfl⟩
    exact (chart ha s).1.2.1.mapsTo (hUH hz)
  obtain ⟨U₁, hU₁, -, he, hU₂⟩ := (closing ha hV).2.2 s hrest
  have hinj := (chart ha s).1.1.inj
  obtain rfl : U₁ = U := by
    refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨w, hw, hw'⟩ : (capOf x.2).unzip s z ∈ (capOf x.2).unzip s '' U := he ▸ mem_image_of_mem _ hz
      rwa [← hinj (hUH hw) (hU₁ hz) hw']
    · obtain ⟨w, hw, hw'⟩ : (capOf x.2).unzip s z ∈ (capOf x.2).unzip s '' U₁ := he.symm ▸ mem_image_of_mem _ hz
      rwa [← hinj (hU₁ hw) (hUH hz) hw']
  have hcap : closeCap (capOf (cutAt γ x s).2) U₁ = closeCap (tail (capOf x.2) s) U₁ := by
    unfold closeCap Stage.track; rw [hη]
  refine ⟨hV, by rw [hcap]; exact (hU₂ hcl).2, ((closing ha hV).2.1 hcl s).1 hrest, ?_⟩
  exact perim_cut (h := x.1) A.chord s hU (chart_local hb.chart).1 (A.nice e _ b hb)

/-- Every surviving disk is obtained. -/
theorem Tame.onto (A : Tame γ x N T) (s : ℝ≥0) {V : Set ℂ} (hV : IsComp (IGBlueprint.H \ range (capOf x.2).η) V) (hs : s < closeCap (capOf x.2) V) :
    ∃ U, IsComp (IGBlueprint.H \ range (capOf (cutAt γ x s).2).η) U ∧ (capOf x.2).unzip s '' U = V := by
  have ha := capOf_spec A.chord
  obtain ⟨e, b, hb⟩ := A.bubble _ hV
  obtain ⟨h0, hcl⟩ := bubble_closes hb
  obtain ⟨U, -, hU, he, -⟩ := (closing ha hV).2.2 s (((closing ha hV).2.1 hcl s).2 hs)
  exact ⟨U, by rwa [(cut_cut γ (x := x) A.chord s 0).2.1.1], he⟩

theorem Tame.count (A : Tame γ x N T) (s t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    cutCount γ x (s + t) ε = cutCount γ x s ε + cutCount γ (cutAt γ x s) t ε := by
  have ha := capOf_spec A.chord
  have hsub : counted γ x s ε ⊆ counted γ x (s + t) ε := fun U hU => ⟨hU.1, hU.2.1.trans le_self_add, hU.2.2⟩
  have him : (fun U => (capOf x.2).unzip s '' U) '' counted γ (cutAt γ x s) t ε = counted γ x (s + t) ε \ counted γ x s ε := by
    ext V
    constructor
    · rintro ⟨U, ⟨h1, h2, h3⟩, rfl⟩
      obtain ⟨k1, k2, k3, k4⟩ := A.survive s h1
      exact ⟨⟨k1, by rw [k2]; exact add_le_add_right h2 s, by rw [← k4]; exact h3⟩, fun h => k3.not_ge h.2.1⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      have hs : s < closeCap (capOf x.2) V := not_le.1 fun h => h4 ⟨h1, h, h3⟩
      obtain ⟨U, hU, rfl⟩ := A.onto s h1 hs
      obtain ⟨k1, k2, k3, k4⟩ := A.survive s hU
      rw [k2] at h2
      exact ⟨U, ⟨hU, le_of_add_le_add_left h2, by rw [k4]; exact h3⟩, rfl⟩
  have hinj : InjOn (fun U => (capOf x.2).unzip s '' U) (counted γ (cutAt γ x s) t ε) := fun U hU V hV he => by
    have h1 : U ⊆ IGBlueprint.H := fun z hz => (comp_sub hU.1 hz).1
    have h2 : V ⊆ IGBlueprint.H := fun z hz => (comp_sub hV.1 hz).1
    exact ((chart ha s).1.1.inj.image_eq_image_iff h1 h2).1 he
  rw [cutCount_eq, cutCount_eq, cutCount_eq, ← hinj.ncard_image, him, add_comm (counted γ x s ε).ncard]
  exact (ncard_sdiff_add_ncard_of_subset hsub (A.finite _ hε)).symm

/-- **The clock after a cut.** -/
theorem Tame.after (A : Tame γ x N T) (s t : ℝ≥0) : N (s + t) = N s + natClock γ (cutAt γ x s) t := by
  have h1 : Tendsto (clockApp γ (cutAt γ x s) t) (𝓝[>] 0) (𝓝 ((N (s + t) : ℝ) - N s)) := by
    refine ((A.lim (s + t)).sub (A.lim s)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    unfold clockApp
    rw [A.count s t hε]; push_cast; ring
  unfold natClock
  rw [h1.limUnder_eq]
  have h2 : N s ≤ N (s + t) := A.mono.monotone le_self_add
  have h3 : ((N (s + t) : ℝ) - N s) = ((N (s + t) - N s : ℝ≥0) : ℝ) := (NNReal.coe_sub h2).symm
  rw [h3, Real.toNNReal_coe, add_tsub_cancel_of_le h2]

/-- **34.J1 on one sample.** -/
theorem Tame.cut (A : Tame γ x N T) (u : ℝ≥0) : let x' := cutNat γ x u
    let g := (capOf x.2).unzip (Zip.qnt γ x u)
    ((∀ t, natClock γ x (Zip.qnt γ x u + t) = u + natClock γ x' t) ∧ ∀ v, cutNat γ x' v = cutNat γ x (u + v)) ∧
    (∀ U', IsComp (IGBlueprint.H \ range (capOf x'.2).η) U' → IsComp (IGBlueprint.H \ range (capOf x.2).η) (g '' U') ∧
      closeNat γ x (g '' U') = u + closeNat γ x' U') ∧
    ∀ U, IsComp (IGBlueprint.H \ range (capOf x.2).η) U → u < closeNat γ x U →
      ∃ U', IsComp (IGBlueprint.H \ range (capOf x'.2).η) U' ∧ g '' U' = U := by
  intro x' g
  have hx' : x' = cutAt γ x (T u) := by show cutAt γ x (Zip.qnt γ x u) = _; rw [A.qnt]
  have hg : g = (capOf x.2).unzip (T u) := by show (capOf x.2).unzip (Zip.qnt γ x u) = _; rw [A.qnt]
  have hc : ∀ t, N (T u + t) = u + natClock γ x' t := fun t => by rw [hx', A.after, A.left]
  rw [A.qnt, A.clock]
  refine ⟨⟨hc, fun v => ?_⟩, fun U' hU' => ?_, fun U hU hlt => ?_⟩
  · have hT : StrictMono T := fun p q h => by
      by_contra hne
      have := A.mono.monotone (not_lt.1 hne)
      rw [A.left, A.left] at this
      exact h.not_ge this
    have hle : T u ≤ T (u + v) := hT.monotone le_self_add
    have hm : StrictMono (natClock γ x') := fun p q h => by
      have := A.mono (add_lt_add_right h (T u))
      rw [hc, hc] at this
      exact lt_of_add_lt_add_left this
    have hq : Zip.qnt γ x' v = T (u + v) - T u := by
      refine invR_of (T := fun v => T (u + v) - T u) hm (fun w => ?_) v
      have h1 : T u ≤ T (u + w) := hT.monotone le_self_add
      have h2 := hc (T (u + w) - T u)
      rw [add_tsub_cancel_of_le h1, A.left] at h2
      exact (add_left_cancel h2).symm
    show cutAt γ x' (Zip.qnt γ x' v) = cutAt γ x (Zip.qnt γ x (u + v))
    rw [hq, A.qnt, hx', (cut_cut γ (x := x) A.chord (T u) _).2.2, add_tsub_cancel_of_le hle]
  · rw [hx'] at hU'
    obtain ⟨k1, k2, -, -⟩ := A.survive (T u) hU'
    rw [hg]
    refine ⟨k1, ?_⟩
    unfold closeNat
    rw [k2, A.clock, hc, hx']
  · unfold closeNat at hlt
    rw [A.clock] at hlt
    have hs : T u < closeCap (capOf x.2) U := by
      by_contra hne
      have := A.mono.monotone (not_lt.1 hne)
      rw [A.left] at this
      exact hlt.not_ge this
    obtain ⟨U', h1, h2⟩ := A.onto (T u) hU hs
    exact ⟨U', by rw [hx']; exact h1, by rw [hg]; exact h2⟩

end Cut

end MoT.S34J1
