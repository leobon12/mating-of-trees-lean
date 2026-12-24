import MoT.S31B1D
import MoT.S35J3D

/-!
# Piece 31.B1, part E: two weldings with the same bead, up to a dilation; the jumps match (deterministic)

`Run`: the contour in a bead is the chord on a clock. `Link`: two clocks of one chord. `jump_match`: at related times the two forests have jumps of
the same size, with the same component.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B1

open MoT.For MoT.Sk28 MoT.S33J1 MoT.S29N3A

variable {γ : ℝ}

/-- The contour `y` in a bead runs through the chord `c` on the clock `θ`. -/
structure Run (y : ℝ≥0 → Sph) (c : Curve) (θ : ℝ≥0 → ℝ) : Prop where
  cont : Continuous θ
  mono : Monotone θ
  zero : θ 0 = 0
  one : ∃ v, θ v = 1
  strict : ∀ v w, v < w → 0 < θ v → θ v < 1 → θ v < θ w
  val : ∀ v, y v = c.run (θ v)
  start : c.start = pt 0
  finish : c.finish = pole

namespace Run
variable {y : ℝ≥0 → Sph} {c : Curve} {θ : ℝ≥0 → ℝ} (H : Run y c θ)
include H

theorem ne : c.start ≠ c.finish := by rw [H.start, H.finish]; exact OnePoint.coe_ne_infty _

theorem nonneg (v : ℝ≥0) : 0 ≤ θ v := by rw [← H.zero]; exact H.mono zero_le

theorem surj {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ∃ v, θ v = s := by
  obtain ⟨vE, h⟩ := H.one
  obtain ⟨v, -, hv⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ vE) H.cont.continuousOn (by rw [H.zero, h]; exact hs)
  exact ⟨v, hv⟩

theorem low {v : ℝ≥0} (h : θ v ≤ 0) : y v = pt 0 := by
  rw [H.val, le_antisymm h (H.nonneg v), ← H.start]; rfl

theorem high {v : ℝ≥0} (h : 1 ≤ θ v) : y v = pole := by
  rw [H.val, S29N1.run_ge h, ← H.finish]; rfl

theorem mem {v : ℝ≥0} (h0 : y v ≠ pt 0) (h1 : y v ≠ pole) : θ v ∈ Ioo (0 : ℝ) 1 :=
  ⟨not_le.1 fun h => h0 (H.low h), not_le.1 fun h => h1 (H.high h)⟩

theorem cont' : Continuous y := by
  rw [show y = fun v => c.run (θ v) from funext H.val]
  exact (N17_2Window.continuous_run _).comp H.cont

theorem lt_iff {v w : ℝ≥0} (hv : θ v ∈ Ioo (0 : ℝ) 1) : θ v < θ w ↔ v < w :=
  ⟨fun h => H.mono.reflect_lt h, fun h => H.strict v w h hv.1 hv.2⟩

/-- Between two times there is a time at which the contour is not at a mark. -/
theorem mark {v w : ℝ≥0} (hv : θ v ∈ Ioo (0 : ℝ) 1) (h : v < w) : ∃ q ∈ Ioo v w, y q ≠ pt 0 ∧ y q ≠ pole := by
  obtain ⟨w₀, k1, k2⟩ : ∃ w₀, v < w₀ ∧ w₀ < w := exists_between h
  obtain ⟨u, k3, k4⟩ : ∃ u, v < u ∧ ∀ q ∈ Icc v u, θ q < 1 := by
    have h1 : θ ⁻¹' Iio 1 ∈ 𝓝 v := (isOpen_Iio.preimage H.cont).mem_nhds hv.2
    obtain ⟨u, h2, h3⟩ := exists_Ico_subset_of_mem_nhds h1 ⟨v + 1, lt_add_one v⟩
    obtain ⟨u', h4, h5⟩ := exists_between h2
    exact ⟨u', h4, fun q hq => h3 ⟨hq.1, hq.2.trans_lt h5⟩⟩
  obtain ⟨w', hw1, hw2⟩ := exists_between (lt_min k1 k3)
  obtain ⟨w'', hv1, hv2⟩ := exists_between hw1
  by_contra! hc
  have hwu : w' < u := hw2.trans_le (min_le_right _ _)
  have hww : w' < w := (hw2.trans_le (min_le_left _ _)).trans k2
  have hm : ∀ q, v < q → q ≤ w' → θ q ∈ Ioo (0 : ℝ) 1 := fun q h1 h2 => ⟨hv.1.trans_le (H.mono h1.le), k4 q ⟨h1.le, h2.trans hwu.le⟩⟩
  have hvw : θ w'' < θ w' := H.strict _ _ hv2 (hm _ hv1 hv2.le).1 (hm _ hv1 hv2.le).2
  have hval : ∀ s ∈ Icc (θ w'') (θ w'), c.run s = pt 0 ∨ c.run s = pole := fun s hs => by
    obtain ⟨q, hq, rfl⟩ := intermediate_value_Icc hv2.le H.cont.continuousOn hs
    rw [← H.val q]
    by_cases h0 : y q = pt 0
    · exact .inl h0
    · exact .inr (hc q ⟨hv1.trans_le hq.1, hq.2.trans_lt hww⟩ h0)
  have hpre : IsPreconnected (c.run '' Icc (θ w'') (θ w')) := isPreconnected_Icc.image _ (N17_2Window.continuous_run _).continuousOn
  have hfin : (c.run '' Icc (θ w'') (θ w')).Finite := (toFinite ({pt 0, pole} : Set Sph)).subset (by
    rintro _ ⟨s, hs, rfl⟩; exact hval s hs)
  have hsub : (c.run '' Icc (θ w'') (θ w')).Subsingleton := by
    by_contra hc
    exact hpre.infinite_of_nontrivial (Set.not_subsingleton_iff.1 hc) hfin
  exact S29N1.no_pause' H.ne ⟨θ w'', Ioo_subset_Icc_self (hm _ hv1 hv2.le)⟩ ⟨θ w', Ioo_subset_Icc_self (hm _ (hv1.trans hv2) le_rfl)⟩ hvw fun z hz =>
    hsub ⟨z, hz, rfl⟩ ⟨_, ⟨le_rfl, hvw.le⟩, rfl⟩

end Run

/-- `R v w`: at the time `v` the first contour, at the time `w` the second contour are inside the bead at the same place of the chord. -/
structure Link (y₁ y₂ : ℝ≥0 → Sph) (D : Sph → Sph) (I₁ I₂ : Set ℝ≥0) (R : ℝ≥0 → ℝ≥0 → Prop) : Prop where
  dom : ∀ v ∈ I₁, ∃ v', R v v'
  cod : ∀ v' ∈ I₂, ∃ v, R v v'
  mem : ∀ v v', R v v' → v ∈ I₁ ∧ v' ∈ I₂
  lt : ∀ v v' w w', R v v' → R w w' → (v < w ↔ v' < w')
  val : ∀ v v', R v v' → y₂ v' = D (y₁ v)

theorem exists_link {y₁ y₂ : ℝ≥0 → Sph} {c : Curve} {θ₁ θ₂ : ℝ≥0 → ℝ} {a : ℝ≥0} (ha : 0 < a) (H₁ : Run y₁ c θ₁) (H₂ : Run y₂ (c.map (dilation a)) θ₂) :
    ∃ R, Link y₁ y₂ (dilation a) (θ₁ ⁻¹' Ioo 0 1) (θ₂ ⁻¹' Ioo 0 1) R := by
  have hD := S35J3.dcont ha
  have hi := S35J3.dinj ha
  obtain ⟨ρ, hρ⟩ := S29N1.two_clocks (q₁ := dilation a ∘ c.run) (q₂ := (c.map (dilation a)).run)
    (hD.comp (N17_2Window.continuous_run _)).continuousOn (N17_2Window.continuous_run _).continuousOn
    (fun s s' hss hc => S29N1.no_pause' H₁.ne s s' hss fun z hz => hi (hc z hz)) (fun s s' hss hc => S29N1.no_pause' H₂.ne s s' hss hc)
    (by rw [N42_1Fin.ofFun_run]; rfl)
  have hρ0 : ρ 0 = 0 := OrderIso.map_bot ρ
  have hρ1 : ρ 1 = 1 := OrderIso.map_top ρ
  have hin : ∀ s : unitInterval, (ρ s : ℝ) ∈ Ioo (0 : ℝ) 1 ↔ (s : ℝ) ∈ Ioo (0 : ℝ) 1 := fun s => by
    have h1 : (0 : ℝ) < ρ s ↔ (0 : ℝ) < s := by
      have := ρ.lt_iff_lt (x := 0) (y := s); rw [hρ0] at this; exact this
    have h2 : (ρ s : ℝ) < 1 ↔ (s : ℝ) < 1 := by
      have := ρ.lt_iff_lt (x := s) (y := 1); rw [hρ1] at this; exact this
    exact and_congr h1 h2
  refine ⟨fun v v' => θ₁ v ∈ Ioo (0 : ℝ) 1 ∧ ∃ s : unitInterval, (s : ℝ) = θ₁ v ∧ (ρ s : ℝ) = θ₂ v', fun v hv => ?_, fun v' hv' => ?_, ?_, ?_, ?_⟩
  · obtain ⟨v', h⟩ := H₂.surj (ρ ⟨θ₁ v, Ioo_subset_Icc_self hv⟩).2
    exact ⟨v', hv, _, rfl, h.symm⟩
  · obtain ⟨v, h⟩ := H₁.surj (ρ.symm ⟨θ₂ v', Ioo_subset_Icc_self hv'⟩).2
    have h2 : (ρ (ρ.symm ⟨θ₂ v', Ioo_subset_Icc_self hv'⟩) : ℝ) = θ₂ v' := by rw [ρ.apply_symm_apply]
    have h4 := (hin (ρ.symm ⟨θ₂ v', Ioo_subset_Icc_self hv'⟩)).1 (by rw [h2]; exact hv')
    exact ⟨v, by rw [h]; exact h4, _, h.symm, h2⟩
  · rintro v v' ⟨h1, s, h2, h3⟩
    exact ⟨h1, by show θ₂ v' ∈ Ioo (0 : ℝ) 1; rw [← h3]; exact (hin s).2 (h2 ▸ h1)⟩
  · rintro v v' w w' ⟨h1, s, h2, h3⟩ ⟨h4, t, h5, h6⟩
    rw [← H₁.lt_iff h1, ← H₂.lt_iff (h3 ▸ (hin s).2 (h2 ▸ h1)), ← h2, ← h3, ← h5, ← h6]
    exact (ρ.lt_iff_lt (x := s) (y := t)).symm
  · rintro v v' ⟨h1, s, h2, h3⟩
    rw [H₂.val, H₁.val, ← h2, ← h3]; exact (hρ s).symm

/-- The order of the marks in the two pictures. -/
theorem Link.sees {y₁ y₂ : ℝ≥0 → Sph} {D : Sph → Sph} {I₁ I₂ : Set ℝ≥0} {R : ℝ≥0 → ℝ≥0 → Prop} (L : Link y₁ y₂ D I₁ I₂ R) (E : Sph ≃ₜ Sph)
    (hE : ⇑E = D) (h0 : D (pt 0) = pt 0) (h1 : D pole = pole) (hI₁ : ∀ v, y₁ v ≠ pt 0 → y₁ v ≠ pole → v ∈ I₁)
    (hI₂ : ∀ v, y₂ v ≠ pt 0 → y₂ v ≠ pole → v ∈ I₂) (U : Region) {w w' : ℝ≥0} (hw : R w w') : Sees y₁ U w ↔ Sees y₂ (D '' U) w' := by
  have hi : Function.Injective D := hE ▸ E.injective
  have hf : D '' frontier U = frontier (D '' U) := by rw [← hE]; exact E.image_frontier U
  have n0 : ∀ q, D q ≠ pt 0 ↔ q ≠ pt 0 := fun q => not_congr ⟨fun h => hi (h.trans h0.symm), fun h => h ▸ h0⟩
  have n1 : ∀ q, D q ≠ pole ↔ q ≠ pole := fun q => not_congr ⟨fun h => hi (h.trans h1.symm), fun h => h ▸ h1⟩
  have eq : ∀ v v' u u', R v v' → R u u' → v = u → v' = u' := fun v v' u u' h h' e => by
    subst e
    exact le_antisymm (not_lt.1 fun h2 => lt_irrefl _ ((L.lt _ _ _ _ h' h).2 h2)) (not_lt.1 fun h2 => lt_irrefl _ ((L.lt _ _ _ _ h h').2 h2))
  have eq' : ∀ v v' u u', R v v' → R u u' → v' = u' → v = u := fun v v' u u' h h' e => by
    subst e
    exact le_antisymm (not_lt.1 fun h2 => lt_irrefl _ ((L.lt _ _ _ _ h' h).1 h2)) (not_lt.1 fun h2 => lt_irrefl _ ((L.lt _ _ _ _ h h').1 h2))
  constructor
  · rintro ⟨q, h2, h3, h4, h5, h6⟩
    obtain ⟨q', hq⟩ := L.dom q (hI₁ q h4 h5)
    have e := L.val q q' hq
    refine ⟨q', (L.lt _ _ _ _ hq hw).1 h2, by rw [e, ← hf]; exact mem_image_of_mem _ h3, by rwa [e, n0], by rwa [e, n1], fun p' hp => ?_⟩
    obtain ⟨p, hp'⟩ := L.cod p' (hI₂ p' (by rwa [hp, e, n0]) (by rwa [hp, e, n1]))
    exact eq _ _ _ _ hp' hq (h6 p (hi (by rw [← L.val _ _ hp', hp, e])))
  · rintro ⟨q', h2, h3, h4, h5, h6⟩
    obtain ⟨q, hq⟩ := L.cod q' (hI₂ q' h4 h5)
    have e := L.val q q' hq
    rw [e] at h3 h4 h5
    refine ⟨q, (L.lt _ _ _ _ hq hw).2 h2, by rw [← hf] at h3; exact (hi.mem_set_image).1 h3, (n0 _).1 h4, (n1 _).1 h5, fun p hp => ?_⟩
    obtain ⟨p', hp'⟩ := L.dom p (hI₁ p (by rw [hp]; exact (n0 _).1 h4) (by rw [hp]; exact (n1 _).1 h5))
    exact eq' _ _ _ _ hp' hq (h6 p' (by rw [L.val _ _ hp', hp, e]))

/-! ## The jumps -/

variable {m₁ m₂ : RawChain (Dec hWin 1)} {F₁ F₂ : (s : Side) → Forest γ s} {φ₁ φ₂ : Side → Pos → Pos} {k₁ k₂ : ℕ} {v : ℝ≥0} {s s' : Side} {U : Region}

/-- A jump during the time of the bead `k` belongs to the bead `k`. -/
theorem jump_bead {m : RawChain (Dec hWin 1)} {F : (s : Side) → Forest γ s} {φ : Side → Pos → Pos} {k j : ℕ} {G : SphereMap} (W : Welding γ m F φ)
    (hF : Fair F) {c c' : Curve} {θ θ' : ℝ≥0 → ℝ} (H : Run (spot γ F φ k) c θ) (H' : Run (spot γ F φ j) c' θ') (hv : θ v ∈ Ioo (0 : ℝ) 1)
    (J : Jm γ m F φ s v j U G) : j = k := by
  have h1 : θ ⁻¹' Ioo 0 1 ∈ 𝓝 v := (isOpen_Ioo.preimage H.cont).mem_nhds hv
  obtain ⟨T, h2, h3⟩ := exists_Ico_subset_of_mem_nhds h1 ⟨v + 1, lt_add_one v⟩
  obtain ⟨u, hu, -, -, h4, h5, h6⟩ := good_height W hF J h2 J.jump
  have hu' : u ∈ Icc 0 (Lev.jump (F s).path v) := ⟨hu.1.le, hu.2.le⟩
  rw [← J.spot hu'] at h5 h6
  set t := Lev.circleTime (F s).path v u with ht
  have htv : v ≤ t := (pass (hF.core s) J.jump hu').le
  have h7 : {q | spot γ F φ j q ≠ pt 0 ∧ spot γ F φ j q ≠ pole} ∈ 𝓝 t :=
    ((isOpen_ne.preimage H'.cont').inter (isOpen_ne.preimage H'.cont')).mem_nhds ⟨h5, h6⟩
  obtain ⟨T', h8, h9⟩ := exists_Ico_subset_of_mem_nhds h7 ⟨t + 1, lt_add_one t⟩
  obtain ⟨q, hq, q0, q1⟩ := H.mark (h3 ⟨htv, h4⟩) h8
  obtain ⟨p0, p1⟩ := h9 ⟨hq.1.le, hq.2⟩
  have e1 := (site_bead W q0 q1).1
  have e2 := (site_bead W p0 p1).1
  exact (beadPt_inj (e2.symm.trans e1) p0 p1).1

theorem half_image {V : Region} (hV : V ⊆ half) : pt '' (pt ⁻¹' V) = V :=
  image_preimage_eq_of_subset (hV.trans (by rintro _ ⟨z, -, rfl⟩; exact ⟨z, rfl⟩))

theorem half_pre {V : Region} (hV : V ⊆ half) : pt ⁻¹' V ⊆ IGBlueprint.H := fun z hz => by
  obtain ⟨w, hw, e⟩ := hV hz
  exact OnePoint.coe_injective e ▸ hw

theorem conf_ext {G : SphereMap} {V : Region} (h : Extended G half V) (hV : V ⊆ half) : Conf (localCoord G) hWin hWin :=
  S35J3.conf_chart (U := pt ⁻¹' V) (by rwa [half_image hV]) (half_pre hV)

/-- A bead `k₁` of a welding and a bead `k₂` of another one with the same decorated disk, `z ↦ a z` being the change of the chart. At times related
by `R` the two contours are at the same place. -/
structure Twin (γ : ℝ) (m₁ : RawChain (Dec hWin 1)) (F₁ : (s : Side) → Forest γ s) (φ₁ : Side → Pos → Pos) (k₁ : ℕ)
    (m₂ : RawChain (Dec hWin 1)) (F₂ : (s : Side) → Forest γ s) (φ₂ : Side → Pos → Pos) (k₂ : ℕ) (a : ℝ≥0) (h₁ h₂ : HField) (c₁ c₂ : Curve)
    (θ₁ θ₂ : ℝ≥0 → ℝ) (R : ℝ≥0 → ℝ≥0 → Prop) : Prop where
  pos : 0 < a
  weld₁ : Welding γ m₁ F₁ φ₁
  weld₂ : Welding γ m₂ F₂ φ₂
  fair₁ : Fair F₁
  fair₂ : Fair F₂
  bead₁ : ∃ l c, m₁ k₁ = some (l, h₁, c) ∧ c 0 = c₁
  bead₂ : ∃ l c, m₂ k₂ = some (l, h₂, c) ∧ c 0 = c₂
  field : h₂ = chg γ hWin (mulChart ((a⁻¹ : ℝ≥0) : ℝ)) h₁
  chord : c₂ = c₁.map (dilation a)
  runs₁ : ∀ j, (m₁ j).isSome → ∃ c θ, Run (spot γ F₁ φ₁ j) c θ
  runs₂ : ∀ j, (m₂ j).isSome → ∃ c θ, Run (spot γ F₂ φ₂ j) c θ
  run₁ : Run (spot γ F₁ φ₁ k₁) c₁ θ₁
  run₂ : Run (spot γ F₂ φ₂ k₂) c₂ θ₂
  link : Link (spot γ F₁ φ₁ k₁) (spot γ F₂ φ₂ k₂) (dilation a) (θ₁ ⁻¹' Ioo 0 1) (θ₂ ⁻¹' Ioo 0 1) R

variable {a : ℝ≥0} {h₁ h₂ : HField} {c₁ c₂ : Curve} {θ₁ θ₂ : ℝ≥0 → ℝ} {R : ℝ≥0 → ℝ≥0 → Prop}

theorem Link.symm {y₁ y₂ : ℝ≥0 → Sph} {I₁ I₂ : Set ℝ≥0} (ha : 0 < a) (L : Link y₁ y₂ (dilation a) I₁ I₂ R) :
    Link y₂ y₁ (dilation (a⁻¹ : ℝ≥0)) I₂ I₁ fun v w => R w v :=
  ⟨L.cod, L.dom, fun v v' h => (L.mem _ _ h).symm, fun _ _ _ _ h h' => (L.lt _ _ _ _ h h').symm, fun v v' h => by
    rw [L.val _ _ h, S35J3.dil_dil ha]⟩

theorem Twin.symm (T : Twin γ m₁ F₁ φ₁ k₁ m₂ F₂ φ₂ k₂ a h₁ h₂ c₁ c₂ θ₁ θ₂ R) :
    Twin γ m₂ F₂ φ₂ k₂ m₁ F₁ φ₁ k₁ a⁻¹ h₂ h₁ c₂ c₁ θ₂ θ₁ fun v w => R w v where
  pos := inv_pos.2 T.pos
  weld₁ := T.weld₂
  weld₂ := T.weld₁
  fair₁ := T.fair₂
  fair₂ := T.fair₁
  bead₁ := T.bead₂
  bead₂ := T.bead₁
  field := by
    have ha : (0 : ℝ) < a := T.pos
    rw [T.field, inv_inv, chg_comp γ (V := hWin) (conf_mul_half (NNReal.coe_pos.2 (inv_pos.2 T.pos))) (conf_mul_half ha)]
    have e : mulChart (((a⁻¹ : ℝ≥0) : ℝ) : ℂ) ∘ mulChart ((a : ℝ) : ℂ) = id := by
      funext z
      have : ((a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
      simp only [mulChart, Function.comp_apply, id, NNReal.coe_inv, Complex.ofReal_inv]
      rw [inv_mul_cancel_left₀ this]
    rw [e, chg_id]
  chord := by rw [T.chord, S35J3.map_back T.pos]
  runs₁ := T.runs₂
  runs₂ := T.runs₁
  run₁ := T.run₂
  run₂ := T.run₁
  link := T.link.symm T.pos

/-- The perimeter does not see the chart. -/
theorem size_match (T : Twin γ m₁ F₁ φ₁ k₁ m₂ F₂ φ₂ k₂ a h₁ h₂ c₁ c₂ θ₁ θ₂ R) {G G' : SphereMap} {v' : ℝ≥0}
    (J : Jm γ m₁ F₁ φ₁ s v k₁ U G) (J' : Jm γ m₂ F₂ φ₂ s' v' k₂ (dilation a '' U) G') :
    Extended (dilation (a⁻¹ : ℝ≥0) ∘ G') half U ∧ ((F₂ s').disk v').rep = chg γ hWin (localCoord (dilation (a⁻¹ : ℝ≥0) ∘ G')) h₁ ∧
      ((F₁ s).disk v).rep = chg γ hWin (localCoord G) h₁ ∧ Lev.jump (F₂ s').path v' = Lev.jump (F₁ s).path v := by
  have ha := T.pos
  obtain ⟨l, h, c, e, -, r1⟩ := J.bead
  obtain ⟨l₁, d₁, hm₁, -⟩ := T.bead₁
  rw [hm₁] at e
  obtain rfl : h₁ = h := congrArg (fun p => p.2.1) (Option.some.inj e)
  obtain ⟨l', h', c', e', -, r2⟩ := J'.bead
  obtain ⟨l₂, d₂, hm₂, -⟩ := T.bead₂
  rw [hm₂] at e'
  obtain rfl : h₂ = h' := congrArg (fun p => p.2.1) (Option.some.inj e')
  have x1 : Extended (dilation (a⁻¹ : ℝ≥0) ∘ G') half U := by
    have := S35J3.ext_post (inv_pos.2 ha) J'.chart
    rwa [S35J3.dil_sc ha] at this
  have hU := J.sub
  have r3 : ((F₂ s').disk v').rep = chg γ hWin (localCoord (dilation (a⁻¹ : ℝ≥0) ∘ G')) h₁ := by
    rw [r2, T.field, chg_comp γ (V := hWin) (conf_mul_half (NNReal.coe_pos.2 (inv_pos.2 ha))) (conf_ext J'.chart J'.sub)]
    refine S29N0.chg_congr γ (fun z hz => ?_) h₁
    obtain ⟨w, -, hw⟩ := J'.sub (J'.chart.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
    show ((((a⁻¹ : ℝ≥0) : ℝ) : ℂ)) * value (G' (pt z)) = value (dilation _ (G' (pt z)))
    rw [← hw]; rfl
  refine ⟨x1, r3, r1, ?_⟩
  rw [← T.fair₂.per s' v' J'.jump, ← T.fair₁.per s v J.jump, r3, r1]
  have hx := half_image hU
  exact S35J3.perim_chart (U := pt ⁻¹' U) (by rw [hx]; exact J.chart) (by rw [hx]; exact x1) (half_pre hU) (r1 ▸ T.fair₁.nice s v J.jump)

/-- **The jumps match.** -/
theorem jump_match (T : Twin γ m₁ F₁ φ₁ k₁ m₂ F₂ φ₂ k₂ a h₁ h₂ c₁ c₂ θ₁ θ₂ R) (hj : v ∈ Lev.jumps (F₁ s).path) (hv : θ₁ v ∈ Ioo (0 : ℝ) 1) :
    ∃ s' v' U G G', Jm γ m₁ F₁ φ₁ s v k₁ U G ∧ Jm γ m₂ F₂ φ₂ s' v' k₂ (dilation a '' U) G' ∧ R v v' := by
  have ha := T.pos
  have L := T.link
  obtain ⟨j, U, G, J⟩ := exists_jm T.weld₁ T.fair₁ hj
  obtain ⟨c', θ', H'⟩ := T.runs₁ j (by obtain ⟨l, h, c, e, -⟩ := J.bead; rw [e]; rfl)
  obtain rfl := jump_bead T.weld₁ T.fair₁ T.run₁ H' hv J
  obtain ⟨l, h, c, e, hU, -⟩ := id J.bead
  obtain ⟨l₁, d₁, hm₁, hd₁⟩ := T.bead₁
  rw [hm₁] at e
  obtain rfl : d₁ = c := congrArg (fun p => p.2.2) (Option.some.inj e)
  obtain ⟨l₂, d₂, hm₂, hd₂⟩ := T.bead₂
  have hU' : IsComp (half \ (d₂ 0).trace) (dilation a '' U) := by
    rw [hd₂, T.chord, ← hd₁]
    exact S35J3.off_trace ha (d₁ 0) ▸ S35J3.comp_dlS ha hU
  obtain ⟨s', v', G', J'⟩ := exists_of_comp T.weld₂ T.fair₂ hm₂ hU'
  obtain ⟨v'', hR⟩ := L.dom v hv
  refine ⟨s', v', U, G, G', J, J', ?_⟩
  have key : ∀ w w', R w w' → (v < w ↔ v' < w') := fun w w' hw => by
    rw [← sees_iff T.weld₁ T.fair₁ J w, ← sees_iff T.weld₂ T.fair₂ J' w']
    exact L.sees (N14_2.dilationHomeo (NNReal.coe_pos.2 ha)) rfl (S35J3.dil_zero _) rfl (fun v h0 h1 => T.run₁.mem h0 h1)
      (fun v h0 h1 => T.run₂.mem h0 h1) U hw
  have h1 : v'' ≤ v' := not_lt.1 fun h => lt_irrefl _ ((key _ _ hR).2 h)
  rcases h1.eq_or_lt with h2 | h2
  · exact h2 ▸ hR
  · exfalso
    have h3 : θ₂ ⁻¹' Ioo 0 1 ∈ 𝓝 v'' := (isOpen_Ioo.preimage T.run₂.cont).mem_nhds (L.mem _ _ hR).2
    obtain ⟨T, h4, h5⟩ := exists_Ico_subset_of_mem_nhds h3 ⟨v'' + 1, lt_add_one v''⟩
    obtain ⟨w', h6, h7⟩ := exists_between (lt_min h4 h2)
    obtain ⟨w, hw⟩ := L.cod w' (h5 ⟨h6.le, h7.trans_le (min_le_left _ _)⟩)
    exact lt_asymm (h7.trans_le (min_le_right _ _)) ((key _ _ hw).1 ((L.lt _ _ _ _ hR hw).2 h6))

end MoT.S31B1
