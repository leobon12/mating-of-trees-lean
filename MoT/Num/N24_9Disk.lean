import MoT.Num.N24_9Exit
import MoT.Num.N24_9Turns

/-!
# 24.9: the arms in a chart of the disk

`cancel`: a chart which is one to one on the closed half-plane can be cancelled in an equality of curves. `Whole.disk_tails`, `Whole.disk_coal`: in the chart, two arms of one colour have common tails off
the image, and two arms which run together have a common tail. `Dk`: the clock of the arm in the chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Real Classical
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_1Fin (Ahead Loaded)

namespace MoT.Num.N24_9

open MoT.Num.N24_8

variable {Φ : SphereMap} {X Y : Curve}

/-- **A chart can be cancelled.** -/
theorem cancel (hc : ContinuousOn Φ (closure half)) (hi : InjOn Φ (closure half)) (hX : X.trace ⊆ closure half) (hY : Y.trace ⊆ closure half) (e : X.map Φ = Y.map Φ) : X = Y := by
  set n : SphereMap := Function.invFunOn Φ (closure half) with hn
  have h1 : ∀ x ∈ closure half, n (Φ x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  have h2 : ContinuousOn n (Φ '' closure half) := by
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨Φ '' (t ∩ closure half), ((isClosed_closure.isCompact.inter_left ht).image_of_continuousOn (hc.mono inter_subset_right)).isClosed, ?_⟩
    ext y; constructor
    · rintro ⟨a, x, hx, rfl⟩
      exact ⟨⟨x, ⟨by rw [← h1 x hx]; exact a, hx⟩, rfl⟩, x, hx, rfl⟩
    · rintro ⟨⟨x, hx, rfl⟩, b⟩
      exact ⟨by show n (Φ x) ∈ t; rw [h1 x hx.2]; exact hx.1, b⟩
  have key : ∀ Z : Curve, Z.trace ⊆ closure half → (Z.map Φ).map n = Z := fun Z hZ => by
    rw [N67_1Fin.map_map' (hc.mono hZ) (h2.mono (image_mono hZ)), N67_1Fin.map_congr' (G := id) (h2.comp (hc.mono hZ) fun x hx => ⟨x, hZ hx, rfl⟩) fun x hx => h1 x (hZ hx)]
    exact (show Z.map id = Z.part 0 1 from by unfold Curve.map Curve.part; congr 1; funext s; simp).trans (N60_4Fin.part_all Z)
  rw [← key X hX, e, key Y hY]

/-- `D` is the image under `m` of the part of `X` up to the time `τ`, and `κ` is its clock, read on the times `[0, τ]` of `X`. -/
structure Dk (X : Curve) (τ : ℝ) (m : SphereMap) (D : Curve) (κ : ℝ → ℝ) : Prop where
  strict : StrictMonoOn κ (Icc 0 τ)
  cts : ContinuousOn κ (Icc 0 τ)
  zero : κ 0 = 0
  one : κ τ = 1
  run : ∀ r ∈ Icc 0 τ, D.run (κ r) = m (X.run r)
  part : ∀ r r' : ℝ, 0 ≤ r → r ≤ r' → r' ≤ τ → D.part (κ r) (κ r') = (X.part r r').map m
  len : 0 < N1_1.Lc D

/-- The clock of the part of a curve up to the time `τ`. -/
theorem exists_hd (hX : 0 < N1_1.Lc X) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) : ∃ κ : ℝ → ℝ, StrictMonoOn κ (Icc 0 τ) ∧ ContinuousOn κ (Icc 0 τ) ∧ κ 0 = 0 ∧ κ τ = 1 ∧
    (∀ r ∈ Icc 0 τ, (X.part 0 τ).run (κ r) = X.run r) ∧ ∀ r r' : ℝ, 0 ≤ r → r ≤ r' → r' ≤ τ → (X.part 0 τ).part (κ r) (κ r') = X.part r r' := by
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked (F := fun s => X.run (0 + (τ - 0) * s)) ((N17_2Window.continuous_run X).comp (by fun_prop)).continuousOn
  have hb : ∀ r, 0 + (τ - 0) * (r / τ) = r := fun r => by rw [sub_zero, zero_add, mul_div_cancel₀ _ hτ.1.ne']
  have hl : ∀ r ∈ Icc 0 τ, r / τ ∈ Icc (0 : ℝ) 1 := fun r hr => ⟨div_nonneg hr.1 hτ.1.le, (div_le_one hτ.1).2 hr.2⟩
  have hst : StrictMonoOn κ (Icc 0 1) := hκ.strict fun p q hp hpq hq => by
    have hab : τ * p < τ * q := mul_lt_mul_of_pos_left hpq hτ.1
    have h1 := N67_1Fin.not_flat hX (a := τ * p) (b := τ * q) (mul_nonneg hτ.1.le hp) hab (by nlinarith [hτ.1, hτ.2])
    by_contra! h
    unfold Curve.Nontrivial at h1
    rw [N47_3Fin.trace_part X (mul_nonneg hτ.1.le hp) hab.le (by nlinarith [hτ.1, hτ.2])] at h1
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne⟩ := h1
    have key : ∀ x ∈ Icc (τ * p) (τ * q), X.run x = X.run (0 + (τ - 0) * p) := fun x hx => by
      have := h (x / τ) ⟨by rw [le_div_iff₀ hτ.1]; linarith [hx.1], by rw [div_le_iff₀ hτ.1]; linarith [hx.2]⟩
      simp only [hb] at this; exact this
    exact hne ((key x hx).trans (key y hy).symm)
  refine ⟨fun r => κ (r / τ), fun r hr r' hr' h => hst (hl r hr) (hl r' hr') (div_lt_div_of_pos_right h hτ.1), hκ.cont.comp (by fun_prop) hl,
    by simp [hκ.zero], by simp only [div_self hτ.1.ne', hκ.one], fun r hr => ?_, fun r r' h1 h2 h3 => ?_⟩
  · have := hκ.run _ (hl r hr)
    simp only [hb] at this; exact this
  · have m1 := hl r ⟨h1, h2.trans h3⟩
    have m2 := hl r' ⟨h1.trans h2, h3⟩
    have hs : Icc (r / τ) (r' / τ) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc m1.1 m2.2
    have hle : r / τ ≤ r' / τ := div_le_div_of_nonneg_right h2 hτ.1.le
    refine (N47_2Fin.part_of (d := X.part 0 τ) (G := fun s => X.run (0 + (τ - 0) * s)) hle (hκ.cont.mono hs) (hκ.mono.mono hs) fun t ht => hκ.run t (hs ht)).trans ?_
    refine N1_2.ofFun_congr fun s _ => ?_
    show X.run _ = X.run _
    congr 1
    have := hτ.1.ne'
    field_simp
    ring

/-- If `m` is one to one on this part, its image has such a clock. -/
theorem exists_dk (hX : 0 < N1_1.Lc X) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) {m : SphereMap} (hm : ContinuousOn m (X.part 0 τ).trace) (hi : InjOn m (X.part 0 τ).trace) :
    ∃ κ, Dk X τ m ((X.part 0 τ).map m) κ := by
  obtain ⟨κ, a1, a2, a3, a4, a5, a6⟩ := exists_hd hX hτ
  have hP : 0 < N1_1.Lc (X.part 0 τ) := N11_4Shb.lc_pos (N67_1Fin.not_flat hX le_rfl hτ.1 hτ.2)
  obtain ⟨κ', p, st⟩ := pic_inj hP hm hi
  have mt : MapsTo κ (Icc 0 τ) (Icc 0 1) := fun r hr => ⟨a3 ▸ a1.monotoneOn ⟨le_rfl, hτ.1.le⟩ hr hr.1, a4 ▸ a1.monotoneOn hr ⟨hτ.1.le, le_rfl⟩ hr.2⟩
  refine ⟨κ' ∘ κ, st.comp a1 mt, p.cts.comp a2 mt, by simp only [Function.comp, a3, p.zero], by simp only [Function.comp, a4, p.one], fun r hr => ?_, fun r r' h1 h2 h3 => ?_, p.len⟩
  · show (Curve.map _ m).run (κ' (κ r)) = _
    rw [p.run _ (mt hr), a5 r hr]
  · have m1 : r ∈ Icc 0 τ := ⟨h1, h2.trans h3⟩
    have m2 : r' ∈ Icc 0 τ := ⟨h1.trans h2, h3⟩
    show (Curve.map _ m).part (κ' (κ r)) (κ' (κ r')) = _
    rw [p.part _ _ (mt m1).1 (a1.monotoneOn m1 m2 h2) (mt m2).2, a6 r r' h1 h2 h3]

namespace Dk

variable {τ : ℝ} {m : SphereMap} {D : Curve} {κ : ℝ → ℝ} (h : Dk X τ m D κ)
include h

/-- Each time of `D` is a time of `X`. -/
theorem surj (hτ : 0 < τ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ∃ t ∈ Icc 0 τ, κ t = x := intermediate_value_Icc hτ.le h.cts (by rwa [h.zero, h.one])

theorem lt {a b : ℝ} (ha : a ∈ Icc 0 τ) (hb : b ∈ Icc 0 τ) : κ a < κ b ↔ a < b := h.strict.lt_iff_lt ha hb

/-- The tails of `D` are the images of the pieces of `X` up to `τ`. -/
theorem tail {r : ℝ} (hr : r ∈ Icc 0 τ) : D.part (κ r) 1 = (X.part r τ).map m := by
  have := h.part r τ hr.1 hr.2 le_rfl; rwa [h.one] at this

end Dk

variable {C : Set Sample} {K : ℝ} {u : ℕ → ℂ} {g : HField} {i j : ℕ} {s : Side}

/-- The arms are in the closed half-plane. -/
theorem Smp.sub (h : Smp K u g) (j : ℕ) (s : Side) : (stoppedArm K .bare (u j) g s).trace ⊆ closure half := by
  rw [← h.shape.2.2.2.1]
  exact (h.past j s).trans (image_mono (Icc_subset_Icc le_rfl (Smp.tm_mem j).2))

/-- The chart read at infinity. -/
theorem ex_chart (hc : ContinuousOn Φ (closure half)) (hi : InjOn Φ (closure half)) : ContinuousOn (Φ ∘ exchange) (closure half) ∧ InjOn (Φ ∘ exchange) (closure half) :=
  ⟨hc.comp N67_1Fin.ex_cont.continuousOn N43_3Fin.maps_exchange, hi.comp N7_1C.exchange_injective.injOn N43_3Fin.maps_exchange⟩

/-- **The clock of an arm in the chart.** -/
theorem Whole.dk (h : Whole C K u g) (hc : ContinuousOn Φ (closure half)) (hi : InjOn Φ (closure half)) {τ : ℝ} (S : Stp C K (u i) g s τ) :
    (outBank K .bare (u i) g s).trace ⊆ closure half ∧ ∃ κ, Dk (outBank K .bare (u i) g s) τ (Φ ∘ exchange) ((stoppedArm K .bare (u i) g s).map Φ) κ := by
  have hL := h.out_loc i s
  have hτ := S.stops.time
  have hs := (N67_1Fin.part_sub (c := outBank K .bare (u i) g s) le_rfl hτ.1.le hτ.2.le).trans hL.sub
  obtain ⟨c1, c2⟩ := ex_chart hc hi
  obtain ⟨κ, hκ⟩ := exists_dk (m := Φ ∘ exchange) hL.len ⟨hτ.1, hτ.2.le⟩ (c1.mono hs) (c2.mono hs)
  refine ⟨hL.sub, κ, ?_⟩
  have e : (stoppedArm K .bare (u i) g s).map Φ = ((outBank K .bare (u i) g s).part 0 τ).map (Φ ∘ exchange) := by
    rw [← S.arm, N67_1Fin.map_map' N67_1Fin.ex_cont.continuousOn]
    · refine N67_1Fin.map_congr' (hc.mono (h.smp.sub i s)) fun x _ => ?_
      show Φ x = Φ (exchange (exchange x)); rw [N3_2.exchange_exchange]
    · rw [← N67_1Fin.trace_map' N67_1Fin.ex_cont.continuousOn, S.arm]; exact c1.mono hs
  rw [e]; exact hκ

variable {G : ∀ i : N62_4.DiskRadii, Word × Fld (N62_4.diskRadiiNest i).middle.inside → Curve}
  {Q : N62_4.DiskRadii → (ℕ → ℝ) × Curve → Curve} {R : ∀ i : N62_4.DiskRadii, (ℕ → ℝ) × HField → Fld (N62_4.diskRadiiNest i).middle.inside}

/-- **Common tails off the image.** -/
theorem Whole.disk_tails (h : Whole C K u g) (hk : flowing (dual K)) (hL : Loaded (dual K) C G Q R) (hc : ContinuousOn Φ (closure half)) (hi : InjOn Φ (closure half)) :
    Tails (Φ '' ((plainFill K g).run '' uIcc (tm K (u i) g) (tm K (u j) g))) ((stoppedArm K .bare (u i) g s).map Φ) ((stoppedArm K .bare (u j) g s).map Φ) := by
  intro a b ha hab hb hJ
  obtain ⟨τ, S⟩ := h.stp i s
  obtain ⟨τ', S'⟩ := h.stp j s
  obtain ⟨-, κ, D⟩ := h.dk hc hi S
  obtain ⟨-, κ', D'⟩ := h.dk hc hi S'
  have t1 := S.stops.time.1
  have t2 := S'.stops.time.1
  obtain ⟨α, hα, rfl⟩ := D.surj t1 ⟨ha, hab.le.trans hb⟩
  obtain ⟨β, hβ, rfl⟩ := D.surj t1 ⟨ha.trans hab.le, hb⟩
  have hm : ∀ {t}, t ∈ Ioo α β → t ∈ Icc 0 τ := fun ht => ⟨hα.1.trans ht.1.le, ht.2.le.trans hβ.2⟩
  obtain ⟨t, ht, t', ht', e⟩ := h.merge hk hL S S' hα.1 ((D.lt hα hβ).1 hab) hβ.2 fun t ht hx =>
    hJ (κ t) ⟨(D.lt hα (hm ht)).2 ht.1, (D.lt (hm ht) hβ).2 ht.2⟩ (by rw [D.run t (hm ht)]; exact mem_image_of_mem _ hx)
  have ht2 := Ioo_subset_Icc_self ht'
  refine ⟨κ t, ⟨(D.lt hα (hm ht)).2 ht.1, (D.lt (hm ht) hβ).2 ht.2⟩, κ' t', ⟨?_, ?_⟩, ?_⟩
  · rw [← D'.zero]; exact (D'.lt ⟨le_rfl, t2.le⟩ ht2).2 ht'.1
  · rw [← D'.one]; exact (D'.lt ht2 ⟨t2.le, le_rfl⟩).2 ht'.2
  · rw [D.tail (hm ht), D'.tail ht2, e]

/-- **Two arms which go on together have a common tail.** -/
theorem Whole.disk_coal (h : Whole C K u g) (hk : flowing (dual K)) (hL : Loaded (dual K) C G Q R) (hc : ContinuousOn Φ (closure half)) (hi : InjOn Φ (closure half)) {a a' : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (ha' : a' ∈ Ico (0 : ℝ) 1) (hA : Ahead ((stoppedArm K .bare (u i) g s).map Φ) ((stoppedArm K .bare (u j) g s).map Φ) a a') :
    ((stoppedArm K .bare (u i) g s).map Φ).part a 1 = ((stoppedArm K .bare (u j) g s).map Φ).part a' 1 := by
  obtain ⟨τ, S⟩ := h.stp i s
  obtain ⟨τ', S'⟩ := h.stp j s
  obtain ⟨sX, κ, D⟩ := h.dk hc hi S
  obtain ⟨sY, κ', D'⟩ := h.dk hc hi S'
  have t1 := S.stops.time
  have t2 := S'.stops.time
  obtain ⟨c1, c2⟩ := ex_chart hc hi
  obtain ⟨p, hp, q, hq, e⟩ := hA
  obtain ⟨α, hα, rfl⟩ := D.surj t1.1 ⟨ha.1, ha.2.le⟩
  obtain ⟨β, hβ, rfl⟩ := D'.surj t2.1 ⟨ha'.1, ha'.2.le⟩
  obtain ⟨π₁, hπ, rfl⟩ := D.surj t1.1 ⟨ha.1.trans hp.1.le, hp.2⟩
  obtain ⟨π₂, hπ', rfl⟩ := D'.surj t2.1 ⟨ha'.1.trans hq.1.le, hq.2⟩
  have o1 := (D.lt hα hπ).1 hp.1
  have o2 := (D'.lt hβ hπ').1 hq.1
  rw [D.part _ _ hα.1 o1.le hπ.2, D'.part _ _ hβ.1 o2.le hπ'.2] at e
  have e' := cancel c1 c2 ((N67_1Fin.part_sub hα.1 o1.le (hπ.2.trans t1.2.le)).trans sX) ((N67_1Fin.part_sub hβ.1 o2.le (hπ'.2.trans t2.2.le)).trans sY) e
  have l1 : α < τ := (D.lt hα ⟨t1.1.le, le_rfl⟩).1 (by rw [D.one]; exact ha.2)
  have l2 : β < τ' := (D'.lt hβ ⟨t2.1.le, le_rfl⟩).1 (by rw [D'.one]; exact ha'.2)
  rw [D.tail hα, D'.tail hβ, h.coal' hk hL S S' ⟨hα.1, l1⟩ ⟨hβ.1, l2⟩ ⟨π₁, ⟨o1, hπ.2.trans t1.2.le⟩, π₂, ⟨o2, hπ'.2.trans t2.2.le⟩, e'⟩]

end MoT.Num.N24_9
