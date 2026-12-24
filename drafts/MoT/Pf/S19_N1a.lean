import MoT.SrfCut
import MoT.SrfGroup
import IGBlueprint.S23
import IGBlueprint.Lib.N17_1FinScale

/-!
# 19.N19.1, part a: the chain of pieces does not depend on the list

Two lists of the pieces of a sector of the plane give the same chain of surfaces, if neither wall has an
arc of multiple points and neither wall has an arc inside the other. Then two charts of one component
with the banks on the walls differ by a dilation, so they have the same marks and the same surface.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N1

open MoT QuantumZipper.CA

local notation "QH" => QuantumZipper.H

/-- The two walls have no arc of multiple points and no arc of one inside the other. -/
structure Separated (A : Side → Curve) : Prop where
  multiple : ∀ s, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ¬ ∀ t ∈ Ioo a b, (A s).run t ∈ (A s).multiple
  common : ∀ s, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ¬ ∀ t ∈ Ioo a b, (A s).run t ∈ (A s.opp).trace

/-- A real Möbius map which never takes a real point to the other side of `0` is a dilation. -/
lemma dilation_of_sign {a b c d : ℝ} (hdet : 0 < a * d - b * c)
    (h : ∀ x : ℝ, 0 ≤ x * (a * x + b) * (c * x + d)) : c = 0 ∧ b = 0 := by
  have h2 : ∀ t : ℝ, 0 < t → |a * c * t ^ 2 + b * d| ≤ (a * d + b * c) * t := by
    intro t ht
    have p := h t
    have m := h (-t)
    have : |t * (a * c * t ^ 2 + b * d)| ≤ t * ((a * d + b * c) * t) := by
      rw [abs_le]
      constructor <;> nlinarith
    rw [abs_mul, abs_of_pos ht] at this
    exact le_of_mul_le_mul_left this ht
  have hbd : b * d = 0 := by
    by_contra hne
    have hpos : 0 < |b * d| := abs_pos.2 hne
    set M : ℝ := |a * d + b * c| + |a * c| + 1 with hM
    have hM0 : 0 < M := by positivity
    set t : ℝ := min 1 (|b * d| / (2 * M)) with ht
    have ht0 : 0 < t := lt_min one_pos (div_pos hpos (by positivity))
    have ht1 : t ≤ 1 := min_le_left _ _
    have htM : t * (2 * M) ≤ |b * d| := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have e1 := h2 t ht0
    have e2 : |b * d| ≤ |a * c * t ^ 2 + b * d| + |a * c| * t ^ 2 := by
      have := abs_sub (a * c * t ^ 2 + b * d) (a * c * t ^ 2)
      rw [add_sub_cancel_left, abs_mul (a * c), abs_of_nonneg (sq_nonneg t)] at this
      exact this
    have e3 : (a * d + b * c) * t ≤ |a * d + b * c| * t :=
      mul_le_mul_of_nonneg_right (le_abs_self _) ht0.le
    have e4 : |a * c| * t ^ 2 ≤ |a * c| * t :=
      mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    have e5 : (|a * d + b * c| + |a * c|) * t ≤ M * t :=
      mul_le_mul_of_nonneg_right (by rw [hM]; linarith) ht0.le
    have e6 : M * t ≤ |b * d| / 2 := by nlinarith
    nlinarith
  have hac : a * c = 0 := by
    by_contra hne
    have hpos : 0 < |a * c| := abs_pos.2 hne
    set t : ℝ := (|a * d + b * c| + 1) / |a * c| with ht
    have ht0 : 0 < t := div_pos (by positivity) hpos
    have e1 := h2 t ht0
    rw [hbd, add_zero, abs_mul, abs_of_nonneg (sq_nonneg t)] at e1
    have e2 : |a * c| * t = |a * d + b * c| + 1 := by rw [ht]; field_simp
    have e3 : |a * c| * t ^ 2 = (|a * d + b * c| + 1) * t := by
      rw [← e2]; ring
    have e4 : (a * d + b * c) * t ≤ |a * d + b * c| * t :=
      mul_le_mul_of_nonneg_right (le_abs_self _) ht0.le
    nlinarith
  rcases mul_eq_zero.1 hac with ha | hc
  · exfalso
    subst ha
    have hb : b ≠ 0 := by rintro rfl; simp at hdet
    have hd : d = 0 := (mul_eq_zero.1 hbd).resolve_left hb
    subst hd
    have := h 1
    simp only [mul_zero, zero_add, one_mul, mul_one, add_zero] at this hdet
    linarith
  · refine ⟨hc, ?_⟩
    subst hc
    have hd : d ≠ 0 := by rintro rfl; simp at hdet
    exact (mul_eq_zero.1 hbd).resolve_right hd

lemma image_Ioo_of_run {u : ℝ → ℝ} (hc : ContinuousOn u (Ioi 0)) (hm : StrictMonoOn u (Ioi 0)) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) : u '' Ioo p q = Ioo (u p) (u q) := by
  have hsub : Icc p q ⊆ Ioi (0 : ℝ) := fun y hy => lt_of_lt_of_le hp hy.1
  refine Subset.antisymm ?_ (intermediate_value_Ioo hpq.le (hc.mono hsub))
  rintro _ ⟨y, hy, rfl⟩
  have hy0 : (0 : ℝ) < y := hp.trans hy.1
  exact ⟨hm (mem_Ioi.2 hp) hy0 hy.1, hm hy0 (mem_Ioi.2 (hp.trans hpq)) hy.2⟩

/-- The image of an interval of bank points is an arc of times of the wall. -/
lemma arc_of_run {F : SphereMap} {s : Side} {C : Curve} {a b : ℝ} {u : ℝ → ℝ} (h : RunsAlong F s C a b u)
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) {S : Set Sph} (hS : ∀ y ∈ Ioo p q, C.run (u y) ∈ S) :
    ∃ a' b' : ℝ, 0 ≤ a' ∧ a' < b' ∧ b' ≤ 1 ∧ ∀ t ∈ Ioo a' b', C.run t ∈ S := by
  obtain ⟨ha, -, hb, hc, hm, him, -⟩ := h
  have hq : (0 : ℝ) < q := hp.trans hpq
  have hmem : ∀ y : ℝ, 0 < y → u y ∈ Ioo a b := fun y hy => him ▸ mem_image_of_mem u (mem_Ioi.2 hy)
  refine ⟨u p, u q, ha.trans (hmem p hp).1.le, hm hp hq hpq, (hmem q hq).2.le.trans hb, fun t ht => ?_⟩
  rw [← image_Ioo_of_run hc hm hp hpq] at ht
  obtain ⟨y, hy, rfl⟩ := ht
  exact hS y hy

lemma sign_mul_pos (s : Side) {x : ℝ} (hx : 0 < s.sign * x) : s.sign * (s.sign * x) = x := by
  cases s <;> simp [Side.sign]

lemma mem_closure_half (x : ℝ) : pt (x : ℂ) ∈ closure half := by
  have h1 : (x : ℂ) ∈ closure QH := by
    have : QH = {z : ℂ | (0 : ℝ) < z.im} := rfl
    rw [this, Complex.closure_setOfPred_lt_im]
    simp
  exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h1)

lemma tendsto_chart {F : SphereMap} (hF : ContinuousOn F (closure half)) (x : ℝ) :
    Tendsto (fun z => F (pt z)) (𝓝[QH] (x : ℂ)) (𝓝 (F (pt (x : ℂ)))) := by
  refine (hF _ (mem_closure_half x)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact (OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun z hz => subset_closure (mem_image_of_mem _ hz)

/-- A chart of a finite region is, in coordinates, a conformal map of the half plane. -/
lemma chart_coord {F : SphereMap} {U : Region} {x y : Sph} (hF : ChordChart F U x y)
    (hU : U ⊆ planeRegion) :
    (∀ z ∈ QH, F (pt z) = pt (localCoord F z)) ∧ DifferentiableOn ℂ (localCoord F) QH ∧
      InjOn (localCoord F) QH := by
  obtain ⟨⟨⟨-, -, hb, -, hd⟩, -⟩, -, -⟩ := hF
  have hm : ∀ {z : ℂ}, z ∈ QH → pt z ∈ half := fun hz => ⟨_, hz, rfl⟩
  have hval : ∀ z ∈ QH, F (pt z) = pt (localCoord F z) := fun z hz => by
    obtain ⟨w, -, e⟩ := hU (hb.mapsTo (hm hz))
    have : localCoord F z = w := by simp only [localCoord, Function.comp_apply, ← e]; rfl
    rw [this, e]
  refine ⟨hval, fun z hz => (hd z (hm hz) ?_).differentiableWithinAt, fun z hz w hw he => ?_⟩
  · rw [hval z hz]; exact OnePoint.coe_ne_infty _
  · have : F (pt z) = F (pt w) := by rw [hval z hz, hval w hw, he]
    exact OnePoint.coe_injective (hb.injOn (hm hz) (hm hw) this)

/-- Two charts of one finite region differ by a real Möbius map, inside and on the boundary. -/
lemma chart_mobius {F F' : SphereMap} {U : Region} {x y x' y' : Sph} (h : ChordChart F U x y)
    (h' : ChordChart F' U x' y') (hfin : U ⊆ planeRegion) :
    ∃ (m : ℂ → ℂ) (a b c d : ℝ), 0 < a * d - b * c ∧ EqOn m (realMobius a b c d) QH ∧
      (∀ z ∈ QH, localCoord F' (m z) = localCoord F z) ∧
      ∀ t : ℝ, c * t + d ≠ 0 → F (pt (t : ℂ)) = F' (pt (((a * t + b) / (c * t + d) : ℝ) : ℂ)) := by
  have h1 := chart_coord h hfin
  have h2 := chart_coord h' hfin
  obtain ⟨hval, hd, hi⟩ := h1
  obtain ⟨hval', hd', hi'⟩ := h2
  have hHo : IsOpen QH := isOpen_lt continuous_const Complex.continuous_im
  have hbF : BijOn F half U := h.1.1.2.2.1
  have hbF' : BijOn F' half U := h'.1.1.2.2.1
  have hcF : ContinuousOn F (closure half) := h.1.2
  have hcF' : ContinuousOn F' (closure half) := h'.1.2
  have himg : ∀ z ∈ QH, localCoord F z ∈ localCoord F' '' QH := fun z hz => by
    obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := hbF'.surjOn (hbF.mapsTo (mem_image_of_mem pt hz))
    exact ⟨w, hw, OnePoint.coe_injective ((hval' w hw).symm.trans (e.trans (hval z hz)))⟩
  set e := univalentOPH hHo hd' hi' with he
  set m : ℂ → ℂ := fun z => e.symm (localCoord F z) with hm
  have hmm : ∀ z ∈ QH, localCoord F' (m z) = localCoord F z := fun z hz =>
    univalentOPH_apply_symm_apply hHo hd' hi' (himg z hz)
  have hmH : ∀ z ∈ QH, m z ∈ QH := fun z hz =>
    (univalentOPH hHo hd' hi').map_target (himg z hz)
  have hmd : DifferentiableOn ℂ m QH :=
    (differentiableOn_univalentOPH_symm hHo hd' hi').comp hd fun z hz => himg z hz
  have hmb : BijOn m QH QH := by
    refine ⟨hmH, fun z hz w hw h => hi hz hw ?_, fun w hw => ?_⟩
    · rw [← hmm z hz, ← hmm w hw, h]
    · obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := hbF.surjOn (hbF'.mapsTo (mem_image_of_mem pt hw))
      have h' : localCoord F z = localCoord F' w :=
        OnePoint.coe_injective ((hval z hz).symm.trans (h.trans (hval' w hw)))
      refine ⟨z, hz, ?_⟩
      show e.symm (localCoord F z) = w
      rw [h']; exact univalentOPH_symm_apply_apply hHo hd' hi' hw
  obtain ⟨a, b, c, d, hdet, hM⟩ := exists_realMobius_of_bijOn_H hmd hmb
  have hchart : ∀ z ∈ QH, F (pt z) = F' (pt (m z)) := fun z hz => by
    rw [hval z hz, hval' _ (hmH z hz), hmm z hz]
  have hbdry : ∀ x : ℝ, c * x + d ≠ 0 → F (pt (x : ℂ)) = F' (pt (((a * x + b) / (c * x + d) : ℝ) : ℂ)) := by
    intro x hx
    have hxc : (c : ℂ) * x + d ≠ 0 := by exact_mod_cast hx
    have hcont : Tendsto (realMobius a b c d) (𝓝[QH] (x : ℂ))
        (𝓝[QH] (((a * x + b) / (c * x + d) : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => hM hz ▸ hmH z hz⟩
      have e1 : (((a * x + b) / (c * x + d) : ℝ) : ℂ) = realMobius a b c d (x : ℂ) := by
        simp [realMobius]
      rw [e1]
      refine ContinuousAt.continuousWithinAt ?_
      unfold realMobius
      exact ContinuousAt.div (by fun_prop) (by fun_prop) hxc
    have hne : (𝓝[QH] (x : ℂ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have : QH = {z : ℂ | (0 : ℝ) < z.im} := rfl
      rw [this, Complex.closure_setOfPred_lt_im]
      simp
    refine tendsto_nhds_unique (tendsto_chart hcF x) ?_
    refine ((tendsto_chart hcF' _).comp hcont).congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
    show F' (pt (realMobius a b c d z)) = F (pt z)
    rw [← hM hz, hchart z hz]
  exact ⟨m, a, b, c, d, hdet, hM, hmm, hbdry⟩

/-- **Two charts of one piece differ by a dilation**, and give the same marks. -/
theorem charts_dilate {A : Side → Curve} (hA : Separated A) {p p' : Piece}
    (hp : IsPiece planeRegion A p) (hp' : IsPiece planeRegion A p') (hU : p.U = p'.U) :
    (∃ α : ℝ, 0 < α ∧ ∀ z ∈ QH, localCoord p.F z = localCoord p'.F (mulChart (α : ℂ) z)) ∧
      ∀ s, p.a s = p'.a s ∧ p.b s = p'.b s := by
  have hfin : p.U ⊆ planeRegion := by
    obtain ⟨z, -, e⟩ := hp.1
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨m, a, b, c, d, hdet, hM, hmm, hbdry⟩ :=
    chart_mobius (hp.2 .left).1 (hU ▸ (hp'.2 .left).1) hfin
  set F := p.F with hF
  set F' := p'.F with hF'
  -- no real point changes side
  have hsign : ∀ x : ℝ, 0 ≤ x * (a * x + b) * (c * x + d) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x0, hx0⟩ := hcon
    have hx00 : x0 ≠ 0 := by rintro rfl; simp at hx0
    obtain ⟨s, hs⟩ : ∃ s : Side, 0 < s.sign * x0 := by
      rcases lt_or_gt_of_ne hx00 with h | h
      · exact ⟨.left, by simp only [Side.sign]; linarith⟩
      · exact ⟨.right, by simp only [Side.sign]; linarith⟩
    have hss : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
    have hopp : s.opp.sign = -s.sign := by cases s <;> simp [Side.sign, Side.opp]
    set y0 := s.sign * x0 with hy0
    have hx : s.sign * y0 = x0 := by rw [hy0, ← mul_assoc, hss, one_mul]
    set f : ℝ → ℝ := fun y => (s.sign * y) * (a * (s.sign * y) + b) * (c * (s.sign * y) + d) with hf
    have hfc : Continuous f := by rw [hf]; fun_prop
    have hf0 : f y0 < 0 := by simp only [hf, hx]; exact hx0
    have hnhds : {y | 0 < y ∧ f y < 0} ∈ 𝓝 y0 :=
      (isOpen_Ioi.inter (isOpen_lt hfc continuous_const)).mem_nhds ⟨hs, hf0⟩
    obtain ⟨p1, q1, hy, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hnhds
    have hp0 : 0 < (p1 + y0) / 2 ∧ (p1 + y0) / 2 < y0 := by
      have : (p1 + y0) / 2 ∈ Ioo p1 q1 := ⟨by linarith [hy.1], by linarith [hy.1, hy.2]⟩
      exact ⟨(hsub this).1, by linarith [hy.1]⟩
    have hin : ∀ y ∈ Ioo ((p1 + y0) / 2) y0, (A s).run (p.u s y) ∈ (A s.opp).trace := by
      intro y hyy
      have hfy : f y < 0 := (hsub ⟨by linarith [hyy.1, hy.1], hyy.2.trans hy.2⟩).2
      have hy0' : 0 < y := hp0.1.trans hyy.1
      set x := s.sign * y with hxdef
      have hfx : x * (a * x + b) * (c * x + d) < 0 := hfy
      have hcx : c * x + d ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hfx; exact lt_irrefl _ hfx
      set w := (a * x + b) / (c * x + d) with hw
      have hxw : x * w < 0 := by
        have e1 : x * w = x * (a * x + b) * (c * x + d) / (c * x + d) ^ 2 := by
          rw [hw]; field_simp
        rw [e1]
        exact div_neg_of_neg_of_pos hfx (by positivity)
      have hsw : 0 < s.opp.sign * w := by
        have e1 : s.opp.sign * w = -(x * w) / y := by
          rw [hopp, hxdef]; field_simp
        rw [e1]
        exact div_pos (neg_pos.2 hxw) hy0'
      have r1 := (hp.2 s).2.2.2.2.2.2.2 y hy0'
      have r2 := (hp'.2 s.opp).2.2.2.2.2.2.2 _ hsw
      have r3 : realPt (s.opp.sign * (s.opp.sign * w)) = realPt w := by
        rw [sign_mul_pos _ hsw]
      rw [r3, ← hF'] at r2
      have key : F (realPt x) = F' (realPt w) := hbdry x hcx
      rw [← hF, ← hxdef, key, r2] at r1
      rw [← r1]
      have hmem := (hp'.2 s.opp).2.2.2.2.2.2.1
      have ha := (hp'.2 s.opp).2.1
      have hb := (hp'.2 s.opp).2.2.2.1
      have : p'.u s.opp (s.opp.sign * w) ∈ Ioo (p'.a s.opp) (p'.b s.opp) :=
        hmem ▸ mem_image_of_mem _ (mem_Ioi.2 hsw)
      exact ⟨_, ⟨ha.trans this.1.le, this.2.le.trans hb⟩, rfl⟩
    obtain ⟨a', b', ha', hab', hb', h⟩ := arc_of_run (hp.2 s).2 hp0.1 hp0.2 hin
    exact hA.common s a' b' ha' hab' hb' h
  obtain ⟨hc0, hb0⟩ := dilation_of_sign hdet hsign
  have hd0 : d ≠ 0 := by rintro rfl; simp [hc0] at hdet
  set α := a / d with hα
  have hα0 : 0 < α := by
    have had : 0 < a * d := by simpa [hb0, hc0] using hdet
    have : α = a * d / d ^ 2 := by rw [hα]; field_simp
    rw [this]; exact div_pos had (by positivity)
  have hmα : ∀ z ∈ QH, m z = mulChart (α : ℂ) z := fun z hz => by
    rw [hM hz]
    simp only [realMobius, hc0, hb0, mulChart, Complex.ofReal_zero, zero_mul, zero_add, add_zero, hα,
      Complex.ofReal_div]
    ring
  refine ⟨⟨α, hα0, fun z hz => ?_⟩, fun s => ?_⟩
  · rw [← hmα z hz, hmm z hz]
  -- the walls are read by the two charts at the same times
  have hbα : ∀ x : ℝ, F (realPt x) = F' (realPt (α * x)) := fun x => by
    have := hbdry x (by simpa [hc0] using hd0)
    have e1 : (a * x + b) / (c * x + d) = α * x := by rw [hc0, hb0, hα]; ring
    rw [e1] at this
    exact this
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩ := (hp.2 s).2
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := (hp'.2 s).2
  set u := p.u s with hu
  set v : ℝ → ℝ := fun y => p'.u s (α * y) with hv
  have hvc : ContinuousOn v (Ioi 0) :=
    hs4.comp (continuous_const.mul continuous_id).continuousOn fun y hy => mem_Ioi.2 (mul_pos hα0 hy)
  have hmem : ∀ y : ℝ, 0 < y → u y ∈ unitInterval ∧ v y ∈ unitInterval := fun y hy => by
    have h1 : u y ∈ Ioo (p.a s) (p.b s) := hr6 ▸ mem_image_of_mem u (mem_Ioi.2 hy)
    have h2 : v y ∈ Ioo (p'.a s) (p'.b s) := hs6 ▸ mem_image_of_mem _ (mem_Ioi.2 (mul_pos hα0 hy))
    exact ⟨⟨hr1.trans h1.1.le, h1.2.le.trans hr3⟩, ⟨hs1.trans h2.1.le, h2.2.le.trans hs3⟩⟩
  have hrun : ∀ y : ℝ, 0 < y → (A s).run (u y) = (A s).run (v y) := fun y hy => by
    have hsy : 0 < α * y := mul_pos hα0 hy
    have r1 : F (realPt (s.sign * y)) = (A s).run (u y) := hr7 y hy
    have r2 : F' (realPt (s.sign * (α * y))) = (A s).run (v y) := hs7 _ hsy
    rw [← r1, ← r2, hbα, show α * (s.sign * y) = s.sign * (α * y) by ring]
  have huv : ∀ y : ℝ, 0 < y → u y = v y := by
    intro y0 hy0
    by_contra hne
    have hcont : ContinuousAt (fun y => u y - v y) y0 :=
      (hr4.continuousAt (Ioi_mem_nhds hy0)).sub (hvc.continuousAt (Ioi_mem_nhds hy0))
    have hnhds : {y | 0 < y ∧ u y - v y ≠ 0} ∈ 𝓝 y0 :=
      inter_mem (Ioi_mem_nhds hy0) (hcont.eventually_ne (sub_ne_zero.2 hne))
    obtain ⟨p1, q1, hy, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hnhds
    have hp0 : 0 < (p1 + y0) / 2 ∧ (p1 + y0) / 2 < y0 := by
      have : (p1 + y0) / 2 ∈ Ioo p1 q1 := ⟨by linarith [hy.1], by linarith [hy.1, hy.2]⟩
      exact ⟨(hsub this).1, by linarith [hy.1]⟩
    have hin : ∀ y ∈ Ioo ((p1 + y0) / 2) y0, (A s).run (u y) ∈ (A s).multiple := by
      intro y hyy
      have h1 := hsub ⟨by linarith [hyy.1, hy.1], hyy.2.trans hy.2⟩
      have hne' : u y ≠ v y := sub_ne_zero.1 h1.2
      show 1 < (A s).visits ((A s).run (u y))
      refine Set.one_lt_encard_iff.2 ⟨u y, v y, ⟨(hmem y h1.1).1, rfl⟩, ⟨(hmem y h1.1).2, ?_⟩, hne'⟩
      exact (hrun y h1.1).symm
    obtain ⟨a', b', ha', hab', hb', h⟩ := arc_of_run (hp.2 s).2 hp0.1 hp0.2 hin
    exact hA.multiple s a' b' ha' hab' hb' h
  have himv : v '' Ioi 0 = p'.u s '' Ioi 0 := by
    ext t
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨α * y, mem_Ioi.2 (mul_pos hα0 hy), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y / α, mem_Ioi.2 (div_pos hy hα0), ?_⟩
      show p'.u s (α * (y / α)) = p'.u s y
      rw [mul_div_cancel₀ _ hα0.ne']
  have hI : Ioo (p.a s) (p.b s) = Ioo (p'.a s) (p'.b s) := by
    rw [← hr6, ← hs6, ← himv]
    exact image_congr fun y hy => huv y hy
  have e1 := congrArg sInf hI
  have e2 := congrArg sSup hI
  rw [csInf_Ioo hr2, csInf_Ioo hs2] at e1
  rw [csSup_Ioo hr2, csSup_Ioo hs2] at e2
  exact ⟨e1, e2⟩

/-- No region is a piece both of two walls and of the same walls with the sides exchanged. -/
theorem no_flip {A : Side → Curve} (hA : Separated A) {p p' : Piece}
    (hp : IsPiece planeRegion A p) (hp' : IsPiece planeRegion (fun s => A s.opp) p')
    (hU : p.U = p'.U) : False := by
  have hfin : p.U ⊆ planeRegion := by
    obtain ⟨z, -, e⟩ := hp.1
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨-, a, b, c, d, hdet, -, -, hbdry⟩ :=
    chart_mobius (hp.2 .left).1 (hU ▸ (hp'.2 .left).1) hfin
  set F := p.F with hF
  set F' := p'.F with hF'
  have hopp : ∀ s : Side, s.opp.sign = -s.sign := fun s => by cases s <;> simp [Side.sign, Side.opp]
  have hoo : ∀ s : Side, s.opp.opp = s := fun s => by cases s <;> rfl
  have hss : ∀ s : Side, s.sign * s.sign = 1 := fun s => by cases s <;> simp [Side.sign]
  have hside : ∀ x : ℝ, x ≠ 0 → ∃ s : Side, 0 < s.sign * x := fun x hx => by
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨.left, by simp only [Side.sign]; linarith⟩
    · exact ⟨.right, by simp only [Side.sign]; linarith⟩
  -- no real point stays on its side
  have hsign : ∀ x : ℝ, x * (a * x + b) * (c * x + d) ≤ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x0, hx0⟩ := hcon
    have hx00 : x0 ≠ 0 := by rintro rfl; simp at hx0
    obtain ⟨s, hs⟩ := hside x0 hx00
    set y0 := s.sign * x0 with hy0
    have hx : s.sign * y0 = x0 := by rw [hy0, ← mul_assoc, hss, one_mul]
    set f : ℝ → ℝ := fun y => (s.sign * y) * (a * (s.sign * y) + b) * (c * (s.sign * y) + d) with hf
    have hfc : Continuous f := by rw [hf]; fun_prop
    have hf0 : 0 < f y0 := by simp only [hf, hx]; exact hx0
    have hnhds : {y | 0 < y ∧ 0 < f y} ∈ 𝓝 y0 :=
      (isOpen_Ioi.inter (isOpen_lt continuous_const hfc)).mem_nhds ⟨hs, hf0⟩
    obtain ⟨p1, q1, hy, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hnhds
    have hp0 : 0 < (p1 + y0) / 2 ∧ (p1 + y0) / 2 < y0 := by
      have : (p1 + y0) / 2 ∈ Ioo p1 q1 := ⟨by linarith [hy.1], by linarith [hy.1, hy.2]⟩
      exact ⟨(hsub this).1, by linarith [hy.1]⟩
    have hin : ∀ y ∈ Ioo ((p1 + y0) / 2) y0, (A s).run (p.u s y) ∈ (A s.opp).trace := by
      intro y hyy
      have hfy : 0 < f y := (hsub ⟨by linarith [hyy.1, hy.1], hyy.2.trans hy.2⟩).2
      have hy0' : 0 < y := hp0.1.trans hyy.1
      set x := s.sign * y with hxdef
      have hfx : 0 < x * (a * x + b) * (c * x + d) := hfy
      have hcx : c * x + d ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hfx; exact lt_irrefl _ hfx
      set w := (a * x + b) / (c * x + d) with hw
      have hxw : 0 < x * w := by
        have e1 : x * w = x * (a * x + b) * (c * x + d) / (c * x + d) ^ 2 := by
          rw [hw]; field_simp
        rw [e1]
        exact div_pos hfx (by positivity)
      have hsw : 0 < s.sign * w := by
        have e1 : s.sign * w = (x * w) / y := by
          rw [hxdef]; field_simp
        rw [e1]
        exact div_pos hxw hy0'
      have r1 := (hp.2 s).2.2.2.2.2.2.2 y hy0'
      have r2 := (hp'.2 s).2.2.2.2.2.2.2 _ hsw
      have r3 : realPt (s.sign * (s.sign * w)) = realPt w := by
        rw [sign_mul_pos _ hsw]
      rw [r3, ← hF'] at r2
      have key : F (realPt x) = F' (realPt w) := hbdry x hcx
      rw [← hF, ← hxdef, key, r2] at r1
      rw [← r1]
      have hmem := (hp'.2 s).2.2.2.2.2.2.1
      have ha := (hp'.2 s).2.1
      have hb := (hp'.2 s).2.2.2.1
      have : p'.u s (s.sign * w) ∈ Ioo (p'.a s) (p'.b s) := hmem ▸ mem_image_of_mem _ (mem_Ioi.2 hsw)
      exact ⟨_, ⟨ha.trans this.1.le, this.2.le.trans hb⟩, rfl⟩
    obtain ⟨a', b', ha', hab', hb', h⟩ := arc_of_run (hp.2 s).2 hp0.1 hp0.2 hin
    exact hA.common s a' b' ha' hab' hb' h
  -- and some real point changes side
  obtain ⟨x0, hx0⟩ : ∃ x : ℝ, x * (a * x + b) * (c * x + d) < 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : ∀ x : ℝ, x * (a * x + b) * (c * x + d) = 0 := fun x =>
      le_antisymm (hsign x) (hcon x)
    have h1 := h0 1
    have h2 := h0 (-1)
    have h3 := h0 2
    have hbd : b * d = 0 := by nlinarith
    have hac : a * c = 0 := by nlinarith
    have had : a * d + b * c = 0 := by nlinarith
    have : (a * d - b * c) ^ 2 = 0 := by
      linear_combination (a * d + b * c) * had - 4 * b * d * hac
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  have hx00 : x0 ≠ 0 := by rintro rfl; simp at hx0
  have hcx0 : c * x0 + d ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hx0; exact lt_irrefl _ hx0
  obtain ⟨s, hs⟩ := hside x0 hx00
  set y0 := s.sign * x0 with hy0
  have hx : s.sign * y0 = x0 := by rw [hy0, ← mul_assoc, hss, one_mul]
  set f : ℝ → ℝ := fun y => (s.sign * y) * (a * (s.sign * y) + b) * (c * (s.sign * y) + d) with hf
  set D : ℝ → ℝ := fun y => c * (s.sign * y) + d with hD
  set z : ℝ → ℝ := fun y => s.opp.sign * ((a * (s.sign * y) + b) / D y) with hz
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hDc : Continuous D := by rw [hD]; fun_prop
  set N : Set ℝ := {y | 0 < y ∧ f y < 0 ∧ 0 < D y * D y0} with hN
  have hNo : IsOpen N := isOpen_Ioi.inter ((isOpen_lt hfc continuous_const).inter
    (isOpen_lt continuous_const (hDc.mul continuous_const)))
  have hD0 : D y0 ≠ 0 := by simp only [hD, hx]; exact hcx0
  have hy0N : y0 ∈ N := ⟨hs, by simp only [hf, hx]; exact hx0, mul_self_pos.2 hD0⟩
  have hDne : ∀ y ∈ N, D y ≠ 0 := fun y hy h => by
    have := hy.2.2
    rw [h, zero_mul] at this
    exact lt_irrefl _ this
  have hz0 : ∀ y ∈ N, 0 < z y := fun y hy => by
    have hfx : (s.sign * y) * (a * (s.sign * y) + b) * D y < 0 := hy.2.1
    have e1 : z y = -((s.sign * y) * (a * (s.sign * y) + b) * D y) / (y * D y ^ 2) := by
      have := hDne y hy
      have := hy.1.ne'
      simp only [hz, hopp]; field_simp
    rw [e1]
    have h1 := hDne y hy
    have h2 := hy.1
    exact div_pos (neg_pos.2 hfx) (by positivity)
  have hzc : ContinuousOn z N :=
    continuousOn_const.mul (ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      hDc.continuousOn hDne)
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩ := (hp.2 s).2
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := (hp'.2 s.opp).2
  simp only [hoo] at hs7
  set u := p.u s with hu
  set v : ℝ → ℝ := fun y => p'.u s.opp (z y) with hv
  have hvc : ContinuousOn v N := hs4.comp hzc fun y hy => mem_Ioi.2 (hz0 y hy)
  have hmem : ∀ y ∈ N, u y ∈ unitInterval ∧ v y ∈ unitInterval := fun y hy => by
    have h1 : u y ∈ Ioo (p.a s) (p.b s) := hr6 ▸ mem_image_of_mem u (mem_Ioi.2 hy.1)
    have h2 : v y ∈ Ioo (p'.a s.opp) (p'.b s.opp) :=
      hs6 ▸ mem_image_of_mem _ (mem_Ioi.2 (hz0 y hy))
    exact ⟨⟨hr1.trans h1.1.le, h1.2.le.trans hr3⟩, ⟨hs1.trans h2.1.le, h2.2.le.trans hs3⟩⟩
  have hrun : ∀ y ∈ N, (A s).run (u y) = (A s).run (v y) := fun y hy => by
    have r1 : F (realPt (s.sign * y)) = (A s).run (u y) := hr7 y hy.1
    have r2 : F' (realPt (s.opp.sign * z y)) = (A s).run (v y) := hs7 _ (hz0 y hy)
    have key : F (realPt (s.sign * y)) = F' (realPt ((a * (s.sign * y) + b) / D y)) :=
      hbdry _ (hDne y hy)
    have e1 : s.opp.sign * z y = (a * (s.sign * y) + b) / D y := by
      have := hz0 y hy
      simp only [hz] at this ⊢
      exact sign_mul_pos _ this
    rw [← r1, ← r2, key, e1]
  have huv : ∀ y ∈ N, u y = v y := by
    intro y1 hy1
    by_contra hne
    have hN1 : N ∈ 𝓝 y1 := hNo.mem_nhds hy1
    have hcont : ContinuousAt (fun y => u y - v y) y1 :=
      (hr4.continuousAt (Ioi_mem_nhds hy1.1)).sub (hvc.continuousAt hN1)
    have hnhds : {y | y ∈ N ∧ u y - v y ≠ 0} ∈ 𝓝 y1 :=
      inter_mem hN1 (hcont.eventually_ne (sub_ne_zero.2 hne))
    obtain ⟨p1, q1, hy, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hnhds
    have hp0 : 0 < (p1 + y1) / 2 ∧ (p1 + y1) / 2 < y1 := by
      have : (p1 + y1) / 2 ∈ Ioo p1 q1 := ⟨by linarith [hy.1], by linarith [hy.1, hy.2]⟩
      exact ⟨(hsub this).1.1, by linarith [hy.1]⟩
    have hin : ∀ y ∈ Ioo ((p1 + y1) / 2) y1, (A s).run (u y) ∈ (A s).multiple := by
      intro y hyy
      have h1 := hsub ⟨by linarith [hyy.1, hy.1], hyy.2.trans hy.2⟩
      have hne' : u y ≠ v y := sub_ne_zero.1 h1.2
      show 1 < (A s).visits ((A s).run (u y))
      refine Set.one_lt_encard_iff.2 ⟨u y, v y, ⟨(hmem y h1.1).1, rfl⟩, ⟨(hmem y h1.1).2, ?_⟩, hne'⟩
      exact (hrun y h1.1).symm
    obtain ⟨a', b', ha', hab', hb', h⟩ := arc_of_run (hp.2 s).2 hp0.1 hp0.2 hin
    exact hA.multiple s a' b' ha' hab' hb' h
  -- the first time grows with `y`, the second one falls
  obtain ⟨p1, q1, hy, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hNo.mem_nhds hy0N)
  set y1 := (p1 + y0) / 2 with hy1
  have hy1N : y1 ∈ N := hsub ⟨by rw [hy1]; linarith [hy.1], by rw [hy1]; linarith [hy.1, hy.2]⟩
  have hlt : y1 < y0 := by rw [hy1]; linarith [hy.1]
  have h1 : u y1 < u y0 := hr5 (mem_Ioi.2 hy1N.1) (mem_Ioi.2 hs) hlt
  rw [huv y1 hy1N, huv y0 hy0N] at h1
  have h2 : z y1 < z y0 :=
    (hs5.lt_iff_lt (mem_Ioi.2 (hz0 y1 hy1N)) (mem_Ioi.2 (hz0 y0 hy0N))).1 h1
  have key : ∀ t t' : ℝ, c * (s.sign * t) + d ≠ 0 → c * (s.sign * t') + d ≠ 0 →
      z t - z t' = -((a * d - b * c) * (t - t') / (D t' * D t)) := fun t t' ht ht' => by
    have e : (a * (s.sign * t) + b) * (c * (s.sign * t') + d)
        - (c * (s.sign * t) + d) * (a * (s.sign * t') + b) = (a * d - b * c) * s.sign * (t - t') := by
      ring
    simp only [hz, hD, hopp]
    rw [← mul_sub, div_sub_div _ _ ht ht', e, mul_comm (c * (s.sign * t') + d), ← mul_div_assoc,
      ← neg_div]
    congr 1
    linear_combination (-((a * d - b * c) * (t - t'))) * hss s
  have h3 := key y0 y1 hD0 (hDne y1 hy1N)
  have h4 : 0 < (a * d - b * c) * (y0 - y1) / (D y1 * D y0) :=
    div_pos (mul_pos hdet (sub_pos.2 hlt)) hy1N.2.2
  linarith

/-- Each entry of one list has a partner in the other: same bead, same component, same marks, same
surface. -/
theorem match_pieces (γ : ℝ) {n : ℕ} (A : (Fin n → Curve) → Side → Curve) (r : RawChain (Dec ⊤ n))
    (hA : ∀ i l h c, r i = some (l, h, c) → Separated (A c))
    {d d' : CutData} (hd : d.Of γ planeRegion A r) (hd' : d'.Of γ planeRegion A r) (m : ℕ)
    (hm : (d.out m).isSome) :
    ∃ m', (d'.out m').isSome ∧ d'.idx m' = d.idx m ∧ (d'.piece m').U = (d.piece m).U ∧
      (∀ s, (d.piece m).a s = (d'.piece m').a s ∧ (d.piece m).b s = (d'.piece m').b s) ∧
      Bead.of γ (fieldAt d.out m) = Bead.of γ (fieldAt d'.out m') := by
  obtain ⟨⟨l1, g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l, h, c, hr, hp, hgc⟩ := hd.1 m l1 g hg
  obtain ⟨m', hm', hi', hU'⟩ := hd'.2.2.1 (d.idx m) l h c hr _ hp
  obtain ⟨⟨l2, g'⟩, hg'⟩ := Option.isSome_iff_exists.1 hm'
  obtain ⟨l3, h3, c3, hr3, hp', hgc'⟩ := hd'.1 m' l2 g' hg'
  rw [hi', hr] at hr3
  obtain ⟨-, rfl, rfl⟩ : l = l3 ∧ h = h3 ∧ c = c3 := by
    simpa only [Option.some.injEq, Prod.mk.injEq] using hr3
  obtain ⟨⟨α, hα, hco⟩, hmarks⟩ := charts_dilate (hA _ _ _ _ hr) hp hp' hU'.symm
  refine ⟨m', hm', hi', hU', hmarks, ?_⟩
  have e1 : fieldAt d.out m = g := by simp [fieldAt, hg]
  have e2 : fieldAt d'.out m' = g' := by simp [fieldAt, hg']
  rw [e1, e2]
  have hfin : (d'.piece m').U ⊆ planeRegion := by
    obtain ⟨z, -, e⟩ := hp'.1
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨-, hdf, hinj⟩ := chart_coord (hp'.2 .left).1 hfin
  have hconf : Conf (localCoord (d'.piece m').F) hWin ⊤ := ⟨hdf, hinj, fun _ _ => trivial⟩
  have hmul := conf_mul_half hα
  have key : g = chg γ hWin (mulChart (α : ℂ)) g' := by
    rw [hgc, hgc', chg_comp γ hconf hmul]
    have hHo : IsOpen QH := isOpen_lt continuous_const Complex.continuous_im
    refine Lib.N21_2Fin.pullAdd_congr_window h (fun z hz => hco z hz) fun z hz => ?_
    have : localCoord (d.piece m).F =ᶠ[𝓝 z] (localCoord (d'.piece m').F ∘ mulChart (α : ℂ)) :=
      eventually_of_mem (hHo.mem_nhds hz) fun w hw => hco w hw
    simp only [corr, this.deriv_eq]
  refine (Quot.sound ⟨α, hα, ?_⟩).symm
  refine Prod.ext key (funext fun i => i.elim0)

/-- **The chain of pieces does not depend on the list.** -/
theorem plainBeads_unique (γ : ℝ) {n : ℕ} (A : (Fin n → Curve) → Side → Curve) (r : RawChain (Dec ⊤ n))
    (hA : ∀ i l h c, r i = some (l, h, c) → Separated (A c))
    {d d' : CutData} (hd : d.Of γ planeRegion A r) (hd' : d'.Of γ planeRegion A r) :
    plainBeads γ d.out = plainBeads γ d'.out := by
  have hsome : ∀ (e : CutData) (k : ℕ), ((e.out.map (Bead.of γ)) k).isSome = (e.out k).isSome :=
    fun e k => by simp [RawChain.map]
  have F := fun (k : {k // ((d.out.map (Bead.of γ)) k).isSome}) =>
    match_pieces γ A r hA hd hd' k.1 (hsome d k.1 ▸ k.2)
  have G := fun (k : {k // ((d'.out.map (Bead.of γ)) k).isSome}) =>
    match_pieces γ A r hA hd' hd k.1 (hsome d' k.1 ▸ k.2)
  let f : {k // ((d.out.map (Bead.of γ)) k).isSome} → {k // ((d'.out.map (Bead.of γ)) k).isSome} :=
    fun k => ⟨(F k).choose, hsome d' _ ▸ (F k).choose_spec.1⟩
  let g : {k // ((d'.out.map (Bead.of γ)) k).isSome} → {k // ((d.out.map (Bead.of γ)) k).isSome} :=
    fun k => ⟨(G k).choose, hsome d _ ▸ (G k).choose_spec.1⟩
  have gf : ∀ k, g (f k) = k := fun k => by
    refine Subtype.ext (hd.2.1 _ _ (hsome d _ ▸ (g (f k)).2) (hsome d _ ▸ k.2) ?_ ?_)
    · exact (G (f k)).choose_spec.2.1.trans (F k).choose_spec.2.1
    · exact (G (f k)).choose_spec.2.2.1.trans (F k).choose_spec.2.2.1
  have fg : ∀ k, f (g k) = k := fun k => by
    refine Subtype.ext (hd'.2.1 _ _ (hsome d' _ ▸ (f (g k)).2) (hsome d' _ ▸ k.2) ?_ ?_)
    · exact (F (g k)).choose_spec.2.1.trans (G k).choose_spec.2.1
    · exact (F (g k)).choose_spec.2.2.1.trans (G k).choose_spec.2.2.1
  have hget : ∀ (e : CutData) (k : ℕ) (hk : ((e.out.map (Bead.of γ)) k).isSome),
      ((e.out.map (Bead.of γ)) k).get hk = (lab e.out k, Bead.of γ (fieldAt e.out k)) := by
    intro e k hk
    obtain ⟨⟨l1, x⟩, hx⟩ := Option.isSome_iff_exists.1 (hsome e k ▸ hk)
    refine Option.get_of_eq_some hk ?_
    simp [RawChain.map, lab, fieldAt, hx]
  refine Quot.sound ⟨⟨f, g, gf, fg⟩, fun k => ?_, fun k k' => ?_⟩
  · rw [hget, hget]
    exact (F k).choose_spec.2.2.2.2
  · rw [hget, hget, hget, hget]
    change lab d.out k.1 < lab d.out k'.1 ↔ lab d'.out (f k).1 < lab d'.out (f k').1
    have i1 : d'.idx (f k).1 = d.idx k.1 := (F k).choose_spec.2.1
    have i2 : d'.idx (f k').1 = d.idx k'.1 := (F k').choose_spec.2.1
    have a1 : (d.piece k.1).a .left = (d'.piece (f k).1).a .left := ((F k).choose_spec.2.2.2.1 .left).1
    have a2 : (d.piece k'.1).a .left = (d'.piece (f k').1).a .left := ((F k').choose_spec.2.2.2.1 .left).1
    rw [hd.2.2.2 _ _ (hsome d _ ▸ k.2) (hsome d _ ▸ k'.2),
      hd'.2.2.2 _ _ (hsome d' _ ▸ (f k).2) (hsome d' _ ▸ (f k').2), i1, i2, a1, a2]

/-- The sector of the plane is the chain of any list of its pieces. -/
theorem cut_eq_of (γ : ℝ) {n : ℕ} (A : (Fin n → Curve) → Side → Curve) (r : RawChain (Dec ⊤ n))
    (hA : ∀ i l h c, r i = some (l, h, c) → Separated (A c))
    {d : CutData} (hd : d.Of γ planeRegion A r) : cut γ planeRegion A r = plainBeads γ d.out := by
  have H : ∃ d : CutData, d.Of γ planeRegion A r := ⟨d, hd⟩
  rw [cut, dite_eq_left H]
  exact plainBeads_unique γ A r hA H.choose_spec hd

end MoT.Pf.S19_N1
