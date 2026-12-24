import MoT.S28K1K
import IGBlueprint.Lib.N4_6LiftFactor

/-!
# Piece 28.K1, proof, part 11: a curve crosses each piece once

`cancel`: a chord is determined by its image under a chart which may glue boundary points. `inBlock_out`: the part of the outward curve
between its first and its last time in a lens is the reversed chord of the lens. `exists_crossing`, `unique_crossing`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace MoT.S28K1

open IGBlueprint IGBlueprint.Lib MoT.For
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below lineArc Icc_cases pk)
open IGBlueprint.Lib.N29_7Fin (LiftOK Walls mem_clH ofReal_clH half_mem exists_walls)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N74_3Fin (fr)

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {e i e' i' e₁ i₁ : ℝ → ℝ} {l : Lens} {p : Piece}

/-- The curve is in the open half-plane at a dense set of times. -/
def Grw (b : Curve) : Prop := ∀ v₀ v₁ : ℝ, 0 ≤ v₀ → v₀ < v₁ → v₁ ≤ 1 → ∃ v ∈ Ioo v₀ v₁, b.run v ∈ half

theorem zero_notMem_half : pt 0 ∉ half := fun ⟨_, hz, e⟩ => zero_notMem_H (OnePoint.coe_injective e ▸ hz)

/-- **A chord is determined by its image** under a chart which is injective inside and glues only countably many boundary points. -/
theorem cancel {F : SphereMap} {V : Region} {b d : Curve} (hF : ContinuousOn F (closure half)) (hi : InjOn F half) (hm : MapsTo F half V)
    (ho : ∀ x ∈ closure half, F x ∈ V → x ∈ half) (hc : ∀ y, (closure half ∩ F ⁻¹' {y}).Countable) (hb0 : b.run 0 = pt 0)
    (hd0 : d.run 0 = pt 0) (hb : b.trace ⊆ closure half) (hd : d.trace ⊆ closure half) (hg : Grw d) (he : b.map F = d.map F) : b = d := by
  have cb : ContinuousOn (F ∘ b.run) (Icc 0 1) := hF.comp (N17_2Window.continuous_run b).continuousOn fun u hu => hb ⟨u, hu, rfl⟩
  have cd : ContinuousOn (F ∘ d.run) (Icc 0 1) := hF.comp (N17_2Window.continuous_run d).continuousOn fun u hu => hd ⟨u, hu, rfl⟩
  obtain ⟨χ, hX⟩ := N62_7Fin.exists_clocked cb
  obtain ⟨ψ, hY⟩ := N62_7Fin.exists_clocked cd
  have hX' : ∀ u ∈ Icc (0:ℝ) 1, (b.map F).run (χ u) = F (b.run u) := hX.run
  have hY' : ∀ u ∈ Icc (0:ℝ) 1, (d.map F).run (ψ u) = F (d.run u) := hY.run
  have h0 : F (pt 0) ∉ V := fun h => zero_notMem_half (ho _ N17_2Chart.pt_zero_mem h)
  obtain ⟨v, hv, hvh⟩ := hg 0 1 le_rfl zero_lt_one le_rfl
  have hvI := Ioo_subset_Icc_self hv
  obtain ⟨w, hw, hwe⟩ := hX.surj (hY.maps hvI)
  have hbw : F (b.run w) = F (d.run v) := by rw [← hX' w hw, ← hY' v hvI, hwe, he]
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have z0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  refine N4_6LiftFactor.lift_eq_of_dense_unique hK hF hb hd (fun y => ?_) ?_ ?_ he ?_
  · have := (hc y).totallySeparatedSpace
    exact totallyDisconnectedSpace_subtype_iff.1 inferInstance
  · refine N6_3.clock_pos_of_ne (u := ⟨w, hw⟩) (Ne.symm ?_)
    show F (b.rep 0) ≠ F (b.rep ⟨w, hw⟩)
    rw [← N1_2.run_eq_rep b 0, ← N1_2.run_eq_rep b ⟨w, hw⟩, z0, hb0, hbw]
    exact fun h => h0 (h ▸ hm hvh)
  · refine N6_3.clock_pos_of_ne (u := ⟨v, hvI⟩) (Ne.symm ?_)
    show F (d.rep 0) ≠ F (d.rep ⟨v, hvI⟩)
    rw [← N1_2.run_eq_rep d 0, ← N1_2.run_eq_rep d ⟨v, hvI⟩, z0, hd0]
    exact fun h => h0 (h ▸ hm hvh)
  · let P : unitInterval → unitInterval := fun u => ⟨ψ u, hY.maps u.2⟩
    have hP : Continuous P := (continuousOn_iff_continuous_domRestrict.1 hY.toClk.cont).subtype_mk _
    have hs : Surjective P := fun v => by
      obtain ⟨u, hu, e⟩ := hY.surj v.2
      exact ⟨⟨u, hu⟩, Subtype.ext e⟩
    have hD : Dense {u : unitInterval | d.run u ∈ half} := dense_of_exists_between fun x y hxy => by
      obtain ⟨v, hv, h⟩ := hg x y x.2.1 hxy y.2.2
      exact ⟨⟨v, x.2.1.trans hv.1.le, hv.2.le.trans y.2.2⟩, h, hv.1, hv.2⟩
    refine (hs.denseRange.dense_image hP hD).mono ?_
    rintro _ ⟨u, hu, rfl⟩ x hx y hy ex ey
    have hr : (d.map F).rep (P u) = F (d.run u) := by rw [← N1_2.run_eq_rep]; exact hY' u u.2
    rw [hr] at ex ey
    exact hi (ho x hx (ex ▸ hm hu)) (ho y hy (ey ▸ hm hu)) (ex.trans ey.symm)

/-- Only countably many points of the closed half-plane have the same image. -/
theorem prc_fibre (hS : Str a c) (hi : l.incident a c) (y : Sph) : (closure half ∩ prc l ⁻¹' {y}).Countable := by
  obtain ⟨hl, -⟩ := exists_walls hS.la hS.lc hi.1 hi.2.2
  by_cases h0 : ∃ z₀ ∈ closure H \ {0}, prc l (pt z₀) = y
  swap
  · refine ((countable_singleton pole).insert (pt 0)).mono ?_
    rintro x ⟨hx, e⟩
    induction x using OnePoint.rec with
    | infty => exact .inr rfl
    | coe z =>
      by_cases hz : z = 0
      · exact .inl (congrArg pt hz)
      · exact (h0 ⟨z, ⟨mem_clH.2 (N1_1.mem_closure_half hx), hz⟩, e⟩).elim
  · obtain ⟨z₀, hz₀, e₀⟩ := h0
    have hs : ∀ n : ℤ, {x | ∃ z ∈ closure H \ {0}, x = pt z ∧ l.liftMap z = deck n (l.liftMap z₀)}.Subsingleton := by
      rintro n _ ⟨z, hz, rfl, h⟩ _ ⟨z', hz', rfl, h'⟩
      rw [hl.inj hz hz' (h.trans h'.symm)]
    refine (((countable_iUnion fun n => (hs n).countable).insert pole).insert (pt 0)).mono ?_
    rintro x ⟨hx, e⟩
    induction x using OnePoint.rec with
    | infty => exact .inr (.inl rfl)
    | coe z =>
      by_cases hz : z = 0
      · exact .inl (congrArg pt hz)
      · have hz' : z ∈ closure H \ {0} := ⟨mem_clH.2 (N1_1.mem_closure_half hx), hz⟩
        have e : prc l (pt z) = y := e
        rw [← e₀, prc_mid hl hz', prc_mid hl hz₀] at e
        obtain ⟨n, hn⟩ := deck_exp e
        exact .inr (.inr (mem_iUnion.2 ⟨n, z, hz', rfl, hn⟩))

/-- A path point over a lens is a point of the chord of this lens. -/
theorem mem_dom (H : Run a c T B φ S) (hS : Sec a c) (hl : l ∈ T) {x : ℝ} (hx : proj (S x) ∈ proj '' points l.dom) :
    S x ∈ points l.dom ∧ x ∈ φ l '' Ioo 0 1 := by
  obtain ⟨z, hz, ez⟩ := hx
  have hi := H.inc l hl
  have hzg : z ∈ a.gapRegion c := inc_sub hi hz
  obtain ⟨o1, o2⟩ := hS.proj_off hzg
  rw [ez] at o1 o2
  have na : S x ∉ range a.pos := fun h => o1 ⟨_, h, rfl⟩
  have nc : S x ∉ range c.pos := fun h => o2 ⟨_, h, rfl⟩
  obtain ⟨g1, g2⟩ := H.in_gap x
  have hg : S x ∈ a.gapRegion c :=
    ⟨by_contra fun h => na (N29_5Fin.mem_range_of_notMem H.str.la h g1), by_contra fun h => nc (N29_5Fin.mem_range_of_notMem H.str.lc g2 h)⟩
  have e1 : S x = z := (hS.injGap.mono hS.sub1) hg hzg ez.symm
  have hd : S x ∈ points l.dom := e1 ▸ hz
  refine ⟨hd, ?_⟩
  rcases H.cov x with ⟨l', hl', v, hv, e2⟩ | h
  · have h1 : pt (pk (S x)) ∈ closure l'.room := by
      have := H.stp_room hl' (Ioo_subset_Icc_self hv)
      rwa [stp_sig, e2] at this
    have h2 : pt (pk (S x)) ∈ closure l.room := subset_closure ⟨S x, hd, rfl⟩
    have h3 := H.str.meet hi (H.inc l' hl') h2 h1 fun h => na (trace_pt H.str.la h.1)
    rw [H.one l hl l' hl' h3]
    exact ⟨v, hv, e2⟩
  · exact (na h.1).elim

/-- At the half-plane times of its chord the path is inside the lens. -/
theorem half_dom (H : Run a c T B φ S) (hl : l ∈ T) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hb : (B l).run v ∈ half) : S (φ l v) ∈ points l.dom := by
  obtain ⟨hL, -⟩ := exists_walls H.str.la H.str.lc (H.inc l hl).1 (H.inc l hl).2.2
  obtain ⟨z, hz, e⟩ := N17_2Raw.mapsTo_exchange_half hb
  rw [H.path l hl v hv]
  show unpack (l.chart (exchange ((B l).run v))) ∈ _
  rw [← e]; exact hL.maps hz

/-- The projected path in a lens. -/
theorem prc_path (H : Run a c T B φ S) (hl : l ∈ T) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    proj (S (φ l v)) = prc l (exchange ((B l).run v)) := by
  show _ = expPacked (l.chart (exchange ((B l).run v)))
  rw [← H.toBase.lp_packed hl hv, H.path l hl v hv]
  exact (N34_5FinPrj.expPacked_pk _).symm

/-- The time of the outward curve at the time `v` of the chord of `l`. -/
def oti (e : ℝ → ℝ) (φ : Lens → ℝ → ℝ) (l : Lens) (v : ℝ) : ℝ := e (1 - Real.sigmoid (φ l v))

section times

variable (H : Run a c T B φ S) (hO : Ock S e i) (hl : l ∈ T)
include H hO hl

omit H hl in
theorem oti_mem {v : ℝ} : oti e φ l v ∈ Ioo (0:ℝ) 1 := hO.te' (flip_mem' (sig_mem _))

theorem oti_run {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : (out S).run (oti e φ l v) = prc l (exchange ((B l).run v)) := by
  unfold oti
  rw [hO.run _ (Ioo_subset_Icc_self (flip_mem' (sig_mem _))), sub_sub_cancel, estp_mid S (sig_mem _), lt_sig]
  exact prc_path H hl hv

theorem oti_anti : StrictAntiOn (oti e φ l) (Icc 0 1) := fun v hv v' hv' h =>
  hO.me (Ioo_subset_Icc_self (flip_mem' (sig_mem _))) (Ioo_subset_Icc_self (flip_mem' (sig_mem _)))
    (by have := H.toBase.sig_mono hl hv hv' h; linarith)

theorem oti_cont : ContinuousOn (oti e φ l) (Icc 0 1) :=
  hO.ce.comp (continuousOn_const.sub (continuous_sigmoid.comp_continuousOn (H.cont l hl))) fun _ _ =>
    Ioo_subset_Icc_self (flip_mem' (sig_mem _))

theorem region_sub (hS : Sec a c) : (out S).inRegion (proj '' points l.dom) ⊆ oti e φ l '' Ioo 0 1 := by
  rintro t ⟨ht, h⟩
  rcases Icc_cases ht with rfl | rfl | h'
  · rw [hO.run_zero] at h
    obtain ⟨z, -, e⟩ := h; exact (Complex.exp_ne_zero _ (OnePoint.coe_injective e)).elim
  · rw [hO.run_one] at h
    obtain ⟨z, -, e⟩ := h; exact (OnePoint.coe_ne_infty _ e).elim
  · rw [hO.run_inv h'] at h
    obtain ⟨-, v, hv, e⟩ := mem_dom H hS hl h
    refine ⟨v, hv, ?_⟩
    unfold oti
    rw [e, sig_lt (flip_mem' (hO.ti' h')), sub_sub_cancel, hO.ei t ht]

theorem region_half {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hb : (B l).run v ∈ half) : oti e φ l v ∈ (out S).inRegion (proj '' points l.dom) := by
  refine ⟨Ioo_subset_Icc_self (oti_mem hO), ?_⟩
  rw [oti_run H hO hl hv, ← prc_path H hl hv]
  exact ⟨_, half_dom H hl hv hb, rfl⟩

theorem firstIn_out (hS : Sec a c) (hg : Grw (B l)) : (out S).firstIn (proj '' points l.dom) = oti e φ l 1 := by
  obtain ⟨v, hv, hb⟩ := hg 0 1 le_rfl zero_lt_one le_rfl
  refine IsGLB.csInf_eq ⟨fun t ht => ?_, fun m hm => ?_⟩ ⟨_, region_half H hO hl (Ioo_subset_Icc_self hv) hb⟩
  · obtain ⟨v, hv, rfl⟩ := region_sub H hO hl hS ht
    exact ((oti_anti H hO hl) (Ioo_subset_Icc_self hv) i1 hv.2).le
  · by_contra! hn
    have h1 := (oti_cont H hO hl) 1 i1
    have h2 : ∀ᶠ v in 𝓝[Icc 0 1] (1:ℝ), oti e φ l v < m := h1.eventually (gt_mem_nhds hn)
    obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
    obtain ⟨v, hv, hb⟩ := hg (max 0 (1 - ε)) 1 (le_max_left _ _) (max_lt zero_lt_one (by linarith)) le_rfl
    have hvI : v ∈ Icc (0:ℝ) 1 := ⟨(le_max_left _ _).trans hv.1.le, hv.2.le⟩
    have h4 : oti e φ l v < m := h3 ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [(le_max_right (0:ℝ) (1 - ε)).trans_lt hv.1, hv.2], hvI⟩
    exact absurd (hm (region_half H hO hl hvI hb)) (not_le.2 h4)

theorem lastIn_out (hS : Sec a c) (hg : Grw (B l)) : (out S).lastIn (proj '' points l.dom) = oti e φ l 0 := by
  obtain ⟨v, hv, hb⟩ := hg 0 1 le_rfl zero_lt_one le_rfl
  refine IsLUB.csSup_eq ⟨fun t ht => ?_, fun m hm => ?_⟩ ⟨_, region_half H hO hl (Ioo_subset_Icc_self hv) hb⟩
  · obtain ⟨v, hv, rfl⟩ := region_sub H hO hl hS ht
    exact ((oti_anti H hO hl) i0 (Ioo_subset_Icc_self hv) hv.1).le
  · by_contra! hn
    have h1 := (oti_cont H hO hl) 0 i0
    have h2 : ∀ᶠ v in 𝓝[Icc 0 1] (0:ℝ), m < oti e φ l v := h1.eventually (lt_mem_nhds hn)
    obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
    obtain ⟨v, hv, hb⟩ := hg 0 (min 1 ε) le_rfl (lt_min zero_lt_one hε) (min_le_left _ _)
    have hvI : v ∈ Icc (0:ℝ) 1 := ⟨hv.1.le, hv.2.le.trans (min_le_left _ _)⟩
    have h4 : m < oti e φ l v := h3 ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2.trans_le (min_le_right (1:ℝ) ε)], hvI⟩
    exact absurd (hm (region_half H hO hl hvI hb)) (not_le.2 h4)

/-- **The part of the outward curve in a lens** is the reversed chord. -/
theorem inBlock_out (hS : Sec a c) (hg : Grw (B l)) :
    (out S).inBlock (proj '' points l.dom) = Curve.ofFun fun u => prc l (exchange ((B l).run (1 - u))) := by
  unfold Curve.inBlock
  rw [firstIn_out H hO hl hS hg, lastIn_out H hO hl hS hg]
  have ha := oti_anti H hO hl
  have hd : 0 < oti e φ l 0 - oti e φ l 1 := sub_pos.2 (ha i0 i1 zero_lt_one)
  have hle : ∀ v ∈ Icc (0:ℝ) 1, oti e φ l 1 ≤ oti e φ l v ∧ oti e φ l v ≤ oti e φ l 0 := fun v hv =>
    ⟨ha.antitoneOn hv i1 hv.2, ha.antitoneOn i0 hv hv.1⟩
  refine (N62_7Fin.ofFun_reparam (g := fun s => (out S).run (oti e φ l 1 + (oti e φ l 0 - oti e φ l 1) * s))
    (φ := fun u => (oti e φ l (1 - u) - oti e φ l 1) / (oti e φ l 0 - oti e φ l 1)) ?_ ⟨fun u hu u' hu' h => ?_, fun u hu => ?_, fun s hs => ?_⟩
    fun u hu => ?_).symm
  · exact ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn
  · refine div_le_div_of_nonneg_right (sub_le_sub_right (ha.antitoneOn (flip_mem hu') (flip_mem hu) (by linarith)) _) hd.le
  · have := hle _ (flip_mem hu)
    exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  · have h1 : oti e φ l 1 + (oti e φ l 0 - oti e φ l 1) * s ∈ Icc (oti e φ l 1) (oti e φ l 0) :=
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    obtain ⟨v, hv, e⟩ := intermediate_value_Icc' zero_le_one (oti_cont H hO hl) h1
    refine ⟨1 - v, flip_mem hv, ?_⟩
    simp only [sub_sub_cancel]
    rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne']
  · rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    exact oti_run H hO hl (flip_mem hu)

end times

end MoT.S28K1
