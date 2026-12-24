import MoT.S28K1R

/-!
# Piece 28.K1, proof, part 18: the crossing of a line between two sheets

`Tms.crossing`: the projected middle line crosses the piece of a lens once, and the crossing is the traversal of the lens in the scale of
the chart of the piece.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open scoped Real

namespace MoT.S28K1

open IGBlueprint IGBlueprint.Lib MoT.For
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below lineArc Icc_cases pk lineArc_mid lt lt_strictMono unpack_pk)
open IGBlueprint.Lib.N34_5FinPrj (expPacked_pk)
open IGBlueprint.Lib.N48_4Fin

variable {a b : Passage} {l : Lens} {p : Piece} {e i ea ia ec ic : ℝ → ℝ} {S S' : ℝ}

section

variable (M : Mid a b) (H : Tms b l S S') (hi : l.incident a (a.translate 1)) (hc : Clk b e i)
include M H hi

omit H in
/-- A point of the middle line over the lens is in the lens. -/
theorem in_dom {x : ℝ} (hx : proj (b.pos x) ∈ proj '' points l.dom) : b.pos x ∈ points l.dom := by
  obtain ⟨z, hz, ez⟩ := hx
  have hS := M.sec
  have hzg := inc_sub hi hz
  obtain ⟨o1, o2⟩ := hS.proj_off hzg
  rw [ez] at o1 o2
  have hg := M.mem_gap (fun h => o1 ⟨_, h, rfl⟩) fun h => o2 ⟨_, h, rfl⟩
  exact (hS.injGap.mono hS.sub1) hg hzg ez.symm ▸ hz

/-- The middle line is in the lens at a dense set of its times. -/
theorem dens {u v : ℝ} (hu : S ≤ u) (huv : u < v) (hv : v ≤ S') : ∃ s ∈ Ioo u v, s ∈ Ioo (0:ℝ) 1 ∧ b.pos (lt s) ∈ points l.dom := by
  obtain ⟨u', h1, h2⟩ := exists_between huv
  obtain ⟨v', h3, h4⟩ := exists_between h2
  have m1 : u' ∈ Ioo (0:ℝ) 1 := ⟨(H.h0.1.trans hu).trans_lt h1, h2.trans_le (hv.trans H.h1.2)⟩
  have m2 : v' ∈ Ioo (0:ℝ) 1 := ⟨m1.1.trans h3, h4.trans_le (hv.trans H.h1.2)⟩
  obtain ⟨x, hx, hg⟩ := M.free (lt_strictMono m1 m2 h3)
  obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt x
  have k1 : u' < s := (lt_strictMono.lt_iff_lt m1 hs).1 hx.1
  have k2 : s < v' := (lt_strictMono.lt_iff_lt hs m2).1 hx.2
  refine ⟨s, ⟨h1.trans k1, k2.trans h4⟩, hs, ?_⟩
  have hS := M.sec
  obtain ⟨l', hi', hd⟩ := N40_4Fin.exists_incident hS.str.la hS.str.lc hS.str.h1 hS.str.h2 hg
  have hz : b.pos (lt s) ∈ points l'.dom := hd ▸ mem_connectedComponentIn hg
  have g1 := H.sub s ⟨hu.trans (h1.trans k1).le, (k2.trans h4).le.trans hv⟩
  rw [lineArc_mid hs] at g1
  have := hS.str.meet hi hi' g1 (subset_closure ⟨_, hz, rfl⟩) fun h =>
    (N29_5Fin.range_notMem_sides hS.str.la _).1 ((trace_pt hS.str.la h.1).choose_spec ▸ hg.1)
  exact this ▸ hz

include hc

omit M H hi in
theorem run_mid {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : (pj b).run (e s) = proj (b.pos (lt s)) := by
  rw [hc.run s (Ioo_subset_Icc_self hs), lineArc_mid hs]; exact expPacked_pk _

theorem reg_sub : (pj b).inRegion (proj '' points l.dom) ⊆ e '' Icc S S' := by
  rintro t ⟨ht, h⟩
  have hit := hc.ti ht
  rw [← hc.ei t ht] at h
  refine ⟨i t, ?_, hc.ei t ht⟩
  rcases Icc_cases hit with h0 | h0 | h0
  · rw [hc.run _ hit, h0, N29_5Fin.lineArc_zero] at h
    obtain ⟨z, -, e'⟩ := h
    rw [show expPacked (pt (-1)) = pt 0 from ite_eq_left rfl] at e'
    exact (Complex.exp_ne_zero _ (OnePoint.coe_injective e')).elim
  · rw [hc.run _ hit, h0, N29_5Fin.lineArc_one] at h
    obtain ⟨z, -, e'⟩ := h
    have h1 : pt (1:ℂ) ≠ pt (-1) := fun h => by
      have := congrArg Complex.re (OnePoint.coe_injective h); norm_num at this
    rw [show expPacked (pt 1) = pole by unfold expPacked; rw [ite_eq_right h1, ite_eq_left rfl]] at e'
    exact (OnePoint.coe_ne_infty _ e').elim
  · rw [run_mid hc h0] at h
    have hd := in_dom M hi h
    refine H.off _ hit ?_
    rw [lineArc_mid h0]; exact subset_closure ⟨_, hd, rfl⟩

omit M H hi in
theorem reg_mem {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hd : b.pos (lt s) ∈ points l.dom) : e s ∈ (pj b).inRegion (proj '' points l.dom) :=
  ⟨hc.te (Ioo_subset_Icc_self hs), by rw [run_mid hc hs]; exact ⟨_, hd, rfl⟩⟩

theorem first_mid : (pj b).firstIn (proj '' points l.dom) = e S := by
  obtain ⟨s, hs, h1, h2⟩ := dens M H hi le_rfl H.lt le_rfl
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, reg_mem hc h1 h2⟩ (fun t ht => ?_) fun w hw => ?_
  · obtain ⟨s, hs, rfl⟩ := reg_sub M H hi hc ht
    exact hc.me.monotoneOn H.h0 ⟨H.h0.1.trans hs.1, hs.2.trans H.h1.2⟩ hs.1
  · have hlt : e S < min w (e S') := lt_min hw (hc.me H.h0 H.h1 H.lt)
    have hm : min w (e S') ∈ Icc (0:ℝ) 1 := ⟨(hc.te H.h0).1.trans hlt.le, (min_le_right _ _).trans (hc.te H.h1).2⟩
    have k1 : S < i (min w (e S')) := by have := hc.mi (hc.te H.h0) hm hlt; rwa [hc.ie S H.h0] at this
    have k2 : i (min w (e S')) ≤ S' := by have := hc.mi.monotoneOn hm (hc.te H.h1) (min_le_right _ _); rwa [hc.ie S' H.h1] at this
    obtain ⟨s, hs, h1, h2⟩ := dens M H hi le_rfl k1 k2
    refine ⟨_, reg_mem hc h1 h2, ?_⟩
    have := hc.me (Ioo_subset_Icc_self h1) (hc.ti hm) hs.2
    rw [hc.ei _ hm] at this
    exact this.trans_le (min_le_left _ _)

theorem last_mid : (pj b).lastIn (proj '' points l.dom) = e S' := by
  obtain ⟨s, hs, h1, h2⟩ := dens M H hi le_rfl H.lt le_rfl
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, reg_mem hc h1 h2⟩ (fun t ht => ?_) fun w hw => ?_
  · obtain ⟨s, hs, rfl⟩ := reg_sub M H hi hc ht
    exact hc.me.monotoneOn ⟨H.h0.1.trans hs.1, hs.2.trans H.h1.2⟩ H.h1 hs.2
  · have hlt : max w (e S) < e S' := max_lt hw (hc.me H.h0 H.h1 H.lt)
    have hm : max w (e S) ∈ Icc (0:ℝ) 1 := ⟨(hc.te H.h0).1.trans (le_max_right _ _), hlt.le.trans (hc.te H.h1).2⟩
    have k1 : i (max w (e S)) < S' := by have := hc.mi hm (hc.te H.h1) hlt; rwa [hc.ie S' H.h1] at this
    have k2 : S ≤ i (max w (e S)) := by have := hc.mi.monotoneOn (hc.te H.h0) hm (le_max_right _ _); rwa [hc.ie S H.h0] at this
    obtain ⟨s, hs, h1, h2⟩ := dens M H hi k2 k1 le_rfl
    refine ⟨_, reg_mem hc h1 h2, ?_⟩
    have := hc.me (hc.ti hm) (Ioo_subset_Icc_self h1) hs.1
    rw [hc.ei _ hm] at this
    exact (le_max_left _ _).trans_lt this

/-- **The traversal of the lens** is a chord, and the chart of the lens maps it to the part of the projected line. -/
theorem trav_props : IsChord half (pt 0) pole (l.traversal b.packedLine) ∧ Grw (l.traversal b.packedLine) ∧
    (l.traversal b.packedLine).map (prc l) = (pj b).inBlock (proj '' points l.dom) := by
  have lb := M.ab.lc
  have hv := hi.1
  have hS := M.sec
  have hd := sub_pos.2 H.lt
  have hbij := hv.2.2.2.1
  set I : SphereMap := InverseOn l.chart (closure half) with hI
  have mt : ∀ {x : ℝ}, x ∈ Icc (0:ℝ) 1 → S + (S' - S) * x ∈ Icc S S' := fun {x} hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have m1 : ∀ {t : ℝ}, t ∈ Icc S S' → t ∈ Icc (0:ℝ) 1 := fun ht => ⟨H.h0.1.trans ht.1, ht.2.trans H.h1.2⟩
  have hin : ∀ y ∈ closure l.room, I y ∈ closure half ∧ l.chart (I y) = y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
    rw [hI, N6_4Fin.inverseOn_eq hbij.injOn hx]; exact ⟨hx, rfl⟩
  have hc1 : ContinuousOn I ((fun t => pt (lineArc b.pos t)) '' Icc S S') :=
    (N29_8Prop.continuousOn_inverse hv).mono (by rintro _ ⟨t, ht, rfl⟩; exact H.sub t ht)
  have hA : ContinuousOn (fun x : ℝ => pt (lineArc b.pos (S + (S' - S) * x))) (Icc 0 1) :=
    (N77_2Fin.arc_cont lb).comp (by fun_prop) fun x hx => m1 (mt hx)
  have hF : ContinuousOn (fun x : ℝ => I (pt (lineArc b.pos (S + (S' - S) * x)))) (Icc 0 1) :=
    hc1.comp hA fun x hx => ⟨_, mt hx, rfl⟩
  obtain ⟨ψ, hψ⟩ := N29_5Fin.packed_par lb
  have hT : l.traversal b.packedLine = Curve.ofFun fun x => I (pt (lineArc b.pos (S + (S' - S) * x))) := by
    unfold Lens.traversal
    rw [H.en, H.ex, N29_8Prop.par_between_map hψ H.h0 H.h1 H.lt hc1]
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  have e1 : ∀ x ∈ Icc (0:ℝ) 1, prc l (I (pt (lineArc b.pos (S + (S' - S) * x)))) = (pj b).run (e (S + (S' - S) * x)) := fun x hx => by
    rw [hc.run _ (m1 (mt hx))]
    show expPacked (l.chart (I _)) = _
    rw [(hin _ (H.sub _ (mt hx))).2]
  have z0 : pt 0 ∈ closure half := N17_2Chart.pt_zero_mem
  have z1 : pole ∈ closure half := N4_5.pole_mem_closure_half
  refine ⟨?_, ?_, ?_⟩
  · rw [hT]
    refine ⟨hφ.start.trans ?_, hφ.finish.trans ?_, hφ.trace.subset.trans ?_⟩
    · show I (pt (lineArc b.pos (S + (S' - S) * 0))) = _
      rw [mul_zero, add_zero, ← H.en]; exact N6_4Fin.inverseOn_eq hbij.injOn z0
    · show I (pt (lineArc b.pos (S + (S' - S) * 1))) = _
      rw [mul_one, add_sub_cancel, ← H.ex]; exact N6_4Fin.inverseOn_eq hbij.injOn z1
    · rintro _ ⟨x, hx, rfl⟩
      exact (hin _ (H.sub _ (mt hx))).1
  · rw [hT]
    refine grw_clocked hφ fun u v h0 h h1 => ?_
    obtain ⟨s, hs, hs1, hs2⟩ := dens M H hi (u := S + (S' - S) * u) (v := S + (S' - S) * v) (by nlinarith) (by nlinarith) (by nlinarith)
    refine ⟨(s - S) / (S' - S), ⟨by rw [lt_div_iff₀ hd]; linarith [hs.1], by rw [div_lt_iff₀ hd]; linarith [hs.2]⟩, ?_⟩
    show I (pt (lineArc b.pos (S + (S' - S) * ((s - S) / (S' - S))))) ∈ half
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel, lineArc_mid hs1]
    obtain ⟨y, hy, hye⟩ := hv.1.2.2.1.surjOn (show pt (b.pos (lt s)) ∈ onSphere l.dom from ⟨_, hs2, rfl⟩)
    obtain ⟨w, hw, hwe⟩ := hv.2.1 hy
    have h2 : w = b.pos (lt s) := by
      have : pt (unpack (l.chart y)) = pt (b.pos (lt s)) := hye
      rw [← hwe, N29_5Fin.packed_eq, unpack_pk] at this; exact OnePoint.coe_injective this
    rw [show pt (pk (b.pos (lt s))) = l.chart y by rw [← hwe, h2]; rfl, hI, N6_4Fin.inverseOn_eq hbij.injOn (subset_closure hy)]
    exact hy
  · have hP : ContinuousOn (fun x : ℝ => prc l (I (pt (lineArc b.pos (S + (S' - S) * x))))) (Icc 0 1) :=
      (prc_cont hS.str hi).comp hF fun x hx => (hin _ (H.sub _ (mt hx))).1
    rw [hT, N62_7Fin.map_ofFun hF hP]
    unfold Curve.inBlock
    rw [first_mid M H hi hc, last_mid M H hi hc]
    have hd' : 0 < e S' - e S := sub_pos.2 (hc.me H.h0 H.h1 H.lt)
    have hle : ∀ t ∈ Icc S S', e S ≤ e t ∧ e t ≤ e S' := fun t ht =>
      ⟨hc.me.monotoneOn H.h0 (m1 ht) ht.1, hc.me.monotoneOn (m1 ht) H.h1 ht.2⟩
    refine N62_7Fin.ofFun_reparam (g := fun s => (pj b).run (e S + (e S' - e S) * s))
      (φ := fun u => (e (S + (S' - S) * u) - e S) / (e S' - e S)) ?_ ⟨fun u hu u' hu' h => ?_, fun u hu => ?_, fun s hs => ?_⟩ fun u hu => ?_
    · exact ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn
    · exact div_le_div_of_nonneg_right (sub_le_sub_right (hc.me.monotoneOn (m1 (mt hu)) (m1 (mt hu')) (by nlinarith)) _) hd'.le
    · have := hle _ (mt hu)
      exact ⟨div_nonneg (by linarith) hd'.le, (div_le_one hd').2 (by linarith)⟩
    · have h1 : e S + (e S' - e S) * s ∈ Icc (e S) (e S') := ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      obtain ⟨t, ht, e'⟩ := intermediate_value_Icc H.lt.le (hc.ce.mono fun t ht => m1 ht) h1
      refine ⟨(t - S) / (S' - S), ⟨div_nonneg (by linarith [ht.1]) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩, ?_⟩
      show (e (S + (S' - S) * ((t - S) / (S' - S))) - e S) / (e S' - e S) = s
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel, e', add_sub_cancel_left, mul_div_cancel_left₀ _ hd'.ne']
    · show (pj b).run (e S + (e S' - e S) * ((e (S + (S' - S) * u) - e S) / (e S' - e S))) = _
      rw [mul_div_cancel₀ _ hd'.ne', add_sub_cancel]
      exact (e1 u hu).symm

end

end MoT.S28K1
