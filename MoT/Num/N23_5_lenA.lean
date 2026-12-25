import MoT.Num.N23_5_lengthDef
import MoT.S11C3O
import MoT.S15A51D
import MoT.S12E1A
import MoT.S13C1
import MoT.S13KE
import MoT.S13OA
import MoT.S13P2B
import MoT.S13P1A
import MoT.S12NC
import MoT.S12G
import MoT.S12E1A
import IGBlueprint.Lib.N6_6
import MoT.Pf.S18_N4g

/-! # 23.5, d, step (a): the two lengths agree in the wedge of weight `4`

The cut of the wedge of weight `4` by an independent `SLE_{γ²}` gives two wedges of weight `2` with matching lengths
(`S11C3.first_cut_aux`). The charts of the two pieces are charts of the two components of `ℍ` off the chord, so the two
bank lengths, carried to the time of the chord, are one measure. Any other chart of a component differs by a real Möbius
map, and the rule of the length is carried by it. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib MoT.Sfc MoT.Anc MoT.Sk11
open QuantumZipper.CA (realMobius realMobius_mem_H)

namespace MoT.N23.Piece

local notation "QH" => QuantumZipper.H

/-- The chart of a component of `ℍ` off the chord: `v` is the time of the chord on its ray of length, the other ray of the
chart is outside `ℍ`. -/
structure Bank (c : Curve) (t : Side) (G : SphereMap) (v : ℝ → ℝ) : Prop where
  chart : Extended G half (S13K.part c t)
  zero : G (pt 0) = pt 0
  inf : G pole = pole
  cont : ContinuousOn v (Ioi 0)
  mono : StrictMonoOn v (Ioi 0)
  image : v '' Ioi 0 = Ioo 0 1
  run : ∀ x > 0, G (realPt (t.opp.sign * x)) = c.run (v x)
  off : ∀ x > 0, G (realPt (t.sign * x)) ∉ half

theorem realPt_notMem_half (x : ℝ) : realPt x ∉ half := by
  rintro ⟨z, hz, e⟩
  have h1 : z = (x : ℂ) := OnePoint.coe_injective e
  have h2 : 0 < z.im := hz
  rw [h1, Complex.ofReal_im] at h2
  exact lt_irrefl _ h2

theorem pole_notMem_half : pole ∉ half := by
  rintro ⟨z, -, e⟩
  exact OnePoint.coe_ne_infty z e

theorem sign_opp (t : Side) : t.opp.sign = -t.sign := by cases t <;> simp [Side.opp, Side.sign]

theorem sign_mul_sign (t : Side) (x : ℝ) : t.sign * (t.sign * x) = x := by cases t <;> simp [Side.sign]

theorem bank_of_piece {c : Curve} {t : Side} {p : Piece} (hc : S13K.Nice c)
    (hp : IsPiece half (walls (sideOf t) fun _ : Fin 1 => c) p) : Bank c t p.F (p.u t.opp) := by
  obtain ⟨q, hq, hs, e, ha, hb⟩ := S13C1.piece_pocket_times hc.good hp
  obtain ⟨q', hq', hs', h0, h1, -⟩ := hc.one t
  obtain ⟨-, h2, h3⟩ := S12G.same_pocket hc.good hq hq' (hc.uniq q q' hq hq' (hs.trans hs'.symm))
  have ha' : p.a t.opp = 0 := by rw [← ha, h2, h0]
  have hb' : p.b t.opp = 1 := by rw [← hb, h3, h1]
  have hU : p.U = S13K.part c t := by rw [← e, ← hs, hc.part_eq hq]
  have hw : walls (sideOf t) (fun _ : Fin 1 => c) t.opp = c := by cases t <;> rfl
  have hr : walls (sideOf t) (fun _ : Fin 1 => c) t = rayCurve t := by cases t <;> rfl
  obtain ⟨hch, -, -, -, hcont, hmono, himg, hval⟩ := hp.2 t.opp
  rw [hw, ha', hb'] at hch
  rw [ha', hb'] at himg
  rw [hw] at hval
  have c0 : c.run 0 = pt 0 := hc.good.2.1
  have c1 : c.run 1 = pole := hc.good.2.2.1
  refine ⟨hU ▸ hch.1, hch.2.1.trans c0, hch.2.2.trans c1, hcont, hmono, himg, hval, fun x hx => ?_⟩
  obtain ⟨-, ha0, -, hb1, -, -, himg', hval'⟩ := hp.2 t
  rw [hr] at hval'
  rw [hval' x hx]
  have hm : p.u t x ∈ Ioo (p.a t) (p.b t) := himg' ▸ mem_image_of_mem _ hx
  have h4 : (rayCurve t).run (p.u t x) ∈ t.physicalRay := by
    rw [← S12E1.ray_open t]
    exact mem_image_of_mem _ ⟨ha0.trans_lt hm.1, hm.2.trans_le hb1⟩
  obtain ⟨y, -, h5⟩ := h4
  rw [← h5]
  exact realPt_notMem_half y

theorem comp_part {c : Curve} {t : Side} {z : Sph} (hc : S13K.Nice c) (hz : z ∈ S13K.part c t) :
    connectedComponentIn (half \ c.trace) z = S13K.part c t := by
  have hsub := S13K.part_sub c
  have hzm : z ∈ half \ c.trace := hsub t hz
  have hd : Disjoint (S13K.part c t) (S13K.part c t.opp) := (hc.disjoint' t).symm
  refine Subset.antisymm ?_ ((hc.region t).2.isPreconnected.subset_connectedComponentIn hz (hsub t))
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (hc.region t).1 (hc.region t.opp).1 hd
    (fun w hw => ?_) ⟨z, mem_connectedComponentIn hzm, hz⟩
  obtain ⟨s, hs⟩ := hc.cover (connectedComponentIn_subset _ _ hw)
  have : s = t ∨ s = t.opp := by cases s <;> cases t <;> simp [Side.opp]
  rcases this with rfl | rfl
  · exact Or.inl hs
  · exact Or.inr hs

/-- At a real point which the Möbius map sends to infinity the chart takes its value at infinity. -/
theorem boundary_pole {F G : SphereMap} (hF : ContinuousOn F (closure half)) (hG : ContinuousOn G (closure half))
    {a b c e : ℝ} (hdet : 0 < a * e - b * c) (hg : ∀ z ∈ QH, F (pt z) = G (pt (realMobius a b c e z))) {x : ℝ}
    (hx : c * x + e = 0) : F (realPt x) = G pole := by
  have := N6_6.neBot_real x
  have h1 : Tendsto (fun z : ℂ => F (pt z)) (𝓝[QH] (x : ℂ)) (𝓝 (F (realPt x))) :=
    N6_6.tendsto_chart hF (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) self_mem_nhdsWithin
  have hnum : (a : ℂ) * x + b ≠ 0 := by
    intro h
    have h' : a * x + b = 0 := by exact_mod_cast h
    have : a * e - b * c = 0 := by linear_combination (-c) * h' + a * hx
    exact hdet.ne' this
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_add] at hx
    rw [h, hx] at hdet
    simp at hdet
  have hden : Tendsto (fun z : ℂ => ‖(c : ℂ) * z + e‖) (𝓝[QH] (x : ℂ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : (c : ℂ) * x + e = 0 := by exact_mod_cast hx
      have : Tendsto (fun z : ℂ => ‖(c : ℂ) * z + e‖) (𝓝 (x : ℂ)) (𝓝 ‖(c : ℂ) * x + e‖) :=
        (by fun_prop : Continuous fun z : ℂ => ‖(c : ℂ) * z + e‖).tendsto _
      rw [h0, norm_zero] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    · filter_upwards [self_mem_nhdsWithin] with z hz
      refine norm_pos_iff.2 fun h => ?_
      have h2 := congrArg Complex.im h
      simp [hc0] at h2
      have h3 : 0 < z.im := hz
      exact h3.ne' h2
  have hM : Tendsto (fun z : ℂ => realMobius a b c e z) (𝓝[QH] (x : ℂ)) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have hn : Tendsto (fun z : ℂ => ‖(a : ℂ) * z + b‖) (𝓝[QH] (x : ℂ)) (𝓝 ‖(a : ℂ) * x + b‖) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop : Continuous fun z : ℂ => ‖(a : ℂ) * z + b‖).tendsto _)
    refine (hn.pos_mul_atTop (norm_pos_iff.2 hnum) (tendsto_inv_nhdsGT_zero.comp hden)).congr fun z => ?_
    show ‖(a : ℂ) * z + b‖ * ‖(c : ℂ) * z + e‖⁻¹ = ‖realMobius a b c e z‖
    rw [← div_eq_mul_inv, ← norm_div]
    rfl
  have h2 : Tendsto (fun z : ℂ => G (pt (realMobius a b c e z))) (𝓝[QH] (x : ℂ)) (𝓝 (G pole)) := by
    have hcl : pole ∈ closure half := by
      refine mem_closure_of_tendsto (b := 𝓝[QH] (x : ℂ)) (f := fun z => pt (realMobius a b c e z)) ?_ ?_
      · exact (OnePoint.tendsto_coe_infty.mono_left (by rw [coclosedCompact_eq_cocompact])).comp hM
      · filter_upwards [self_mem_nhdsWithin] with z hz using ⟨_, realMobius_mem_H hdet hz, rfl⟩
    refine (hG pole hcl).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (OnePoint.tendsto_coe_infty.mono_left (by rw [coclosedCompact_eq_cocompact])).comp hM
    · filter_upwards [self_mem_nhdsWithin] with z hz using subset_closure ⟨_, realMobius_mem_H hdet hz, rfl⟩
  exact tendsto_nhds_unique h1 (h2.congr' (by
    filter_upwards [self_mem_nhdsWithin] with z hz using (hg z hz).symm))

/-- A chart from the side `i` with a non-empty arc is the chart of the component on the side `i`, after a real Möbius map. -/
theorem half_chart_bank {c : Curve} (hc : S13K.Nice c) {G : Side → SphereMap} {v : Side → ℝ → ℝ}
    (hB : ∀ t, Bank c t (G t) (v t)) {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (hh : HalfChart c i F J u)
    (hJ : J.Nonempty) :
    ∃ a b d e : ℝ, 0 < a * e - b * d ∧ (∀ z ∈ QH, F (pt z) = G i (pt (realMobius a b d e z))) ∧
      ∀ x ∈ J, d * x + e ≠ 0 ∧ 0 < i.opp.sign * ((a * x + b) / (d * x + e)) ∧
        u x = v i (i.opp.sign * ((a * x + b) / (d * x + e))) := by
  obtain ⟨U, hU, hF⟩ := hh.comp
  obtain ⟨z0, hz0, rfl⟩ := hU
  obtain ⟨t, ht⟩ := hc.cover hz0
  rw [comp_part hc ht] at hF
  have hpole : pole ∉ S13K.part c t := fun h => pole_notMem_half (S13K.part_sub c t h).1
  obtain ⟨a, b, d, e, hdet, hFG⟩ := Pf.S18_N4e.two_charts hF (hB t).chart hpole
  have hFc : ContinuousOn F (closure half) := hF.2
  have hGc : ContinuousOn (G t) (closure half) := (hB t).chart.2
  have key : ∀ x ∈ J, d * x + e ≠ 0 ∧ 0 < t.opp.sign * ((a * x + b) / (d * x + e)) ∧
      u x = v t (t.opp.sign * ((a * x + b) / (d * x + e))) := by
    intro x hx
    have hux := hh.maps hx
    have hval := hh.value x hx
    have huI : u x ∈ unitInterval := ⟨hux.1.le, hux.2.le⟩
    have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
    have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
    have c0 : c.run 0 = pt 0 := hc.good.2.1
    have c1 : c.run 1 = pole := hc.good.2.2.1
    have hne0 : F (realPt x) ≠ pt 0 := fun h => by
      have := hc.good.1 huI h0I ((hval.symm.trans h).trans c0.symm)
      exact hux.1.ne' this
    have hne1 : F (realPt x) ≠ pole := fun h => by
      have := hc.good.1 huI h1I ((hval.symm.trans h).trans c1.symm)
      exact hux.2.ne this
    have hin : F (realPt x) ∈ half := by
      rw [hval]
      refine hc.mem_half ⟨u x, huI, rfl⟩ (fun h => hne0 ?_) (fun h => hne1 ?_)
      · rw [hval, h, c0]
      · rw [hval, h, c1]
    have hd : d * x + e ≠ 0 := fun h =>
      hne1 ((boundary_pole hFc hGc hdet hFG h).trans (hB t).inf)
    have hbv := Pf.S18_N4e.boundary_value hFc hGc hdet hFG hd
    set M := (a * x + b) / (d * x + e) with hMdef
    have hM0 : M ≠ 0 := fun h => hne0 (by rw [hbv, h]; exact (hB t).zero)
    have hpos : 0 < t.opp.sign * M := by
      rcases lt_trichotomy (t.opp.sign * M) 0 with h | h | h
      · exfalso
        have h' : 0 < t.sign * M := by
          rw [sign_opp, neg_mul] at h
          linarith
        have := (hB t).off _ h'
        rw [sign_mul_sign, ← hbv] at this
        exact this hin
      · have : t.opp.sign ≠ 0 := by cases t <;> simp [Side.opp, Side.sign]
        exact absurd ((mul_eq_zero.1 h).resolve_left this) hM0
      · exact h
    refine ⟨hd, hpos, ?_⟩
    have h2 := (hB t).run _ hpos
    rw [sign_mul_sign, ← hbv, hval] at h2
    have h3 : v t (t.opp.sign * M) ∈ Ioo (0 : ℝ) 1 := (hB t).image ▸ mem_image_of_mem _ hpos
    exact hc.good.1 huI ⟨h3.1.le, h3.2.le⟩ h2
  have hit : i = t := by
    obtain ⟨x0, hx0⟩ := hJ
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hh.isOpen x0 hx0
    have hy0 : x0 + ε / 2 ∈ J := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    set y0 := x0 + ε / 2 with hy0def
    have hxy : x0 < y0 := by rw [hy0def]; linarith
    have hsame : 0 < (d * x0 + e) * (d * y0 + e) := by
      by_contra hneg
      have hz : (0 : ℝ) ∈ uIcc (d * x0 + e) (d * y0 + e) := by
        rcases mul_nonpos_iff.1 (not_lt.1 hneg) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_uIcc.2 (Or.inr ⟨h2, h1⟩)
        · exact mem_uIcc.2 (Or.inl ⟨h1, h2⟩)
      obtain ⟨z, hz1, hz2⟩ := intermediate_value_uIcc (f := fun z => d * z + e) (a := x0) (b := y0)
        (by fun_prop) hz
      exact (key z (hh.conn.uIcc_subset hx0 hy0 hz1)).1 hz2
    have hM : (a * x0 + b) / (d * x0 + e) < (a * y0 + b) / (d * y0 + e) := by
      have h1 := (key x0 hx0).1
      have h2 := (key y0 hy0).1
      have e1 : (a * y0 + b) / (d * y0 + e) - (a * x0 + b) / (d * x0 + e)
          = (a * e - b * d) * (y0 - x0) / ((d * x0 + e) * (d * y0 + e)) := by
        rw [div_sub_div _ _ h2 h1, mul_comm (d * y0 + e)]
        ring
      have := div_pos (mul_pos hdet (sub_pos.2 hxy)) hsame
      rw [← e1] at this
      linarith
    obtain ⟨-, p0, q0⟩ := key x0 hx0
    obtain ⟨-, p1, q1⟩ := key y0 hy0
    have hmono := hh.mono
    cases t <;> cases i <;> try rfl
    all_goals exfalso
    · simp only [Side.opp, Side.sign, one_mul] at p0 p1 q0 q1
      have h1 : u x0 < u y0 := by rw [q0, q1]; exact (hB .left).mono p0 p1 hM
      have h2 : u y0 < u x0 := hmono hx0 hy0 hxy
      exact lt_asymm h1 h2
    · simp only [Side.opp, Side.sign, neg_one_mul] at p0 p1 q0 q1
      have h1 : u y0 < u x0 := by rw [q0, q1]; exact (hB .right).mono p1 p0 (neg_lt_neg hM)
      have h2 : u x0 < u y0 := hmono hx0 hy0 hxy
      exact lt_asymm h1 h2
  subst hit
  exact ⟨a, b, d, e, hdet, hFG, key⟩

/-- **The deterministic step.** A chord, the two charts of the pieces, matching lengths and the rule of the length in the two
charts give the length in every chart of `ℍ` off the chord. -/
theorem half_length_of_pieces {γ : ℝ} {h : HField} {c : Curve} (hc : S13K.Nice c) {q : Side → Piece} (hq : PiecesOf c q)
    (hm : PieceMatch γ h q) (hg : ∀ t, Pf.S18_N4g.Good γ (pieceField γ h (q t))) : ∃ ν : Measure ℝ, HalfLength γ h c ν := by
  set g : Side → HField := fun t => pieceField γ h (q t) with hgdef
  set v : Side → ℝ → ℝ := fun t => (q t).u t.opp with hvdef
  have hB : ∀ t, Bank c t (q t).F (v t) := fun t => bank_of_piece hc (hq t)
  set lam : Side → Measure ℝ := fun t => bankLen γ (g t) t.opp with hlam
  have hconc : ∀ t, lam t (Ioi 0)ᶜ = 0 := fun t => by
    show bankLen γ (g t) t.opp (Ioi 0)ᶜ = 0
    unfold bankLen
    rw [Measure.restrict_apply measurableSet_Ioi.compl, compl_inter_self, measure_empty]
  have hrest : ∀ t, (lam t).restrict (Ioi 0) = lam t := fun t =>
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (hconc t))
  have hvm : ∀ t, AEMeasurable (v t) (lam t) := fun t => by
    have := (hB t).cont.aemeasurable (μ := lam t) measurableSet_Ioi
    rwa [hrest] at this
  set ν : Side → Measure ℝ := fun t => (lam t).map (v t) with hνdef
  have hν : ∀ t (T : Set ℝ), MeasurableSet T → ν t T = lam t (Ioi 0 ∩ v t ⁻¹' T) := fun t T hT => by
    show (lam t).map (v t) T = _
    rw [Measure.map_apply_of_aemeasurable (hvm t) hT, inter_comm]
    exact (measure_inter_conull (hconc t)).symm
  -- the two lengths are one measure
  have hbelow : ∀ t (s : ℝ), s ≤ 0 → Ioi 0 ∩ v t ⁻¹' Iic s = ∅ := fun t s hs => by
    refine eq_empty_of_forall_notMem fun x ⟨hx, hxs⟩ => ?_
    have : v t x ∈ Ioo (0 : ℝ) 1 := (hB t).image ▸ mem_image_of_mem _ hx
    exact absurd (this.1.trans_le (le_trans hxs hs)) (lt_irrefl _)
  have hsec : ∀ t (s : ℝ), s ∈ Ioo (0 : ℝ) 1 → ∃ x > 0, v t x = s ∧ Ioi 0 ∩ v t ⁻¹' Iic s = Ioc 0 x := by
    intro t s hs
    rw [← (hB t).image] at hs
    obtain ⟨x, hx, rfl⟩ := hs
    refine ⟨x, hx, rfl, Set.ext fun y => ⟨fun ⟨hy, hys⟩ => ⟨hy, ?_⟩, fun ⟨hy, hyx⟩ => ⟨hy, ?_⟩⟩⟩
    · exact ((hB t).mono.le_iff_le hy hx).1 hys
    · exact ((hB t).mono.le_iff_le hy hx).2 hyx
  have hIic : ∀ s < (1 : ℝ), ν .left (Iic s) = ν .right (Iic s) ∧ ν .left (Iic s) < ⊤ := by
    intro s hs1
    rw [hν _ _ measurableSet_Iic, hν _ _ measurableSet_Iic]
    rcases le_or_gt s 0 with hs | hs
    · rw [hbelow _ _ hs, hbelow _ _ hs, measure_empty, measure_empty]
      exact ⟨rfl, ENNReal.zero_lt_top⟩
    obtain ⟨x, hx, hxs, ex⟩ := hsec .left s ⟨hs, hs1⟩
    obtain ⟨y, hy, hys, ey⟩ := hsec .right s ⟨hs, hs1⟩
    rw [ex, ey]
    exact ⟨(hm.seam x hx y hy).1 (hxs.trans hys.symm), hm.finL x⟩
  have hone : ∀ t, ∀ᵐ s ∂ν t, s ∈ Iio (1 : ℝ) := fun t => by
    rw [ae_iff]
    show ν t (Iio 1)ᶜ = 0
    rw [hν _ _ measurableSet_Iio.compl]
    refine measure_mono_null (fun x ⟨hx, h1⟩ => ?_) (measure_empty (μ := lam t))
    have : v t x ∈ Ioo (0 : ℝ) 1 := (hB t).image ▸ mem_image_of_mem _ hx
    exact h1 this.2
  have heq : ν .left = ν .right := by
    set s : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 1) with hsdef
    have hs1 : ∀ n, s n < 1 := fun n => by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [hsdef]; linarith
    have hU : ⋃ n, Iic (s n) = Iio 1 := by
      refine Subset.antisymm (iUnion_subset fun n => Iic_subset_Iio.2 (hs1 n)) fun x hx => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (show x < 1 from hx))
      refine mem_iUnion.2 ⟨n, ?_⟩
      show x ≤ 1 - 1 / ((n : ℝ) + 1)
      linarith
    have hr : (ν .left).restrict (⋃ n, Iic (s n)) = (ν .right).restrict (⋃ n, Iic (s n)) := by
      refine Measure.restrict_iUnion_congr.2 fun n => ?_
      have : IsFiniteMeasure ((ν .left).restrict (Iic (s n))) :=
        isFiniteMeasure_restrict.2 (hIic _ (hs1 n)).2.ne
      refine Measure.ext_of_Iic _ _ fun r => ?_
      rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic]
      exact (hIic _ (min_le_right r (s n) |>.trans_lt (hs1 n))).1
    rw [hU, Measure.restrict_eq_self_of_ae_mem (hone .left), Measure.restrict_eq_self_of_ae_mem (hone .right)] at hr
    exact hr
  have hνi : ∀ i, ν .left = ν i := fun i => by cases i <;> first | rfl | exact heq
  -- the piece chart is a chart of the side `i`
  have hsign : ∀ i : Side, IsOpen i.opp.ray ∧ i.opp.ray ⊆ {0}ᶜ := fun i =>
    ⟨isOpen_lt continuous_const (continuous_const.mul continuous_id), fun x hx h0 => by
      have h1 : 0 < i.opp.sign * x := hx
      rw [mem_singleton_iff.1 h0, mul_zero] at h1
      exact lt_irrefl _ h1⟩
  have hseen : ∀ i, Ioo (0 : ℝ) 1 ⊆ halfSeen c i := by
    intro i s hs
    obtain ⟨z, hz⟩ := (hc.region i).2.nonempty
    refine ⟨(q i).F, i.opp.ray, fun x => v i (i.opp.sign * x), ⟨?_, (hsign i).1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact ⟨_, ⟨z, S13K.part_sub c i hz, (comp_part hc hz).symm⟩, (hB i).chart⟩
    · cases i
      · have e : (Side.left).opp.ray = Ioi 0 := by ext; simp [Side.opp, Side.ray, Side.sign]
        rw [e]; exact ordConnected_Ioi
      · have e : (Side.right).opp.ray = Iio 0 := by ext; simp [Side.opp, Side.ray, Side.sign]
        rw [e]; exact ordConnected_Iio
    · exact (hB i).cont.comp (continuous_const.mul continuous_id).continuousOn fun x hx => hx
    · cases i
      · show StrictMonoOn _ _
        intro x hx y hy hxy
        exact (hB .left).mono hx hy (by simpa [Side.opp, Side.sign] using hxy)
      · show StrictAntiOn _ _
        intro x hx y hy hxy
        exact (hB .right).mono hy hx (by simpa [Side.opp, Side.sign] using hxy)
    · exact fun x hx => (hB i).image ▸ mem_image_of_mem _ (show i.opp.sign * x ∈ Ioi 0 from hx)
    · intro x hx
      have := (hB i).run (i.opp.sign * x) hx
      rwa [sign_mul_sign] at this
    · rw [← (hB i).image] at hs
      obtain ⟨y, hy, rfl⟩ := hs
      refine ⟨i.opp.sign * y, ?_, ?_⟩
      · show 0 < i.opp.sign * (i.opp.sign * y)
        rw [sign_mul_sign]; exact hy
      · show v i (i.opp.sign * (i.opp.sign * y)) = v i y
        rw [sign_mul_sign]
  -- the field in any chart
  have hfield : ∀ (i : Side) (F : SphereMap) (a b d e : ℝ), 0 < a * e - b * d →
      (∀ z ∈ QH, F (pt z) = (q i).F (pt (realMobius a b d e z))) →
      chg γ hWin (localCoord F) h = chg γ hWin (realMobius a b d e) (g i) := by
    intro i F a b d e hdet hFG
    have h1 : Conf (localCoord (q i).F) hWin hWin := S13P2.conf_piece (hq i)
    rw [show g i = chg γ hWin (localCoord (q i).F) h from rfl, MoT.chg_comp γ h1 (Pf.S18_N4f.conf_mobius hdet)]
    refine Pf.S18_N4g.chg_congr γ (fun z hz => ?_) h
    exact congrArg value (hFG z hz)
  refine ⟨ν .left, ⟨fun i => ?_, fun i F J u hh => ?_, fun i F J u hh => ?_⟩⟩
  · rw [hνi i]
    refine measure_mono_null (compl_subset_compl.2 (hseen i)) ?_
    rw [hν _ _ measurableSet_Ioo.compl]
    refine measure_mono_null (fun x ⟨hx, h1⟩ => ?_) (measure_empty (μ := lam i))
    exact h1 ((hB i).image ▸ mem_image_of_mem _ hx)
  · rcases J.eq_empty_or_nonempty with rfl | hJ
    · simp
    obtain ⟨a, b, d, e, hdet, hFG, hJx⟩ := half_chart_bank hc hB hh hJ
    set M : ℝ → ℝ := fun x => (a * x + b) / (d * x + e) with hMdef
    set w : ℝ → ℝ := fun x => i.opp.sign * M x with hwdef
    have hw0 : ∀ x ∈ J, 0 < w x := fun x hx => (hJx x hx).2.1
    have huw : ∀ x ∈ J, u x = v i (w x) := fun x hx => (hJx x hx).2.2
    have hinj : InjOn u J := by
      cases i
      · exact (show StrictMonoOn u J from hh.mono).injOn
      · exact (show StrictAntiOn u J from hh.mono).injOn
    have hwinj : InjOn w J := fun x hx y hy e' => hinj hx hy (by rw [huw x hx, huw y hy, e'])
    have hwc : ContinuousOn w J :=
      continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (hJx x hx).1)
    have hec : EdgeChart (realMobius a b d e) hWin hWin J i.opp.ray M := by
      refine ⟨Pf.S18_N4f.conf_mobius hdet, ⟨hh.isOpen, fun x hx => ⟨1, one_pos, ?_⟩⟩, fun x hx => ⟨?_, ?_⟩⟩
      · ext z
        exact and_comm
      · exact hw0 x hx
      · have h1 := (N6_6.continuousAt_realMobius (a := a) (b := b) (c := d) (d := e) (hJx x hx).1).tendsto
        rw [N6_6.realMobius_ofReal] at h1
        exact tendsto_nhdsWithin_of_tendsto_nhds h1
    obtain ⟨hlim, -, hlen⟩ := hg i i.opp.ray (hsign i).1 (hsign i).2 (fun _ => 0) continuousOn_const hWin
      (realMobius a b d e) J M hec
    have e0 : g i + regular hWin (fun _ => (0 : ℝ)) = g i := by rw [N25_2.regular_zero, add_zero]
    change QuantumZipper.IsVagueLimitOnR J
      (edgeSeq γ (chg γ hWin (realMobius a b d e) (g i + regular hWin fun _ => 0))) _ at hlim
    change ∀ B ⊆ J, MeasurableSet B →
      edgeLen γ J (chg γ hWin (realMobius a b d e) (g i + regular hWin fun _ => 0)) B =
        ∫⁻ x in M '' B, ENNReal.ofReal (Real.exp (γ / 2 * 0)) ∂edgeLen γ i.opp.ray (g i) at hlen
    rw [e0] at hlim hlen
    rw [hfield i F a b d e hdet hFG]
    set lJ := qLenOn γ J (chg γ hWin (realMobius a b d e) (g i)) with hlJ
    have hlen' : ∀ B ⊆ J, MeasurableSet B → lJ B = qLenOn γ i.opp.ray (g i) (M '' B) := by
      intro B hBJ hBm
      have := hlen B hBJ hBm
      rw [edgeLen_half, edgeLen_half] at this
      rw [hlJ, this]
      simp
    -- the length on the ray of the piece is the bank length
    have hdiff : diffuseSupport (Ioi 0) (bankLen γ (g i) i.opp) := by
      cases i
      · exact hm.diffuseL
      · exact hm.diffuseR
    have hray : QuantumZipper.IsVagueLimitOnR i.opp.ray (lenSeq γ (g i)) (qLenOn γ i.opp.ray (g i)) := by
      obtain ⟨ρ, hρ⟩ := S13O.innerLimit_of_diffuse hdiff i
      rw [S13P1.qLenOn_eq (hsign i).1 hρ]
      exact hρ
    have hbank : ∀ B ⊆ J, MeasurableSet B → lJ B = lam i (w '' B) := by
      intro B hBJ hBm
      have hwB : w '' B ⊆ Ioi 0 := image_subset_iff.2 fun x hx => hw0 x (hBJ hx)
      have hwBm : MeasurableSet (w '' B) := hBm.image_of_continuousOn_injOn (hwc.mono hBJ) (hwinj.mono hBJ)
      rw [hlen' B hBJ hBm]
      show _ = bankLen γ (g i) i.opp (w '' B)
      rw [S13O.bankLen_eq hray (S13O.innerLimit_of_diffuse hdiff i.opp) hwB hwBm, image_image]
      simp only [hwdef, sign_mul_sign]
    refine Measure.ext fun T hT => ?_
    have huJ : MeasurableSet (u '' J) := hh.isOpen.measurableSet.image_of_continuousOn_injOn hh.cont hinj
    set B := J ∩ u ⁻¹' T with hBdef
    have hBm : MeasurableSet B := by
      have : B = Subtype.val '' (J.restrict u ⁻¹' T) := by
        ext x
        constructor
        · rintro ⟨hx, hxT⟩
          exact ⟨⟨x, hx⟩, hxT, rfl⟩
        · rintro ⟨⟨y, hy⟩, hyT, rfl⟩
          exact ⟨hy, hyT⟩
      rw [this]
      exact hh.isOpen.measurableSet.subtype_image (hh.cont.domRestrict.measurable hT)
    have hL : (ν .left).restrict (u '' J) T = lam i (w '' B) := by
      rw [Measure.restrict_apply hT, hνi i, hν i _ (hT.inter huJ)]
      congr 1
      ext y
      constructor
      · rintro ⟨hy, hyT, x, hx, hxy⟩
        refine ⟨x, ⟨hx, show u x ∈ T by rw [hxy]; exact hyT⟩, ?_⟩
        exact (hB i).mono.injOn (hw0 x hx) hy ((huw x hx).symm.trans hxy)
      · rintro ⟨x, ⟨hx, hxT⟩, rfl⟩
        refine ⟨hw0 x hx, ?_, x, hx, huw x hx⟩
        show v i (w x) ∈ T
        rw [← huw x hx]
        exact hxT
    have hR : (lJ.restrict J).map u T = lJ B := by
      rw [Measure.map_apply_of_aemeasurable (hh.cont.aemeasurable hh.isOpen.measurableSet) hT,
        Measure.restrict_apply' hh.isOpen.measurableSet, hBdef, inter_comm]
    rw [hL, hR, hbank B inter_subset_left hBm]
  · rcases J.eq_empty_or_nonempty with rfl | hJ
    · exact Pf.S18_N4f.edgeRule_empty γ hWin _
    obtain ⟨a, b, d, e, hdet, hFG, hJx⟩ := half_chart_bank hc hB hh hJ
    rw [hfield i F a b d e hdet hFG]
    have hden : ∀ x ∈ J, d * x + e ≠ 0 := fun x hx => (hJx x hx).1
    refine Pf.S18_N4f.edgeRule_mobius hdet hh.isOpen hden ?_
    refine hg i _ (Pf.S18_N4g.isOpen_image hdet hh.isOpen hden) ?_
    rintro _ ⟨x, hx, rfl⟩ h0
    have := (hJx x hx).2.1
    rw [mem_singleton_iff] at h0
    simp only at h0
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this

/-- The fields of the two pieces of the cut of the wedge of weight `4` satisfy the rule of the length on both rays. -/
theorem ae_piece_good (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ p ∂cutLaw γ 2 2, ∀ q, PiecesOf p.2 q → ∀ t, Pf.S18_N4g.Good γ (pieceField γ p.1 (q t)) := by
  have h22 : γ ^ 2 / 2 < 2 := by nlinarith [hγ.1, hγ.2]
  obtain ⟨S, hS, hinv, hgood, hae⟩ := Pf.S18_N4g.exists_invariant γ (thickField γ 2)
    (Pf.S18_N4g.ae_good γ hγ _ ((MoT.Sk03.text_fields hγ).2.2.2.2.2.1 2 h22.le).2)
  have hQ : ∀ p q : Dec hWin 0, SameDisk γ p q → (p.1 ∈ S) = (q.1 ∈ S) := by
    rintro p _ ⟨a, ha, rfl⟩
    have e : (mulDec γ (a : ℂ) p).1 = Pf.S18_N4g.dil γ (Real.log a) p.1 := by
      show chg γ hWin (mulChart a) p.1 = _
      unfold Pf.S18_N4g.dil
      rw [Real.exp_log ha]
    rw [e, hinv]
  set Q : Bead γ → Prop := Quot.lift (fun p : Dec hWin 0 => p.1 ∈ S) hQ with hQdef
  have hQm : MeasurableSet {b : Bead γ | Q b} := by
    show MeasurableSet ((Quot.mk (SameDisk γ (n := 0))) ⁻¹' {b : Bead γ | Q b})
    exact measurable_fst hS
  have hb : ∀ᵐ b ∂beadLaw γ 2, Q b := by
    refine (ae_map_iff (Bead.measurable_of γ).aemeasurable hQm).2 ?_
    filter_upwards [hae] with h hh
    exact hh
  have : IsProbabilityMeasure (beadLaw γ 2) := by
    have := (MoT.Sk03.text_fields hγ).2.2.2.2.2.1 2 h22.le
    unfold beadLaw
    infer_instance
  obtain ⟨Φ, hΦ, hΦp⟩ := (S11C3.first_cut_aux hγ h22).law
  have h2 : ∀ᵐ bb ∂(beadLaw γ 2).prod (beadLaw γ 2), Q bb.1 ∧ Q bb.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hb).and (Measure.quasiMeasurePreserving_snd.ae hb)
  have h3 : ∀ᵐ p ∂cutLaw γ 2 2, Q (Φ p).1 ∧ Q (Φ p).2 := ae_of_ae_map hΦ.1 (hΦ.2.symm ▸ h2)
  filter_upwards [h3, hΦp] with p hp hΦe q hq t
  rw [hΦe q hq] at hp
  refine hgood _ ?_
  cases t
  · exact hp.1
  · exact hp.2

/-- In the wedge of weight `4` with an independent chord `SLE_{γ²}` there is one measure on the time of the chord which is
the length from both sides, in the charts of the components of `ℍ` off the chord. -/
theorem n23_5_lenA (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ p ∂(thickField γ 4).prod (adjLaw (γ ^ 2) 0 0), ∃ ν : Measure ℝ, HalfLength γ p.1 p.2 ν := by
  have h22 : γ ^ 2 / 2 < 2 := by nlinarith [hγ.1, hγ.2]
  have hk := S13F.flowing_sq hγ
  have e : cutLaw γ 2 2 = (thickField γ 4).prod (adjLaw (γ ^ 2) 0 0) := by unfold cutLaw; norm_num
  have : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) := S12N.prob_adj hk (by norm_num) (by norm_num)
  have hnice : ∀ᵐ c ∂adjLaw (γ ^ 2) 0 0, S13K.Nice c := by
    filter_upwards [(S12G.chord_geometry hk (by norm_num : (-2 : ℝ) < 0) (by norm_num : (-2 : ℝ) < 0)).1] with c hc
    refine S13K.nice_of_geom hc fun s => ?_
    have h4 : γ ^ 2 ≤ 4 := by nlinarith [hγ.1, hγ.2]
    have : avoid (γ ^ 2) ≤ 0 := by unfold avoid; linarith
    cases s <;> simpa [Side.select] using this
  have hn : ∀ᵐ p ∂cutLaw γ 2 2, S13K.Nice p.2 := e ▸ Measure.quasiMeasurePreserving_snd.ae hnice
  rw [← e]
  filter_upwards [hn, (S11C3.first_cut_aux hγ h22).rules, ae_piece_good γ hγ] with p hN hR hG
  have hex : ∀ t, ∃ p', IsPiece half (walls (sideOf t) fun _ : Fin 1 => p.2) p' := fun t => by
    obtain ⟨r, hr, hs, -⟩ := hN.one t
    obtain ⟨p', hp', -⟩ := S13C1.pocket_piece_times hN.good hr
    exact ⟨p', by rwa [hs] at hp'⟩
  choose q hq using hex
  have hq' : PiecesOf p.2 q := hq
  exact half_length_of_pieces hN hq' (hR q hq') (hG q hq')

end MoT.N23.Piece
