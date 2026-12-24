import MoT.S19BRAA
import MoT.SkBDef
import MoT.Pf.S19_N19_2e

/-!
# S19BRA, part B: the timed curve of a bead

`exists_timed`: the time change of part A in the outward time of the curve. `exists_beadLift`: every block has a timed lift. `lift_eq`: a timed lift is
determined by its chart and filling.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped unitInterval Real

namespace MoT.S19BRA

open MoT.Sfc MoT.SkB MoT.Pf.S19_N19_U

variable {c : Contour} {a : ℝ} {e : Side} {V : Region}

/-! ## The components -/

theorem comp_sub (hV : IsComp (openHalf c a e) V) : V ⊆ openHalf c a e := by
  obtain ⟨z, -, rfl⟩ := hV
  exact connectedComponentIn_subset _ _

theorem comp_open (hV : IsComp (openHalf c a e) V) : IsOpen V := by
  obtain ⟨z, ⟨w, hw, rfl⟩, rfl⟩ := hV
  have h := MoT.Pf.S19_N19_2.image_component MoT.Pf.S19_N19_2.pt_embedding hw
  have h2 : connectedComponentIn (openHalf c a e) (pt w) = pt '' connectedComponentIn (points (win (halfImage c a e))) w := h
  rw [h2]
  exact OnePoint.isOpenMap_coe _ (IsOpen.connectedComponentIn (win (halfImage c a e)).isOpen)

theorem comp_pole (hV : IsComp (openHalf c a e) V) : pole ∉ V := fun h => by
  obtain ⟨w, -, hw⟩ := comp_sub hV h
  exact OnePoint.coe_ne_infty w hw

/-- A component is closed in the open half. -/
theorem comp_closed (hV : IsComp (openHalf c a e) V) {x : Sph} (hx : x ∈ closure V) (hxW : x ∈ openHalf c a e) : x ∈ V := by
  obtain ⟨z, hz, rfl⟩ := hV
  have h1 : IsPreconnected (insert x (connectedComponentIn (openHalf c a e) z)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hx subset_closure)
  exact h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hz))
    (insert_subset hxW (connectedComponentIn_subset _ _)) (mem_insert _ _)

/-! ## The outward time -/

theorem continuous_outPath (hc : c.proper) : Continuous (outPath c a e) :=
  OnePoint.continuous_coe.comp (hc.1.comp (continuous_const.add (continuous_const.mul continuous_id)))

/-- The curve is in the open half at positive outward times only. -/
theorem pos_of_mem (hf : ContourFacts c) (hV : IsComp (openHalf c a e) V) {u : ℝ} (hu : outPath c a e u ∈ V) : 0 < u := by
  by_contra hn
  have hn := not_lt.1 hn
  obtain ⟨w, hw, hwe⟩ := comp_sub hV hu
  have h1 : w = c.η (a + e.sign * u) := OnePoint.coe_injective hwe
  have h2 : c.η (a + e.sign * u) ∈ interior (halfImage c a e) := h1 ▸ hw
  have h3 := interior_subset h2
  cases e with
  | left =>
    have h4 : c.η (a + Side.left.sign * u) ∈ MoT.Sfc.cut c a := ⟨h3, ⟨_, by simp only [Side.sign, mem_Ici]; linarith, rfl⟩⟩
    rw [hf.cut_past] at h4
    exact h4.2 h2
  | right =>
    have h4 : c.η (a + Side.right.sign * u) ∈ MoT.Sfc.cut c a := ⟨⟨_, by simp only [Side.sign, mem_Iic]; linarith, rfl⟩, h3⟩
    rw [hf.cut_future] at h4
    exact h4.2 h2

/-- The parameter of the outward time `u`. -/
def om (u : ℝ) : ℝ := u / (1 + u)
/-- The outward time of the parameter `v`. -/
def ka (v : ℝ) : ℝ := v / (1 - v)

theorem om_mem {u : ℝ} (hu : 0 ≤ u) : om u ∈ Ico (0 : ℝ) 1 :=
  ⟨div_nonneg hu (by linarith), by unfold om; rw [div_lt_one (by linarith)]; linarith⟩
theorem ka_om {u : ℝ} (hu : 0 ≤ u) : ka (om u) = u := by
  have h1 : (1 : ℝ) + u ≠ 0 := by linarith
  unfold ka om
  field_simp
  ring
theorem om_ka {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) : om (ka v) = v := by
  have h1 : (1 : ℝ) - v ≠ 0 := (sub_pos.2 hv.2).ne'
  unfold ka om
  field_simp
  ring
theorem ka_nonneg {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) : 0 ≤ ka v := div_nonneg hv.1 (sub_pos.2 hv.2).le
theorem ka_lt {v w : ℝ} (hv : v < 1) (hw : w < 1) : ka v < ka w ↔ v < w := by
  unfold ka
  rw [div_lt_div_iff₀ (sub_pos.2 hv) (sub_pos.2 hw)]
  constructor <;> intro h <;> nlinarith
theorem ka_le {v w : ℝ} (hv : v < 1) (hw : w < 1) : ka v ≤ ka w ↔ v ≤ w := by
  rw [← not_lt, ← not_lt, ka_lt hw hv]
theorem outPath_om {u : ℝ} (hu : 0 ≤ u) : outFun c a e (om u) = outPath c a e u := by
  unfold outFun outPath
  rw [ite_eq_left (om_mem hu).2, mul_div_assoc]
  exact congrArg (fun v => pt (c.η (a + e.sign * v))) (ka_om hu)
theorem outPath_ka {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) : outPath c a e (ka v) = outFun c a e v := by
  rw [← outPath_om (ka_nonneg hv), om_ka hv]

/-- How the times `B` of a bead correspond to the parameters of the filling `q`: `ρ` increasing and continuous from `B` onto `[0,1]`, or onto `[0,1)` if the
bead is not closed. `T` is the inverse. -/
structure Timed (c : Contour) (a : ℝ) (e : Side) (V : Region) (F : SphereMap) (q : Curve) (ρ : ℝ → I) (T : I → ℝ) : Prop where
  lifts : ∀ u ∈ beadTimes c a e V, F (q.rep (ρ u)) = outPath c a e u
  cont : ContinuousOn ρ (beadTimes c a e V)
  mono : StrictMonoOn ρ (beadTimes c a e V)
  inv : ∀ s : I, s < 1 → T s ∈ beadTimes c a e V ∧ ρ (T s) = s
  contT : ContinuousOn T {s | s < 1}
  shape : (∃ o d, 0 ≤ o ∧ o < d ∧ beadTimes c a e V = Icc o d ∧ ρ d = 1) ∨
    (∃ o, 0 ≤ o ∧ beadTimes c a e V = Ici o ∧ (∀ u ∈ beadTimes c a e V, ρ u < 1) ∧ F (q.rep 1) = pole)

/-- **The time change of a bead.** -/
theorem exists_timed (hc : c.proper) (hs : Function.Surjective c.η)
    (hb : ∀ s t, s < t → ∃ z, ∃ r > 0, c.η ⁻¹' Metric.ball z r ⊆ Ioo s t) (hf : ContourFacts c)
    (hV : IsComp (openHalf c a e) V) (hB : (outward c a e).singleBlock V)
    {F : SphereMap} (hF : Extended F half V) {q : Curve} (hq : q.trace = closure half) (hqF : q.map F = (outward c a e).inBlock V) :
    ∃ ρ T, Timed c a e V F q ρ T := by
  obtain ⟨Θ, hΘm, hΘc, hΘ, hcl⟩ := exists_clock hc hs hb (comp_open hV) (comp_pole hV) hB hF hq hqF
  have h01 : (Θ 0 : ℝ) < Θ 1 := hΘm zero_lt_one
  have hΘ0 : (Θ 0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨(Θ 0).2.1, h01.trans_le (Θ 1).2.2⟩
  have hran : ∀ v : I, v ∈ Icc (Θ 0) (Θ 1) → ∃ s, Θ s = v := fun v hv => by
    obtain ⟨s, -, h⟩ := intermediate_value_Icc zero_le_one hΘc.continuousOn hv
    exact ⟨s, h⟩
  -- the times
  have hBt : beadTimes c a e V = {u | 0 ≤ u ∧ om u ∈ Icc (Θ 0 : ℝ) (Θ 1)} := by
    refine Subset.antisymm (closure_minimal (fun u hu => ?_) ?_) fun u hu => ?_
    · have h0 := (pos_of_mem hf hV hu).le
      refine ⟨h0, ?_⟩
      have hm : (⟨om u, (om_mem h0).1, (om_mem h0).2.le⟩ : I) ∈ closure {v : I | outFun c a e v ∈ V} :=
        subset_closure (by show outFun c a e (om u) ∈ V; rw [outPath_om h0]; exact hu)
      rw [hcl] at hm
      exact hm
    · have h1 : ContinuousOn om (Ici 0) := by
        unfold om
        exact continuousOn_id.div (continuousOn_const.add continuousOn_id) fun u hu => by
          have : (0 : ℝ) ≤ u := hu
          show (1 : ℝ) + u ≠ 0
          linarith
      exact h1.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Icc
    · obtain ⟨h0, hu⟩ := hu
      set v : I := ⟨om u, (om_mem h0).1, (om_mem h0).2.le⟩ with hv
      have hm : v ∈ closure {v : I | outFun c a e v ∈ V} := by rw [hcl]; exact hu
      have hk : ContinuousAt (fun v : I => ka v) v := by
        unfold ka
        exact continuous_subtype_val.continuousAt.div (continuousAt_const.sub continuous_subtype_val.continuousAt) (sub_pos.2 (om_mem h0).2).ne'
      have h2 := mem_closure_image hk hm
      rw [show ka (v : ℝ) = u from ka_om h0] at h2
      refine closure_mono ?_ h2
      rintro _ ⟨w, hw, rfl⟩
      have hw1 : (w : ℝ) < 1 := by
        refine lt_of_le_of_ne w.2.2 fun h => comp_pole hV ?_
        have hw' : outFun c a e w ∈ V := hw
        rwa [h, outFun, ite_eq_right (lt_irrefl _)] at hw'
      show outPath c a e (ka w) ∈ V
      rw [outPath_ka ⟨w.2.1, hw1⟩]
      exact hw
  set oI : ℝ → I := fun u => projIcc 0 1 zero_le_one (om u) with hoI
  have hoIv : ∀ u, 0 ≤ u → (oI u : ℝ) = om u := fun u hu => by
    simp only [hoI, projIcc_of_mem zero_le_one ⟨(om_mem hu).1, (om_mem hu).2.le⟩]
  set ρ : ℝ → I := fun u => Function.invFun Θ (oI u) with hρ
  have hρΘ : ∀ u ∈ beadTimes c a e V, Θ (ρ u) = oI u := fun u hu => by
    rw [hBt] at hu
    refine Function.invFun_eq (hran _ ?_)
    show (Θ 0 : ℝ) ≤ oI u ∧ (oI u : ℝ) ≤ Θ 1
    rw [hoIv u hu.1]; exact hu.2
  have hρv : ∀ u ∈ beadTimes c a e V, (Θ (ρ u) : ℝ) = om u := fun u hu => by
    rw [hρΘ u hu, hoIv u (by rw [hBt] at hu; exact hu.1)]
  have h0B : ∀ u ∈ beadTimes c a e V, 0 ≤ u := fun u hu => by rw [hBt] at hu; exact hu.1
  have hT : ∀ s : I, s < 1 → (Θ s : ℝ) ∈ Ico (0 : ℝ) 1 := fun s hs => ⟨(Θ s).2.1, lt_of_lt_of_le (hΘm hs) (Θ 1).2.2⟩
  have hTB : ∀ s : I, (Θ s : ℝ) < 1 → ka (Θ s) ∈ beadTimes c a e V ∧ ρ (ka (Θ s)) = s := fun s hs => by
    have h1 : (Θ s : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨(Θ s).2.1, hs⟩
    have h2 : ka (Θ s) ∈ beadTimes c a e V := by
      rw [hBt]
      exact ⟨ka_nonneg h1, by rw [om_ka h1]; exact ⟨hΘm.monotone s.2.1, hΘm.monotone s.2.2⟩⟩
    exact ⟨h2, hΘm.injective (Subtype.ext (by rw [hρv _ h2, om_ka h1]))⟩
  refine ⟨ρ, fun s => ka (Θ s), fun u hu => ?_, ?_, fun u hu v hv huv => ?_, fun s hs => hTB s (hT s hs).2, ?_, ?_⟩
  · rw [hΘ, hρv u hu, outPath_om (h0B u hu)]
  · refine (hΘc.isClosedEmbedding hΘm.injective).isEmbedding.isInducing.continuousOn_iff.2 ?_
    refine ContinuousOn.congr (f := oI) ?_ fun u hu => hρΘ u hu
    refine continuous_projIcc.comp_continuousOn ?_
    unfold om
    exact continuousOn_id.div (continuousOn_const.add continuousOn_id) fun u hu => by
      have := h0B u hu
      show (1 : ℝ) + u ≠ 0
      linarith
  · refine hΘm.lt_iff_lt.1 (show (Θ (ρ u) : ℝ) < Θ (ρ v) from ?_)
    rw [hρv u hu, hρv v hv, ← ka_lt (om_mem (h0B u hu)).2 (om_mem (h0B v hv)).2, ka_om (h0B u hu), ka_om (h0B v hv)]
    exact huv
  · intro s hs
    have : ContinuousAt (fun s : I => ka (Θ s)) s := by
      unfold ka
      exact (continuous_subtype_val.comp hΘc).continuousAt.div
        (continuousAt_const.sub (continuous_subtype_val.comp hΘc).continuousAt) (sub_pos.2 (hT s hs).2).ne'
    exact this.continuousWithinAt
  · have key : ∀ u, 0 ≤ u → ∀ v ∈ Ico (0 : ℝ) 1, (v ≤ om u ↔ ka v ≤ u) ∧ (om u ≤ v ↔ u ≤ ka v) := fun u hu v hv => by
      rw [← ka_le hv.2 (om_mem hu).2, ← ka_le (om_mem hu).2 hv.2, ka_om hu]
      exact ⟨Iff.rfl, Iff.rfl⟩
    rcases lt_or_eq_of_le (Θ 1).2.2 with h1 | h1
    · refine Or.inl ⟨ka (Θ 0), ka (Θ 1), ka_nonneg hΘ0, (ka_lt hΘ0.2 h1).2 h01, ?_, (hTB 1 h1).2⟩
      rw [hBt]
      ext u
      constructor
      · rintro ⟨hu, h2, h3⟩
        exact ⟨(key u hu _ hΘ0).1.1 h2, (key u hu _ ⟨(Θ 1).2.1, h1⟩).2.1 h3⟩
      · rintro ⟨h2, h3⟩
        have hu := (ka_nonneg hΘ0).trans h2
        exact ⟨hu, (key u hu _ hΘ0).1.2 h2, (key u hu _ ⟨(Θ 1).2.1, h1⟩).2.2 h3⟩
    · refine Or.inr ⟨ka (Θ 0), ka_nonneg hΘ0, ?_, fun u hu => ?_, ?_⟩
      · rw [hBt]
        ext u
        constructor
        · rintro ⟨hu, h2, -⟩
          exact (key u hu _ hΘ0).1.1 h2
        · intro h2
          have hu := (ka_nonneg hΘ0).trans h2
          exact ⟨hu, (key u hu _ hΘ0).1.2 h2, by rw [h1]; exact (om_mem hu).2.le⟩
      · refine lt_of_le_of_ne (ρ u).2.2 fun h => ?_
        have h2 := hρv u hu
        rw [show ρ u = 1 from h, h1] at h2
        exact (om_mem (h0B u hu)).2.ne' h2
      · rw [hΘ, h1, outFun, ite_eq_right (lt_irrefl _)]

/-! ## The lift -/

theorem rep_mem {q : Curve} (hq : q.trace = closure half) (s : I) : q.rep s ∈ closure half := by
  rw [← hq, ← run_rep]; exact ⟨s, s.2, rfl⟩

/-- **Every block has a timed lift.** -/
theorem exists_beadLift (hc : c.proper) (hs : Function.Surjective c.η)
    (hb : ∀ s t, s < t → ∃ z, ∃ r > 0, c.η ⁻¹' Metric.ball z r ⊆ Ioo s t) (hf : ContourFacts c)
    (hV : IsComp (openHalf c a e) V) (hB : (outward c a e).singleBlock V) {γ : ℝ} {h : PlaneField} {p : Dec hWin 1}
    (hp : IsBlock γ h (outward c a e) V p) : ∃ F b, BeadLift γ h c a e V p F b := by
  obtain ⟨F, x, y, hF, h1, h2, h3, h4, h5⟩ := hp
  obtain ⟨ρ, T, H⟩ := exists_timed hc hs hb hf hV hB hF.1 h4 h5
  exact ⟨F, fun u => (p.2 0).rep (ρ u), hV, ⟨x, y, hF⟩, h1, h2, h3, h4, h5, (p.2 0).rep.continuous.comp_continuousOn H.cont,
    fun u hu => ⟨rep_mem h4 _, H.lifts u hu⟩⟩

/-- **The timed curve is the filling after the time change.** -/
theorem lift_eq {γ : ℝ} {h : PlaneField} {p : Dec hWin 1} {F : SphereMap} {b : ℝ → Sph} (L : BeadLift γ h c a e V p F b)
    {ρ : ℝ → I} {T : I → ℝ} (H : Timed c a e V F (p.2 0) ρ T) : ∀ u ∈ beadTimes c a e V, b u = (p.2 0).rep (ρ u) := by
  obtain ⟨x, y, hF⟩ := L.chart
  have hpole := comp_pole L.comp
  refine Set.EqOn.of_subset_closure (s := outPath c a e ⁻¹' V) (fun u hu => ?_) L.cont
    ((p.2 0).rep.continuous.comp_continuousOn H.cont) subset_closure subset_rfl
  have huB : u ∈ beadTimes c a e V := subset_closure hu
  have hu' : outPath c a e u ∈ V := hu
  have h1 : b u ∈ half := by
    by_contra hn
    exact chart_outside hF.1 hpole (L.maps u huB).1 hn (by rw [(L.maps u huB).2]; exact hu')
  have h2 : (p.2 0).rep (ρ u) ∈ half := by
    by_contra hn
    exact chart_outside hF.1 hpole (rep_mem L.trace _) hn (by rw [H.lifts u huB]; exact hu')
  exact hF.1.1.2.2.1.injOn h1 h2 ((L.maps u huB).2.trans (H.lifts u huB).symm)

end MoT.S19BRA
