/-
19.N19.5, clause 2: the length of the walk from the time `t` up to its merger with the walk from the time `a`, seen in the
chart of a block at `a`, is one function of the field of the chart and the arc.

It uses `MoT.Pf.S18_main.lemma18_1` (the walks and their lengths at almost every time). It is a reduction to the typed
statements which are open, those on which `n18_4_edge` (the rule of the length in the charts of the shores of the walks) and
`n17_3_area` (the area is the image of time) rest.  The function is `Lam`.
-/
import MoT.Sec19N4
import MoT.AncLen
import MoT.Pf.S18_N4
import MoT.Pf.S19_N19_3c
import MoT.Pf.S19_N5le
import MoT.Pf.S18_main

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N5l

open MoT MoT.Sfc MoT.Anc MoT.S19

local notation "I₀" => unitInterval

theorem ae_timea {Q : ℝ → Prop} (hQ : ∀ᵐ t : ℝ, Q t) (a : ℝ) (e : Side) : ∀ᵐ s : ℝ, Q (a + e.sign * s) := by
  cases e
  · have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) a).quasiMeasurePreserving.ae hQ
    simpa [Side.sign, sub_eq_add_neg] using h
  · have h := (measurePreserving_add_left (volume : Measure ℝ) a).quasiMeasurePreserving.ae hQ
    simpa [Side.sign] using h

/-- A boundary point of a block of a half lies on the cut. -/
theorem cut_of_frontiera {c : Contour} (hF : MoT.ContourFacts c) {a : ℝ} {e : Side} {V : Region}
    (hV : IsComp (onSphere (IGBlueprint.win (halfImage c a e))) V) {w : ℂ} (h1 : pt w ∈ closure V) (h2 : pt w ∉ V) :
    w ∈ MoT.Sfc.cut c a := by
  obtain ⟨x, hx, rfl⟩ := MoT.Pf.S19_N19_3.isComp_iff.1 hV
  have h3 : w ∈ closure (connectedComponentIn (interior (halfImage c a e)) x) :=
    MoT.Pf.S19_N19_3.mem_closure_pt.1 h1
  have hcl : w ∈ halfImage c a e :=
    closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset)
      (MoT.Pf.S19_N19_3.isClosed_half hF a e) h3
  refine MoT.Pf.S19_N19_3.cut_of_not_interior hF hcl fun hi => h2 (mem_image_of_mem _ ?_)
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 h3 _ (isOpen_interior.connectedComponentIn (x := w))
    (mem_connectedComponentIn hi)
  rw [connectedComponentIn_eq hz2, ← connectedComponentIn_eq hz1]
  exact mem_connectedComponentIn hi

/-- **The length of the arc of the walk is read from the field of the chart and the arc.** -/
theorem n19_5_lengtho (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ Λ : HField → Curve → ℝ≥0∞,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ a : ℝ, ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η a e))) V →
            BlockChart (outward η a e) V f b → ∀ i : Side,
            ∀ᵐ s : ℝ, 0 < s → pt (η.η (a + e.sign * s)) ∈ V →
              let B := walk (γ ^ 2) η (a + e.sign * s) i
              let m := B.merger (walk (γ ^ 2) η a i)
              ∀ α : Curve, α.trace ⊆ closure half → α.map f = B.part 0 m.1 →
                wallLen γ (h x) B (Icc 0 m.1) = Λ (chg γ hWin (localCoord f) (h x)) α := by
  refine ⟨MoT.Pf.S19_N5lb.Lam γ, ?_⟩
  intro Ω _ P h ξ hC a
  have h1 := (MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => a) 1).1
  have h2 := MoT.Pf.S18_N4.n18_4_edge γ hγ P h ξ hC (fun _ => 0) (fun _ => a)
  filter_upwards [h1, h2, MoT.Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC] with x g1 g2 g3
  intro η e V f b hV hb i
  have hF : MoT.ContourFacts η := g3.2.1
  set T : ℕ → ℝ := fun _ => a with hT
  have g1' : ∀ᵐ t : ℝ, GoodWalks γ (h x) η (markTimes η (fun _ => 0) ∪ range T ∪ range (fun _ : Fin 1 => t)) :=
    ((volume_preserving_funUnique (Fin 1) ℝ).symm _).quasiMeasurePreserving.ae g1
  filter_upwards [ae_timea g1' a e, ae_timea g2.2 a e] with s hG hE
  intro hs hsV B m α hα hmap
  set t : ℝ := a + e.sign * s with ht
  set S : Set ℝ := markTimes η (fun _ => 0) ∪ range T ∪ range (fun _ : Fin 1 => t) with hS
  have haS : a ∈ S := Or.inl (Or.inr ⟨0, rfl⟩)
  have htS : t ∈ S := Or.inr ⟨0, rfl⟩
  have hta : t ≠ a := by
    intro he
    have : e.sign * s = 0 := by linarith
    exact hs.ne' ((mul_eq_zero.1 this).resolve_left (MoT.Pf.S19_N19_3.sign_ne e))
  set A : Curve := walk (γ ^ 2) η a i with hA
  set M : ℝ := m.1 with hMdef
  have hmer : IsLeast (B.tailPairs A) m := hG.merge t htS a haS hta i
  have hM : M ∈ Ioo (0 : ℝ) 1 := hmer.1.1
  have hm2 : m.2 ∈ Ioo (0 : ℝ) 1 := hmer.1.2.1
  have htail : B.part M 1 = A.part m.2 1 := hmer.1.2.2
  have hcommon := hG.common t htS i
  have hends := hG.ends t htS i
  have hfr := hG.frontier a haS
  obtain ⟨⟨x0, y0, hchart⟩, -, -, -, -⟩ := hb
  have hf : Extended f half V := hchart.1
  have hpole : pole ∉ V := by
    intro hp
    obtain ⟨y, -, rfl⟩ := MoT.Pf.S19_N19_3.isComp_iff.1 hV
    obtain ⟨z, -, hz⟩ := hp
    exact OnePoint.coe_ne_infty z hz
  have hVi : ∀ w : ℂ, w ∈ MoT.Sfc.cut η a → pt w ∉ V := by
    intro w hw hwV
    obtain ⟨y, -, rfl⟩ := MoT.Pf.S19_N19_3.isComp_iff.1 hV
    obtain ⟨z, hz, hze⟩ := hwV
    have hzw : z = w := OnePoint.coe_injective hze
    have hwi : w ∈ interior (halfImage η a e) := hzw ▸ connectedComponentIn_subset _ _ hz
    refine MoT.Pf.S19_N19_3.not_opp hF hwi ?_
    cases e
    · exact hw.2
    · exact hw.1
  have hcutA : ∀ (j : Side) (w : ℂ), pt w ∈ (walk (γ ^ 2) η a j).trace → w ∈ MoT.Sfc.cut η a := by
    intro j w hw
    rw [hfr]
    cases j
    · exact Or.inl hw
    · exact Or.inr hw
  have hpB : pole ∈ B.trace := ⟨1, unitInterval.one_mem, hends.2.1⟩
  have hBm : B.run '' Icc 0 M = (α.map f).trace := by
    rw [hmap, IGBlueprint.Lib.N15_1.trace_part B le_rfl hM.1.le hM.2.le]
  have hBcl : ∀ r ∈ Icc (0 : ℝ) M, B.run r ∈ closure V := by
    intro r hr
    have hcont : ContinuousOn (fun u => f (α.run u)) I₀ :=
      hf.2.comp (IGBlueprint.Lib.N17_2Window.continuous_run α).continuousOn fun u hu => hα ⟨u, hu, rfl⟩
    have h3 : B.run r ∈ (α.map f).trace := hBm ▸ mem_image_of_mem _ hr
    rw [show α.map f = Curve.ofFun (fun u => f (α.run u)) from rfl, IGBlueprint.Lib.N5_2.trace_ofFun hcont] at h3
    obtain ⟨u, hu, he⟩ := h3
    have h4 : f (α.run u) ∈ closure (f '' half) :=
      (hf.2.mono subset_rfl).image_closure (mem_image_of_mem _ (hα ⟨u, hu, rfl⟩))
    rw [hf.1.2.2.1.image_eq] at h4
    exact he ▸ h4
  have hne : ∃ r ∈ Icc (0 : ℝ) M, B.run r ≠ B.run 0 := by
    by_contra hcon
    push Not at hcon
    have hsub : Ioo (0 : ℝ) M ⊆ {u ∈ I₀ | B.run u ∈ B.multiple} := by
      intro u hu
      have huI : u ∈ I₀ := ⟨hu.1.le, hu.2.le.trans hM.2.le⟩
      refine ⟨huI, ?_⟩
      show 1 < B.visits (B.run u)
      refine Set.one_lt_encard_iff.2 ⟨0, u, ?_, ?_, hu.1.ne⟩
      · exact ⟨unitInterval.zero_mem, (hcon u ⟨hu.1.le, hu.2.le⟩).symm⟩
      · exact ⟨huI, rfl⟩
    have h3 := hcommon.2.2.1 0 M le_rfl hM.1 hM.2.le
    exact h3.ne' (measure_mono_null hsub (hG.simple t htS i))
  have hout : ∀ r ∈ Icc M 1, B.run r ∉ V := by
    intro r hr hrV
    have h3 : B.run r ∈ (B.part M 1).trace := by
      rw [IGBlueprint.Lib.N15_1.trace_part B hM.1.le hM.2.le le_rfl]
      exact mem_image_of_mem _ hr
    rw [htail, IGBlueprint.Lib.N15_1.trace_part A hm2.1.le hm2.2.le le_rfl] at h3
    have h4 : B.run r ∈ A.trace := by
      obtain ⟨u, hu, he⟩ := h3
      exact ⟨u, ⟨hm2.1.le.trans hu.1, hu.2⟩, he⟩
    by_cases hrp : B.run r = pole
    · exact hpole (hrp ▸ hrV)
    · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hrp
      have hw' : pt w = B.run r := hw
      exact hVi w (hcutA i w (hw' ▸ h4)) (hw' ▸ hrV)
  have hbad : wallLen γ (h x) B {r | r ∈ Ioo 0 M ∧ B.run r ∉ V} = 0 := by
    have hsame : wallLen γ (h x) B {u ∈ Ioo 0 M | B.run u ∈ A.trace} = 0 := hG.same t htS a haS hta i
    have hoth : wallLen γ (h x) B {u ∈ Ioo 0 1 | B.run u ∈ (walk (γ ^ 2) η a i.opp).trace} = 0 :=
      hG.other t htS a haS i
    refine measure_mono_null ?_ (measure_union_null hsame hoth)
    rintro r ⟨hr, hrV⟩
    have hrI : r ∈ I₀ := ⟨hr.1.le, hr.2.le.trans hM.2.le⟩
    have hrp : B.run r ≠ pole := by
      intro he
      have : r ∈ B.times pole := ⟨hrI, he⟩
      rw [hends.2.2] at this
      exact (hr.2.trans hM.2).ne this
    obtain ⟨w, hw⟩ : ∃ w : ℂ, pt w = B.run r := OnePoint.ne_infty_iff_exists.1 hrp
    have hwc : w ∈ MoT.Sfc.cut η a :=
      cut_of_frontiera hF hV (hw ▸ hBcl r (Ioo_subset_Icc_self hr)) (hw ▸ hrV)
    have hj : ∀ j : Side, pt w ∈ (walk (γ ^ 2) η a j).trace →
        r ∈ {u ∈ Ioo 0 M | B.run u ∈ A.trace} ∪ {u ∈ Ioo 0 1 | B.run u ∈ (walk (γ ^ 2) η a i.opp).trace} := by
      intro j hj
      rw [hw] at hj
      by_cases hji : j = i
      · rw [hji] at hj
        exact Or.inl ⟨hr, hj⟩
      · have : j = i.opp := by
          cases i <;> cases j <;> first | rfl | exact absurd rfl hji
        rw [this] at hj
        exact Or.inr ⟨⟨hr.1, hr.2.trans hM.2⟩, hj⟩
    rw [hfr] at hwc
    rcases hwc with hw1 | hw1
    · exact hj .left hw1
    · exact hj .right hw1
  exact MoT.Pf.S19_N5le.keyb γ (h x) f V hf hpole B α M hM hα hmap hpB hne hout (wallLen γ (h x) B)
    hcommon.1 hcommon.2.1 hbad (hE i)

end MoT.Pf.S19_N5l
