import MoT.Num.N23_RayDef
import MoT.FullC
import MoT.Pf.S20_N1
import MoT.Pf.S18_WalkTime

/-! # 23.6: the two rays from two marks, up to their merger, stay in the image of the times between them

Text (proof.tex, the arc between two visits). The fact at the quantum times of the marks (`walk_sub`), carried back to
`curveLaw` through a coupling: a walk and the image of an interval do not depend on the parametrisation of the contour. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT MoT.Sfc MoT.N23 MoT.Pf.S18_WalkMeas

theorem ray_arc (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (y : ℕ → ℂ) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∀ s ∈ Sfc.markTimes c y, ∀ t ∈ Sfc.markTimes c y, s ≠ t →
      let A := Sfc.walk (γ ^ 2) c s i
      let B := Sfc.walk (γ ^ 2) c t i
      B.merger A = (A.merger B).swap ∧ (A.merger B).1 ∈ Ico (0 : ℝ) 1 ∧
        ∀ u ∈ Ioc 0 (A.merger B).1, A.run u = pt (point A u) ∧ point A u ∈ c.η '' uIcc s t := by
  have hC := MoT.Full.coupled_prod hγ
  have hprob := hC.prob
  have hμ : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) := by
    rw [← hC.field.2]; exact (Measure.isProbabilityMeasure_map_iff hC.field.1).2 inferInstance
  have hν : IsProbabilityMeasure (Sfc.curveLaw γ) := by
    rw [← hC.curve.2]; exact (Measure.isProbabilityMeasure_map_iff hC.curve.1).2 inferInstance
  have hmd : ∀ᵐ c ∂Sfc.curveLaw γ, c ∈ MoT.Pf.S17_N17_2.Md := MoT.Pf.S17_N17_2.ae_md (flowing_sq hγ)
  -- the statement for the walks at prescribed points, proved on the coupling
  let Q : Contour → Prop := fun c => ∀ i, ∀ n m : ℕ, c.through (y n) ≠ c.through (y m) →
    let A := walkFrom (γ ^ 2) i (c, y n)
    let B := walkFrom (γ ^ 2) i (c, y m)
    B.merger A = (A.merger B).swap ∧ (A.merger B).1 ∈ Ico (0 : ℝ) 1 ∧
      ∀ u ∈ Ioc 0 (A.merger B).1, A.run u = pt (point A u) ∧
        point A u ∈ c.η '' uIcc (c.through (y n)) (c.through (y m))
  have key : ∀ᵐ x ∂(coneField γ (4 - γ ^ 2)).prod (Sfc.curveLaw γ), Q x.2 := by
    have hmd' : ∀ᵐ x ∂(coneField γ (4 - γ ^ 2)).prod (Sfc.curveLaw γ), x.2 ∈ MoT.Pf.S17_N17_2.Md := by
      have h0 : ∀ᵐ c ∂((coneField γ (4 - γ ^ 2)).prod (Sfc.curveLaw γ)).map Prod.snd, c ∈ MoT.Pf.S17_N17_2.Md := by
        rw [hC.curve.2]; exact hmd
      exact ae_of_ae_map hC.curve.1 h0
    filter_upwards [(MoT.SkB.lemma18_1 γ hγ _ _ _ hC y (fun _ => 0) 0).1,
      MoT.Pf.S17_N17_3.quantum_clock γ hγ _ _ _ hC, MoT.Pf.S18_WalkTime.walk_quantum γ hγ _ _ _ hC, hmd']
      with x hx hq hwq hc
    obtain ⟨v, hw⟩ := hx.exists
    obtain ⟨-, hproper, -, -, -, τ, -, -, hξ⟩ := hq
    set η := quantumCurve γ x.1 x.2 with hη
    have hξu : ∀ u, x.2.η u = η.η (τ u) := fun u => by rw [hξ]; rfl
    have hat : x.2.atArea := ⟨hc.1.1.1, hc.1.1.2, MoT.Pf.S17_N17_2.area_of_md hc⟩
    -- the first visit of a point in quantum time is the image of the first visit in area time
    have hthr : ∀ w : ℂ, η.through w = τ (x.2.through w) ∧ η.η (τ (x.2.through w)) = w := by
      intro w
      have hspec := (IGBlueprint.Lib.N34_4.Trav.through_spec hat w).1
      have hne : (x.2.η ⁻¹' {w}).Nonempty := ⟨_, hspec⟩
      have hbdd : BddBelow (x.2.η ⁻¹' {w}) := by
        have h1 : ∀ᶠ t in atBot, (pt ∘ x.2.η) t ∈ ({pt w}ᶜ : Set Sph) :=
          hat.1.2.1 (isOpen_compl_singleton.mem_nhds (fun h => OnePoint.coe_ne_infty w (Eq.symm h)))
        obtain ⟨N, hN⟩ := eventually_atBot.1 h1
        exact ⟨N, fun t ht => le_of_lt (lt_of_not_ge fun hle => hN t hle (congrArg pt ht))⟩
      have himg : η.η ⁻¹' {w} = τ '' (x.2.η ⁻¹' {w}) := by
        have e : x.2.η ⁻¹' {w} = τ ⁻¹' (η.η ⁻¹' {w}) := by
          ext u; simp [hξu]
        rw [e, image_preimage_eq _ τ.surjective]
      refine ⟨?_, ?_⟩
      · show sInf (η.η ⁻¹' {w}) = τ (sInf (x.2.η ⁻¹' {w}))
        rw [himg, τ.map_csInf' hne hbdd]
      · rw [← hξu]; exact hspec
    intro i n m hnm
    have hs : η.through (y n) ∈ markTimes η y ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range v := Or.inl (Or.inl ⟨n, rfl⟩)
    have ht : η.through (y m) ∈ markTimes η y ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range v := Or.inl (Or.inl ⟨m, rfl⟩)
    have hne : η.through (y n) ≠ η.through (y m) := by
      rw [(hthr (y n)).1, (hthr (y m)).1]; exact fun h => hnm (τ.injective h)
    have hwalk : ∀ k, η.through (y k) ∈ markTimes η y ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range v →
        walk (γ ^ 2) η (η.through (y k)) i = walkFrom (γ ^ 2) i (x.2, y k) := by
      intro k hk
      have h1 := hwq _ (hw.single _ hk) i
      have h2 : η.η (η.through (y k)) = y k := by rw [(hthr (y k)).1]; exact (hthr (y k)).2
      rw [h2] at h1
      exact h1
    have hA := hwalk n hs
    have hB := hwalk m ht
    have hm : IsLeast ((walk (γ ^ 2) η (η.through (y n)) i).tailPairs (walk (γ ^ 2) η (η.through (y m)) i))
        ((walk (γ ^ 2) η (η.through (y n)) i).merger (walk (γ ^ 2) η (η.through (y m)) i)) :=
      hw.merge _ hs _ ht hne i
    have hm' : IsLeast ((walk (γ ^ 2) η (η.through (y m)) i).tailPairs (walk (γ ^ 2) η (η.through (y n)) i))
        ((walk (γ ^ 2) η (η.through (y m)) i).merger (walk (γ ^ 2) η (η.through (y n)) i)) :=
      hw.merge _ ht _ hs hne.symm i
    have hsw := MoT.Pf.S20_N1.merger_swap hm hm'
    -- the walk from the first mark, up to the merger, stays in the image of the interval between the two visits
    have hsub : (walk (γ ^ 2) η (η.through (y n)) i).run ''
        Icc 0 ((walk (γ ^ 2) η (η.through (y n)) i).merger (walk (γ ^ 2) η (η.through (y m)) i)).1 ⊆
        pt '' (η.η '' uIcc (η.through (y n)) (η.through (y m))) := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [uIcc_of_le hlt.le]
        exact (MoT.Pf.S20_N1.walk_sub hw hproper.1 hs ht hlt i).1
      · rw [uIcc_of_ge hlt.le]
        have h2 := (MoT.Pf.S20_N1.walk_sub hw hproper.1 ht hs hlt i).2
        rw [MoT.Pf.S20_N1.merger_swap hm hm', Prod.snd_swap] at h2
        exact h2
    have harc : η.η '' uIcc (η.through (y n)) (η.through (y m)) =
        x.2.η '' uIcc (x.2.through (y n)) (x.2.through (y m)) := by
      have e : x.2.η = η.η ∘ τ := funext hξu
      rw [e, image_comp, (hthr (y n)).1, (hthr (y m)).1]
      congr 1
      rw [uIcc, uIcc, τ.image_Icc, τ.map_inf, τ.map_sup]
    have hends := (hw.ends _ hs i).2.2
    rw [harc, hA, hB] at hsub
    rw [hA, hB] at hsw hm
    rw [hA] at hends
    intro A B
    refine ⟨hsw, Ioo_subset_Ico_self hm.1.1, fun u hu => ?_⟩
    have hu1 : u < 1 := hu.2.trans_lt hm.1.1.2
    have hpole : A.run u ≠ pole := by
      intro e
      have h1 : u ∈ A.times pole := ⟨⟨hu.1.le, hu1.le⟩, e⟩
      rw [show A.times pole = {1} from hends] at h1
      exact hu1.ne h1
    obtain ⟨p, hp⟩ := OnePoint.ne_infty_iff_exists.1 hpole
    have hpt : point A u = p := by unfold point; rw [← hp]; rfl
    refine ⟨by rw [hpt]; exact hp.symm, ?_⟩
    obtain ⟨q, hq, e⟩ := hsub (mem_image_of_mem A.run ⟨hu.1.le, hu.2⟩)
    have hqp : q = p := OnePoint.coe_injective (e.trans hp.symm)
    rw [hpt, ← hqp]; exact hq
  obtain ⟨_x, hQ⟩ := (Measure.ae_ae_of_ae_prod key).exists
  filter_upwards [hQ, MoT.Pf.S18_WalkMeas.walkFrom_eq hγ] with c hc hfrom
  rintro i _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hst
  have h := hc i n m hst
  simp only [hfrom] at h
  exact h

end MoT.N23.Piece
