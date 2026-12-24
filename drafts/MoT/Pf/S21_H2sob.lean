import MoT.Pf.S21_H2soa
import MoT.Pf.S19_N19_3ot
import MoT.Pf.S17_RerootAC
import MoT.Pf.S17_N17_3

/-!
# The two facts on the curve alone at one quantum time

That the components of the two halves are the pieces between the walls, and that the walls meet their common points in the
same order in each half, are properties of the curve. So they hold at a fixed quantum time as soon as they hold at the time `0` for every
coupled system: they do not depend on the clock at the time `0`, and the curve re-rooted at the time `t` and put back into
area time has no new null sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint OnePoint
open scoped unitInterval

namespace MoT.Pf.S21_H2so

open MoT MoT.Sfc MoT.Anc MoT.S19 MoT.Pf.S19_N19_3o MoT.Pf.S19_N19_3ot

/-- A piece between walls is carried by a translation to a piece between the translated walls. -/
theorem piece_move (a : ℂ) (A : Side → Curve) (E : Side → unitInterval ≃o unitInterval)
    (hE : ∀ s (u : unitInterval), ((A s).map (IGBlueprint.translate a)).run (E s u) = IGBlueprint.translate a ((A s).run u))
    (p : Piece) (hp : IsPiece planeRegion A p) :
    ∃ q : Piece, IsPiece planeRegion (fun s => (A s).map (IGBlueprint.translate a)) q ∧
      q.U = IGBlueprint.translate a '' p.U := by
  set T := IGBlueprint.translate a with hT
  have hrun : ∀ s (w : ℝ), w ∈ unitInterval → ((A s).map T).run (ext (E s) w) = T ((A s).run w) := by
    intro s w hw
    rw [ext_coe (E s) ⟨w, hw⟩]
    exact hE s ⟨w, hw⟩
  have htrace : ∀ s, ((A s).map T).trace = T '' (A s).trace := by
    intro s
    unfold Curve.trace
    rw [image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨u, hu⟩ := (E s).surjective ⟨w, hw⟩
      refine ⟨u, u.2, ?_⟩
      show T ((A s).run u) = _
      rw [← hE s u, hu]
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨E s ⟨u, hu⟩, (E s ⟨u, hu⟩).2, hE s ⟨u, hu⟩⟩
  obtain ⟨hcomp, hsides⟩ := hp
  refine ⟨⟨T '' p.U, T ∘ p.F, fun s => ext (E s) (p.a s), fun s => ext (E s) (p.b s),
    fun s x => ext (E s) (p.u s x)⟩, ⟨?_, fun s => ?_⟩, rfl⟩
  · have h1 := isComp_translate a hcomp
    rw [← hT] at h1
    have h2 : T '' (planeRegion \ ((A .left).trace ∪ (A .right).trace)) =
        planeRegion \ (((A .left).map T).trace ∪ ((A .right).map T).trace) := by
      rw [htrace, htrace, ← image_union]
      conv_rhs => arg 1; rw [← translate_planeRegion a, ← hT]
      rw [← image_sdiff (translate_inj a)]
    exact h2 ▸ h1
  · obtain ⟨hch, hra, hab, hb1, huc, hus, hui, huF⟩ := hsides s
    have haI : p.a s ∈ unitInterval := ⟨hra, hab.le.trans hb1⟩
    have hbI : p.b s ∈ unitInterval := ⟨hra.trans hab.le, hb1⟩
    have huI : ∀ x ∈ Ioi (0 : ℝ), p.u s x ∈ Ioo (p.a s) (p.b s) := fun x hx => hui ▸ mem_image_of_mem _ hx
    have huI' : ∀ x ∈ Ioi (0 : ℝ), p.u s x ∈ unitInterval := fun x hx =>
      ⟨hra.trans (huI x hx).1.le, (huI x hx).2.le.trans hb1⟩
    refine ⟨?_, (ext_mem _ _).1, ext_strict _ haI hbI hab, (ext_mem _ _).2,
      (ext_continuous _).comp_continuousOn huc,
      fun x hx y hy hxy => ext_strict _ (huI' x hx) (huI' y hy) (hus hx hy hxy), ?_, fun x hx => ?_⟩
    · have h1 := chordChart_translate a hch
      rw [← hT] at h1
      show ChordChart (T ∘ p.F) (T '' p.U) (((A s).map T).run (ext (E s) (p.a s)))
        (((A s).map T).run (ext (E s) (p.b s)))
      rw [hrun s _ haI, hrun s _ hbI]
      exact h1
    · show (fun x => ext (E s) (p.u s x)) '' Ioi 0 = Ioo (ext (E s) (p.a s)) (ext (E s) (p.b s))
      rw [← image_image (ext (E s)) (p.u s), hui]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨w, hw, rfl⟩
        have hwI : w ∈ unitInterval := ⟨hra.trans hw.1.le, hw.2.le.trans hb1⟩
        exact ⟨ext_strict _ haI hwI hw.1, ext_strict _ hwI hbI hw.2⟩
      · intro y hy
        have hyI : y ∈ unitInterval := ⟨(ext_mem _ _).1.trans hy.1.le, hy.2.le.trans (ext_mem _ _).2⟩
        have hback : ext (E s) (ext (E s).symm y) = y := ext_symm (E s) hyI
        refine ⟨ext (E s).symm y, ⟨?_, ?_⟩, hback⟩
        · have h2 := ext_strict (E s).symm (ext_mem _ _) hyI hy.1
          have h3 : ext (E s).symm (ext (E s) (p.a s)) = p.a s := by
            have := ext_symm (E s).symm haI
            rwa [OrderIso.symm_symm] at this
          rwa [h3] at h2
        · have h2 := ext_strict (E s).symm hyI (ext_mem _ _) hy.2
          have h3 : ext (E s).symm (ext (E s) (p.b s)) = p.b s := by
            have := ext_symm (E s).symm hbI
            rwa [OrderIso.symm_symm] at this
          rwa [h3] at h2
    · show T (p.F (realPt (s.sign * x))) = ((A s).map T).run (ext (E s) (p.u s x))
      rw [hrun s _ (huI' x hx), huF x hx]

/-- The two facts on the curve. -/
def CurveAt (γ : ℝ) (η : Contour) (t : ℝ) : Prop := PiecesAt γ η t ∧ SameOrderAt γ η t

/-- At time `0` the two facts do not depend on the clock. -/
theorem curveAt_clock (γ : ℝ) {c η : Contour} (hc : c.areaTime) (τ : ℝ ≃o ℝ) (h0 : τ 0 = 0)
    (hcη : c = retime η τ) (h : CurveAt γ η 0) : CurveAt γ c 0 := by
  have hη : η = retime c τ.symm := by
    rw [hcη]; cases η; simp [retime, Function.comp_def]
  have h0' : τ.symm 0 = 0 := by rw [OrderIso.symm_apply_eq, h0]
  have hw : ∀ i, walk (γ ^ 2) η 0 i = walk (γ ^ 2) c 0 i := fun i => by
    rw [hη, MoT.Sfc.walk_retime _ hc, h0']
  have himg : ∀ A : Set ℝ, c.η '' A = η.η '' (τ '' A) := fun A => by
    rw [hcη, image_image]; rfl
  have hhalf : ∀ e, halfImage c 0 e = halfImage η 0 e := fun e => by
    cases e
    · show c.η '' Iic 0 = η.η '' Iic 0
      rw [himg, OrderIso.image_Iic, h0]
    · show c.η '' Ici 0 = η.η '' Ici 0
      rw [himg, OrderIso.image_Ici, h0]
  unfold CurveAt PiecesAt SameOrderAt at h ⊢
  simp only [← hw, hhalf]
  exact h

/-- The two facts at time `t` for `η` from the facts at time `0` for the re-rooted curve in area time. -/
theorem curveAt_reroot (γ : ℝ) {η d : Contour} {t : ℝ} (hd : d.atArea) (h0 : d.η 0 = 0)
    (hcl : clocked volume (reroot η t) = d) (τ : ℝ ≃o ℝ) (hτ : τ 0 = 0) (hr : reroot η t = retime d τ)
    (h : CurveAt γ d 0) : CurveAt γ η t := by
  set a := η.η t with ha
  have hroot : reroot d 0 = d := by
    unfold reroot
    simp [h0]
  have hw : ∀ i, walk (γ ^ 2) η t i = (walk (γ ^ 2) d 0 i).map (IGBlueprint.translate a) := by
    intro i
    have h1 : walk (γ ^ 2) d 0 i = i.select (rootWalks (γ ^ 2) d).1 (rootWalks (γ ^ 2) d).2 := by
      unfold walk
      rw [hroot, clocked_self (μ := volume) hd.2.2, h0, translate_zero_id]
      exact IGBlueprint.Lib.N42_1Fin.ofFun_run _
    rw [h1]
    unfold walk
    rw [hcl]
  have hηd : ∀ s, η.η (t + s) = d.η (τ s) + a := fun s => by
    have h1 : (reroot η t).η s = (retime d τ).η s := by rw [hr]
    change η.η (t + s) - η.η t = d.η (τ s) at h1
    rw [ha, ← h1, sub_add_cancel]
  have hhalf : ∀ e, halfImage η t e = (· + a) '' halfImage d 0 e := by
    have hsub : ∀ (A B : Set ℝ), (fun s => t + s) '' A = B → τ '' A = A → η.η '' B = (· + a) '' (d.η '' A) := by
      intro A B hAB hτA
      conv_rhs => rw [← hτA]
      rw [← hAB, image_image, image_image, image_image]
      exact image_congr fun s _ => hηd s
    intro e
    cases e
    · refine hsub (Iic 0) (Iic t) ?_ (by rw [OrderIso.image_Iic, hτ])
      simp
    · refine hsub (Ici 0) (Ici t) ?_ (by rw [OrderIso.image_Ici, hτ])
      simp
  have hfwd : ∀ (e : Side) (V : Region), IsComp (onSphere (win (halfImage d 0 e))) V →
      IsComp (onSphere (win (halfImage η t e))) (IGBlueprint.translate a '' V) := by
    intro e V hV
    have := isComp_translate a hV
    rwa [← translate_window, ← hhalf] at this
  have hback : ∀ (e : Side) (V : Region), IsComp (onSphere (win (halfImage η t e))) (IGBlueprint.translate a '' V) →
      IsComp (onSphere (win (halfImage d 0 e))) V := by
    intro e V hV
    have := isComp_translate (-a) hV
    rw [hhalf, translate_window] at this
    simpa [image_image, translate_neg] using this
  choose E hE using fun i => run_map_iso (walk (γ ^ 2) d 0 i) (sphH a).continuous (translate_inj a)
  rw [sphH_coe] at hE
  have hAw : ∀ e : Side, (fun s => walk (γ ^ 2) η t (e.select s.opp s)) =
      fun s => (walk (γ ^ 2) d 0 (e.select s.opp s)).map (IGBlueprint.translate a) := fun e => by
    funext s; exact hw _
  refine ⟨fun e U => ?_, fun e p p' hp hp' hc hc' hne hlt => ?_⟩
  · rw [hAw]
    constructor
    · intro hU
      have himg : IGBlueprint.translate a '' (IGBlueprint.translate (-a) '' U) = U := by
        rw [image_image]; simp [translate_pos]
      have hV := hback e (IGBlueprint.translate (-a) '' U) (by rwa [himg])
      obtain ⟨p, hp, hpU⟩ := (h.1 e _).1 hV
      obtain ⟨q, hq, hqU⟩ := piece_move a (fun s => walk (γ ^ 2) d 0 (e.select s.opp s))
        (fun s => E _) (fun s u => hE _ u) p hp
      exact ⟨q, hq, by rw [hqU, hpU, himg]⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, hq, hqU, -⟩ := piece_translate a (fun s => walk (γ ^ 2) d 0 (e.select s.opp s))
        (fun s => E _) (fun s u => hE _ u) p hp
      rw [hqU]
      exact hfwd e _ ((h.1 e _).2 ⟨q, hq, rfl⟩)
  · rw [hAw] at hp hp'
    obtain ⟨q, hq, hqU, hqa⟩ := piece_translate a (fun s => walk (γ ^ 2) d 0 (e.select s.opp s))
      (fun s => E _) (fun s u => hE _ u) p hp
    obtain ⟨q', hq', hqU', hqa'⟩ := piece_translate a (fun s => walk (γ ^ 2) d 0 (e.select s.opp s))
      (fun s => E _) (fun s u => hE _ u) p' hp'
    have hne' : q.U ≠ q'.U := fun e' => hne (by rw [hqU, hqU', e'])
    have hlt' : q.a .left < q'.a .left := by
      rw [(hqa .left).2, (hqa' .left).2] at hlt
      exact (ext_strict (E _)).monotoneOn.reflect_lt (hqa .left).1 (hqa' .left).1 hlt
    have key := h.2 e q q' hq hq' (hback e _ (hqU ▸ hc)) (hback e _ (hqU' ▸ hc')) hne' hlt'
    rw [(hqa .right).2, (hqa' .right).2]
    exact ext_strict (E _) (hqa .right).1 (hqa' .right).1 key

/-- **The facts on the curve at every fixed quantum time**, from the facts at time `0` for every coupled system. -/
theorem curveAt_time (γ : ℝ) (hγ : γ ∈ Ioo 0 2)
    (hzero : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, CurveAt γ (quantumCurve γ (h x) (ξ x)) 0)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ) :
    ∀ᵐ x ∂P, CurveAt γ (quantumCurve γ (h x) (ξ x)) t := by
  have := hC.prob
  have hPh : IsProbabilityMeasure (P.map h) := ⟨by rw [Measure.map_apply_of_aemeasurable hC.field.1 MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hPξ : IsProbabilityMeasure (P.map ξ) := ⟨by rw [Measure.map_apply_of_aemeasurable hC.curve.1 MeasurableSet.univ, preimage_univ, measure_univ]⟩
  set P₀ : Measure (PlaneField × Contour) := (P.map h).prod (P.map ξ) with hP₀
  have hC₀ : Coupled γ P₀ Prod.fst Prod.snd := by
    refine ⟨inferInstance, ⟨measurable_fst.aemeasurable, ?_⟩, ⟨measurable_snd.aemeasurable, ?_⟩, ?_⟩
    · rw [hP₀, Measure.map_fst_prod, measure_univ, one_smul]
      exact hC.field.2
    · rw [hP₀, Measure.map_snd_prod, measure_univ, one_smul]
      exact hC.curve.2
    · exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hcurve : ∀ᵐ c ∂curveLaw γ, c.atArea ∧ CurveAt γ c 0 := by
    have h1 : ∀ᵐ x ∂P₀, x.2.atArea :=
      ae_of_ae_map (p := Contour.atArea) hC₀.curve.1
        (hC₀.curve.2.symm ▸ (MoT.Sfc.curveLaw_good hγ).mono fun _ h => h.1)
    have h2 : ∀ᵐ x ∂P₀, CurveAt γ x.2 0 := by
      filter_upwards [h1, MoT.Pf.S17_N17_3.quantum_clock γ hγ P₀ _ _ hC₀, hzero _ P₀ _ _ hC₀] with x hx hcl hz
      obtain ⟨-, -, -, -, -, τ, -, h0, hτ⟩ := hcl
      exact curveAt_clock γ hx.2.2 τ h0 hτ hz
    have h3 : ∀ᵐ c ∂(P.map ξ), CurveAt γ c 0 := by
      rw [ae_iff] at h2 ⊢
      have : {x : PlaneField × Contour | ¬CurveAt γ x.2 0} = univ ×ˢ {c | ¬CurveAt γ c 0} := by
        ext x; simp
      rw [this, hP₀, Measure.prod_prod, measure_univ, one_mul] at h2
      exact h2
    rw [hC.curve.2] at h3
    exact ((MoT.Sfc.curveLaw_good hγ).mono fun _ h => h.1).and h3
  have hξ : ∀ᵐ x ∂P, (ξ x).atArea :=
    ae_of_ae_map (p := Contour.atArea) hC.curve.1
      (hC.curve.2.symm ▸ (MoT.Sfc.curveLaw_good hγ).mono fun _ h => h.1)
  filter_upwards [MoT.Pf.S17_RerootAC.reroot_ac γ hγ P h ξ hC t _ hcurve, hξ,
    MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hd hx hcl
  obtain ⟨-, -, -, -, -, d₀, -, h0, hd₀⟩ := hcl
  set η := quantumCurve γ (h x) (ξ x) with hη
  have hη' : η = retime (ξ x) d₀.symm := by
    rw [hd₀]; cases η; simp [retime, Function.comp_def]
  obtain ⟨τ, hτ, hr⟩ := reroot_retime (ξ x) d₀.symm t
  rw [← hη'] at hr
  set s := d₀.symm t
  have hclk : clocked volume (reroot η t) = reroot (ξ x) s :=
    clocked_unique (μ := volume) (MoT.Sfc.areaTime_reroot hx.2.2 s) τ hτ hr
  rw [hclk] at hd
  exact curveAt_reroot γ hd.1 (by simp [reroot]) hclk τ hτ hr hd.2

end MoT.Pf.S21_H2so
