import MoT.Pf.S19_N19_2

/-! The two lists of `19.N19.2` with one more clause: the fillings of the beads, in the charts of the lists, lie in every
measurable set of full law. This repeats the lemma `MoT.Pf.S19_N19_2.fillings_body` and its proof, with the clause added. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin MoT MoT.Sfc
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Smp measurable_ctr)
open IGBlueprint.Lib.N34_5Fin hiding off fld
open IGBlueprint.Lib.N36_2Fin (Fit swp)

namespace MoT.Pf.S25_Fl2

open MoT.Pf.S19_N19_2
open MoT.Pf.S19_N19_2.Setting (sh measurable_sh ae_sh Inv)

theorem fillings_charts (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (C : Coupled γ P h ξ) :
    ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (ξ x) 0 e (r e x)) ∧
      (P.map (fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => beads γ (r e x))) =
        ((P.map fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => forget (r e x))).prod
            (Measure.infinitePi fun _ : Side × ℕ => fillLaw γ)).map
          fun q => (q.1.1, fun e => beads γ (attach (q.1.2 e, fun n => q.2 (e, n))))) ∧
      ∀ S : Set (Fin 1 → Curve), MeasurableSet S → fillLaw γ Sᶜ = 0 →
        ∀ᵐ x ∂P, ∀ e n l p, r e x n = some (l, p) → p.2 ∈ S := by
  have hk : flowing (γ ^ 2) := ⟨pow_pos hγ.1 2, by nlinarith [hγ.1, hγ.2]⟩
  set k := γ ^ 2 with hkk
  obtain ⟨s⟩ := exists_setting hk
  obtain ⟨D⟩ := s.exists_data
  obtain ⟨Φ, hΦm, hΦ⟩ := exists_fieldOf hk
  have := C.prob
  have := isProb_plaw (good hk)
  have := Setting.prob_mu hk
  have hnu : fillLaw γ = Setting.nu k := rfl
  have : IsProbabilityMeasure (Setting.nu k) := by rw [← hnu]; infer_instance
  rw [hnu]
  -- the field of the curve
  have hh : AEMeasurable h P := C.field.1
  have hξ : AEMeasurable ξ P := C.curve.1
  set g : Ω → PlaneField := fun x => Φ (ξ x) with hgdef
  have hg : AEMeasurable g P := hΦm.comp_aemeasurable hξ
  have hξlaw : P.map ξ = (plaw (sd k)).map (ctr k) := by rw [law_ctr hk]; exact C.curve.2
  have hctr := measurable_ctr hk
  have hglaw : P.map g = plaw (sd k) := by
    have h1 : P.map g = (P.map ξ).map Φ := (AEMeasurable.map_map_of_aemeasurable hΦm.aemeasurable hξ).symm
    rw [h1, hξlaw, Measure.map_map hΦm hctr]
    refine (Measure.map_congr ?_).trans Measure.map_id
    exact hΦ
  have hξg : ∀ᵐ x ∂P, ξ x = ctr k (g x) := by
    set S : Set Contour := {c | (∀ q : ℚ, (ctr k (Φ c)).η q = c.η q) ∧ Continuous c.η ∧ Continuous (ctr k (Φ c)).η} with hS
    have hSm : MeasurableSet S := by
      have he : ∀ t : ℝ, Measurable fun c : Contour => c.η t := fun t => measurable_eta t
      have hc : MeasurableSet {c : Contour | Continuous c.η} := by
        have hm : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _
        have h1 := (measurable_snd.comp hm) (measurableSet_singleton true)
        have e : {c : Contour | Continuous c.η}
            = (Prod.snd ∘ fun c : Contour => (c.η, decide (Continuous c.η))) ⁻¹' {true} := by
          ext c; simp
        rw [e]
        exact h1
      have hcm := hctr.comp hΦm
      have hq : MeasurableSet {c : Contour | ∀ q : ℚ, (ctr k (Φ c)).η q = c.η q} := by
        have e : {c : Contour | ∀ q : ℚ, (ctr k (Φ c)).η q = c.η q}
            = ⋂ q : ℚ, {c : Contour | (ctr k (Φ c)).η q = c.η q} := by
          ext c; simp
        rw [e]
        exact MeasurableSet.iInter fun q => measurableSet_eq_fun ((he q).comp hcm) (he q)
      exact hq.inter (hc.inter (hcm hc))
    have h1 : ∀ᵐ c ∂(plaw (sd k)).map (ctr k), c ∈ S := by
      refine (ae_map_iff hctr.aemeasurable hSm).2 ?_
      filter_upwards [hΦ, ctr_ae hk] with g' h1 h2
      have hc : Continuous (ctr k g').η := h2.1.1.1
      show (∀ q : ℚ, (ctr k (Φ (ctr k g'))).η q = (ctr k g').η q) ∧ Continuous (ctr k g').η ∧
        Continuous (ctr k (Φ (ctr k g'))).η
      rw [h1]
      exact ⟨fun _ => rfl, hc, hc⟩
    rw [← hξlaw] at h1
    filter_upwards [ae_of_ae_map hξ h1] with x hx
    have e : (ctr k (Φ (ξ x))).η = (ξ x).η :=
      Continuous.ext_on Rat.denseRange_cast hx.2.2 hx.2.1 (by rintro _ ⟨q, rfl⟩; exact hx.1 q)
    change ξ x = ctr k (Φ (ξ x))
    generalize ctr k (Φ (ξ x)) = c at e
    cases c
    cases hxi : ξ x
    rw [hxi] at e
    exact congrArg _ e.symm
  have transfer : ∀ p : PlaneField → Prop, (∀ᵐ g' ∂plaw (sd k), p g') → ∀ᵐ x ∂P, p (g x) := fun p hp => by
    rw [← hglaw] at hp
    exact ae_of_ae_map hg hp
  -- the measurable pieces
  obtain ⟨i0, hi0⟩ : (0 : ℂ) ∈ range s.d := s.d_range ▸ (s.q0 ▸ Setting.zero_mem)
  have hmark0 : ∀ᵐ g' ∂plaw (sd k), (ctr k g').atArea ∧ (ctr k g').atMark (s.q s.j0) := by
    filter_upwards [ctr_ae hk, s.mark_ae] with g' h1 h2
    refine ⟨h1.1, ?_⟩
    rw [s.q0, ← hi0]
    exact h2 i0
  have hA : AEMeasurable (fun g' => (ctr k g').side (s.q s.j0) .right) (plaw (sd k)) :=
    (IGBlueprint.Lib.N32_3Fin.measStep (plaw (sd k)) (ctr k) (s.q s.j0) hctr.aemeasurable hmark0 .right).1
  set H := hA.mk _ with hHdef
  have hHm : Measurable H := hA.measurable_mk
  have hHe : ∀ᵐ g' ∂plaw (sd k), s.half' g' = H g' := hA.ae_eq_mk
  choose Co hCo using s.exists_code
  have hN := fun n => reader_chart (Co n) (s.q s.j0) γ
  choose N hNm hNe using hN
  choose fB hfBm hfBe using s.exists_win
  set rm : Side → ℕ → PlaneField × PlaneField → Option (ℝ × Dec hWin 1) := fun e n p =>
    if sw e (D.wm p.2) ∈ D.oc n then
      some (first (H (sh k e p.2)) (fB n (sw e (D.wm p.2))), (N n (p.1, sw e (D.wm p.2)), fun _ => D.fm n (sh k e p.2)))
    else none with hrm
  set F : PlaneField × Inv → Side → RawChain (Fld hWin) := fun p e n =>
    if sw e p.2.1 ∈ D.oc n then some (Lam (p.2.2.1 e) n, N n (p.1, sw e p.2.1)) else none with hF
  have hsw : ∀ (e : Side) (n : ℕ), MeasurableSet {p : PlaneField × PlaneField | sw e (D.wm p.2) ∈ D.oc n} := fun e n =>
    ((measurable_sw e).comp (D.hwm.comp measurable_snd)) (D.hoc n)
  have hrmm : ∀ e n, Measurable (rm e n) := fun e n => by
    have hsh : Measurable fun p : PlaneField × PlaneField => sh k e p.2 := (measurable_sh hk e).comp measurable_snd
    have hw : Measurable fun p : PlaneField × PlaneField => sw e (D.wm p.2) :=
      (measurable_sw e).comp (D.hwm.comp measurable_snd)
    refine Measurable.ite (hsw e n) (measurable_some.comp ?_) measurable_const
    exact (measurable_first (hHm.comp hsh) ((hfBm n).comp hw)).prodMk
      (((hNm n).comp (measurable_fst.prodMk hw)).prodMk
        (measurable_pi_iff.2 fun _ => (D.hfm n).comp hsh))
  have hFm : Measurable F := by
    refine measurable_pi_iff.2 fun e => measurable_pi_iff.2 fun n => ?_
    have hw : Measurable fun p : PlaneField × Inv => sw e p.2.1 :=
      (measurable_sw e).comp (measurable_fst.comp measurable_snd)
    refine Measurable.ite (hw (D.hoc n)) (measurable_some.comp ?_) measurable_const
    have hb : Measurable fun p : PlaneField × Inv => p.2.2.1 e :=
      (measurable_pi_apply e).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
    exact ((measurable_Lam n).comp hb).prodMk ((hNm n).comp (measurable_fst.prodMk hw))
  -- what holds for a typical field of the curve
  have hsheet := s.sheet_ae
  have hocc : ∀ᵐ g' ∂plaw (sd k), ∀ n, (s.Wa g' ∈ D.oc n ↔ s.occ n g') := ae_all_iff.2 D.occ_ae
  have hfil : ∀ᵐ g' ∂plaw (sd k), ∀ n, s.occ n g' → D.fm n g' = s.fil n g' := ae_all_iff.2 D.fm_ae
  have hcode : ∀ᵐ g' ∂plaw (sd k), ∀ n, g' ∈ s.fut n → (Co n).Of (s.Wa g') (s.lw n (s.Wa g')) (s.q s.j0) :=
    ae_all_iff.2 hCo
  have hwin : ∀ᵐ g' ∂plaw (sd k), ∀ n, s.occ n g' → fB n (s.Wa g') = s.win n (s.Wa g') := ae_all_iff.2 hfBe
  have key : ∀ᵐ g' ∂plaw (sd k), (rootWalks k (ctr k g') = (s.XX D g').2.2) ∧ ∀ e, ∃ (occ : ℕ → Prop) (l l' : ℕ → ℝ)
      (_ : DecidablePred occ), (∀ n m, occ n → occ m → (l n < l m ↔ l' n < l' m)) ∧ ∀ φ : PlaneField,
        (∀ n, rm e n (φ, g') = if occ n then
          some (l n, (s.cf γ n φ (sh k e g'), fun _ => D.fm n (sh k e g'))) else none) ∧
        (∀ n, F (φ, s.XX D g') e n = if occ n then some (l' n, s.cf γ n φ (sh k e g')) else none) ∧
        (∀ n, rm e n (φ, g') = s.Rr γ φ (sh k e g') n) := by
    filter_upwards [D.rm_ae, D.wm_ae, hsheet, ae_sh hk .left s.typ_ae, s.typ_ae, ae_sh hk .left s.mark_ae, s.mark_ae,
      ae_sh hk .left hocc, hocc, ae_sh hk .left hfil, hfil, ae_sh hk .left hcode, hcode, ae_sh hk .left hwin, hwin,
      ae_sh hk .left hHe, hHe] with g' hr hw hS T1 T0 M1 M0 o1 o0 f1 f0 c1 c0 w1 w0 H1 H0
    refine ⟨hr.symm, fun e => ?_⟩
    set g'' := sh k e g' with hg''
    obtain ⟨T, M, ho, hf, hc, hwn, hHh⟩ : s.Typ g'' ∧ (∀ i, (ctr k g'').atMark (s.d i)) ∧
        (∀ n, (s.Wa g'' ∈ D.oc n ↔ s.occ n g'')) ∧ (∀ n, s.occ n g'' → D.fm n g'' = s.fil n g'') ∧
        (∀ n, g'' ∈ s.fut n → (Co n).Of (s.Wa g'') (s.lw n (s.Wa g'')) (s.q s.j0)) ∧
        (∀ n, s.occ n g'' → fB n (s.Wa g'') = s.win n (s.Wa g'')) ∧ s.half' g'' = H g'' := by
      cases e
      · exact ⟨T1, M1, o1, f1, c1, w1, H1⟩
      · exact ⟨T0, M0, o0, f0, c0, w0, H0⟩
    have hwe : sw e (D.wm g') = s.Wa g'' := by rw [hw, hg'', (hS e).1]
    have hoce : ∀ n, (sw e (D.wm g') ∈ D.oc n ↔ s.occ n g'') := fun n => by rw [hwe]; exact ho n
    refine ⟨fun n => s.occ n g'', fun n => s.lab n g'', fun n => Lam ((s.XX D g').2.1 e) n, inferInstance, ?_, ?_⟩
    · intro n m hn hm
      rw [s.lab_lt T M hn hm]
      refine (Lam_lt_iff (fun n => s.occ n g'') (fun n => (ctr k g'').through (s.d n)) _ ?_ ?_ hn hm).symm
      · intro a b
        change decide (sw e (D.wm g') ∈ D.oc a ∧ sw e (D.wm g') ∈ D.oc b ∧ Bef (ctr k g'') (s.d a) (s.d b)) = _
        rw [decide_eq_decide, hoce, hoce, bef_iff T.area]
      · intro a b ha hb hab
        refine s.d_inj ?_
        rw [← (s.time T M ha).2, ← (s.time T M hb).2]
        exact congrArg _ hab
    · intro φ
      have hN' : ∀ n, s.occ n g'' → N n (φ, sw e (D.wm g')) = s.cf γ n φ g'' := fun n hn => by
        rw [hwe, hNe n _ _ (hc n hn.1) φ]
        rfl
      have h1 : ∀ n, rm e n (φ, g') = if s.occ n g'' then
          some (s.lab n g'', (s.cf γ n φ g'', fun _ => D.fm n g'')) else none := by
        intro n
        change (if sw e (D.wm g') ∈ D.oc n then some (first (H g'') (fB n (sw e (D.wm g'))),
          (N n (φ, sw e (D.wm g')), fun _ : Fin 1 => D.fm n g'')) else none) = _
        by_cases hn : s.occ n g''
        · rw [ite_eq_left ((hoce n).2 hn), ite_eq_left hn, hN' n hn, hwe, hwn n hn, first_eq, ← hHh]
          rfl
        · rw [ite_eq_right (fun h => hn ((hoce n).1 h)), ite_eq_right hn]
      refine ⟨h1, fun n => ?_, fun n => ?_⟩
      · change (if sw e (D.wm g') ∈ D.oc n then
          some (Lam ((s.XX D g').2.1 e) n, N n (φ, sw e (D.wm g'))) else none) = _
        by_cases hn : s.occ n g''
        · rw [ite_eq_left ((hoce n).2 hn), ite_eq_left hn, hN' n hn]
        · rw [ite_eq_right (fun h => hn ((hoce n).1 h)), ite_eq_right hn]
      · rw [h1]
        unfold Setting.Rr
        by_cases hn : s.occ n g''
        · rw [ite_eq_left hn, ite_eq_left hn, hf n hn]
        · rw [ite_eq_right hn, ite_eq_right hn]
  -- the two lists
  set r : Side → Ω → RawChain (Dec hWin 1) := fun e x n => rm e n (h x, g x) with hr
  have hrae : ∀ e, AEMeasurable (r e) P := fun e =>
    (measurable_pi_iff.2 (hrmm e)).comp_aemeasurable (hh.prodMk hg)
  refine ⟨r, hrae, ?_, ?_, ?_⟩
  · have T1 := transfer _ (ae_sh hk .left s.typ_ae)
    have T0 := transfer _ s.typ_ae
    filter_upwards [hξg, transfer _ key, T1, T0, transfer _ (past_eq_future hk)] with x hx hkey t1 t0 hpf e
    have hre : r e x = s.Rr γ (h x) (sh k e (g x)) := by
      funext n
      obtain ⟨_, _, _, _, _, hh'⟩ := hkey.2 e
      exact (hh' (h x)).2.2 n
    rw [hre, hx]
    cases e
    · exact (isHalf_congr hpf.1 hpf.2 _).2 (s.isHalf_right γ (h x) t1)
    · exact s.isHalf_right γ (h x) t0
  · -- the laws
    set ν := Measure.infinitePi (fun _ : Side × ℕ => Setting.nu k) with hν
    set W : Ω → (PlaneField × (Curve × Curve)) × (Side → RawChain (Fld hWin)) :=
      fun x => ((h x, rootWalks k (ξ x)), fun e => forget (r e x)) with hW
    set G : ((PlaneField × (Curve × Curve)) × (Side → RawChain (Fld hWin))) × (Side × ℕ → Fin 1 → Curve) →
        (PlaneField × (Curve × Curve)) × (Side → Chain (DBead γ 1)) :=
      fun q => (q.1.1, fun e => beads γ (attach (q.1.2 e, fun n => q.2 (e, n)))) with hG
    set K : (PlaneField × Inv) × (Side × ℕ → Fin 1 → Curve) → (PlaneField × (Curve × Curve)) × (Side → Chain (DBead γ 1)) :=
      fun q => ((q.1.1, q.1.2.2.2), fun e => beads γ (attach (F q.1 e, fun n => q.2 (e, n)))) with hK
    have hu : ∀ {α : Type} [MeasurableSpace α] (f : α → Side × ℕ → Fin 1 → Curve), Measurable f → ∀ e : Side,
        Measurable fun a (n : ℕ) => f a (e, n) := fun f hf e =>
      measurable_pi_iff.2 fun n => (measurable_pi_apply (e, n)).comp hf
    have hGm : Measurable G := by
      refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.2 fun e => ?_)
      refine (measurable_beads γ 1).comp (measurable_attach ?_ (hu _ measurable_snd e))
      exact (measurable_pi_apply e).comp (measurable_snd.comp measurable_fst)
    have hKm : Measurable K := by
      refine ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp measurable_fst)))).prodMk (measurable_pi_iff.2 fun e => ?_)
      refine (measurable_beads γ 1).comp (measurable_attach ?_ (hu _ measurable_snd e))
      exact (measurable_pi_apply e).comp (hFm.comp measurable_fst)
    have hXXg : AEMeasurable (fun x => s.XX D (g x)) P := (s.measurable_XX D).comp_aemeasurable hg
    have hAm : AEMeasurable (fun x => (h x, s.XX D (g x))) P := hh.prodMk hXXg
    have hwalk : ∀ᵐ x ∂P, rootWalks k (ξ x) = (s.XX D (g x)).2.2 := by
      filter_upwards [hξg, transfer _ key] with x hx hkey
      rw [hx]
      exact hkey.1
    have hWm : AEMeasurable W P := by
      refine (hh.prodMk ?_).prodMk ?_
      · refine AEMeasurable.congr (f := fun x => (s.XX D (g x)).2.2) ?_ (hwalk.mono fun _ h => h.symm)
        exact (measurable_snd.comp measurable_snd).comp_aemeasurable hXXg
      · refine aemeasurable_pi_iff.2 fun e => ?_
        have hfg : Measurable (forget : RawChain (Dec hWin 1) → RawChain (Fld hWin)) :=
          RawChain.measurable_map measurable_fst
        exact hfg.comp_aemeasurable (hrae e)
    have qf : Measure.QuasiMeasurePreserving (Prod.fst : Ω × (Side × ℕ → Fin 1 → Curve) → Ω) (P.prod ν) P :=
      Measure.quasiMeasurePreserving_fst
    -- the right side
    have hR : ((P.map W).prod ν).map G = (P.prod ν).map fun q => K ((h q.1, s.XX D (g q.1)), q.2) := by
      set W' := hWm.mk _ with hW'
      have hW'm : Measurable W' := hWm.measurable_mk
      have e1 : (P.map W).prod ν = (P.prod ν).map (Prod.map W' id) := by
        rw [Measure.map_congr hWm.ae_eq_mk, ← Measure.map_prod_map P ν hW'm measurable_id, Measure.map_id]
      rw [e1, Measure.map_map hGm (hW'm.prodMap measurable_id)]
      refine Measure.map_congr ?_
      have hall : ∀ᵐ x ∂P, W x = W' x ∧ rootWalks k (ξ x) = (s.XX D (g x)).2.2 ∧ ∀ e (u : ℕ → Fin 1 → Curve),
          beads γ (attach (forget (r e x), u)) = beads γ (attach (F (h x, s.XX D (g x)) e, u)) := by
        filter_upwards [hWm.ae_eq_mk, hwalk, transfer _ key] with x h1 h2 hkey
        refine ⟨h1, h2, fun e u => ?_⟩
        obtain ⟨occ, l, l', _, hll, hh'⟩ := hkey.2 e
        obtain ⟨a, b, -⟩ := hh' (h x)
        have e1 : attach (forget (r e x), u) = fun n => if occ n then
            some (l n, (s.cf γ n (h x) (sh k e (g x)), u n)) else none := by
          funext n
          change ((rm e n (h x, g x)).map fun p => (p.1, p.2.1)).map (fun q => (q.1, q.2, u n)) = _
          rw [a n]
          split_ifs <;> rfl
        have e2 : attach (F (h x, s.XX D (g x)) e, u) = fun n => if occ n then
            some (l' n, (s.cf γ n (h x) (sh k e (g x)), u n)) else none := by
          funext n
          change (F (h x, s.XX D (g x)) e n).map (fun q => (q.1, q.2, u n)) = _
          rw [b n]
          split_ifs <;> rfl
        rw [e1, e2]
        exact beads_relabel γ occ l l' _ hll
      filter_upwards [qf.ae hall] with q hq
      change G (W' q.1, q.2) = K ((h q.1, s.XX D (g q.1)), q.2)
      rw [← hq.1]
      refine Prod.ext (Prod.ext rfl hq.2.1) (funext fun e => ?_)
      exact hq.2.2 e _
    -- the left side
    have hL : P.map (fun x => ((h x, rootWalks k (ξ x)), fun e => beads γ (r e x)))
        = (P.prod ν).map fun q => K ((h q.1, s.XX D (g q.1)),
            padded (s.XX D) (s.OO D) (s.bb D) (g q.1, q.2)) := by
      have e0 : (P.prod ν).map (Prod.fst : Ω × (Side × ℕ → Fin 1 → Curve) → Ω) = P := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      have hZ : AEMeasurable (fun x => ((h x, rootWalks k (ξ x)), fun e => beads γ (r e x))) P := by
        refine (hWm.fst).prodMk (aemeasurable_pi_iff.2 fun e => ?_)
        exact (measurable_beads γ 1).comp_aemeasurable (hrae e)
      conv_lhs => rw [← e0]
      rw [AEMeasurable.map_map_of_aemeasurable (by rw [e0]; exact hZ) measurable_fst.aemeasurable]
      refine Measure.map_congr ?_
      have hall : ∀ᵐ x ∂P, rootWalks k (ξ x) = (s.XX D (g x)).2.2 ∧ ∀ e (u : Side × ℕ → Fin 1 → Curve),
          beads γ (r e x) = beads γ (attach (F (h x, s.XX D (g x)) e,
            fun n => padded (s.XX D) (s.OO D) (s.bb D) (g x, u) (e, n))) := by
        filter_upwards [hwalk, transfer _ key, transfer _ hsheet, transfer _ D.wm_ae,
          transfer _ hocc, transfer _ (ae_sh hk .left hocc)] with x h2 hkey hS hw o0 o1
        refine ⟨h2, fun e u => ?_⟩
        obtain ⟨occ, l, l', _, hll, hh'⟩ := hkey.2 e
        obtain ⟨a, b, -⟩ := hh' (h x)
        have e1 : r e x = fun n => if occ n then
            some (l n, (s.cf γ n (h x) (sh k e (g x)), fun _ => D.fm n (sh k e (g x)))) else none := funext a
        have e2 : attach (F (h x, s.XX D (g x)) e, fun n => padded (s.XX D) (s.OO D) (s.bb D) (g x, u) (e, n))
            = fun n => if occ n then
              some (l' n, (s.cf γ n (h x) (sh k e (g x)), fun _ => D.fm n (sh k e (g x)))) else none := by
          funext n
          change (F (h x, s.XX D (g x)) e n).map (fun q => (q.1, q.2, padded (s.XX D) (s.OO D) (s.bb D) (g x, u) (e, n))) = _
          rw [b n]
          by_cases hn : occ n
          · have hO : s.OO D (s.XX D (g x)) (e, n) := by
              change sw e (D.wm (g x)) ∈ D.oc n
              by_contra hc
              have h1 : F (h x, s.XX D (g x)) e n = none := ite_eq_right hc
              rw [b n, ite_eq_left hn] at h1
              exact Option.some_ne_none _ h1
            have hp : padded (s.XX D) (s.OO D) (s.bb D) (g x, u) (e, n) = fun _ => D.fm n (sh k e (g x)) :=
              ite_eq_left hO
            rw [hp, ite_eq_left hn, ite_eq_left hn]
            rfl
          · rw [ite_eq_right hn, ite_eq_right hn]
            rfl
        rw [e1, e2]
        exact beads_relabel γ occ l l' _ hll
      filter_upwards [qf.ae hall] with q hq
      change ((h q.1, rootWalks k (ξ q.1)), fun e => beads γ (r e q.1))
        = K ((h q.1, s.XX D (g q.1)), padded (s.XX D) (s.OO D) (s.bb D) (g q.1, q.2))
      refine Prod.ext (Prod.ext rfl hq.1) (funext fun e => ?_)
      exact hq.2 e _
    -- the two laws of the data with the fillings
    have hpad : Measurable (padded (s.XX D) (s.OO D) (s.bb D)) :=
      measurable_padded (s.measurable_XX D) (s.measurableSet_OO D) (s.measurable_bb D)
    set T1 : PlaneField × (Side × ℕ → Fin 1 → Curve) → Inv × (Side × ℕ → Fin 1 → Curve) :=
      fun q => (s.XX D q.1, padded (s.XX D) (s.OO D) (s.bb D) q) with hT1
    set T2 : PlaneField × (Side × ℕ → Fin 1 → Curve) → Inv × (Side × ℕ → Fin 1 → Curve) :=
      Prod.map (s.XX D) id with hT2
    have hT1m : Measurable T1 := ((s.measurable_XX D).comp measurable_fst).prodMk hpad
    have hT2m : Measurable T2 := (s.measurable_XX D).prodMap measurable_id
    have hTT : ((plaw (sd k)).prod ν).map T1 = ((plaw (sd k)).prod ν).map T2 := by
      rw [hT1, s.map_fill D, hT2, ← Measure.map_prod_map _ _ (s.measurable_XX D) measurable_id, Measure.map_id]
    have joint : P.map (fun x => (h x, g x)) = (P.map h).prod (plaw (sd k)) := by
      have hi : IndepFun h g P := C.indep.comp measurable_id hΦm
      rw [(indepFun_iff_map_prod_eq_prod_map_map hh hg).1 hi, hglaw]
    have : IsProbabilityMeasure (P.map h) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hh MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have law : ∀ T : PlaneField × (Side × ℕ → Fin 1 → Curve) → Inv × (Side × ℕ → Fin 1 → Curve), Measurable T →
        (P.prod ν).map (fun q => ((h q.1, (T (g q.1, q.2)).1), (T (g q.1, q.2)).2))
          = ((P.map h).prod (((plaw (sd k)).prod ν).map T)).map MeasurableEquiv.prodAssoc.symm := by
      intro T hT
      set A' := (hh.prodMk hg).mk _ with hA'
      have hA'm : Measurable A' := (hh.prodMk hg).measurable_mk
      set M : (PlaneField × PlaneField) × (Side × ℕ → Fin 1 → Curve) →
          (PlaneField × Inv) × (Side × ℕ → Fin 1 → Curve) :=
        fun q => ((q.1.1, (T (q.1.2, q.2)).1), (T (q.1.2, q.2)).2) with hM
      have hTq : Measurable fun q : (PlaneField × PlaneField) × (Side × ℕ → Fin 1 → Curve) => T (q.1.2, q.2) :=
        hT.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have hMm : Measurable M :=
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp hTq)).prodMk (measurable_snd.comp hTq)
      have e1 : (P.prod ν).map (fun q => ((h q.1, (T (g q.1, q.2)).1), (T (g q.1, q.2)).2))
          = ((P.prod ν).map (Prod.map A' id)).map M := by
        rw [Measure.map_map hMm (hA'm.prodMap measurable_id)]
        refine Measure.map_congr ?_
        filter_upwards [qf.ae (hh.prodMk hg).ae_eq_mk] with q hq
        change M ((h q.1, g q.1), q.2) = M (A' q.1, q.2)
        rw [hq]
      have e2 : (P.prod ν).map (Prod.map A' id) = ((P.map h).prod (plaw (sd k))).prod ν := by
        rw [← Measure.map_prod_map P ν hA'm measurable_id, Measure.map_id, ← joint,
          Measure.map_congr (hh.prodMk hg).ae_eq_mk]
      have e3 : ((P.map h).prod (plaw (sd k))).prod ν
          = ((P.map h).prod ((plaw (sd k)).prod ν)).map MeasurableEquiv.prodAssoc.symm := by
        rw [← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
          MeasurableEquiv.prodAssoc.measurable, MeasurableEquiv.symm_comp_self, Measure.map_id]
      have e4 : (P.map h).prod (((plaw (sd k)).prod ν).map T)
          = ((P.map h).prod ((plaw (sd k)).prod ν)).map (Prod.map id T) := by
        rw [← Measure.map_prod_map _ _ measurable_id hT, Measure.map_id]
      rw [e1, e2, e3, e4, Measure.map_map hMm MeasurableEquiv.prodAssoc.symm.measurable,
        Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (measurable_id.prodMap hT)]
      rfl
    have push : ∀ T : PlaneField × (Side × ℕ → Fin 1 → Curve) → Inv × (Side × ℕ → Fin 1 → Curve), Measurable T →
        (P.prod ν).map (fun q => K ((h q.1, (T (g q.1, q.2)).1), (T (g q.1, q.2)).2))
          = (((P.map h).prod (((plaw (sd k)).prod ν).map T)).map MeasurableEquiv.prodAssoc.symm).map K := by
      intro T hT
      rw [← law T hT]
      refine (AEMeasurable.map_map_of_aemeasurable hKm.aemeasurable ?_).symm
      have hgq : AEMeasurable (fun q : Ω × (Side × ℕ → Fin 1 → Curve) => (g q.1, q.2)) (P.prod ν) :=
        (hg.comp_quasiMeasurePreserving qf).prodMk measurable_snd.aemeasurable
      have hTq := hT.comp_aemeasurable hgq
      exact ((hh.comp_quasiMeasurePreserving qf).prodMk hTq.fst).prodMk hTq.snd
    rw [hL, hR]
    refine (push T1 hT1m).trans ?_
    rw [hTT]
    exact (push T2 hT2m).symm
  · -- the fillings of the beads lie in every set of full law
    intro S hS hS0
    set ν := Measure.infinitePi (fun _ : Side × ℕ => Setting.nu k) with hν
    have hpad : Measurable (padded (s.XX D) (s.OO D) (s.bb D)) :=
      measurable_padded (s.measurable_XX D) (s.measurableSet_OO D) (s.measurable_bb D)
    have hlaw : ((plaw (sd k)).prod ν).map (padded (s.XX D) (s.OO D) (s.bb D)) = ν := by
      have hT1m : Measurable fun q : PlaneField × (Side × ℕ → Fin 1 → Curve) =>
          (s.XX D q.1, padded (s.XX D) (s.OO D) (s.bb D) q) := ((s.measurable_XX D).comp measurable_fst).prodMk hpad
      have h1 := congrArg (Measure.map Prod.snd) (s.map_fill D)
      rw [Measure.map_map measurable_snd hT1m, Measure.map_snd_prod, Measure.map_apply (s.measurable_XX D) MeasurableSet.univ,
        preimage_univ, measure_univ, one_smul] at h1
      exact h1
    have h1 : ∀ᵐ q ∂(plaw (sd k)).prod ν, ∀ c : Side × ℕ, padded (s.XX D) (s.OO D) (s.bb D) q c ∈ S := by
      refine ae_all_iff.2 fun c => ?_
      have hm : Measurable fun q => padded (s.XX D) (s.OO D) (s.bb D) q c := (measurable_pi_apply c).comp hpad
      refine (ae_map_iff hm.aemeasurable hS).1 ?_
      have e : ((plaw (sd k)).prod ν).map (fun q => padded (s.XX D) (s.OO D) (s.bb D) q c) = Setting.nu k := by
        have h2 := Measure.map_map (μ := (plaw (sd k)).prod ν) (measurable_pi_apply c) hpad
        change _ = Setting.nu k
        refine h2.symm.trans ?_
        rw [hlaw, hν]
        exact Measure.infinitePi_map_eval _ c
      rw [e]
      exact ae_iff.2 hS0
    have h2 : ∀ᵐ g' ∂plaw (sd k), ∀ e n, sw e (D.wm g') ∈ D.oc n → (fun _ : Fin 1 => D.fm n (sh k e g')) ∈ S := by
      filter_upwards [Measure.ae_ae_of_ae_prod h1] with g' hg' e n ho
      obtain ⟨u, hu⟩ := hg'.exists
      have hO : s.OO D (s.XX D g') (e, n) := by
        change sw e (D.wm g') ∈ D.oc n
        exact ho
      have hp : padded (s.XX D) (s.OO D) (s.bb D) (g', u) (e, n) = fun _ => D.fm n (sh k e g') := ite_eq_left hO
      exact hp ▸ hu (e, n)
    filter_upwards [transfer _ h2] with x hx e n l p hr'
    change (if sw e (D.wm (g x)) ∈ D.oc n then
      some (first (H (sh k e (g x))) (fB n (sw e (D.wm (g x)))),
        (N n (h x, sw e (D.wm (g x))), fun _ : Fin 1 => D.fm n (sh k e (g x)))) else none) = some (l, p) at hr'
    split_ifs at hr' with ho
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hr')
    exact hx e n ho

end MoT.Pf.S25_Fl2
