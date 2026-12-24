import MoT.S35S2
import MoT.S35S3A
import MoT.S35S4AE
import MoT.S35S4B
import MoT.S35Z2A
import MoT.S35Z2B

/-!
# The join of Sections 34 and 35, part A: one side of the figure (35.1), the figure after a signed shift, 35.2 (law, unzipping)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk35

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
  {F : (e : Side) → Ω → For.Forest γ e.opp}

/-! ## Words -/

omit [MeasurableSpace Ω] in
theorem figOf_low (h : Ω → HField) (c : Ω → Curve) (F : (e : Side) → Ω → For.Forest γ e.opp) (ω : Ω) :
    (figOf h c F ω).low = fun e => F e ω := by
  funext e; cases e <;> rfl

omit [MeasurableSpace Ω] in
theorem figOf_code (h : Ω → HField) (c : Ω → Curve) (F : (e : Side) → Ω → For.Forest γ e.opp) (ω : Ω) :
    (figOf h c F ω).code = Zip.codeOf γ (h ω, c ω) (fun e => F e ω) := by
  unfold Fig.code; rw [figOf_low]; rfl

/-! ## The shift is Borel on codes -/

theorem jump_shift (y : ℝ → ℝ) (u r : ℝ) : Lev.jump (fun t => y (u + t) - y u) r = Lev.jump y (u + r) := by
  have hm : map (fun t => u + t) (𝓝[<] r) = 𝓝[<] (u + r) := by
    have := (Homeomorph.addLeft u).isEmbedding.map_nhdsWithin_eq (Iio r) r
    simp at this ⊢
  have hl : Function.leftLim (fun t => y (u + t) - y u) r = Function.leftLim y (u + r) - y u := by
    by_cases H : ∃ l, Tendsto y (𝓝[<] (u + r)) (𝓝 l)
    · obtain ⟨l, hl⟩ := H
      rw [leftLim_eq_of_tendsto hl]
      refine leftLim_eq_of_tendsto (Tendsto.sub_const ?_ _)
      rw [← hm] at hl
      exact hl
    · rw [leftLim_eq_of_not_tendsto _ H]
      refine leftLim_eq_of_not_tendsto _ ?_
      rintro ⟨l, hl⟩
      refine H ⟨l + y u, ?_⟩
      rw [← hm, tendsto_map'_iff]
      exact (hl.add_const (y u)).congr fun x => sub_add_cancel _ _
  show y (u + r) - y u - _ = y (u + r) - _
  rw [hl]; ring

theorem fallList_shift {𝓓 : Type} [MeasurableSpace 𝓓] (y : ℝ → ℝ) (m : ℝ → 𝓓) (u : ℝ) :
    fallList (fun t => y (u + t) - y u) (fun t => m (u + t)) = (fallList y m).map fun q => (q.1 - u, q.2) := by
  have hg : Measurable fun q : ℝ × ℝ × 𝓓 => (q.1 - u, q.2) := (measurable_fst.sub_const u).prodMk measurable_snd
  let E : Zip.falls (fun t => y (u + t) - y u) ≃ Zip.falls y :=
    { toFun := fun r => ⟨u + r, by have := r.2; unfold Zip.falls at *; rw [mem_ofPred_eq, jump_shift] at this; exact this⟩
      invFun := fun r => ⟨r - u, by have := r.2; unfold Zip.falls at *; rw [mem_ofPred_eq, jump_shift, add_sub_cancel]; exact this⟩
      left_inv := fun r => by ext; simp
      right_inv := fun r => by ext; simp }
  ext A hA
  rw [Measure.map_apply hg hA]
  unfold fallList
  rw [Measure.sum_apply _ hA, Measure.sum_apply _ (hg hA), ← E.tsum_eq]
  refine tsum_congr fun r => ?_
  rw [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (hg hA)]
  have h1 : ((r : ℝ), -Lev.jump (fun t => y (u + t) - y u) r, m (u + r)) =
      (fun q : ℝ × ℝ × 𝓓 => (q.1 - u, q.2)) ((E r : ℝ), -Lev.jump y (E r), m (E r)) := by
    show _ = (u + (r : ℝ) - u, -Lev.jump y (u + r), m (u + r))
    rw [jump_shift, add_sub_cancel_left]
  simp only [h1, indicator, mem_preimage, Pi.one_apply]

theorem measurable_shift (u : ℝ) : Measurable (Zip.Code.shift (γ := γ) u) := by
  refine measurable_pi_iff.2 fun e => ?_
  have h1 : Measurable (Zip.SideCode.shift (γ := γ) u) := by
    refine measurable_comap_iff.2 ?_
    have hc : Measurable fun s : Zip.SideCode γ => (s.path, s.list) := comap_measurable _
    have hp : Measurable fun s : Zip.SideCode γ => s.path := measurable_fst.comp hc
    have hl : Measurable fun s : Zip.SideCode γ => s.list := measurable_snd.comp hc
    refine Measurable.prodMk (measurable_pi_iff.2 fun t => ((measurable_pi_apply _).comp hp).sub ((measurable_pi_apply _).comp hp)) ?_
    have h2 : (fun s : Zip.SideCode γ => (s.shift u).list) = fun s => (s.list).map fun q => (q.1 - u, q.2) :=
      funext fun s => fallList_shift s.path s.mark u
    show Measurable fun s : Zip.SideCode γ => (s.shift u).list
    rw [h2]
    exact (Measure.measurable_map _ ((measurable_fst.sub_const u).prodMk measurable_snd)).comp hl
  exact h1.comp (measurable_pi_apply e)

theorem code_shift_shift (u v : ℝ) (s : Zip.Code γ) : (s.shift u).shift v = s.shift (u + v) :=
  funext fun e => (s e).shift_shift u v

theorem code_shift_zero {s : Zip.Code γ} (h : ∀ e, (s e).path 0 = 0) : s.shift 0 = s := funext fun e => Zip.SideCode.shift_zero (h e)

/-! ## One side -/

/-- (slidepass) at almost every `z` gives it at every `z`: `z ↦ sup {v < r : Y_v < Y_r + z}` is left continuous. -/
theorem pass_all {e : Side} {s : Zip.SideCode γ} {X : Set For.Pos} {Q : ℝ → For.Pos} {Dk : ℝ → (Sph → For.Pos) → HField → Prop}
    (A : DiskSpace γ e s X Q Dk) (hlow : ∀ r m : ℝ, ∃ v < r, s.path v < m) {r : ℝ} {φ : Sph → For.Pos} {g : HField} (hD : Dk r φ g)
    (hae : ∀ᵐ z ∂(volume : Measure ℝ).restrict (Ioo 0 (-Lev.jump s.path r)),
      φ (Zip.zPt γ e g z) = Q (sSup {v | v < r ∧ s.path v < s.path r + z})) :
    ∀ z ∈ Ioo 0 (-Lev.jump s.path r), φ (Zip.zPt γ e g z) = Q (sSup {v | v < r ∧ s.path v < s.path r + z}) := by
  intro z hz
  set l := -Lev.jump s.path r
  set S : ℝ → Set ℝ := fun z => {v | v < r ∧ s.path v < s.path r + z} with hS
  have hne : ∀ z, (S z).Nonempty := fun z => by
    obtain ⟨v, h1, h2⟩ := hlow r (s.path r + z); exact ⟨v, h1, h2⟩
  have hbd : ∀ z, BddAbove (S z) := fun z => ⟨r, fun v hv => hv.1.le⟩
  have hT : Tendsto (fun z => sSup (S z)) (𝓝[<] z) (𝓝 (sSup (S z))) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨v, hv, hav⟩ := exists_lt_of_lt_csSup (hne z) ha
      have h1 : s.path v - s.path r < z := by linarith [hv.2]
      filter_upwards [Ioo_mem_nhdsLT h1] with w hw
      exact hav.trans_le (le_csSup (hbd w) ⟨hv.1, by linarith [hw.1]⟩)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (csSup_le_csSup (hbd z) (hne w) fun v hv => ⟨hv.1, hv.2.trans (by linarith [mem_Iio.1 hw])⟩).trans_lt ha
  have hZ : ContinuousOn (fun z => φ (Zip.zPt γ e g z)) (Ioo 0 l) := by
    refine (A.closed r φ g hD).2.comp (A.bdry r φ g hD).1 fun w hw => ?_
    obtain ⟨x, hx⟩ : Zip.zPt γ e g w ∈ range realPt := (A.bdry r φ g hD).2 ▸ mem_image_of_mem _ hw
    rw [← hx]; exact Lib.N2_9.realPt_mem_closure_half x
  have h1 : Tendsto (fun z => φ (Zip.zPt γ e g z)) (𝓝[<] z) (𝓝 (φ (Zip.zPt γ e g z))) :=
    ((hZ z hz).continuousAt (Ioo_mem_nhds hz.1 hz.2)).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_frequently_eq h1 ((A.cont.tendsto _).comp hT) fun hcon => ?_
  obtain ⟨a, ha, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hz.1).1 hcon
  have h2 := (ae_restrict_iff' measurableSet_Ioo).1 hae
  have h3 : volume (Ioo (max a 0) z) = 0 := by
    refine measure_mono_null (fun w hw => ?_) (ae_iff.1 h2)
    have h4 : ¬ φ (Zip.zPt γ e g w) = Q (sSup (S w)) := hsub ⟨(le_max_left _ _).trans_lt hw.1, hw.2⟩
    exact fun h5 => h4 (h5 ⟨(le_max_right _ _).trans_lt hw.1, hw.2.trans hz.2⟩)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
  have := max_lt (mem_Iio.1 ha) hz.1
  linarith

/-- **The description of one side** holds almost surely for every figure: 35.S2, S3, S4, J1, J2 together. -/
theorem ae_sideSlide (hγ : Zip.Range γ) (H : Zip.Full γ P h c F) :
    ∀ᵐ ω ∂P, ∀ e d, Zip.IsExtList γ (h ω, c ω) e d → SideSlide γ (h ω, c ω) (fun e => F e ω) e d := by
  filter_upwards [MoT.S35S2.fibres hγ H, MoT.S35J2.marked_jumps hγ H, MoT.S35S3A.pass_ae hγ H, MoT.S35S4A.side_space' hγ H, (MoT.S35J1.code_law hγ H).2.1] with ω h1 h2 h3 h4 h5 e d hd
  rw [figOf_code] at h5
  simp only [figOf_code] at h1 h2 h3 h4
  have A := h4 e d hd
  exact { toDiskSpace := A
          cadlag := (h5 e).2.1
          low := (h5 e).2.2
          fibre := h1 e d hd
          disk := (h2 e d hd).1
          mark := (h2 e d hd).2
          pass := fun r φ g hD => pass_all A (h5 e).2.2 hD (h3 e d hd r φ g hD) }

/-- **Lemma 35.1**, exactly as in `ZipSlide`. -/
theorem lemma35_1 : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} {F : (e : Side) → Ω → For.Forest γ e.opp} (hγ : MoT.Zip.Range γ) (H : MoT.Zip.Full γ P h c F),
    ∀ᵐ ω ∂P, ∀ e d, MoT.Zip.IsExtList γ (h ω, c ω) e d →
      let s := MoT.Zip.codeOf γ (h ω, c ω) (fun e => F e ω) e
      let X := MoT.Zip.forestOf γ (h ω, c ω) e
      let Q := MoT.Zip.skel γ d.out X (F e ω)
      (∀ t t', t < t' → (Q t = Q t' ↔ s.path t = s.path t' ∧ s.path t' = InfSet.sInf (s.path '' Ico t t'))) ∧
      (∀ r ∈ MoT.Zip.falls s.path, ∃ φ g, MoT.Zip.DiskAt γ d.out X (F e ω) r φ g) ∧
      (∀ r φ g, MoT.Zip.DiskAt γ d.out X (F e ω) r φ g → r ∈ MoT.Zip.falls s.path ∧ For.RDisk.mk γ g = s.mark r ∧ MoT.Zip.perim γ g = -Lev.jump s.path r ∧
        φ pole = Q r ∧ ∀ z ∈ Ioo 0 (-Lev.jump s.path r), φ (MoT.Zip.zPt γ e g z) = Q (SupSet.sSup {v | v < r ∧ s.path v < s.path r + z})) ∧
      Continuous Q ∧ (∀ K ⊆ MoT.Zip.sideSpace γ d.out X (F e ω), IsCompact K → IsCompact (Q ⁻¹' K)) ∧
      MoT.Zip.sideSpace γ d.out X (F e ω) = range Q ∪ {w | ∃ r φ g, ∃ z ∈ IGBlueprint.H, MoT.Zip.DiskAt γ d.out X (F e ω) r φ g ∧ w = φ (pt z)} := by
  intro γ Ω _ P h c F hγ H
  filter_upwards [ae_sideSlide hγ H] with ω hω e d hd
  have A := hω e d hd
  exact ⟨A.fibre, A.disk, fun r φ g hD => ⟨(A.mark r φ g hD).1, (A.mark r φ g hD).2.1, (A.mark r φ g hD).2.2.1,
    (A.mark r φ g hD).2.2.2, A.pass r φ g hD⟩, A.cont, A.proper, A.union⟩

/-! ## The figure read from the shifted code -/

/-- The figure with the code shifted by `u`. -/
def slid (R : Zip.Code γ → Fig γ) (h : Ω → HField) (c : Ω → Curve) (F : (e : Side) → Ω → For.Forest γ e.opp) (u : ℝ) (ω : Ω) : Fig γ :=
  R ((figOf h c F ω).code.shift u)

/-- **Invariance in the strong form**: the figure read from the shifted code is a figure of the same law, on the same space. -/
theorem slid_full (hγ : Zip.Range γ) {R : Zip.Code γ → Fig γ} (hR : IsReader γ R) (H : Zip.Full γ P h c F) (u : ℝ) :
    Zip.Full γ P (fun ω => (slid R h c F u ω).1.1) (fun ω => (slid R h c F u ω).1.2) (fun e ω => (slid R h c F u ω).low e) := by
  have hI := (MoT.S35J1.code_law hγ H).2.2.2.2 u
  have h1 : IdentDistrib (slid R h c F u) (fun ω => R (figOf h c F ω).code) P P := hI.comp hR.meas
  have h2 : P.map (fun ω => R (figOf h c F ω).code) = P.map (figOf h c F) := Measure.map_congr (hR.reads Ω _ P h c F H)
  exact ⟨H.prob, h1.aemeasurable_fst, h1.map_eq.trans (h2.trans H.law.2)⟩

theorem lower_code {q : Fig γ} (hq : ∀ e, IsCadlag (q.low e).path) (e : Side) : Zip.lower q.code e = q.low e :=
  Zip.lower_codeOf γ q.1 q.low e (hq e)

theorem Full.forest_law (hγ : Zip.Range γ) (H : Zip.Full γ P h c F) (e : Side) : HasLawOn P (F e) (For.forestLaw γ e.opp) := by
  have := H.prob
  have hch := Zip.isProb_chord (show 0 < Zip.ctr γ by linarith [(Zip.ctr_range hγ).1])
  have key : ∀ {Z : Type} [MeasurableSpace Z] (f : Fig γ → Z) (ν : Measure Z), Measurable f →
      (((thickField γ (Zip.topW γ)).prod (adjLaw (Zip.ctr γ) 0 0)).prod
        ((For.forestLaw γ Side.left.opp).prod (For.forestLaw γ Side.right.opp))).map f = ν →
      HasLawOn P (fun ω => f ((h ω, c ω), F .left ω, F .right ω)) ν := fun f ν hf hν =>
    ⟨hf.comp_aemeasurable H.law.1, by rw [← hν, ← H.law.2]; exact (AEMeasurable.map_map_of_aemeasurable hf.aemeasurable H.law.1).symm⟩
  cases e with
  | left =>
    refine key (fun q => q.2.1) _ (measurable_fst.comp measurable_snd) ?_
    refine (Measure.map_map measurable_fst measurable_snd).symm.trans ?_
    rw [Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod,
      measure_univ, one_smul]
  | right =>
    refine key (fun q => q.2.2) _ (measurable_snd.comp measurable_snd) ?_
    refine (Measure.map_map measurable_snd measurable_snd).symm.trans ?_
    rw [Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod,
      measure_univ, one_smul]

theorem Full.ae_good (hγ : Zip.Range γ) (H : Zip.Full γ P h c F) : ∀ᵐ ω ∂P, ∀ e, (F e ω).Good := by
  refine ae_all_iff.2 fun e => ?_
  exact Zip.HasLawOn.ae (Full.forest_law hγ H e) (For.ae_good hγ)

/-- What is known almost surely of the figure read from the code shifted by a fixed `u`. -/
theorem ae_slid (hγ : Zip.Range γ) {R : Zip.Code γ → Fig γ} (hR : IsReader γ R) (H : Zip.Full γ P h c F) (u : ℝ) :
    ∀ᵐ ω ∂P, (slid R h c F u ω).code = (figOf h c F ω).code.shift u ∧
      (slid R h c F u ω).low = Zip.lower ((figOf h c F ω).code.shift u) := by
  filter_upwards [(MoT.S35Z2B.shifted_code hγ hR H).2 u, Full.ae_good hγ (slid_full hγ hR H u)] with ω h1 h2
  exact ⟨h1, by rw [← h1]; exact funext fun e => (lower_code (fun e => (h2 e).1.cadlag) e).symm⟩

/-! ## Theorem 35.2, law and unzipping -/

/-- **Theorem 35.2, invariance**, exactly as in `ZipSlide`. -/
theorem thm35_2_law : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} {F : (e : Side) → Ω → For.Forest γ e.opp} (hγ : MoT.Zip.Range γ) (H : MoT.Zip.Full γ P h c F),
    let s := fun ω => MoT.Zip.codeOf γ (h ω, c ω) (fun e => F e ω)
    let fig := fun ω => (MoT.Zip.deco γ (h ω, c ω), F .left ω, F .right ω)
    (∀ u : ℝ, IdentDistrib (fun ω => (s ω).shift u) s P P) ∧ Recovers P s fig ∧ Recovers P fig s := by
  intro γ Ω _ P h c F hγ H
  obtain ⟨⟨R, hR⟩, hG⟩ := MoT.S35Z2A.reads_figure hγ
  obtain ⟨j1, -, -, -, j5⟩ := MoT.S35J1.code_law hγ H
  have e1 : (fun ω => Zip.codeOf γ (h ω, c ω) (fun e => F e ω)) = fun ω => (figOf h c F ω).code :=
    funext fun ω => (figOf_code h c F ω).symm
  intro s fig
  have hs : s = fun ω => (figOf h c F ω).code := e1
  refine ⟨fun u => ?_, ?_, ?_⟩
  · have := j5 u
    rw [hs]; exact this
  · rw [hs]
    refine ⟨j1, fun s => (R s).surf, ?_, ?_⟩
    · exact ((Zip.measurable_deco γ).comp (measurable_fst.comp hR.meas)).prodMk (measurable_snd.comp hR.meas)
    · filter_upwards [hR.reads Ω _ P h c F H] with ω hω
      rw [hω]; rfl
  · rw [hs]
    exact hG Ω _ P h c F H

/-- **Theorem 35.2, unzipping**, exactly as in `ZipSlide`. -/
theorem thm35_2_unzip : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} {F : (e : Side) → Ω → For.Forest γ e.opp} (hγ : MoT.Zip.Range γ) (H : MoT.Zip.Full γ P h c F) (u : ℝ≥0),
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      let s := MoT.Zip.codeOf γ x (fun e => F e ω)
      let x' := MoT.Zip.cutNat γ x u
      let F' := MoT.Zip.lower (s.shift u)
      MoT.Zip.codeOf γ x' F' = s.shift u ∧
      ∀ e d d', MoT.Zip.IsExtList γ x e d → MoT.Zip.IsExtList γ x' e d' →
        ∃ Φ : MoT.Zip.sideSpace γ d'.out (MoT.Zip.forestOf γ x' e) (F' e) ≃ₜ MoT.Zip.sideSpace γ d.out (MoT.Zip.forestOf γ x e) (F e ω),
          (∀ t, (Φ ⟨_, MoT.Zip.skel_mem d'.out (MoT.Zip.forestOf γ x' e) (F' e) t⟩ : For.Pos) = MoT.Zip.skel γ d.out (MoT.Zip.forestOf γ x e) (F e ω) (u + t)) ∧
          ∀ r φ' g', MoT.Zip.DiskAt γ d'.out (MoT.Zip.forestOf γ x' e) (F' e) r φ' g' → ∃ φ g ψ, MoT.Zip.DiskAt γ d.out (MoT.Zip.forestOf γ x e) (F e ω) (u + r) φ g ∧
            ConfOnto ψ hWin hWin ∧ g' = chg γ hWin ψ g ∧
            ∀ z ∈ IGBlueprint.H, ∀ hm : φ' (pt z) ∈ MoT.Zip.sideSpace γ d'.out (MoT.Zip.forestOf γ x' e) (F' e),
              (Φ ⟨_, hm⟩ : For.Pos) = φ (pt (ψ z)) := by
  intro γ Ω _ P h c F hγ H u
  obtain ⟨⟨R, hR⟩, -⟩ := MoT.S35Z2A.reads_figure hγ
  have H' := slid_full hγ hR H u
  filter_upwards [(MoT.S35Z2B.shifted_code hγ hR H).1 u, ae_slid hγ hR H u, MoT.S35J3.same_words hγ H'.setting, ae_sideSlide hγ H, ae_sideSlide hγ H'] with
    ω h1 h2 h3 h4 h5
  intro x s x' F'
  have hs : s = (figOf h c F ω).code := (figOf_code h c F ω).symm
  set q := slid R h c F u ω with hq
  have hF' : q.low = F' := by rw [h2.2]; show _ = Zip.lower (s.shift u); rw [hs]
  have hdeco : Zip.deco γ x' = Zip.deco γ q.1 := h1.symm
  obtain ⟨g1, -⟩ := h3 x' hdeco
  have hcode : Zip.codeOf γ x' F' = q.code := by
    funext e
    obtain ⟨-, a2, a3, -⟩ := g1 e
    show Zip.sideCode γ x' e (F' e) = Zip.sideCode γ q.1 e (q.low e)
    rw [hF']
    unfold Zip.sideCode
    rw [a2, a3]
  have hcode' : Zip.codeOf γ x' F' = s.shift u := by rw [hcode, h2.1, hs]
  refine ⟨hcode', fun e d d' hd hd' => ?_⟩
  obtain ⟨a1, -, -, a4⟩ := g1 e
  obtain ⟨d₁, hd₁, hout⟩ := a4 d' hd'
  have A := h4 e d hd
  have A' := h5 e d₁ hd₁
  have A'' : IsSlide γ e ((s.shift u) e) (Zip.sideSpace γ d'.out (Zip.forestOf γ x' e) (F' e))
      (Zip.skel γ d'.out (Zip.forestOf γ x' e) (F' e)) (Zip.DiskAt γ d'.out (Zip.forestOf γ x' e) (F' e)) := by
    have hz : IsSlide γ e (q.code e) (Zip.sideSpace γ d₁.out (Zip.forestOf γ q.1 e) (q.low e))
      (Zip.skel γ d₁.out (Zip.forestOf γ q.1 e) (q.low e)) (Zip.DiskAt γ d₁.out (Zip.forestOf γ q.1 e) (q.low e)) := A'
    rw [hF', ← hcode, hcode', hout] at hz
    have a1' : Zip.forestOf γ x' e = Zip.forestOf γ q.1 e := a1
    rw [a1']; exact hz
  obtain ⟨Φ, p1, p2⟩ := MoT.S35S4B.n35_S4b A A'' u rfl
  exact ⟨Φ, fun t => p1 t _, p2⟩

end MoT.Sk35
