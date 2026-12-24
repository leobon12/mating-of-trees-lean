import MoT.Pf.S19_N19_3c

/-!
# The block structure of the outward curve, from `Fill`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped unitInterval ENNReal
open IGBlueprint MoT.Sfc IGBlueprint.Lib.CurveBorel

namespace MoT.Pf.S19_N19_3

open MoT.Pf.S19_N19_U (outFun)

section Blocks

variable {c : Contour} {t : ℝ} {e : Side} {μ : Measure ℂ}

/-- The data of the curve which are used. -/
structure Facts (c : Contour) (t : ℝ) (μ : Measure ℂ) : Prop where
  proper : c.proper
  surj : Function.Surjective c.η
  area : μ = volume.map c.η
  shape : MoT.ContourFacts c
  cut_area : μ (MoT.Sfc.cut c t) = 0

theorem time_eq (e : Side) (t r : ℝ) : t + e.sign * (e.sign * (r - t)) = r := by
  rw [sign_mul_sign]
  ring

/-- The times on one side at which the curve is in the cut are a null set. -/
theorem cut_times_null (H : Facts c t μ) (e : Side) {S : Set ℝ} (hS : ∀ s ∈ S, c.η (t + e.sign * s) ∈ MoT.Sfc.cut c t) :
    volume S = 0 := by
  have hc : Continuous c.η := H.proper.1
  have hcut : MeasurableSet (MoT.Sfc.cut c t) := by
    have : MoT.Sfc.cut c t = halfImage c t .left ∩ halfImage c t .right := rfl
    rw [this]
    exact ((isClosed_half H.shape t .left).inter (isClosed_half H.shape t .right)).measurableSet
  have h0 : volume (c.η ⁻¹' MoT.Sfc.cut c t) = 0 := by
    have := H.cut_area
    rwa [H.area, Measure.map_apply hc.measurable hcut] at this
  refine measure_mono_null (t := (fun s => t + e.sign * s) ⁻¹' (c.η ⁻¹' MoT.Sfc.cut c t)) hS ?_
  rw [(measurePreserving_time t e).measure_preimage (hcut.preimage hc.measurable).nullMeasurableSet, h0]
where
  measurePreserving_time (t : ℝ) (e : Side) : MeasurePreserving (fun s => t + e.sign * s) volume volume := by
    cases e
    · have : (fun s => t + Side.sign .left * s) = fun s => t - s := by
        funext s
        simp [Side.sign, sub_eq_add_neg]
      rw [this]
      exact Measure.measurePreserving_sub_left volume t
    · have : (fun s => t + Side.sign .right * s) = fun s => t + s := by
        funext s
        simp [Side.sign]
      rw [this]
      exact measurePreserving_add_left volume t

/-- A component of the open half, as a set of the plane. -/
structure Block (c : Contour) (t : ℝ) (e : Side) (V : Set ℂ) : Prop where
  base : ∃ x ∈ interior (halfImage c t e), V = connectedComponentIn (interior (halfImage c t e)) x

theorem Block.isOpen {V : Set ℂ} (h : Block c t e V) : IsOpen V := by
  obtain ⟨x, -, rfl⟩ := h.base
  exact isOpen_interior.connectedComponentIn

theorem Block.subset {V : Set ℂ} (h : Block c t e V) : V ⊆ interior (halfImage c t e) := by
  obtain ⟨x, -, rfl⟩ := h.base
  exact connectedComponentIn_subset _ _

theorem Block.nonempty {V : Set ℂ} (h : Block c t e V) : V.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := h.base
  exact ⟨x, mem_connectedComponentIn hx⟩

theorem Block.nontrivial {V : Set ℂ} (h : Block c t e V) : V.Nontrivial := by
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨r, hr, hsub⟩ := isOpen_iff.1 h.isOpen x hx
  refine ⟨x, hx, x + (r / 2 : ℝ), hsub ?_, fun h' => ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  · rw [eq_comm, add_eq_left, Complex.ofReal_eq_zero] at h'
    linarith

theorem Block.fill {V : Set ℂ} (h : Block c t e V) (hfill : Fill c t e) {s₁ s s₂ : ℝ} (h1 : 0 < s₁)
    (h12 : s₁ ≤ s) (h23 : s ≤ s₂) (m1 : c.η (t + e.sign * s₁) ∈ V) (m2 : c.η (t + e.sign * s₂) ∈ V) :
    c.η (t + e.sign * s) ∈ closure V := by
  obtain ⟨x, -, rfl⟩ := h.base
  exact hfill s₁ s s₂ h1 h12 h23 x m1 m2

/-- A time at which the curve is in a block is a time of the side. -/
theorem Block.pos {V : Set ℂ} (h : Block c t e V) (hF : MoT.ContourFacts c) {s : ℝ}
    (hs : c.η (t + e.sign * s) ∈ V) : 0 < s := by
  have := pos_of_mem hF (h.subset hs)
  rwa [add_sub_cancel_left, sign_mul_sign] at this

theorem Block.visit {V : Set ℂ} (h : Block c t e V) (H : Facts c t μ) {w : ℂ} (hw : w ∈ V) :
    ∃ s, 0 < s ∧ c.η (t + e.sign * s) = w := by
  obtain ⟨r, rfl⟩ := H.surj w
  refine ⟨e.sign * (r - t), pos_of_mem H.shape (h.subset hw), ?_⟩
  rw [time_eq]

/-- What is shown for one block, in the parameters of the outward curve. -/
structure BlockData (c : Contour) (t : ℝ) (e : Side) (U : Region) : Prop where
  lt : (outward c t e).firstIn U < (outward c t e).lastIn U
  inside : (outward c t e).inRegion U ⊆ Icc ((outward c t e).firstIn U) ((outward c t e).lastIn U)
  dense : Icc ((outward c t e).firstIn U) ((outward c t e).lastIn U) ⊆ closure ((outward c t e).inRegion U)
  single : (outward c t e).singleBlock U

theorem block_data (H : Facts c t μ) (hfill : Fill c t e) {V : Set ℂ} (hV : Block c t e V) {U : Region}
    (hU : (U : Set Sph) = pt '' V) : BlockData c t e U := by
  have hc := H.proper
  set A := outward c t e with hA
  set Φ := outRaw c hc t e with hΦ
  set f := phi c hc t e with hf
  have hUo : IsOpen (U : Set Sph) := hU ▸ OnePoint.isOpenEmbedding_coe.isOpenMap _ hV.isOpen
  have hrun : ∀ u, A.run (f u) = Φ u := fun u => run_phi hc t e u
  have hfm : Monotone f := phi_mono c hc t e
  have hfs : Function.Surjective f := phi_surj hc t e
  have hfc : Continuous f := phi_continuous c hc t e
  have hin : A.inRegion U = (fun u => (f u : ℝ)) '' {u | Φ u ∈ (U : Set Sph)} := inRegion_eq hc t e U
  have hmemin : ∀ u, Φ u ∈ (U : Set Sph) → (f u : ℝ) ∈ A.inRegion U := fun u hu => by
    rw [hin]
    exact ⟨u, hu, rfl⟩
  have hsub01 : A.inRegion U ⊆ Icc (0 : ℝ) 1 := fun v hv => hv.1
  have hbb : BddBelow (A.inRegion U) := bddBelow_Icc.mono hsub01
  have hba : BddAbove (A.inRegion U) := bddAbove_Icc.mono hsub01
  have hcov : (U : Set Sph) ⊆ A.run '' A.inRegion U := by
    intro y hy
    rw [hU] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    obtain ⟨s, hs, rfl⟩ := hV.visit H hw
    have h1 : Φ (par s) = pt (c.η (t + e.sign * s)) := outRaw_par hc t e hs.le
    refine ⟨f (par s), hmemin _ ?_, by rw [hrun, h1]⟩
    rw [h1, hU]
    exact mem_image_of_mem _ hw
  have hne : (A.inRegion U).Nonempty := by
    obtain ⟨w, hw⟩ := hV.nonempty
    have : pt w ∈ (U : Set Sph) := hU ▸ mem_image_of_mem _ hw
    obtain ⟨v, hv, -⟩ := hcov this
    exact ⟨v, hv⟩
  have hin_Icc : A.inRegion U ⊆ Icc (A.firstIn U) (A.lastIn U) := fun v hv =>
    ⟨csInf_le hbb hv, le_csSup hba hv⟩
  have h0f : 0 ≤ A.firstIn U := le_csInf hne fun v hv => (hsub01 hv).1
  have hl1 : A.lastIn U ≤ 1 := csSup_le hne fun v hv => (hsub01 hv).2
  have hlt : A.firstIn U < A.lastIn U := by
    refine lt_of_le_of_ne ((hin_Icc hne.some_mem).1.trans (hin_Icc hne.some_mem).2) fun hfl => ?_
    have h1 : A.inRegion U ⊆ {A.firstIn U} := by
      intro v hv
      have := hin_Icc hv
      rw [← hfl, Icc_self] at this
      exact this
    obtain ⟨x, hx, y, hy, hxy⟩ := hV.nontrivial
    obtain ⟨v, hv, hvx⟩ := hcov (hU ▸ mem_image_of_mem _ hx : pt x ∈ (U : Set Sph))
    obtain ⟨w, hw, hwy⟩ := hcov (hU ▸ mem_image_of_mem _ hy : pt y ∈ (U : Set Sph))
    rw [h1 hv] at hvx
    rw [h1 hw] at hwy
    exact hxy (OnePoint.coe_injective (hvx.symm.trans hwy))
  have hcl : closure (U : Set Sph) = closure (pt '' V) := by rw [hU]
  -- between the first and the last visit the curve stays in the closed block
  have hkey : ∀ v ∈ Ioo (A.firstIn U) (A.lastIn U), A.run v ∈ closure (U : Set Sph) := by
    intro v hv
    obtain ⟨v₁, hv₁, h1v⟩ := (csInf_lt_iff hbb hne).1 hv.1
    obtain ⟨v₂, hv₂, hv2⟩ := (lt_csSup_iff hba hne).1 hv.2
    rw [hin] at hv₁ hv₂
    obtain ⟨u₁, hu₁, rfl⟩ := hv₁
    obtain ⟨u₂, hu₂, rfl⟩ := hv₂
    have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨h0f.trans hv.1.le, hv.2.le.trans hl1⟩
    obtain ⟨u, hu⟩ := hfs ⟨v, hv01⟩
    have hu' : (f u : ℝ) = v := congrArg Subtype.val hu
    have h1u : u₁ < u := lt_of_not_ge fun h => not_le.2 h1v (hu' ▸ hfm h)
    have hu2 : u < u₂ := lt_of_not_ge fun h => not_le.2 hv2 (hu' ▸ hfm h)
    have hfin : ∀ u' : I, Φ u' ∈ (U : Set Sph) → (u' : ℝ) < 1 ∧
        c.η (t + e.sign * ((u' : ℝ) / (1 - u'))) ∈ V := by
      intro u' hu'
      rw [hU] at hu'
      have h1 : (u' : ℝ) < 1 := by
        refine lt_of_not_ge fun h => ?_
        have : Φ u' = pole := by
          show outFun c t e u' = pole
          rw [outFun, if_neg (not_lt.2 h)]
        rw [this] at hu'
        obtain ⟨w, -, hw⟩ := hu'
        exact OnePoint.coe_ne_infty w hw
      rw [hΦ, outRaw_lt hc t e h1] at hu'
      exact ⟨h1, OnePoint.coe_injective.mem_set_image.1 hu'⟩
    obtain ⟨-, m1⟩ := hfin u₁ hu₁
    obtain ⟨h2lt, m2⟩ := hfin u₂ hu₂
    have hult : (u : ℝ) < 1 := lt_trans hu2 h2lt
    have hu1lt : (u₁ : ℝ) < 1 := lt_trans h1u hult
    have hmono : ∀ a b : ℝ, a ≤ b → b < 1 → a / (1 - a) ≤ b / (1 - b) := fun a b hab hb => by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hs1 : 0 < (u₁ : ℝ) / (1 - u₁) := hV.pos H.shape m1
    have := hV.fill hfill hs1 (hmono _ _ (show (u₁ : ℝ) ≤ u from h1u.le) hult)
      (hmono _ _ (show (u : ℝ) ≤ u₂ from hu2.le) h2lt) m1 m2
    rw [← hu', hrun, hΦ, outRaw_lt hc t e hult, hcl]
    exact mem_closure_pt.2 this
  set g : ℝ → Sph := fun v => A.rep (projIcc 0 1 zero_le_one v) with hg
  have hgc : Continuous g := A.rep.continuous.comp continuous_projIcc
  have hgrun : ∀ v ∈ Icc (0 : ℝ) 1, g v = A.run v := fun v hv => by
    rw [hg]
    dsimp only
    rw [projIcc_of_mem _ hv]
    exact (IGBlueprint.Lib.N1_2.run_eq_rep A ⟨v, hv⟩).symm
  have hI : Icc (A.firstIn U) (A.lastIn U) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h0f hl1
  have hclI : closure (Ioo (A.firstIn U) (A.lastIn U)) = Icc (A.firstIn U) (A.lastIn U) := closure_Ioo hlt.ne
  have hclosed : ∀ v ∈ Icc (A.firstIn U) (A.lastIn U), A.run v ∈ closure (U : Set Sph) := by
    intro v hv
    rw [← hgrun v (hI hv)]
    refine closure_minimal (s := Ioo (A.firstIn U) (A.lastIn U)) (t := g ⁻¹' closure (U : Set Sph))
      (fun w hw => ?_) (isClosed_closure.preimage hgc) (hclI.symm ▸ hv)
    rw [mem_preimage, hgrun w (hI (Ioo_subset_Icc_self hw))]
    exact hkey w hw
  have htr : (A.inBlock U).trace = closure (U : Set Sph) := by
    have h1 : (A.inBlock U).trace = A.run '' Icc (A.firstIn U) (A.lastIn U) :=
      IGBlueprint.Lib.N15_1.trace_part A h0f hlt.le hl1
    have h2 : A.run '' Icc (A.firstIn U) (A.lastIn U) = g '' Icc (A.firstIn U) (A.lastIn U) :=
      image_congr fun v hv => (hgrun v (hI hv)).symm
    rw [h1]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact hclosed v hv
    · rw [h2]
      refine closure_minimal ?_ (isCompact_Icc.image hgc).isClosed
      rw [← h2]
      exact hcov.trans (image_mono hin_Icc)
  have hdense : Icc (A.firstIn U) (A.lastIn U) ⊆ closure (A.inRegion U) := by
    rw [← hclI]
    refine closure_minimal (fun v hv => by_contra fun hvc => ?_) isClosed_closure
    set N : Set ℝ := Ioo (A.firstIn U) (A.lastIn U) ∩ (closure (A.inRegion U))ᶜ with hN
    have hNo : IsOpen N := isOpen_Ioo.inter isClosed_closure.isOpen_compl
    have hv01 : v ∈ Icc (0 : ℝ) 1 := hI (Ioo_subset_Icc_self hv)
    obtain ⟨u₀, hu₀⟩ := hfs ⟨v, hv01⟩
    set O : Set ℝ := {a : ℝ | a ∈ Ioo (0 : ℝ) 1 ∧ (f (projIcc 0 1 zero_le_one a) : ℝ) ∈ N} with hO
    have hOo : IsOpen O := isOpen_Ioo.inter
      (hNo.preimage (continuous_subtype_val.comp (hfc.comp continuous_projIcc)))
    have hOne : O.Nonempty := by
      have h1 : (u₀ : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo zero_ne_one]
        exact u₀.2
      have h2 : IsOpen {a : ℝ | (f (projIcc 0 1 zero_le_one a) : ℝ) ∈ N} :=
        hNo.preimage (continuous_subtype_val.comp (hfc.comp continuous_projIcc))
      have h3 : (u₀ : ℝ) ∈ {a : ℝ | (f (projIcc 0 1 zero_le_one a) : ℝ) ∈ N} := by
        rw [mem_setOf_eq, projIcc_val, hu₀]
        exact ⟨hv, hvc⟩
      obtain ⟨a, ha1, ha2⟩ := mem_closure_iff.1 h1 _ h2 h3
      exact ⟨a, ha2, ha1⟩
    obtain ⟨a₀, ha₀⟩ := hOne
    obtain ⟨δ, hδ, hball⟩ := isOpen_iff.1 hOo a₀ ha₀
    have hlo : a₀ ∈ Ioo (0 : ℝ) 1 := ha₀.1
    have ha' : a₀ + δ / 2 ∈ O := hball (by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith)
    set s₀ := a₀ / (1 - a₀) with hs₀
    set s₁ := (a₀ + δ / 2) / (1 - (a₀ + δ / 2)) with hs₁
    have h01 : s₀ < s₁ := by
      have h1 := hlo.2
      have h2 := ha'.1.2
      rw [hs₀, hs₁, div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hs00 : 0 < s₀ := div_pos hlo.1 (by linarith [hlo.2])
    have hnull : volume (Ioo s₀ s₁) = 0 := by
      refine cut_times_null H e fun s hs => ?_
      have hs0 : 0 < s := hs00.trans hs.1
      set a := s / (1 + s) with ha
      have ha1 : a < 1 := (div_lt_one (by linarith)).2 (by linarith)
      have hinv : ∀ b : ℝ, b < 1 → (b / (1 - b)) / (1 + b / (1 - b)) = b := fun b hb => by
        have : (1 : ℝ) - b ≠ 0 := by linarith
        field_simp
        ring
      have hmono : ∀ x y : ℝ, 0 ≤ x → x < y → x / (1 + x) < y / (1 + y) := fun x y hx hxy => by
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have haO : a ∈ O := by
        refine hball ?_
        have h1 : a₀ < a := by
          rw [← hinv a₀ hlo.2]
          exact hmono _ _ hs00.le hs.1
        have h2 : a < a₀ + δ / 2 := by
          rw [← hinv (a₀ + δ / 2) ha'.1.2]
          exact hmono _ _ hs0.le hs.2
        rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        linarith
      have hpa : projIcc 0 1 zero_le_one a = par s := rfl
      have hN' := haO.2
      rw [hpa] at hN'
      have hnot : Φ (par s) ∉ (U : Set Sph) := fun h => hN'.2 (subset_closure (hmemin _ h))
      have hmemcl : Φ (par s) ∈ closure (U : Set Sph) := by
        rw [← hrun]
        exact hclosed _ (Ioo_subset_Icc_self hN'.1)
      rw [hΦ, outRaw_par hc t e hs0.le] at hnot hmemcl
      rw [hcl, mem_closure_pt] at hmemcl
      have hnV : c.η (t + e.sign * s) ∉ V := fun h => hnot (hU ▸ mem_image_of_mem _ h)
      have hH : c.η (t + e.sign * s) ∈ halfImage c t e := mem_half hs0.le
      refine cut_of_not_interior H.shape hH fun hint => hnV ?_
      obtain ⟨x, hx, hVx⟩ := hV.base
      set W := connectedComponentIn (interior (halfImage c t e)) (c.η (t + e.sign * s)) with hW
      obtain ⟨y, hyW, hyV⟩ := mem_closure_iff.1 hmemcl W isOpen_interior.connectedComponentIn
        (mem_connectedComponentIn hint)
      have h1 : W = V := by
        rw [hVx] at hyV ⊢
        exact (connectedComponentIn_eq hyW).trans (connectedComponentIn_eq hyV).symm
      exact h1 ▸ mem_connectedComponentIn hint
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
    linarith
  refine ⟨hlt, hin_Icc, hdense, hne, ?_, ?_⟩
  · exact Subset.antisymm (closure_minimal hin_Icc isClosed_Icc) hdense
  · rw [htr]

/-- The conclusions of N19.3 for one side. -/
theorem blocks_of_fill (H : Facts c t μ) (hfill : Fill c t e) :
    let A := outward c t e
    let W := onSphere (win (halfImage c t e))
    let J := fun U : Set Sph => {s : ℝ | 0 < s ∧ pt (c.η (t + e.sign * s)) ∈ U}
    (∀ U, IsComp W U → A.singleBlock U ∧
        (∀ s₁ ∈ J U, ∀ s₂ ∈ J U, ∀ s ∈ Icc s₁ s₂, pt (c.η (t + e.sign * s)) ∈ closure U) ∧
        volume (J U) = μ (pt ⁻¹' U)) ∧
      (∀ U U', IsComp W U → IsComp W U' → U ≠ U' →
        Disjoint (Ioo (A.firstIn U) (A.lastIn U)) (Ioo (A.firstIn U') (A.lastIn U'))) ∧
      (∀ U U', IsComp W U → IsComp W U' → A.firstIn U < A.firstIn U' → ∀ s ∈ J U, ∀ s' ∈ J U', s < s') ∧
      volume {s : ℝ | 0 < s ∧ ∀ U, IsComp W U → pt (c.η (t + e.sign * s)) ∉ U} = 0 := by
  intro A W J
  have hc := H.proper
  -- a component of the sphere is a block of the plane
  have hblk : ∀ U, IsComp W U → ∃ V, Block c t e V ∧ U = pt '' V ∧ ∃ R : Region, (R : Set Sph) = U := by
    intro U hU
    obtain ⟨x, hx, rfl⟩ := isComp_iff.1 hU
    refine ⟨_, ⟨x, hx, rfl⟩, rfl, ?_⟩
    exact ⟨_, rfl⟩
  have hdata : ∀ U, IsComp W U → ∃ V R, Block c t e V ∧ (R : Set Sph) = U ∧ U = pt '' V ∧ BlockData c t e R := by
    intro U hU
    obtain ⟨V, hV, hUV, R, hR⟩ := hblk U hU
    exact ⟨V, R, hV, hR, hUV, block_data H hfill hV (hR.trans hUV)⟩
  have hdisj : ∀ U U', IsComp W U → IsComp W U' → U ≠ U' → Disjoint U U' := by
    rintro _ _ ⟨a, -, rfl⟩ ⟨b, -, rfl⟩ hne
    refine Set.disjoint_left.2 fun y ha hb => hne ?_
    rw [connectedComponentIn_eq ha, connectedComponentIn_eq hb]
  have hIoo : ∀ U U', IsComp W U → IsComp W U' → U ≠ U' →
      Disjoint (Ioo (A.firstIn U) (A.lastIn U)) (Ioo (A.firstIn U') (A.lastIn U')) := by
    intro U U' hU hU' hne
    obtain ⟨V, R, hV, rfl, hUV, D⟩ := hdata U hU
    obtain ⟨V', R', hV', rfl, hUV', D'⟩ := hdata U' hU'
    refine Set.disjoint_left.2 fun v hv hv' => ?_
    set g : ℝ → Sph := fun w => A.rep (projIcc 0 1 zero_le_one w) with hg
    have hgc : Continuous g := A.rep.continuous.comp continuous_projIcc
    have hgin : ∀ (S : Region) w, w ∈ A.inRegion S → g w ∈ (S : Set Sph) := by
      rintro S w ⟨hw, hrun⟩
      have : g w = A.run w := by
        rw [hg]
        dsimp only
        rw [projIcc_of_mem _ hw]
        exact (IGBlueprint.Lib.N1_2.run_eq_rep A ⟨w, hw⟩).symm
      rw [this]
      exact hrun
    have hingg : ∀ (S : Region) w, w ∈ Ioo (A.firstIn R) (A.lastIn R) → g w ∈ (S : Set Sph) →
        S = R → w ∈ A.inRegion R := by
      rintro S w hw hgw rfl
      have h01 : w ∈ Icc (0 : ℝ) 1 := by
        have h0 : 0 ≤ A.firstIn S := Real.sInf_nonneg fun x hx => hx.1.1
        have h1 : A.lastIn S ≤ 1 := Real.sSup_le (fun x hx => hx.1.2) zero_le_one
        exact ⟨h0.trans hw.1.le, hw.2.le.trans h1⟩
      refine ⟨h01, ?_⟩
      have : g w = A.run w := by
        rw [hg]
        dsimp only
        rw [projIcc_of_mem _ h01]
        exact (IGBlueprint.Lib.N1_2.run_eq_rep A ⟨w, h01⟩).symm
      exact this ▸ hgw
    set O := Ioo (A.firstIn R) (A.lastIn R) ∩ Ioo (A.firstIn R') (A.lastIn R') with hO
    have hOo : IsOpen O := isOpen_Ioo.inter isOpen_Ioo
    obtain ⟨v₁, hv₁O, hv₁⟩ := mem_closure_iff.1 (D.dense (Ioo_subset_Icc_self hv)) O hOo ⟨hv, hv'⟩
    have hRo : IsOpen (R : Set Sph) := by
      rw [hUV]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hV.isOpen
    have hW' : IsOpen (O ∩ g ⁻¹' (R : Set Sph)) := hOo.inter (hRo.preimage hgc)
    obtain ⟨v₂, ⟨hv₂O, hv₂R⟩, hv₂⟩ := mem_closure_iff.1
      (D'.dense (Ioo_subset_Icc_self hv₁O.2)) _ hW' ⟨hv₁O, hgin R v₁ hv₁⟩
    exact Set.disjoint_left.1 (hdisj _ _ hU hU' hne) hv₂R (hgin R' v₂ hv₂)
  refine ⟨fun U hU => ?_, hIoo, fun U U' hU hU' hlt s hs s' hs' => ?_, ?_⟩
  · obtain ⟨V, R, hV, rfl, hUV, D⟩ := hdata U hU
    have hmem : ∀ s, pt (c.η (t + e.sign * s)) ∈ (R : Set Sph) ↔ c.η (t + e.sign * s) ∈ V := fun s => by
      rw [hUV]
      exact OnePoint.coe_injective.mem_set_image
    refine ⟨D.single, fun s₁ h1 s₂ h2 s hs => ?_, ?_⟩
    · rw [hUV, mem_closure_pt]
      exact hV.fill hfill h1.1 hs.1 hs.2 ((hmem _).1 h1.2) ((hmem _).1 h2.2)
    · have hJ : J R = (fun s => t + e.sign * s) ⁻¹' (c.η ⁻¹' V) := by
        ext s
        refine ⟨fun h => (hmem s).1 h.2, fun h => ⟨hV.pos H.shape h, (hmem s).2 h⟩⟩
      have hVm : MeasurableSet V := hV.isOpen.measurableSet
      have hpre : pt ⁻¹' (R : Set Sph) = V := by
        rw [hUV]
        exact OnePoint.coe_injective.preimage_image _
      rw [hJ, hpre, H.area, Measure.map_apply hc.1.measurable hVm]
      exact (cut_times_null.measurePreserving_time t e).measure_preimage
        (hVm.preimage hc.1.measurable).nullMeasurableSet
  · obtain ⟨V, R, hV, rfl, hUV, D⟩ := hdata U hU
    obtain ⟨V', R', hV', rfl, hUV', D'⟩ := hdata U' hU'
    have hne : (R : Set Sph) ≠ R' := fun h => by
      rw [h] at hlt
      exact lt_irrefl _ hlt
    have hle : A.lastIn R ≤ A.firstIn R' := by
      refine le_of_not_gt fun h => ?_
      have hm : A.firstIn R' < min (A.lastIn R) (A.lastIn R') := lt_min h D'.lt
      obtain ⟨v, h1, h2⟩ := exists_between hm
      exact Set.disjoint_left.1 (hIoo _ _ hU hU' hne) ⟨hlt.trans h1, h2.trans_le (min_le_left _ _)⟩
        ⟨h1, h2.trans_le (min_le_right _ _)⟩
    have hin : ∀ (S : Region) s, s ∈ J S → (phi c hc t e (par s) : ℝ) ∈ A.inRegion S := fun S s hs => by
      refine ⟨(phi c hc t e (par s)).2, ?_⟩
      rw [run_phi hc, outRaw_par hc t e hs.1.le]
      exact hs.2
    have h1 := hin R s hs
    have h2 := hin R' s' hs'
    refine lt_of_not_ge fun hss => ?_
    have hle' : (phi c hc t e (par s') : ℝ) ≤ phi c hc t e (par s) :=
      phi_mono c hc t e (par_mono hs'.1.le hss)
    have heq : (phi c hc t e (par s) : ℝ) = phi c hc t e (par s') :=
      le_antisymm (((D.inside h1).2.trans hle).trans (D'.inside h2).1) hle'
    have r1 := h1.2
    have r2 := h2.2
    rw [heq] at r1
    exact Set.disjoint_left.1 (hdisj _ _ hU hU' hne) r1 r2
  · refine cut_times_null H e fun s hs => ?_
    have hH : c.η (t + e.sign * s) ∈ halfImage c t e := mem_half hs.1.le
    refine cut_of_not_interior H.shape hH fun hint => ?_
    exact hs.2 (pt '' connectedComponentIn (interior (halfImage c t e)) (c.η (t + e.sign * s)))
      (isComp_iff.2 ⟨_, hint, rfl⟩) (mem_image_of_mem _ (mem_connectedComponentIn hint))

end Blocks

end MoT.Pf.S19_N19_3
