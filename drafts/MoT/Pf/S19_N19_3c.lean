import MoT.Pf.S19_N19_3a
import MoT.Pf.S19_N19_U
import MoT.Pf.S17_N1a
import IGBlueprint.Lib.N5_2W

/-!
# The blocks of one half, at one time, for one curve

`Fill c t e`: between two visits of a block of the half the curve stays in its closure. It follows from
the existence of the fillings (`IsHalf`), and it is all that is needed for the block structure of the
outward curve, together with the area facts of the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped unitInterval ENNReal
open IGBlueprint MoT.Sfc IGBlueprint.Lib.CurveBorel

namespace MoT.Pf.S19_N19_3

open MoT.Pf.S19_N19_U (outFun continuous_outFun trace_inBlock)

/-! ### Components on the sphere -/

theorem comp_pt {S : Set ℂ} {x : ℂ} (hx : x ∈ S) :
    connectedComponentIn (pt '' S) (pt x) = pt '' connectedComponentIn S x := by
  have he : IsEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isEmbedding
  refine Subset.antisymm ?_ ?_
  · set C := connectedComponentIn (pt '' S) (pt x) with hC
    have hsub : C ⊆ pt '' S := connectedComponentIn_subset _ _
    have himg : pt '' (pt ⁻¹' C) = C :=
      image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))
    have hpre : IsPreconnected (pt ⁻¹' C) :=
      he.isInducing.isPreconnected_image.1 (himg.symm ▸ isPreconnected_connectedComponentIn)
    have h1 : pt ⁻¹' C ⊆ connectedComponentIn S x := by
      refine hpre.subset_connectedComponentIn (mem_connectedComponentIn (mem_image_of_mem _ hx)) ?_
      intro y hy
      exact he.injective.mem_set_image.1 (hsub hy)
    exact himg.symm.le.trans (image_mono h1)
  · exact (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hx)) (image_mono (connectedComponentIn_subset _ _))

theorem isComp_iff {H : Set ℂ} {U : Set Sph} :
    IsComp (onSphere (win H)) U ↔ ∃ x ∈ interior H, U = pt '' connectedComponentIn (interior H) x := by
  show (∃ z ∈ pt '' interior H, U = connectedComponentIn (pt '' interior H) z) ↔ _
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, h.trans (comp_pt hx)⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨pt x, mem_image_of_mem _ hx, h.trans (comp_pt hx).symm⟩

theorem mem_closure_pt {V : Set ℂ} {w : ℂ} : pt w ∈ closure (pt '' V) ↔ w ∈ closure V := by
  have he : IsEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isEmbedding
  rw [he.closure_eq_preimage_closure_image V]
  rfl

/-! ### The two sides -/

theorem sign_mul_sign (e : Side) (x : ℝ) : e.sign * (e.sign * x) = x := by
  cases e <;> simp [Side.sign]

theorem sign_ne (e : Side) : e.sign ≠ 0 := by cases e <;> simp [Side.sign]

theorem mem_half {c : Contour} {t : ℝ} {e : Side} {s : ℝ} (hs : 0 ≤ s) :
    c.η (t + e.sign * s) ∈ halfImage c t e := by
  cases e
  · exact ⟨_, show t + Side.sign .left * s ≤ t by simp [Side.sign, hs], rfl⟩
  · exact ⟨_, show t ≤ t + Side.sign .right * s by simp [Side.sign, hs], rfl⟩

theorem mem_opp {c : Contour} {t : ℝ} {e : Side} {r : ℝ} (hr : e.sign * (r - t) ≤ 0) :
    c.η r ∈ halfImage c t e.opp := by
  cases e
  · exact ⟨r, show t ≤ r by simp [Side.sign] at hr; linarith, rfl⟩
  · exact ⟨r, show r ≤ t by simp [Side.sign] at hr; linarith, rfl⟩

theorem half_regular {c : Contour} (hF : MoT.ContourFacts c) (t : ℝ) (e : Side) :
    halfImage c t e = closure (interior (halfImage c t e)) := by
  cases e
  · exact hF.past_regular t
  · exact hF.future_regular t

theorem isClosed_half {c : Contour} (hF : MoT.ContourFacts c) (t : ℝ) (e : Side) :
    IsClosed (halfImage c t e) := by
  rw [half_regular hF]
  exact isClosed_closure

theorem not_opp {c : Contour} (hF : MoT.ContourFacts c) {t : ℝ} {e : Side} {z : ℂ}
    (hz : z ∈ interior (halfImage c t e)) : z ∉ halfImage c t e.opp := by
  intro h
  rw [half_regular hF t e.opp] at h
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 h _ isOpen_interior hz
  cases e
  · exact Set.disjoint_left.1 (hF.disjoint t) hw1 hw2
  · exact Set.disjoint_left.1 (hF.disjoint t) hw2 hw1

theorem mem_cut {c : Contour} {t : ℝ} {e : Side} {z : ℂ} (h1 : z ∈ halfImage c t e)
    (h2 : z ∈ halfImage c t e.opp) : z ∈ MoT.Sfc.cut c t := by
  cases e
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h1⟩

/-- A point of a side which is not inside it lies on the cut. -/
theorem cut_of_not_interior {c : Contour} (hF : MoT.ContourFacts c) {t : ℝ} {e : Side} {z : ℂ}
    (h1 : z ∈ halfImage c t e) (h2 : z ∉ interior (halfImage c t e)) : z ∈ MoT.Sfc.cut c t := by
  refine mem_cut h1 (by_contra fun h => h2 ?_)
  refine interior_maximal (fun w hw => ?_) (isClosed_half hF t e.opp).isOpen_compl h
  have hu : w ∈ past c t ∪ future c t := by
    rw [hF.cover]
    exact mem_univ w
  cases e
  · exact hu.resolve_right hw
  · exact hu.resolve_left hw

theorem pos_of_mem {c : Contour} (hF : MoT.ContourFacts c) {t : ℝ} {e : Side} {r : ℝ}
    (hr : c.η r ∈ interior (halfImage c t e)) : 0 < e.sign * (r - t) :=
  lt_of_not_ge fun h => not_opp hF hr (mem_opp h)

/-! ### `Fill`, and where it comes from -/

/-- Between two visits of a block the curve stays in the closed block. -/
def Fill (c : Contour) (t : ℝ) (e : Side) : Prop :=
  ∀ s₁ s s₂ : ℝ, 0 < s₁ → s₁ ≤ s → s ≤ s₂ → ∀ x : ℂ,
    c.η (t + e.sign * s₁) ∈ connectedComponentIn (interior (halfImage c t e)) x →
    c.η (t + e.sign * s₂) ∈ connectedComponentIn (interior (halfImage c t e)) x →
      c.η (t + e.sign * s) ∈ closure (connectedComponentIn (interior (halfImage c t e)) x)

/-- The parameter of the time `s` on the outward curve. -/
def par (s : ℝ) : I := projIcc 0 1 zero_le_one (s / (1 + s))

theorem par_coe {s : ℝ} (hs : 0 ≤ s) : (par s : ℝ) = s / (1 + s) := by
  unfold par
  rw [projIcc_of_mem]
  exact ⟨div_nonneg hs (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem par_mono {s s' : ℝ} (hs : 0 ≤ s) (h : s ≤ s') : par s ≤ par s' := by
  show (par s : ℝ) ≤ par s'
  rw [par_coe hs, par_coe (hs.trans h), div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The outward curve as a raw curve. -/
def outRaw (c : Contour) (hc : c.proper) (t : ℝ) (e : Side) : RawCurve :=
  ⟨fun u => outFun c t e u, continuous_outFun hc t e⟩

theorem outRaw_lt {c : Contour} (hc : c.proper) (t : ℝ) (e : Side) {u : I} (hu : (u : ℝ) < 1) :
    outRaw c hc t e u = pt (c.η (t + e.sign * ((u : ℝ) / (1 - u)))) := by
  show outFun c t e u = _
  rw [outFun, if_pos hu, mul_div_assoc]

theorem outRaw_par {c : Contour} (hc : c.proper) (t : ℝ) (e : Side) {s : ℝ} (hs : 0 ≤ s) :
    outRaw c hc t e (par s) = pt (c.η (t + e.sign * s)) := by
  have h1 : (par s : ℝ) < 1 := by
    rw [par_coe hs, div_lt_one (by linarith)]
    linarith
  rw [outRaw_lt hc t e h1, par_coe hs]
  congr 3
  have : (1 : ℝ) + s ≠ 0 := by linarith
  field_simp
  ring

/-- The parameter change from the formula to the curve. -/
def phi (c : Contour) (hc : c.proper) (t : ℝ) (e : Side) : I → I := IGBlueprint.Lib.N4_3Rep.Phi (outRaw c hc t e)

theorem outward_eq {c : Contour} (hc : c.proper) (t : ℝ) (e : Side) :
    outward c t e = Curve.ofRaw (outRaw c hc t e) :=
  IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl

theorem clock_outRaw {c : Contour} (hc : c.proper) (t : ℝ) (e : Side) : 0 < Curve.clock (outRaw c hc t e) 1 := by
  refine IGBlueprint.Lib.N5_2.clock_pos_of_ne _ (a := 0) (b := 1) ?_
  have h0 : outRaw c hc t e 0 = pt (c.η t) := by
    rw [outRaw_lt hc t e (by norm_num)]
    norm_num
  have h1 : outRaw c hc t e 1 = pole := by
    show outFun c t e ((1 : I) : ℝ) = pole
    rw [outFun, if_neg (by norm_num)]
  rw [h0, h1]
  exact OnePoint.coe_ne_infty _

theorem phi_mono (c : Contour) (hc : c.proper) (t : ℝ) (e : Side) : Monotone (phi c hc t e) :=
  IGBlueprint.Lib.N4_3Rep.Phi_mono _

theorem phi_surj {c : Contour} (hc : c.proper) (t : ℝ) (e : Side) : Function.Surjective (phi c hc t e) :=
  IGBlueprint.Lib.N4_3Rep.Phi_surj _ (clock_outRaw hc t e)

theorem phi_continuous (c : Contour) (hc : c.proper) (t : ℝ) (e : Side) : Continuous (phi c hc t e) :=
  IGBlueprint.Lib.N4_3Rep.Phi_continuous _

theorem run_phi {c : Contour} (hc : c.proper) (t : ℝ) (e : Side) (u : I) :
    (outward c t e).run (phi c hc t e u) = outRaw c hc t e u := by
  rw [IGBlueprint.Lib.N1_2.run_eq_rep, outward_eq hc]
  exact IGBlueprint.Lib.N1_1.rep_ofRaw_Phi (clock_outRaw hc t e) u

theorem inRegion_eq {c : Contour} (hc : c.proper) (t : ℝ) (e : Side) (U : Region) :
    (outward c t e).inRegion U
      = (fun u => (phi c hc t e u : ℝ)) '' {u | outRaw c hc t e u ∈ (U : Set Sph)} := by
  ext v
  constructor
  · rintro ⟨hv, hrun⟩
    obtain ⟨u, hu⟩ := phi_surj hc t e ⟨v, hv⟩
    have hu' : (phi c hc t e u : ℝ) = v := congrArg Subtype.val hu
    refine ⟨u, ?_, hu'⟩
    rw [mem_setOf_eq, ← run_phi hc, hu']
    exact hrun
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(phi c hc t e u).2, ?_⟩
    rw [run_phi hc]
    exact hu

theorem fill_of_isHalf {γ : ℝ} {h : PlaneField} {c : Contour} (hc : c.proper) {t : ℝ} {e : Side}
    {r : RawChain (Dec hWin 1)} (hr : IsHalf γ h c t e r) : Fill c t e := by
  intro s₁ s s₂ h1 h12 h23 x hx1 hx2
  set V := connectedComponentIn (interior (halfImage c t e)) x with hV
  have hxi : x ∈ interior (halfImage c t e) := connectedComponentIn_nonempty_iff.1 ⟨_, hx1⟩
  obtain ⟨W, hW1, hW2⟩ := hr
  obtain ⟨U, hU⟩ : ∃ U : Region, U = pt '' V := ⟨_, rfl⟩
  have hcomp : IsComp (onSphere (win (halfImage c t e))) U := by
    rw [hU]
    exact isComp_iff.2 ⟨x, hxi, rfl⟩
  obtain ⟨n, ⟨hn, hWn⟩, -⟩ := hW2 U hcomp
  obtain ⟨⟨l, p⟩, hlp⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨-, -, hblock⟩ := hW1 n l p hlp
  rw [hWn] at hblock
  have htr := trace_inBlock hblock
  set A := outward c t e with hA
  have hin : ∀ s', 0 < s' → c.η (t + e.sign * s') ∈ V → (phi c hc t e (par s') : ℝ) ∈ A.inRegion U := by
    intro s' hs' hmem
    rw [hA, inRegion_eq hc]
    refine ⟨par s', ?_, rfl⟩
    rw [mem_setOf_eq, outRaw_par hc t e hs'.le, hU]
    exact mem_image_of_mem _ hmem
  have m1 := hin s₁ h1 hx1
  have m2 := hin s₂ (h1.trans_le (h12.trans h23)) hx2
  have hsub : A.inRegion U ⊆ Icc (0 : ℝ) 1 := fun v hv => hv.1
  have hbb : BddBelow (A.inRegion U) := bddBelow_Icc.mono hsub
  have hba : BddAbove (A.inRegion U) := bddAbove_Icc.mono hsub
  have hf : A.firstIn U ≤ (phi c hc t e (par s) : ℝ) :=
    (csInf_le hbb m1).trans (phi_mono c hc t e (par_mono h1.le h12))
  have hl : (phi c hc t e (par s) : ℝ) ≤ A.lastIn U :=
    le_trans (phi_mono c hc t e (par_mono (h1.le.trans h12) h23)) (le_csSup hba m2)
  have h0f : 0 ≤ A.firstIn U := le_csInf ⟨_, m1⟩ fun v hv => (hsub hv).1
  have hl1 : A.lastIn U ≤ 1 := csSup_le ⟨_, m1⟩ fun v hv => (hsub hv).2
  have hmem : A.run (phi c hc t e (par s)) ∈ (A.inBlock U).trace := by
    unfold Curve.inBlock
    rw [IGBlueprint.Lib.N15_1.trace_part A h0f (hf.trans hl) hl1]
    exact mem_image_of_mem _ ⟨hf, hl⟩
  have := htr hmem
  rw [hA, run_phi hc, outRaw_par hc t e (h1.le.trans h12), hU] at this
  exact mem_closure_pt.1 this

/-- A change of clock which keeps the time `0` keeps `Fill` at `0`. -/
theorem fill_retime {c : Contour} {τ : ℝ ≃o ℝ} (h0 : τ 0 = 0) {e : Side} (h : Fill (retime c τ) 0 e) :
    Fill c 0 e := by
  have hτ : ∀ r, τ (τ.symm r) = r := τ.apply_symm_apply
  have h0' : τ.symm 0 = 0 := by rw [τ.symm_apply_eq, h0]
  have hhalf : halfImage (retime c τ) 0 e = halfImage c 0 e := by
    cases e
    · show (c.η ∘ τ) '' Iic 0 = c.η '' Iic 0
      rw [image_comp, τ.image_Iic, h0]
    · show (c.η ∘ τ) '' Ici 0 = c.η '' Ici 0
      rw [image_comp, τ.image_Ici, h0]
  -- the time of the new clock on the same side
  set σ' : ℝ → ℝ := fun s => e.sign * τ.symm (e.sign * s) with hσ'
  have hpos : ∀ s, 0 < s → 0 < σ' s := fun s hs => by
    have := τ.symm.strictMono
    cases e
    · have h1 : τ.symm (-s) < τ.symm 0 := this (by linarith)
      simp only [hσ', Side.sign]
      rw [h0'] at h1
      norm_num
      exact h1
    · have h1 : τ.symm 0 < τ.symm s := this hs
      simp only [hσ', Side.sign]
      rw [h0'] at h1
      simpa using h1
  have hmono : ∀ s s', s ≤ s' → σ' s ≤ σ' s' := fun s s' hss => by
    have := τ.symm.monotone
    cases e
    · have h1 : τ.symm (-s') ≤ τ.symm (-s) := this (by linarith)
      simp only [hσ', Side.sign]
      simpa using h1
    · have h1 : τ.symm s ≤ τ.symm s' := this hss
      simpa [hσ', Side.sign] using h1
  have hval : ∀ s, (retime c τ).η (0 + e.sign * σ' s) = c.η (0 + e.sign * s) := fun s => by
    show c.η (τ (0 + e.sign * (e.sign * τ.symm (e.sign * s)))) = _
    rw [zero_add, zero_add, sign_mul_sign, hτ]
  intro s₁ s s₂ h1 h12 h23 x hx1 hx2
  have := h (σ' s₁) (σ' s) (σ' s₂) (hpos _ h1) (hmono _ _ h12) (hmono _ _ h23) x
    (by rw [hhalf, hval]; exact hx1) (by rw [hhalf, hval]; exact hx2)
  rwa [hhalf, hval] at this

end MoT.Pf.S19_N19_3
