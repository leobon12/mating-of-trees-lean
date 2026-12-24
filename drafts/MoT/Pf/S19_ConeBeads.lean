import MoT.Pf.S19_N1
import MoT.Pf.S18_N4g
import MoT.ForTestWall
import IGBlueprint.Lib.N32_1FinWi

/-!
# The beads of the cone cut along the two root walks

`ConeBeads` (used in 19.N19.1) follows from the statement of node 16.C2 for the two root walks,
`PairBeads`: the cone cut along the first walk is the wedge of the weight of the cone; given this
chain the second walk is, in each bead, an independent `SLE_k(-k/2; -k/2)`; the second walk read in
the chart of a bead is this curve, the beads come one after the other along both walks, and the
components of the plane cut along both walks are the components of the beads cut along the curve.
`PairBeads` is a premise here. What is proved is that the cut of the plane along the two walks is
then the cut of the beads along the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_ConeBeads

open MoT MoT.Sfc MoT.Anc MoT.S19

/-- The sector of a bead, cut along the second walk, which lies in the half `e` of the cone: the
future half is left of that curve, the past half right of it. -/
def sideIdx (e : Side) : Fin 2 := e.select 1 0

/-- The second walk `c2 1` in the beads `d` of the cone cut along the first walk `c2 0`: the curve
`c m 0` is what the chart of the bead `m` sees of it, with the increasing clock `τ m`. -/
structure BeadLifts (c2 : Fin 2 → Curve) (d : CutData) (c : ℕ → Fin 1 → Curve) (τ : ℕ → ℝ → ℝ) : Prop where
  clock : ∀ m, (d.out m).isSome →
    ContinuousOn (τ m) (Icc 0 1) ∧ StrictMonoOn (τ m) (Icc 0 1) ∧ MapsTo (τ m) (Icc 0 1) (Icc 0 1)
  lift : ∀ m, (d.out m).isSome → ∀ t ∈ Icc (0 : ℝ) 1, (d.piece m).F ((c m 0).run t) = (c2 1).run (τ m t)
  only : ∀ m, (d.out m).isSome →
    (c2 1).trace ∩ (d.piece m).U ⊆ (d.piece m).F '' ((c m 0).trace ∩ half)
  labs : ∀ m m', (d.out m).isSome → (d.out m').isSome → lab d.out m = lab d.out m' → m = m'
  order : ∀ m m', (d.out m).isSome → (d.out m').isSome → lab d.out m < lab d.out m' →
    (d.piece m).b .left ≤ (d.piece m').a .left ∧ τ m 1 ≤ τ m' 0
  pieces : ∀ e p, IsPiece planeRegion (halfWalls e c2) p → ∃ m, (d.out m).isSome ∧
    ∃ q, IsPiece half (walls (sideIdx e) (c m)) q ∧ p.U = (d.piece m).F '' q.U

/-- **Node 16.C2 for the two root walks** (premise). -/
def PairBeads {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (P : Measure Ω) (q : Ω → Dec ⊤ 2) : Prop :=
  ∃ (Θ : Type) (_ : MeasurableSpace Θ) (Q : Measure Θ) (_ : IsProbabilityMeasure Q)
    (X : Ω × Θ → RawChain HField) (c : Ω × Θ → ℕ → Fin 1 → Curve),
    HasLawOn (P.prod Q) (fun p => plainBeads γ (X p)) (wedge γ (4 - γ ^ 2)) ∧
    HasLawOn (P.prod Q) (fun p => (X p, c p)) (((P.prod Q).map X).prod (Measure.infinitePi fun _ : ℕ =>
      asProb (oneCurve (adjLaw (γ ^ 2) (2 - γ ^ 2 / 2 - 2) (2 - γ ^ 2 / 2 - 2))))) ∧
    ∀ᵐ p ∂P.prod Q,
      (∀ i : Fin 2, ∃ d' : CutData, d'.Of γ half (walls i) (attach (X p, c p))) ∧
      ∃ d : CutData, IsSlitCut γ ((q p.1).1, fun _ => (q p.1).2 0) d ∧ X p = d.out ∧
        ∃ τ, BeadLifts (q p.1).2 d (c p) τ

/-! ### Intervals and banks -/

/-- A continuous increasing function on the half-line with values in `[0, 1]` has an open interval as
its image. -/
lemma image_Ioi {u : ℝ → ℝ} (hc : ContinuousOn u (Ioi 0)) (hm : StrictMonoOn u (Ioi 0))
    (h01 : MapsTo u (Ioi 0) (Icc 0 1)) :
    u '' Ioi 0 = Ioo (sInf (u '' Ioi 0)) (sSup (u '' Ioi 0)) ∧ 0 ≤ sInf (u '' Ioi 0) ∧
      sInf (u '' Ioi 0) < sSup (u '' Ioi 0) ∧ sSup (u '' Ioi 0) ≤ 1 := by
  have hne : (u '' Ioi 0).Nonempty := ⟨u 1, 1, mem_Ioi.2 one_pos, rfl⟩
  have hbb : BddBelow (u '' Ioi 0) := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (h01 hx).1⟩
  have hba : BddAbove (u '' Ioi 0) := ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact (h01 hx).2⟩
  have hin : ∀ x, 0 < x → u x ∈ Ioo (sInf (u '' Ioi 0)) (sSup (u '' Ioi 0)) := by
    intro x hx
    have h2 : (0 : ℝ) < x / 2 := by linarith
    have h3 : (0 : ℝ) < x + 1 := by linarith
    exact ⟨(csInf_le hbb ⟨x / 2, h2, rfl⟩).trans_lt (hm h2 hx (by linarith)),
      (hm hx h3 (by linarith)).trans_le (le_csSup hba ⟨x + 1, h3, rfl⟩)⟩
  refine ⟨Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hin x hx) fun y hy => ?_,
    le_csInf hne (by rintro _ ⟨x, hx, rfl⟩; exact (h01 hx).1),
    (hin 1 one_pos).1.trans (hin 1 one_pos).2,
    csSup_le hne (by rintro _ ⟨x, hx, rfl⟩; exact (h01 hx).2)⟩
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, h1⟩ := exists_lt_of_csInf_lt hne hy.1
  obtain ⟨_, ⟨x₂, hx₂, rfl⟩, h2⟩ := exists_lt_of_lt_csSup hne hy.2
  exact (isPreconnected_Ioi.image u hc).ordConnected.out ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ ⟨h1.le, h2.le⟩

/-- The infimum of an increasing function over an interval does not depend on the right end. -/
lemma sInf_image_Ioo {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Ioo 0 1)) (h0 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ φ t)
    {a b a' b' : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (ha' : 0 ≤ a') (hab' : a' < b') (hb' : b' ≤ 1)
    (h : a < a') : sInf (φ '' Ioo a b) < sInf (φ '' Ioo a' b') := by
  set t := min ((a + a') / 2) ((a + b) / 2) with ht
  have hat : a < t := lt_min (by linarith) (by linarith)
  have hta : t < a' := (min_le_left _ _).trans_lt (by linarith)
  have htb : t < b := (min_le_right _ _).trans_lt (by linarith)
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt hat, htb.trans_le hb⟩
  have hsub : ∀ {c d : ℝ}, 0 ≤ c → d ≤ 1 → Ioo c d ⊆ Ioo (0 : ℝ) 1 := fun hc hd _ hx =>
    ⟨hc.trans_lt hx.1, hx.2.trans_le hd⟩
  have hbdd : BddBelow (φ '' Ioo a b) := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact h0 x (hsub ha hb hx)⟩
  have h1 : sInf (φ '' Ioo a b) < φ t := by
    have hm : (a + t) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    exact (csInf_le hbdd ⟨_, hm, rfl⟩).trans_lt (hφ (hsub ha hb hm) ht01 (by linarith))
  refine h1.trans_le (le_csInf ((nonempty_Ioo.2 hab').image φ) ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact (hφ ht01 (hsub ha' hb' hx) (hta.trans hx.1)).le

lemma sInf_image_Ioo_iff {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Ioo 0 1)) (h0 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ φ t)
    {a b a' b' : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (ha' : 0 ≤ a') (hab' : a' < b') (hb' : b' ≤ 1) :
    a < a' ↔ sInf (φ '' Ioo a b) < sInf (φ '' Ioo a' b') := by
  refine ⟨sInf_image_Ioo hφ h0 ha hab hb ha' hab' hb', fun h => ?_⟩
  rcases lt_trichotomy a a' with h1 | h1 | h1
  · exact h1
  · -- the same left end
    exfalso
    subst h1
    have hm : a < min b b' := lt_min hab hab'
    have hle : ∀ {d : ℝ}, min b b' ≤ d → d ≤ 1 → sInf (φ '' Ioo a d) = sInf (φ '' Ioo a (min b b')) := by
      intro d hd hd1
      have hsub : ∀ x ∈ Ioo a d, x ∈ Ioo (0 : ℝ) 1 := fun x hx => ⟨ha.trans_lt hx.1, hx.2.trans_le hd1⟩
      have hbdd : BddBelow (φ '' Ioo a d) := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact h0 x (hsub x hx)⟩
      have hsubm : Ioo a (min b b') ⊆ Ioo a d := Ioo_subset_Ioo_right hd
      refine le_antisymm (csInf_le_csInf hbdd ((nonempty_Ioo.2 hm).image φ) (image_mono hsubm))
        (le_csInf ((nonempty_Ioo.2 (hm.trans_le hd)).image φ) ?_)
      rintro _ ⟨x, hx, rfl⟩
      set y := (a + min x (min b b')) / 2 with hy
      have h2 : a < min x (min b b') := lt_min hx.1 hm
      have hym : y ∈ Ioo a (min b b') := ⟨by linarith, by linarith [min_le_right x (min b b')]⟩
      have hyx : y < x := by linarith [min_le_left x (min b b')]
      exact (csInf_le (hbdd.mono (image_mono hsubm)) ⟨y, hym, rfl⟩).trans
        (hφ (hsub y (hsubm hym)) (hsub x hx) hyx).le
    rw [hle (min_le_left _ _) hb, hle (min_le_right _ _) hb'] at h
    exact lt_irrefl _ h
  · exact absurd h (not_lt.2 (sInf_image_Ioo hφ h0 ha' hab' hb' ha hab hb h1).le)

/-- A bank which runs along a curve gives a chart with marks on the curve. -/
lemma runsAlong_of {F : SphereMap} (hF : ContinuousOn F (closure half)) {s : Side} {C : Curve} {u : ℝ → ℝ}
    (hc : ContinuousOn u (Ioi 0)) (hm : StrictMonoOn u (Ioi 0)) (h01 : MapsTo u (Ioi 0) (Icc 0 1))
    (h : ∀ x > 0, F (realPt (s.sign * x)) = C.run (u x)) :
    RunsAlong F s C (sInf (u '' Ioi 0)) (sSup (u '' Ioi 0)) u ∧
      F (pt 0) = C.run (sInf (u '' Ioi 0)) ∧ F pole = C.run (sSup (u '' Ioi 0)) := by
  obtain ⟨himg, h0, hab, h1⟩ := image_Ioi hc hm h01
  set a := sInf (u '' Ioi 0) with ha
  set b := sSup (u '' Ioi 0) with hb
  have hcl : ∀ x : ℝ, realPt x ∈ closure half := by
    intro x
    have h2 : (x : ℂ) ∈ closure QuantumZipper.H := by
      rw [show QuantumZipper.H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
      simp
    exact (image_closure_subset_closure_image OnePoint.continuous_coe) ⟨x, h2, rfl⟩
  have hreal : Continuous fun x : ℝ => realPt (s.sign * x) :=
    OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  have hsign : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
  have hbdd1 : BddBelow (u '' Ioi 0) := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (h01 hx).1⟩
  have hbdd2 : BddAbove (u '' Ioi 0) := ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact (h01 hx).2⟩
  have hmono : MonotoneOn u (Ioi 0) := hm.monotoneOn
  have key : ∀ (l : Filter ℝ) [l.NeBot] (p : Sph) (t : ℝ), l ≤ 𝓟 (Ioi 0) →
      Tendsto (fun x : ℝ => realPt (s.sign * x)) l (𝓝 p) → p ∈ closure half → Tendsto u l (𝓝 t) →
      F p = C.run t := by
    intro l _ p t hl h1 hp h2
    have hw : Tendsto (fun x : ℝ => realPt (s.sign * x)) l (𝓝[closure half] p) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun x => hcl _⟩
    have h3 : Tendsto (fun x => F (realPt (s.sign * x))) l (𝓝 (F p)) := (hF p hp).tendsto.comp hw
    have h4 : Tendsto (fun x => C.run (u x)) l (𝓝 (C.run t)) := (IGBlueprint.Lib.N32_1Fin.continuous_run C).continuousAt.tendsto.comp h2
    refine tendsto_nhds_unique (h3.congr' ?_) h4
    filter_upwards [le_principal_iff.1 hl] with x hx
    exact h x hx
  refine ⟨⟨h0, hab, h1, hc, hm, himg, h⟩, ?_, ?_⟩
  · refine key (𝓝[>] (0 : ℝ)) (pt 0) a inf_le_right ?_ ?_ (MonotoneOn.tendsto_nhdsGT hmono hbdd1)
    · have h2 := (hreal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [realPt] using h2
    · have h2 := hcl 0
      simpa [realPt] using h2
  · have hpole : pole ∈ closure half := by
      have h2 : Tendsto (fun x : ℝ => pt ((x : ℂ) * Complex.I)) atTop (𝓝 pole) := by
        refine OnePoint.tendsto_coe_infty.comp ?_
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_abs_atTop_atTop.congr fun x => ?_
        simp
      refine mem_closure_of_tendsto h2 ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact ⟨(x : ℂ) * Complex.I, by show 0 < ((x : ℂ) * Complex.I).im; simpa using hx, rfl⟩
    have htop : Tendsto u (atTop : Filter ℝ) (𝓝 b) := by
      have hmax : Monotone fun x : Ioi (0 : ℝ) => u x := fun x y hxy => hmono x.2 y.2 hxy
      have h2 : Tendsto (fun x : Ioi (0 : ℝ) => u x) atTop (𝓝 b) := by
        have h3 := tendsto_atTop_ciSup hmax ⟨1, by rintro _ ⟨x, rfl⟩; exact (h01 x.2).2⟩
        rwa [show (⨆ x : Ioi (0 : ℝ), u x) = b from by rw [hb, sSup_image']] at h3
      exact tendsto_comp_val_Ioi_atTop.1 h2
    refine key atTop pole b (le_principal_iff.2 (Ioi_mem_atTop 0)) ?_ hpole htop
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_abs_atTop_atTop.congr fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    cases s <;> simp [Side.sign]

/-- The distance from `0` along the real ray increases with its clock. -/
def rayDist (s : Side) (t : ℝ) : ℝ := s.sign * (value ((rayCurve s).run t)).re

lemma sign_mul_sign (s : Side) : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]

lemma ray_run_eq (s : Side) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (rayCurve s).run t = realPt (s.sign * rayDist s t) ∧ 0 < rayDist s t := by
  have h : (rayCurve s).run t ∈ (rayCurve s).openTrace := mem_image_of_mem _ ht
  rw [For.rayCurve_eq, Lib.N14_1.alongRay_openTrace] at h
  obtain ⟨y, hy, e⟩ := h
  have e' : (rayCurve s).run t = realPt y := by rw [For.rayCurve_eq]; exact e.symm
  have h1 : rayDist s t = s.sign * y := by
    unfold rayDist
    rw [e']
    simp [value, realPt, pt, OnePoint.elim_some]
  refine ⟨by rw [e', h1, ← mul_assoc, sign_mul_sign, one_mul], by rw [h1]; exact hy⟩

lemma rayDist_strictMono (s : Side) : StrictMonoOn (rayDist s) (Ioo 0 1) := by
  have hcont : ContinuousOn (rayDist s) (Ico 0 1) := by
    refine continuousOn_const.mul (Complex.continuous_re.comp_continuousOn ?_)
    intro t ht
    have hne : (rayCurve s).run t ≠ pole := by
      rcases ht.1.eq_or_lt with h | h
      · rw [← h, For.rayCurve_eq]
        rw [show (alongRay s).run 0 = pt 0 from Lib.N14_1.alongRay_start s]
        exact OnePoint.coe_ne_infty _
      · rw [(ray_run_eq s ⟨h, ht.2⟩).1]; exact OnePoint.coe_ne_infty _
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
    have h1 : ContinuousAt value ((rayCurve s).run t) := by
      rw [← hz, OnePoint.continuousAt_coe]
      exact continuousAt_id
    exact (h1.comp (IGBlueprint.Lib.N32_1Fin.continuous_run _).continuousAt).continuousWithinAt
  have h0 : rayDist s 0 = 0 := by
    unfold rayDist
    rw [For.rayCurve_eq, show (alongRay s).run 0 = pt 0 from Lib.N14_1.alongRay_start s]
    simp [value, pt, OnePoint.elim_some]
  have hinj : InjOn (rayDist s) (Ico 0 1) := by
    intro t ht t' ht' e
    have hsimple : (rayCurve s).Simple := For.ray_simple s
    rcases ht.1.eq_or_lt with h | h <;> rcases ht'.1.eq_or_lt with h' | h'
    · rw [← h, ← h']
    · have h2 := (ray_run_eq s ⟨h', ht'.2⟩).2
      rw [← e, ← h, h0] at h2
      exact absurd h2 (lt_irrefl _)
    · have h2 := (ray_run_eq s ⟨h, ht.2⟩).2
      rw [e, ← h', h0] at h2
      exact absurd h2 (lt_irrefl _)
    · refine hsimple ⟨ht.1, ht.2.le⟩ ⟨ht'.1, ht'.2.le⟩ ?_
      rw [(ray_run_eq s ⟨h, ht.2⟩).1, (ray_run_eq s ⟨h', ht'.2⟩).1, e]
  intro t ht t' ht' htt
  have h1 : (0 : ℝ) < t' := ht'.1
  have hsub : Icc 0 t' ⊆ Ico (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.trans_lt ht'.2⟩
  have hpos : rayDist s 0 ≤ rayDist s t' := by rw [h0]; exact (ray_run_eq s ht').2.le
  have hmono := (hcont.mono hsub).strictMonoOn_of_injOn_Icc h1.le hpos (hinj.mono hsub)
  exact hmono ⟨ht.1.le, htt.le⟩ ⟨h1.le, le_rfl⟩ htt

/-! ### A chart of a chart -/

lemma isOpen_half : IsOpen half :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_im)

/-- What is used of a chart of a domain of the plane. -/
structure PlaneChart (F : SphereMap) (U : Region) : Prop where
  ext : Extended F half U
  fin : U ⊆ planeRegion

namespace PlaneChart

variable {F : SphereMap} {U : Region}

lemma ne_pole (hF : PlaneChart F U) {z : ℂ} (hz : z ∈ QuantumZipper.H) : F (pt z) ≠ pole := by
  have h := hF.fin (hF.ext.1.2.2.1.mapsTo (show pt z ∈ half from ⟨z, hz, rfl⟩))
  obtain ⟨w, -, hw⟩ := h
  rw [← hw]
  exact OnePoint.coe_ne_infty _

lemma pt_localCoord (hF : PlaneChart F U) {z : ℂ} (hz : z ∈ QuantumZipper.H) : pt (localCoord F z) = F (pt z) := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hF.ne_pole hz)
  unfold localCoord
  simp only [Function.comp_apply, ← hw]
  rfl

lemma diffAt (hF : PlaneChart F U) {z : ℂ} (hz : z ∈ QuantumZipper.H) : DifferentiableAt ℂ (localCoord F) z :=
  hF.ext.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hF.ne_pole hz)

lemma injOn_coord (hF : PlaneChart F U) : InjOn (localCoord F) QuantumZipper.H := by
  intro z hz w hw e
  have h1 : F (pt z) = F (pt w) := by rw [← hF.pt_localCoord hz, ← hF.pt_localCoord hw, e]
  exact OnePoint.coe_injective (hF.ext.1.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ h1)

lemma isOpen_image (hF : PlaneChart F U) {V : Region} (hV : IsOpen V) (hVs : V ⊆ half) : IsOpen (F '' V) := by
  have hH : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  have han : AnalyticOnNhd ℂ (localCoord F) QuantumZipper.H :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hF.diffAt hz).differentiableWithinAt) hH
  have hpre : IsPreconnected QuantumZipper.H := (convex_halfSpace_im_gt 0).isPreconnected
  have h1 : (Complex.I : ℂ) ∈ QuantumZipper.H := show (0 : ℝ) < Complex.I.im by simp
  have h2 : (2 * Complex.I : ℂ) ∈ QuantumZipper.H := show (0 : ℝ) < (2 * Complex.I).im by simp
  rcases han.is_constant_or_isOpen hpre with ⟨w, hw⟩ | hop
  · have h3 := hF.injOn_coord h1 h2 ((hw _ h1).trans (hw _ h2).symm)
    exact absurd (congrArg Complex.im h3) (by norm_num)
  set W : Set ℂ := pt ⁻¹' V
  have hW : IsOpen W := hV.preimage OnePoint.continuous_coe
  have hWH : W ⊆ QuantumZipper.H := by
    intro z hz
    obtain ⟨w, hw, e⟩ := hVs hz
    rwa [← OnePoint.coe_injective e]
  have e : F '' V = pt '' (localCoord F '' W) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hVs hx
      exact ⟨_, ⟨z, hx, rfl⟩, hF.pt_localCoord hz⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨pt z, hz, (hF.pt_localCoord (hWH hz)).symm⟩
  rw [e]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (hop W hWH hW)

lemma conf (hF : PlaneChart F U) : Conf (localCoord F) hWin ⊤ :=
  ⟨fun z hz => (hF.diffAt hz).differentiableWithinAt, hF.injOn_coord, fun _ _ => trivial⟩

end PlaneChart

/-- A component of the half-plane cut along `T` is open, and so is the rest. -/
lemma comp_open {T V : Set Sph} (hT : IsClosed T) (hV : IsComp (half \ T) V) :
    IsOpen V ∧ IsOpen ((half \ T) \ V) := by
  have ho : IsOpen (half \ T) := isOpen_half.sdiff hT
  have key : ∀ x ∈ half \ T, IsOpen (connectedComponentIn (half \ T) x) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hx.1
    have e : half \ T = pt '' (QuantumZipper.H \ pt ⁻¹' T) := by
      ext y
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, h⟩
        exact ⟨w, ⟨hw, h⟩, rfl⟩
      · rintro ⟨w, ⟨hw, h⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, h⟩
    have hz' : z ∈ QuantumZipper.H \ pt ⁻¹' T := ⟨hz, hx.2⟩
    have h1 : IsComp (QuantumZipper.H \ pt ⁻¹' T) (connectedComponentIn (QuantumZipper.H \ pt ⁻¹' T) z) :=
      ⟨z, hz', rfl⟩
    obtain ⟨w, hw, hc⟩ := (MoT.Pf.S19_N1.isComp_image_pt).2 h1
    have hzm : pt z ∈ connectedComponentIn (half \ T) w := by
      rw [e, ← hc]
      exact ⟨z, mem_connectedComponentIn hz', rfl⟩
    rw [← e] at hc
    rw [connectedComponentIn_eq hzm] at hc
    rw [← hc]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _
      ((isOpen_lt continuous_const Complex.continuous_im).sdiff
        (hT.preimage OnePoint.continuous_coe)).connectedComponentIn
  obtain ⟨z, hz, rfl⟩ := hV
  refine ⟨key z hz, isOpen_iff_forall_mem_open.2 fun x hx => ?_⟩
  refine ⟨connectedComponentIn (half \ T) x, fun y hy => ⟨connectedComponentIn_subset _ _ hy, fun hyz => ?_⟩,
    key x hx.1, mem_connectedComponentIn hx.1⟩
  refine hx.2 ?_
  have h1 := connectedComponentIn_eq hy
  have h2 := connectedComponentIn_eq hyz
  rw [h2, ← h1]
  exact mem_connectedComponentIn hx.1

/-- **A component of a cut bead is a component of the plane cut along both curves.** -/
lemma isComp_image {F : SphereMap} {U A B T V : Set Sph} (hF : PlaneChart F U) (hU : IsComp (planeRegion \ A) U)
    (hT : IsClosed T) (hin : F '' (T ∩ half) ⊆ B) (honly : B ∩ U ⊆ F '' (T ∩ half))
    (hV : IsComp (half \ T) V) : IsComp (planeRegion \ (A ∪ B)) (F '' V) := by
  have hbij := hF.ext.1.2.2.1
  obtain ⟨hVo, hRo⟩ := comp_open hT hV
  obtain ⟨z, hz, rfl⟩ := hV
  set V := connectedComponentIn (half \ T) z with hVd
  have hVs : V ⊆ half \ T := connectedComponentIn_subset _ _
  have hzV : z ∈ V := mem_connectedComponentIn hz
  have himg : F '' (half \ T) = U \ B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hbij.mapsTo hx.1, fun hB => ?_⟩
      obtain ⟨x', hx', e⟩ := honly ⟨hB, hbij.mapsTo hx.1⟩
      exact hx.2 (hbij.injOn hx'.2 hx.1 e ▸ hx'.1)
    · rintro ⟨hy, hB⟩
      obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
      exact ⟨x, ⟨hx, fun h => hB (hin ⟨x, ⟨h, hx⟩, rfl⟩)⟩, rfl⟩
  have hUA : U ⊆ planeRegion \ A := by
    obtain ⟨w, -, rfl⟩ := hU
    exact connectedComponentIn_subset _ _
  have hsub : F '' V ⊆ planeRegion \ (A ∪ B) := by
    intro y hy
    have h1 : y ∈ U \ B := himg ▸ image_mono hVs hy
    exact ⟨(hUA h1.1).1, fun h => h.elim (hUA h1.1).2 h1.2⟩
  have hFz : F z ∈ planeRegion \ (A ∪ B) := hsub ⟨z, hzV, rfl⟩
  have hconn : IsPreconnected (F '' V) :=
    isPreconnected_connectedComponentIn.image F (hF.ext.1.2.2.2.1.mono (hVs.trans sdiff_subset))
  refine ⟨F z, hFz, Subset.antisymm (hconn.subset_connectedComponentIn ⟨z, hzV, rfl⟩ hsub) ?_⟩
  set W := connectedComponentIn (planeRegion \ (A ∪ B)) (F z) with hW
  have hWs : W ⊆ planeRegion \ (A ∪ B) := connectedComponentIn_subset _ _
  have hzW : F z ∈ W := mem_connectedComponentIn hFz
  have hWU : W ⊆ U := by
    have hFzU : F z ∈ U := hbij.mapsTo hz.1
    obtain ⟨w, -, hUw⟩ := hU
    have h1 : W ⊆ connectedComponentIn (planeRegion \ A) (F z) :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn hzW
        fun y hy => ⟨(hWs hy).1, fun h => (hWs hy).2 (Or.inl h)⟩
    rw [hUw] at hFzU ⊢
    rwa [← connectedComponentIn_eq hFzU] at h1
  have hcover : W ⊆ F '' V ∪ F '' ((half \ T) \ V) := by
    intro y hy
    have h1 : y ∈ U \ B := ⟨hWU hy, fun h => (hWs hy).2 (Or.inr h)⟩
    rw [← himg] at h1
    obtain ⟨x, hx, rfl⟩ := h1
    by_cases h : x ∈ V
    · exact Or.inl ⟨x, h, rfl⟩
    · exact Or.inr ⟨x, ⟨hx, h⟩, rfl⟩
  have hdisj : Disjoint (F '' V) (F '' ((half \ T) \ V)) := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
    exact hx'.2 (hbij.injOn hx'.1.1 (hVs hx).1 e ▸ hx)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (hF.isOpen_image hVo (hVs.trans sdiff_subset)) (hF.isOpen_image hRo (sdiff_subset.trans sdiff_subset))
    hdisj hcover ⟨F z, hzW, z, hzV, rfl⟩

/-- The composite of the chart of a bead and the chart of a piece of the bead. -/
lemma extended_comp {F H : SphereMap} {U V : Set Sph} (hF : PlaneChart F U) (hH : Extended H half V)
    (hVs : V ⊆ half) (hconn : IsConnected (F '' V)) : Extended (F ∘ H) half (F '' V) := by
  have hHm : MapsTo H half half := fun x hx => hVs (hH.1.2.2.1.mapsTo hx)
  have hHcl : MapsTo H (closure half) (closure half) := fun x hx =>
    closure_mono hVs (by
      have h1 := hH.2.image_closure ⟨x, hx, rfl⟩
      rwa [hH.1.2.2.1.image_eq] at h1)
  have hopen : IsOpen (F '' V) := hF.isOpen_image hH.1.2.1.1 hVs
  refine ⟨⟨hH.1.1, ⟨hopen, hconn⟩, ?_, ?_, ?_⟩, hF.ext.2.comp hH.2 hHcl⟩
  · exact ((hF.ext.1.2.2.1.injOn.mono hVs).bijOn_image).comp hH.1.2.2.1
  · exact hF.ext.1.2.2.2.1.comp hH.1.2.2.2.1 hHm
  · intro z hz _
    obtain ⟨w, hw, e⟩ := hz
    have hzH : z ∈ QuantumZipper.H := OnePoint.coe_injective e ▸ hw
    have hHV : H (pt z) ∈ V := hH.1.2.2.1.mapsTo ⟨z, hzH, rfl⟩
    have hne : H (pt z) ≠ pole := by
      obtain ⟨x, -, hx⟩ := hVs hHV
      rw [← hx]
      exact OnePoint.coe_ne_infty _
    have hHd : DifferentiableAt ℂ (localCoord H) z := hH.1.2.2.2.2 z ⟨z, hzH, rfl⟩ hne
    obtain ⟨x, hx, ex⟩ := hVs hHV
    have hval : localCoord H z = x := by
      unfold localCoord
      simp only [Function.comp_apply, ← ex]
      rfl
    have hFd : DifferentiableAt ℂ (localCoord F) (localCoord H z) := hval ▸ hF.diffAt hx
    refine (hFd.comp z hHd).congr_of_eventuallyEq ?_
    have hHo : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hHo.mem_nhds hzH] with y hy
    obtain ⟨x', -, ex'⟩ := hVs (hH.1.2.2.1.mapsTo (show pt y ∈ half from ⟨y, hy, rfl⟩))
    show value (F (H (pt y))) = value (F (pt (value (H (pt y)))))
    rw [← ex']
    rfl

/-! ### The pieces of the plane -/

/-- The piece of the plane made of the piece `p` of a bead with chart `F`: `φ s` turns the time on the
wall of the bead into the time on the wall of the plane. -/
def compPiece (F : SphereMap) (p : Piece) (φ : Side → ℝ → ℝ) : Piece where
  U := F '' p.U
  F := F ∘ p.F
  a s := sInf ((fun x => φ s (p.u s x)) '' Ioi 0)
  b s := sSup ((fun x => φ s (p.u s x)) '' Ioi 0)
  u s x := φ s (p.u s x)

/-- The times on the walls of a bead and of the plane correspond. -/
structure Clock (F : SphereMap) (C D : Curve) (φ : ℝ → ℝ) : Prop where
  cont : ContinuousOn φ (Ioo 0 1)
  mono : StrictMonoOn φ (Ioo 0 1)
  range : MapsTo φ (Ioo 0 1) (Icc 0 1)
  run : ∀ t ∈ Ioo (0 : ℝ) 1, F (C.run t) = D.run (φ t)

lemma compPiece_chart {F : SphereMap} {U : Set Sph} (hF : PlaneChart F U) {p : Piece} {K : Region}
    {A D : Side → Curve} (hp : IsPiece K A p) (hK : K = half) (hpU : p.U ⊆ half)
    (hconn : IsConnected (F '' p.U)) {φ : Side → ℝ → ℝ} (hφ : ∀ s, Clock F (A s) (D s) (φ s)) (s : Side) :
    ChordChart (compPiece F p φ).F (compPiece F p φ).U ((D s).run ((compPiece F p φ).a s))
        ((D s).run ((compPiece F p φ).b s)) ∧
      RunsAlong (compPiece F p φ).F s (D s) ((compPiece F p φ).a s) ((compPiece F p φ).b s)
        ((compPiece F p φ).u s) := by
  obtain ⟨⟨hext, -, -⟩, ha, hab, hb, hvc, hvm, hvi, hvF⟩ := hp.2 s
  have hE : Extended (F ∘ p.F) half (F '' p.U) := extended_comp hF hext hpU hconn
  have hv01 : MapsTo (p.u s) (Ioi 0) (Ioo 0 1) := fun x hx => by
    have h1 : p.u s x ∈ Ioo (p.a s) (p.b s) := hvi ▸ mem_image_of_mem _ hx
    exact ⟨ha.trans_lt h1.1, h1.2.trans_le hb⟩
  have h := runsAlong_of (F := F ∘ p.F) hE.2 (s := s) (C := D s) (u := fun x => φ s (p.u s x))
    ((hφ s).cont.comp hvc hv01) ((hφ s).mono.comp hvm hv01) ((hφ s).range.comp hv01)
    (fun x hx => by
      show F (p.F (realPt (s.sign * x))) = _
      rw [hvF x hx]
      exact (hφ s).run _ (hv01 hx))
  exact ⟨⟨hE, h.2.1, h.2.2⟩, h.1⟩

lemma compPiece_a {F : SphereMap} {p : Piece} {K : Region} {A : Side → Curve} (hp : IsPiece K A p)
    (φ : Side → ℝ → ℝ) (s : Side) : (compPiece F p φ).a s = sInf (φ s '' Ioo (p.a s) (p.b s)) := by
  obtain ⟨-, -, -, -, -, -, hvi, -⟩ := hp.2 s
  show sInf ((fun x => φ s (p.u s x)) '' Ioi 0) = _
  rw [← hvi, image_image]

/-! ### The cut of the plane along both walks -/

/-- The clock from the wall `s` of the piece of the half `e` in the bead `m` to the wall of the plane. -/
def clockOf (e : Side) (d : CutData) (τ : ℕ → ℝ → ℝ) (m : ℕ) (s : Side) : ℝ → ℝ :=
  if s = e then τ m else fun t => (d.piece m).u s (rayDist s t)

lemma walls_bead (e s : Side) (c : Fin 1 → Curve) :
    walls (sideIdx e) c s = if s = e then c 0 else rayCurve s := by
  cases e <;> cases s <;> rfl

lemma walls_plane (e s : Side) (c : Fin 2 → Curve) : halfWalls e c s = if s = e then c 1 else c 0 := by
  cases e <;> cases s <;> rfl

lemma lab_attach {X : RawChain HField} {c : ℕ → Fin 1 → Curve} (m : ℕ) :
    lab (attach (U := hWin) (X, c)) m = lab X m := by
  rcases h : X m with _ | v <;> simp [lab, attach, h]

/-- **The cut of the plane along the two walks is the cut of the beads along the second.** -/
theorem half_cut (γ : ℝ) (q : Dec ⊤ 2) (d : CutData) (hd : IsSlitCut γ (q.1, fun _ => q.2 0) d)
    (c : ℕ → Fin 1 → Curve) (τ : ℕ → ℝ → ℝ) (hL : BeadLifts q.2 d c τ) (e : Side) (d' : CutData)
    (hd' : d'.Of γ half (walls (sideIdx e)) (attach (d.out, c))) :
    IsHalfCut γ q e ⟨fun _ => 0,
      fun k => compPiece (d.piece (d'.idx k)).F (d'.piece k) (clockOf e d τ (d'.idx k)), d'.out⟩ := by
  obtain ⟨d1, d2, d3, d4⟩ := hd
  obtain ⟨e1, e2, e3, e4⟩ := hd'
  -- the beads
  have bead : ∀ m, (d.out m).isSome → PlaneChart (d.piece m).F (d.piece m).U ∧
      IsComp (planeRegion \ (q.2 0).trace) (d.piece m).U ∧
      (∀ s, RunsAlong (d.piece m).F s (q.2 0) ((d.piece m).a s) ((d.piece m).b s) ((d.piece m).u s)) ∧
      ∃ l, d.out m = some (l, chg γ hWin (localCoord (d.piece m).F) q.1) := by
    intro m hm
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l0, h0, c0, hr, hp, hgf⟩ := d1 m l g hg
    have h1 : d.idx m = 0 ∧ (l0, h0, c0) = ((0 : ℝ), q.1, fun _ => q.2 0) := by
      unfold RawChain.single at hr
      split_ifs at hr with h
      exact ⟨h, (Option.some.inj hr).symm⟩
    have h2 : h0 = q.1 := congrArg (fun z => z.2.1) h1.2
    have h3 : c0 = fun _ => q.2 0 := congrArg (fun z => z.2.2) h1.2
    subst h2 h3
    have hcomp : IsComp (planeRegion \ (q.2 0).trace) (d.piece m).U := by
      have h4 := hp.1
      simp only [slitWalls, union_self] at h4
      exact h4
    refine ⟨⟨(hp.2 .left).1.1, ?_⟩, hcomp, fun s => (hp.2 s).2, l, hgf ▸ hg⟩
    obtain ⟨w, -, hw⟩ := hcomp
    rw [hw]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hclosed : ∀ C : Curve, IsClosed C.trace := fun C =>
    (isCompact_Icc.image (IGBlueprint.Lib.N32_1Fin.continuous_run C)).isClosed
  -- the pieces of the beads
  have piece : ∀ k, (d'.out k).isSome → (d.out (d'.idx k)).isSome ∧
      IsPiece half (walls (sideIdx e) (c (d'.idx k))) (d'.piece k) ∧
      IsComp (half \ (c (d'.idx k) 0).trace) (d'.piece k).U ∧ (d'.piece k).U ⊆ half := by
    intro k hk
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨l0, h0, c0, hr, hp, -⟩ := e1 k l g hg
    unfold attach at hr
    obtain ⟨⟨l1, h1⟩, hX, hr'⟩ := Option.map_eq_some_iff.1 hr
    have hc0 : c0 = c (d'.idx k) := (congrArg (fun z => z.2.2) hr').symm
    subst hc0
    have hcomp : IsComp (half \ (c (d'.idx k) 0).trace) (d'.piece k).U := by
      have h4 := hp.1
      rw [walls_bead, walls_bead] at h4
      have hray : ∀ s : Side, half \ ((rayCurve s).trace ∪ (c (d'.idx k) 0).trace) =
          half \ (c (d'.idx k) 0).trace := by
        intro s
        rw [← Set.sdiff_sdiff, (For.ray_trace_half s).sdiff_eq_left]
      cases e
      · rw [if_pos rfl, if_neg (by decide), union_comm, hray] at h4
        exact h4
      · rw [if_neg (by decide), if_pos rfl, hray] at h4
        exact h4
    refine ⟨Option.isSome_iff_exists.2 ⟨_, hX⟩, hp, hcomp, ?_⟩
    obtain ⟨w, -, hw⟩ := hcomp
    rw [hw]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hclock : ∀ m, (d.out m).isSome → ∀ s,
      Clock (d.piece m).F (walls (sideIdx e) (c m) s) (halfWalls e q.2 s) (clockOf e d τ m s) := by
    intro m hm s
    obtain ⟨-, -, hR, -⟩ := bead m hm
    rw [walls_bead, walls_plane]
    unfold clockOf
    by_cases hs : s = e
    · simp only [if_pos hs]
      obtain ⟨hc, hmo, hma⟩ := hL.clock m hm
      exact ⟨hc.mono Ioo_subset_Icc_self, hmo.mono Ioo_subset_Icc_self,
        fun t ht => hma (Ioo_subset_Icc_self ht), fun t ht => hL.lift m hm t (Ioo_subset_Icc_self ht)⟩
    · simp only [if_neg hs]
      obtain ⟨-, -, -, huc, hum, hui, huF⟩ := hR s
      have hpos : MapsTo (rayDist s) (Ioo 0 1) (Ioi 0) := fun t ht => (ray_run_eq s ht).2
      have hrc : ContinuousOn (rayDist s) (Ioo 0 1) := by
        refine continuousOn_const.mul (Complex.continuous_re.comp_continuousOn fun t ht => ?_)
        have hne : (rayCurve s).run t ≠ pole := by
          rw [(ray_run_eq s ht).1]; exact OnePoint.coe_ne_infty _
        obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
        have h1 : ContinuousAt value ((rayCurve s).run t) := by
          rw [← hz, OnePoint.continuousAt_coe]
          exact continuousAt_id
        exact (h1.comp (IGBlueprint.Lib.N32_1Fin.continuous_run _).continuousAt).continuousWithinAt
      refine ⟨huc.comp hrc hpos, hum.comp (rayDist_strictMono s) hpos, fun t ht => ?_, fun t ht => ?_⟩
      · have h1 : (d.piece m).u s (rayDist s t) ∈ Ioo ((d.piece m).a s) ((d.piece m).b s) :=
          hui ▸ mem_image_of_mem _ (hpos ht)
        exact ⟨(hR s).1.trans h1.1.le, h1.2.le.trans (hR s).2.2.1⟩
      · rw [(ray_run_eq s ht).1]
        exact huF _ (hpos ht)
  have himage : ∀ k, (d'.out k).isSome →
      IsComp (planeRegion \ ((q.2 0).trace ∪ (q.2 1).trace)) ((d.piece (d'.idx k)).F '' (d'.piece k).U) := by
    intro k hk
    obtain ⟨hm, -, hcomp, -⟩ := piece k hk
    obtain ⟨hF, hU, -, -⟩ := bead _ hm
    refine isComp_image hF hU (hclosed _) ?_ (hL.only _ hm) hcomp
    rintro _ ⟨x, ⟨⟨t, ht, rfl⟩, -⟩, rfl⟩
    rw [hL.lift _ hm t ht]
    exact ⟨_, (hL.clock _ hm).2.2 ht, rfl⟩
  have hpiece : ∀ k, (d'.out k).isSome → IsPiece planeRegion (halfWalls e q.2)
      (compPiece (d.piece (d'.idx k)).F (d'.piece k) (clockOf e d τ (d'.idx k))) := by
    intro k hk
    obtain ⟨hm, hp, -, hpU⟩ := piece k hk
    obtain ⟨hF, -, -, -⟩ := bead _ hm
    have hc := himage k hk
    have hconn : IsConnected ((d.piece (d'.idx k)).F '' (d'.piece k).U) := by
      obtain ⟨w, hw, h⟩ := hc
      rw [h]
      exact isConnected_connectedComponentIn_iff.2 hw
    refine ⟨?_, fun s => compPiece_chart hF hp rfl hpU hconn (hclock _ hm) s⟩
    have hun : (halfWalls e q.2 .left).trace ∪ (halfWalls e q.2 .right).trace =
        (q.2 0).trace ∪ (q.2 1).trace := by
      rw [walls_plane, walls_plane]
      cases e
      · rw [if_pos rfl, if_neg (by decide), union_comm]
      · rw [if_neg (by decide), if_pos rfl]
    rw [hun]
    exact hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k l g hg
    have hk : (d'.out k).isSome := Option.isSome_iff_exists.2 ⟨_, hg⟩
    refine ⟨0, q.1, q.2, rfl, hpiece k hk, ?_⟩
    obtain ⟨hm, hp, -, hpU⟩ := piece k hk
    obtain ⟨hF, -, -, l1, hout⟩ := bead _ hm
    obtain ⟨l0, h0, c0, hr, -, hgf⟩ := e1 k l g hg
    unfold attach at hr
    simp only [hout, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
    have hext : Extended (d'.piece k).F half (d'.piece k).U := (hp.2 .left).1.1
    have hH : PlaneChart (d'.piece k).F (d'.piece k).U :=
      ⟨hext, hpU.trans (image_mono (subset_univ _))⟩
    have hconfH : Conf (localCoord (d'.piece k).F) hWin hWin := by
      refine ⟨hH.conf.diff, hH.conf.inj, fun z hz => ?_⟩
      have h1 := hpU (hext.1.2.2.1.mapsTo (show pt z ∈ half from ⟨z, hz, rfl⟩))
      rw [← hH.pt_localCoord hz] at h1
      obtain ⟨w, hw, ew⟩ := h1
      exact OnePoint.coe_injective ew ▸ hw
    rw [hgf, ← hr.2.1, chg_comp γ hF.conf hconfH]
    refine MoT.Pf.S18_N4g.chg_congr γ (fun z hz => ?_) q.1
    show localCoord _ (localCoord (d'.piece k).F z) = value ((d.piece (d'.idx k)).F ((d'.piece k).F (pt z)))
    unfold localCoord
    have h1 := hH.pt_localCoord hz
    unfold localCoord at h1
    simp only [Function.comp_apply] at h1 ⊢
    rw [h1]
  · intro k k' hk hk' _ hU
    obtain ⟨hm, hp, hcomp, hpU⟩ := piece k hk
    obtain ⟨hm', -, hcomp', hpU'⟩ := piece k' hk'
    obtain ⟨hF, hUn, -, -⟩ := bead _ hm
    obtain ⟨hF', hUn', -, -⟩ := bead _ hm'
    change (d.piece (d'.idx k)).F '' (d'.piece k).U = (d.piece (d'.idx k')).F '' (d'.piece k').U at hU
    have hne : (d'.piece k).U.Nonempty := (hp.2 .left).1.1.1.2.1.2.nonempty
    obtain ⟨x, hx⟩ := hne
    have h1 : (d.piece (d'.idx k)).F x ∈ (d.piece (d'.idx k)).U := hF.ext.1.2.2.1.mapsTo (hpU hx)
    have h2 : (d.piece (d'.idx k)).F x ∈ (d.piece (d'.idx k')).U := by
      have h3 : (d.piece (d'.idx k)).F x ∈ (d.piece (d'.idx k')).F '' (d'.piece k').U := hU ▸ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, ey⟩ := h3
      rw [← ey]
      exact hF'.ext.1.2.2.1.mapsTo (hpU' hy)
    have hbeads : (d.piece (d'.idx k)).U = (d.piece (d'.idx k')).U := by
      obtain ⟨w, -, hw⟩ := hUn
      obtain ⟨w', -, hw'⟩ := hUn'
      rw [hw] at h1 ⊢
      rw [hw'] at h2 ⊢
      rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]
    have hidx : ∀ m, (d.out m).isSome → d.idx m = 0 := by
      intro m hm0
      obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hm0
      obtain ⟨l0, h0, c0, hr, -⟩ := d1 m l g hg
      unfold RawChain.single at hr
      split_ifs at hr with h
      exact h
    have hmm : d'.idx k = d'.idx k' := d2 _ _ hm hm' (by rw [hidx _ hm, hidx _ hm']) hbeads
    rw [← hmm] at hU
    have hUU : (d'.piece k).U = (d'.piece k').U :=
      (hF.ext.1.2.2.1.injOn.image_eq_image_iff hpU hpU').1 hU
    exact e2 k k' hk hk' hmm hUU
  · intro i l h c2 hr p hp
    unfold RawChain.single at hr
    split_ifs at hr with hi
    have h1 := Option.some.inj hr
    have h2 : q.2 = c2 := congrArg (fun z => z.2.2) h1
    subst h2
    obtain ⟨m, hm, r, hr1, hr2⟩ := hL.pieces e p hp
    obtain ⟨-, -, -, l1, hout⟩ := bead _ hm
    have hatt : attach (U := hWin) (d.out, c) m =
        some (l1, chg γ hWin (localCoord (d.piece m).F) q.1, c m) := by
      unfold attach
      simp only [hout, Option.map_some]
    obtain ⟨k, hk, hkm, hkU⟩ := e3 m _ _ _ hatt r hr1
    refine ⟨k, hk, hi.symm, ?_⟩
    show (d.piece (d'.idx k)).F '' (d'.piece k).U = p.U
    rw [hkm, hkU, hr2]
  · intro k k' hk hk'
    obtain ⟨hm, hp, -, -⟩ := piece k hk
    obtain ⟨hm', hp', -, -⟩ := piece k' hk'
    obtain ⟨-, ha, hab, hb, -⟩ := hp.2 .left
    obtain ⟨-, ha', hab', hb', -⟩ := hp'.2 .left
    have hA := compPiece_a (F := (d.piece (d'.idx k)).F) hp (clockOf e d τ (d'.idx k)) .left
    have hA' := compPiece_a (F := (d.piece (d'.idx k')).F) hp' (clockOf e d τ (d'.idx k')) .left
    have RA := (hpiece k hk).2 .left
    have RA' := (hpiece k' hk').2 .left
    have hlt := RA.2.2.1
    have hlt' := RA'.2.2.1
    have d4' := e4 k k' hk hk'
    rw [lab_attach, lab_attach] at d4'
    show lab d'.out k < lab d'.out k' ↔ lab (RawChain.single q) 0 < lab (RawChain.single q) 0 ∨
      (0 = 0 ∧ (compPiece (d.piece (d'.idx k)).F (d'.piece k) (clockOf e d τ (d'.idx k))).a .left <
        (compPiece (d.piece (d'.idx k')).F (d'.piece k') (clockOf e d τ (d'.idx k'))).a .left)
    rw [d4']
    simp only [lt_self_iff_false, false_or, true_and]
    by_cases hmm : d'.idx k = d'.idx k'
    · rw [hA, hA', hmm]
      simp only [lt_self_iff_false, false_or, true_and]
      have hc := hclock _ hm' Side.left
      exact sInf_image_Ioo_iff hc.mono (fun t ht => (hc.range ht).1) ha hab hb ha' hab' hb'
    · simp only [hmm, false_and, or_false]
      -- the walls of a piece stay within the times of its bead
      have within : ∀ j, (d'.out j).isSome →
          (e = .right → (d.piece (d'.idx j)).a .left ≤
              (compPiece (d.piece (d'.idx j)).F (d'.piece j) (clockOf e d τ (d'.idx j))).a .left ∧
            (compPiece (d.piece (d'.idx j)).F (d'.piece j) (clockOf e d τ (d'.idx j))).b .left ≤
              (d.piece (d'.idx j)).b .left) ∧
          (e = .left → τ (d'.idx j) 0 ≤
              (compPiece (d.piece (d'.idx j)).F (d'.piece j) (clockOf e d τ (d'.idx j))).a .left ∧
            (compPiece (d.piece (d'.idx j)).F (d'.piece j) (clockOf e d τ (d'.idx j))).b .left ≤
              τ (d'.idx j) 1) := by
        intro j hj
        obtain ⟨hmj, hpj, -, -⟩ := piece j hj
        obtain ⟨-, haj, -, hbj, -, hvm, hvi, -⟩ := hpj.2 .left
        have hv : ∀ x ∈ Ioi (0 : ℝ), (d'.piece j).u .left x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
          have h1 : (d'.piece j).u .left x ∈ Ioo ((d'.piece j).a .left) ((d'.piece j).b .left) :=
            hvi ▸ mem_image_of_mem _ hx
          exact ⟨haj.trans_lt h1.1, h1.2.trans_le hbj⟩
        have key : ∀ lo hi : ℝ, (∀ t ∈ Ioo (0 : ℝ) 1, clockOf e d τ (d'.idx j) .left t ∈ Icc lo hi) →
            lo ≤ (compPiece (d.piece (d'.idx j)).F (d'.piece j) (clockOf e d τ (d'.idx j))).a .left ∧
              (compPiece (d.piece (d'.idx j)).F (d'.piece j) (clockOf e d τ (d'.idx j))).b .left ≤ hi := by
          intro lo hi h
          have hne : ((fun x => clockOf e d τ (d'.idx j) .left ((d'.piece j).u .left x)) '' Ioi 0).Nonempty :=
            (nonempty_Ioi).image _
          refine ⟨le_csInf hne ?_, csSup_le hne ?_⟩
          · rintro _ ⟨x, hx, rfl⟩
            exact (h _ (hv x hx)).1
          · rintro _ ⟨x, hx, rfl⟩
            exact (h _ (hv x hx)).2
        refine ⟨fun he => key _ _ fun t ht => ?_, fun he => key _ _ fun t ht => ?_⟩
        · obtain ⟨-, -, hR, -⟩ := bead _ hmj
          obtain ⟨-, -, -, -, -, hui, -⟩ := hR .left
          have h1 : clockOf e d τ (d'.idx j) .left t =
              (d.piece (d'.idx j)).u .left (rayDist .left t) := by
            unfold clockOf
            rw [if_neg (by rw [he]; decide)]
          rw [h1]
          exact Ioo_subset_Icc_self (hui ▸ mem_image_of_mem _ (ray_run_eq .left ht).2)
        · obtain ⟨-, hmo, -⟩ := hL.clock _ hmj
          have h1 : clockOf e d τ (d'.idx j) .left t = τ (d'.idx j) t := by
            unfold clockOf
            rw [if_pos he.symm]
          rw [h1]
          exact ⟨hmo.monotoneOn (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1.le,
            hmo.monotoneOn (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2.le⟩
      have step : ∀ j j', (d'.out j).isSome → (d'.out j').isSome →
          lab d.out (d'.idx j) < lab d.out (d'.idx j') →
          (compPiece (d.piece (d'.idx j)).F (d'.piece j) (clockOf e d τ (d'.idx j))).a .left <
            (compPiece (d.piece (d'.idx j')).F (d'.piece j') (clockOf e d τ (d'.idx j'))).a .left := by
        intro j j' hj hj' h
        have ho := hL.order _ _ (piece j hj).1 (piece j' hj').1 h
        have hab0 := ((hpiece j hj).2 .left).2.2.1
        refine hab0.trans_le ?_
        cases he : e
        · have h1 := ((within j hj).2 he).2
          have h2 := ((within j' hj').2 he).1
          rw [he] at h1 h2
          exact h1.trans (ho.2.trans h2)
        · have h1 := ((within j hj).1 he).2
          have h2 := ((within j' hj').1 he).1
          rw [he] at h1 h2
          exact h1.trans (ho.1.trans h2)
      refine ⟨step k k' hk hk', fun h => ?_⟩
      rcases lt_trichotomy (lab d.out (d'.idx k)) (lab d.out (d'.idx k')) with h1 | h1 | h1
      · exact h1
      · exact absurd (hL.labs _ _ hm hm' h1) hmm
      · exact absurd h (not_lt.2 (step k' k hk' hk h1).le)

/-! ### The beads of the cone -/

/-- `ConeBeads` from node 16.C2. -/
theorem coneBeads_of {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (P : Measure Ω) (q : Ω → Dec ⊤ 2)
    (H : PairBeads γ P q) : MoT.Pf.S19_N1.ConeBeads γ P q := by
  obtain ⟨Θ, mΘ, Q, hQ, X, c, h1, h2, h3⟩ := H
  refine ⟨Θ, mΘ, Q, hQ, X, c, 0, ?_, h2, ?_⟩
  · rwa [show 2 - γ ^ 2 / 2 + (2 - γ ^ 2 / 2) = 4 - γ ^ 2 by ring]
  filter_upwards [h3] with p ⟨hsec, d, hd, hX, τ, hL⟩
  have key : ∀ e : Side, ∃ D, IsHalfCut γ (q p.1) e D ∧
      plainBeads γ D.out = sector γ (sideIdx e) (attach (X p, c p)) := by
    intro e
    have H' := hsec (sideIdx e)
    refine ⟨_, half_cut γ (q p.1) d hd (c p) τ hL e H'.choose (hX ▸ H'.choose_spec), ?_⟩
    unfold sector cut
    rw [dif_pos H']
  exact ⟨key .right, key .left⟩

/-- **The beads of the cone** for the two root walks, from node 16.C2. -/
theorem coneBeads {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (H : PairBeads γ P fun x => rootWalls γ (h x) (quantumCurve γ (h x) (ξ x))) :
    MoT.Pf.S19_N1.ConeBeads γ P fun x => rootWalls γ (h x) (quantumCurve γ (h x) (ξ x)) :=
  coneBeads_of γ P _ H

end MoT.Pf.S19_ConeBeads

#print axioms MoT.Pf.S19_ConeBeads.coneBeads
