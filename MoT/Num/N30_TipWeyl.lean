import MoT.Num.N30_Shrink
import MoT.Num.N30_Counts
import MoT.S09B2AD
import MoT.S34J1

/-!
# The Weyl rule for the counts of one pair

`Good γ x` is what is used of one pair of a field and a chord. `tip_mem`: at the time of disconnection the tip is on the boundary of the disk. `near_finite`: up to
finitely many disks, a continuous function is on the whole disk close to its value at that tip, because large disks are few. `conv_add`: so the counts of
`H + φ` in a window tend to the clock of `H` with the density `e^{c φ(η(t))}`, which is (29.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0

/-- The disks of the chord. -/
def comps (c : Curve) : Set (Set ℂ) := {U | IsComp (IGBlueprint.H \ range (Zip.capOf c).η) U}

/-- Their times. -/
def dcl (c : Curve) (U : Set ℂ) : ℝ≥0 := Zip.closeCap (Zip.capOf c) U

/-- One good sample. -/
structure Good (γ : ℝ) (x : HField × Curve) : Prop where
  area : Sk03.AreaGood γ x.1
  diff : diffuseSupport (points hWin) (qArea γ x.1)
  chd : x.2 ∈ Chords
  cls : ∀ U ∈ comps x.2, 0 < dcl x.2 U ∧ ∃ t, IsComp (IGBlueprint.H \ (Zip.capOf x.2).track t) U

theorem Good.drv {γ : ℝ} {x : HField × Curve} (G : Good γ x) : Zip.Drives (Zip.capOf x.2) x.2 := Zip.capOf_spec G.chd

theorem rng {γ : ℝ} (hγ : Zip.Range γ) : 0 < γ ∧ γ < 2 ∧ 2 < γ ^ 2 ∧ γ ^ 2 < 4 := by
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  refine ⟨h0, hγ.2, ?_, by nlinarith [hγ.2]⟩
  have := Real.lt_sq_of_sqrt_lt hγ.1
  linarith

theorem qN_pos {γ : ℝ} (hγ : Zip.Range γ) : 0 < qN γ := by
  obtain ⟨h0, -⟩ := rng hγ
  unfold qN Zip.pIdx; positivity

theorem qN_mul {γ : ℝ} (hγ : Zip.Range γ) (y : ℝ) : qN γ * (γ * y) = cN γ * y := by
  obtain ⟨h0, -⟩ := rng hγ
  unfold qN cN Zip.pIdx; field_simp; try ring

/-- A disk is a component at its closing time. -/
theorem comp_at {a : Stage} {c : Curve} {V : Set ℂ} (h : Zip.Drives a c) (hV : IsComp (IGBlueprint.H \ range a.η) V)
    (hc : ∃ t, IsComp (IGBlueprint.H \ a.track t) V) {t : ℝ≥0} (ht : Zip.closeCap a V ≤ t) :
    IsComp (IGBlueprint.H \ a.track t) V ∧ Disjoint V (rest a t) :=
  closed_off h hV fun h1 => absurd ((lt_closeCap h hV hc t).1 h1) (not_lt.2 ht)

theorem open_comp {a : Stage} {c : Curve} {V : Set ℂ} (h : Zip.Drives a c) (t : ℝ≥0) (hV : IsComp (IGBlueprint.H \ a.track t) V) : IsOpen V := by
  obtain ⟨z, -, rfl⟩ := hV
  exact (Lib.N11_1FinStpRim.isOpen_H.sdiff (track_compact h t).isClosed).connectedComponentIn

/-- **The tip at the closing time is on the boundary of the disk.** -/
theorem tip_mem {a : Stage} {c : Curve} {V : Set ℂ} (h : Zip.Drives a c) (hV : IsComp (IGBlueprint.H \ range a.η) V)
    (hc : ∃ t, IsComp (IGBlueprint.H \ a.track t) V) (h0 : 0 < Zip.closeCap a V) : a.η (Zip.closeCap a V) ∈ closure V := by
  by_contra hn
  have h1 : a.η ⁻¹' (closure V)ᶜ ∈ 𝓝 (Zip.closeCap a V) := (eta_cont h).continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hn)
  obtain ⟨l, hl, hl'⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨0, h0⟩
  obtain ⟨s, hs1, hs2⟩ := exists_between hl
  have h2 : V ⊆ rest a s := (lt_closeCap h hV hc s).2 hs2
  obtain ⟨h3, -⟩ := comp_at h hV hc le_rfl
  have hVo := open_comp h _ h3
  have h4 : rest a s ⊆ V := by
    refine (rest_conn h s).subset_of_closure_inter_subset hVo ?_ fun z hz => ?_
    · obtain ⟨z, hz⟩ := comp_nonempty hV; exact ⟨z, h2 hz, hz⟩
    · by_contra hzV
      have h5 : z ∈ frontier V := by rw [hVo.frontier_eq]; exact ⟨hz.1, hzV⟩
      have h6 : z ∈ (IGBlueprint.H \ a.track (Zip.closeCap a V))ᶜ := by
        obtain ⟨w, -, e⟩ := h3
        rw [show frontier V = _ from congrArg frontier e] at h5
        exact InteractingSLE.frontier_connectedComponentIn_subset_compl (Lib.N11_1FinStpRim.isOpen_H.sdiff (track_compact h _).isClosed) w h5
      have h7 := rest_off h s hz.2
      have h8 : z ∈ a.track (Zip.closeCap a V) := by by_contra h8; exact h6 ⟨h7.1, h8⟩
      obtain ⟨u, hu, rfl⟩ := h8
      rcases le_or_gt u s with h9 | h9
      · exact h7.2 ⟨u, ⟨hu.1, h9⟩, rfl⟩
      · exact hl' ⟨hs1.trans h9, hu.2⟩ hz.1
  obtain ⟨v, -, hv⟩ := visit h (lt_add_one s)
  exact (comp_sub hV (h4 hv)).2 ⟨v, rfl⟩

/-- **Only finitely many disks are not small.** -/
theorem near_finite {γ : ℝ} {x : HField × Curve} (G : Good γ x) {D : Set ℂ} (hD : IGBlueprint.H ⊆ D) {φ : ℂ → ℝ} (hφ : ContinuousOn φ D)
    {S T : ℝ≥0} (htip : ∀ u ∈ Icc S T, tip x.2 u ∈ D) {e : ℝ} (he : 0 < e) :
    {V | V ∈ comps x.2 ∧ S < dcl x.2 V ∧ dcl x.2 V ≤ T ∧ ¬ ∀ z ∈ V, |φ z - φ (tip x.2 (dcl x.2 V))| ≤ e}.Finite := by
  have h := G.drv
  have hK : IsCompact ((Zip.capOf x.2).η '' Icc S T) := isCompact_Icc.image (eta_cont h)
  have hK' : IsCompact ((↑) ⁻¹' ((Zip.capOf x.2).η '' Icc S T) : Set D) := by
    refine Subtype.isCompact_iff.2 ?_
    rw [image_preimage_eq_of_subset]
    · exact hK
    · rw [Subtype.range_coe]; rintro _ ⟨u, hu, rfl⟩; exact htip u hu
  have h1 := hK'.uniformContinuousAt_of_continuousAt (D.domRestrict φ) (fun p _ => (continuousOn_iff_continuous_domRestrict.1 hφ).continuousAt)
    (Metric.dist_mem_uniformity he)
  obtain ⟨r, hr, h2⟩ := Metric.mem_uniformity_dist.1 h1
  refine (shrink h T r hr).subset ?_
  rintro V ⟨hV, h3, h4, h5⟩
  obtain ⟨k1, k2⟩ := G.cls V hV
  obtain ⟨c1, c2⟩ := comp_at h hV k2 h4
  have hb : Bornology.IsBounded V := other_bounded h T c1 fun h6 => by
    obtain ⟨z, hz⟩ := comp_nonempty hV
    exact disjoint_left.1 c2 hz (h6 ▸ hz)
  refine ⟨c1, hb, ?_⟩
  by_contra h6
  refine h5 fun z hz => ?_
  have h7 := tip_mem h hV k2 k1
  have hzD : z ∈ D := hD (comp_sub hV hz).1
  have htD : tip x.2 (dcl x.2 V) ∈ D := htip _ ⟨h3.le, h4⟩
  have h8 : dist (tip x.2 (dcl x.2 V)) z < r := by
    have := Metric.dist_le_diam_of_mem hb.closure h7 (subset_closure hz)
    rw [Metric.diam_closure] at this
    exact this.trans_lt (not_le.1 h6)
  have h9 := h2 (a := ⟨_, htD⟩) (b := ⟨z, hzD⟩) h8 ⟨_, ⟨h3.le, h4⟩, rfl⟩
  have h10 : dist (φ (tip x.2 (dcl x.2 V))) (φ z) < e := h9
  rw [dist_comm, Real.dist_eq] at h10
  exact h10.le

/-- The area of a disk after adding a function which is nearly constant on it. -/
theorem area_near {γ : ℝ} (hγ : Zip.Range γ) {h : HField} (H : Sk03.AreaGood γ h) {φ : ℂ → ℝ} (hφ : ContinuousOn φ IGBlueprint.H) {V : Set ℂ}
    (hVo : IsOpen V) {v e : ℝ} (hv : ∀ z ∈ V, |φ z - v| ≤ e / γ) :
    ENNReal.ofReal (Real.exp (γ * v - e)) * qArea γ h V ≤ qArea γ (h + regular hWin φ) V ∧
      qArea γ (h + regular hWin φ) V ≤ ENNReal.ofReal (Real.exp (γ * v + e)) * qArea γ h V := by
  obtain ⟨h0, h2, -⟩ := rng hγ
  have h1 := (S03A2M.area_add ⟨h0, h2⟩ H (u := φ) hφ).2
  rw [h1, withDensity_apply _ hVo.measurableSet]
  have hb : ∀ z ∈ V, γ * v - e ≤ γ * φ z ∧ γ * φ z ≤ γ * v + e := fun z hz => by
    have h3 := abs_le.1 (hv z hz)
    have h4 : γ * (e / γ) = e := by field_simp
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h3.1 h0.le, mul_le_mul_of_nonneg_left h3.2 h0.le]
  constructor
  · rw [← setLIntegral_const]
    exact setLIntegral_mono' hVo.measurableSet fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hb z hz).1)
  · rw [← setLIntegral_const]
    exact setLIntegral_mono' hVo.measurableSet fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hb z hz).2)

/-- The disks above `ε` in the window. -/
abbrev dsel (γ : ℝ) (x : HField × Curve) (s t : ℝ≥0) (ε : ℝ) : Set (Set ℂ) := sel (comps x.2) (dcl x.2) (fun U => qArea γ x.1 U) s t ε

/-- The normalized number of disks in the window. -/
abbrev dcnt (γ CA : ℝ) (x : HField × Curve) (s t : ℝ≥0) (ε : ℝ) : ℝ := ncnt (qN γ) CA (comps x.2) (dcl x.2) (fun U => qArea γ x.1 U) s t ε

theorem tip_cont {γ : ℝ} {x : HField × Curve} (G : Good γ x) : Continuous (tip x.2) := eta_cont G.drv

/-- **The Weyl rule for the counts.** -/
theorem conv_add {γ CA : ℝ} (hγ : Zip.Range γ) (hCA : 0 < CA) {x : HField × Curve} (G : Good γ x) {D : Set ℂ} (hD : IGBlueprint.H ⊆ D)
    {φ : ℂ → ℝ} (hφ : ContinuousOn φ D) {S T : ℝ≥0} (hST : S ≤ T) (htip : ∀ u ∈ Icc S T, tip x.2 u ∈ D) {m : Measure ℝ≥0}
    (hm : m (Icc S T) ≠ ⊤) (hf : ∀ ε : ℝ, 0 < ε → (dsel γ x S T ε).Finite)
    (hl : ∀ s t, S ≤ s → s ≤ t → t ≤ T → Tendsto (dcnt γ CA x s t) (𝓝[>] 0) (𝓝 (m (Ioc s t)).toReal)) :
    (∀ ε : ℝ, 0 < ε → (dsel γ (addF x φ) S T ε).Finite) ∧
      Tendsto (dcnt γ CA (addF x φ) S T) (𝓝[>] 0) (𝓝 (∫ u in Ioc S T, Real.exp (cN γ * φ (tip x.2 u)) ∂m)) := by
  obtain ⟨h0, -⟩ := rng hγ
  have hψ : ContinuousOn (fun u => γ * φ (tip x.2 u)) (Icc S T) :=
    continuousOn_const.mul (hφ.comp (tip_cont G).continuousOn htip)
  have hb : ∀ e : ℝ, 0 < e → (bad (comps x.2) (dcl x.2) (fun U => qArea γ x.1 U) (fun U => qArea γ (x.1 + regular hWin φ) U)
      (fun u => γ * φ (tip x.2 u)) S T e).Finite := fun e he => by
    refine (near_finite G hD hφ htip (div_pos he h0)).subset ?_
    rintro V ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun h5 => h4 ?_⟩
    obtain ⟨-, k2⟩ := G.cls V h1
    exact area_near hγ G.area (hφ.mono hD) (open_comp G.drv _ (comp_at G.drv h1 k2 le_rfl).1) h5
  have h1 := weights (qN_pos hγ) hCA hST hf hl hm hψ hb
  refine ⟨h1.1, ?_⟩
  have h2 : wint (qN γ) (fun u => γ * φ (tip x.2 u)) m S T = ∫ u in Ioc S T, Real.exp (cN γ * φ (tip x.2 u)) ∂m := by
    unfold wint; simp only [qN_mul hγ]
  rw [← h2]; exact h1.2

end MoT.N30
