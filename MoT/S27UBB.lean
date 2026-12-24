import MoT.S27UBA
import MoT.Pf.S19_N19_Uc

/-!
# 27.U2, part B: the bead is the same in two samples

`Read.unique`: two samples with the same gap, the same timed disk and the same `r`, whose beads contain the curve at a common time, have the
same traversal interval and the same bead as a surface.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib Bornology
open scoped NNReal ENNReal Real Classical unitInterval
open SupercriticalConformalCovariance (IsConformalBijection)

namespace MoT.S27UB

open MoT.Srf MoT.Sfc MoT.SkB MoT.Sk26

/-- Two increasing parametrisations of one interval differ by an increasing bijection of `[0,1]`. -/
theorem exists_iso {τ τ' : ℝ → ℝ} (h : StrictMonoOn τ (Ioo 0 1)) (h' : StrictMonoOn τ' (Ioo 0 1))
    (he : τ' '' Ioo 0 1 = τ '' Ioo 0 1) :
    ∃ e : I ≃o I, ∀ s : I, (s : ℝ) ∈ Ioo (0 : ℝ) 1 → (e s : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ τ (e s) = τ' s := by
  have h1 : ∀ s : I, ∃ t : I, (s = 0 → t = 0) ∧ (s = 1 → t = 1) ∧
      ((s : ℝ) ∈ Ioo (0 : ℝ) 1 → (t : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ τ t = τ' s) := by
    intro s
    by_cases hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1
    · obtain ⟨t, ht, e⟩ : τ' s ∈ τ '' Ioo 0 1 := he ▸ mem_image_of_mem _ hs
      refine ⟨⟨t, ht.1.le, ht.2.le⟩, fun h0 => ?_, fun h0 => ?_, fun _ => ⟨ht, e⟩⟩
      · subst h0; exact absurd hs.1 (lt_irrefl _)
      · subst h0; exact absurd hs.2 (lt_irrefl _)
    · exact ⟨s, id, id, fun h0 => absurd h0 hs⟩
  choose e h0 h2 h3 using h1
  have hcase : ∀ s : I, s = 0 ∨ s = 1 ∨ (s : ℝ) ∈ Ioo (0 : ℝ) 1 := fun s => by
    rcases eq_or_lt_of_le s.2.1 with h | h
    · exact Or.inl (Subtype.ext h.symm)
    · rcases eq_or_lt_of_le s.2.2 with h4 | h4
      · exact Or.inr (Or.inl (Subtype.ext h4))
      · exact Or.inr (Or.inr ⟨h, h4⟩)
  have hm : StrictMono e := by
    intro s t hst
    have hst' : (s : ℝ) < t := hst
    show (e s : ℝ) < e t
    rcases hcase s with rfl | rfl | hs
    · rw [h0 0 rfl]
      rcases hcase t with rfl | rfl | ht
      · exact absurd hst (lt_irrefl _)
      · rw [h2 1 rfl]; exact zero_lt_one
      · exact (h3 t ht).1.1
    · exact absurd hst (not_lt.2 t.2.2)
    · rcases hcase t with rfl | rfl | ht
      · exact absurd hst (not_lt.2 s.2.1)
      · rw [h2 1 rfl]; exact (h3 s hs).1.2
      · rw [← h.lt_iff_lt (h3 s hs).1 (h3 t ht).1, (h3 s hs).2, (h3 t ht).2]
        exact h' hs ht hst
  have hsur : Function.Surjective e := by
    intro t
    rcases hcase t with rfl | rfl | ht
    · exact ⟨0, h0 0 rfl⟩
    · exact ⟨1, h2 1 rfl⟩
    · obtain ⟨s, hs, hse⟩ : τ t ∈ τ' '' Ioo 0 1 := he ▸ mem_image_of_mem _ ht
      refine ⟨⟨s, hs.1.le, hs.2.le⟩, Subtype.ext ?_⟩
      obtain ⟨h4, h5⟩ := h3 ⟨s, hs.1.le, hs.2.le⟩ hs
      exact h.injOn h4 ht (h5.trans hse)
  exact ⟨hm.orderIsoOfSurjective e hsur, fun s hs => h3 s hs⟩

theorem run_coe (c : Curve) (t : I) : c.run t = c.rep t := by
  unfold Curve.run
  rw [dite_eq_left t.2]

variable {γ : ℝ} {h h' : PlaneField} {c c' : Contour} {a b r : ℝ} {q : TDisk} {E E' : Region} {p p' : Dec hWin 1} {F F' : SphereMap}
  {B B' : ℝ → Sph}

/-- The traversal interval is read from the timed disk. -/
theorem Read.times_eq (R : Read γ h c a b r q E p F B) (R' : Read γ h' c' a b r q E' p' F' B') {w : ℝ≥0} (hw : (w : ℝ) ≤ b - a)
    (hwE : pt (c.η (a + w)) ∈ E) (hwE' : pt (c'.η (a + w)) ∈ E') :
    outPath c r .left ⁻¹' E = outPath c' r .left ⁻¹' E' := by
  have h1 := (R.chart hw hwE).1
  have h2 := (R'.chart hw hwE').1
  ext u
  constructor
  · intro hu
    have hu' := R.times (subset_closure hu)
    exact (h2 u hu').2 ((h1 u hu').1 hu)
  · intro hu
    have hu' := R'.times (subset_closure hu)
    exact (h1 u hu').2 ((h2 u hu').1 hu)

/-- **The bead is the same in two samples.** -/
theorem Read.unique (R : Read γ h c a b r q E p F B) (R' : Read γ h' c' a b r q E' p' F' B') {w : ℝ≥0} (hw : (w : ℝ) ≤ b - a)
    (hwE : pt (c.η (a + w)) ∈ E) (hwE' : pt (c'.η (a + w)) ∈ E') :
    beadTimes c r .left E = beadTimes c' r .left E' ∧ DBead.mk γ p = DBead.mk γ p' := by
  have hN := R.times_eq R' hw hwE hwE'
  have hJ : beadTimes c' r .left E' = beadTimes c r .left E := congrArg closure hN.symm
  refine ⟨hJ.symm, ?_⟩
  obtain ⟨-, φ, hφ, hφH, hpf, hB⟩ := R.chart hw hwE
  obtain ⟨-, φ', hφ', hφH', hpf', hB'⟩ := R'.chart hw hwE'
  set J := beadTimes c r .left E with hJd
  set N := outPath c r .left ⁻¹' E with hNd
  have hNJ : N ⊆ J := subset_closure
  set θ := Function.invFunOn φ QuantumZipper.H ∘ φ' with hθd
  have hθ : IsConformalBijection θ QuantumZipper.H QuantumZipper.H :=
    InteractingSLE.isConformalBijection_comp (InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hφ) hφ'
  have hφθ : ∀ z ∈ QuantumZipper.H, φ (θ z) = φ' z := fun z hz => Function.invFunOn_eq (hφ.2.surjOn (hφ'.2.mapsTo hz))
  -- the two curves in the bead
  have hz : ∀ u ∈ N, ∃ z ∈ QuantumZipper.H, B' u = pt z ∧ B u = pt (θ z) := by
    intro u hu
    obtain ⟨z, hz, e1, e2⟩ := hB u (hNJ hu) hu
    obtain ⟨z', hz', e1', e2'⟩ := hB' u (hJ ▸ hNJ hu) (hN ▸ hu : u ∈ outPath c' r .left ⁻¹' E')
    refine ⟨z', hz', e1', ?_⟩
    rw [e1]
    refine congrArg pt (hφ.2.injOn hz (hθ.2.mapsTo hz') ?_)
    rw [hφθ z' hz']
    exact OnePoint.coe_injective (e2.trans e2'.symm)
  have hcB : ContinuousOn B J := R.lift.cont
  have hcB' : ContinuousOn B' J := hJ ▸ R'.lift.cont
  obtain ⟨o, d, hod, hJod⟩ := R.thin
  have hend : ∀ u ∈ J, ∃ z : ℕ → ℂ, (∀ n, z n ∈ QuantumZipper.H) ∧ Tendsto (fun n => pt (z n)) atTop (𝓝 (B' u)) ∧
      Tendsto (fun n => pt (θ (z n))) atTop (𝓝 (B u)) := by
    intro u hu
    obtain ⟨x, hx, hxu⟩ := mem_closure_iff_seq_limit.1 (show u ∈ closure N from hu)
    choose z hz1 hz2 hz3 using fun n => hz (x n) (hx n)
    have h1 : Tendsto x atTop (𝓝[J] u) := tendsto_nhdsWithin_iff.2 ⟨hxu, Eventually.of_forall fun n => hNJ (hx n)⟩
    exact ⟨z, hz1, ((hcB' u hu).tendsto.comp h1).congr hz2, ((hcB u hu).tendsto.comp h1).congr hz3⟩
  have ho : o ∈ J := by rw [hJd, hJod]; exact left_mem_Icc.2 hod.le
  have hd : d ∈ J := by rw [hJd, hJod]; exact right_mem_Icc.2 hod.le
  have hoL : IsLeast J o := by rw [hJd, hJod]; exact isLeast_Icc hod.le
  have hdG : IsGreatest J d := by rw [hJd, hJod]; exact isGreatest_Icc hod.le
  obtain ⟨z1, hz1, ha, hb⟩ := hend o ho
  obtain ⟨z2, hz2, hc, he⟩ := hend d hd
  rw [R.opening o ho hoL] at hb
  rw [R.closing d hd hdG] at he
  rw [R'.opening o (hJ ▸ ho) (hJ ▸ hoL)] at ha
  rw [R'.closing d (hJ ▸ hd) (hJ ▸ hdG)] at hc
  have hzero : ∀ (w : ℕ → ℂ), Tendsto (fun n => pt (w n)) atTop (𝓝 (pt 0)) → Tendsto w atTop (𝓝 0) := fun w h =>
    OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.tendsto_nhds_iff.2 h
  have hinf : ∀ (w : ℕ → ℂ), Tendsto (fun n => pt (w n)) atTop (𝓝 pole) → Tendsto w atTop (cobounded ℂ) := by
    intro w h
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.2 h
  obtain ⟨v, hv, hθv⟩ := Pf.S19_N19_U.dilation_of_aut hθ (l1 := atTop) (l2 := atTop) hz1 hz2 (hzero _ ha) (hzero _ hb)
    (hinf _ hc) (hinf _ he)
  have hvc : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv.ne'
  set dl : Sph → Sph := atInfinity (mulChart (v : ℂ)⁻¹) with hdl
  have hdlc : Continuous dl := Pf.S19_N19_U.continuous_dil (inv_ne_zero hvc)
  -- one curve is the dilation of the other
  have hBB : ∀ u ∈ J, B' u = dl (B u) := by
    intro u hu
    obtain ⟨z, hz, h1, h2⟩ := hend u hu
    refine tendsto_nhds_unique h1 (((hdlc.tendsto _).comp h2).congr fun n => ?_)
    show pt ((v : ℂ)⁻¹ * θ (z n)) = pt (z n)
    rw [hθv _ (hz n), inv_mul_cancel_left₀ hvc]
  refine Quot.sound ⟨v, hv, Prod.ext ?_ (funext fun i => ?_)⟩
  · show p'.1 = chg γ hWin (mulChart v) p.1
    have hφc : Conf φ hWin hWin := ⟨hφ.1, hφ.2.injOn, hφH⟩
    rw [hpf, hpf', chg_comp γ hφc (conf_mul_half hv)]
    refine S34J1.chg_eqOn (fun z hz => ?_) _
    show φ' z = φ (v * z)
    rw [← hθv z hz, hφθ z hz]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    show p'.2 0 = (p.2 0).map dl
    obtain ⟨τ, h1, h2, h3⟩ := R.untimed
    obtain ⟨τ', h1', h2', h3'⟩ := R'.untimed
    rw [hJ] at h2'
    obtain ⟨e, hiso⟩ := exists_iso h1 h1' (h2'.trans h2.symm)
    set k : RawCurve := ⟨fun s => dl ((p.2 0).rep s), hdlc.comp (p.2 0).rep.continuous⟩ with hk
    have hm : (p.2 0).map dl = Curve.ofRaw k := N17_2Chart.ofFun_eq fun u => by
      show dl _ = dl _
      rw [run_coe]
    rw [hm, ← N17_2Chart.ofRaw_rep (p'.2 0)]
    refine N46_2Fin.ofRaw_comp e fun s => ?_
    show (p'.2 0).rep s = dl ((p.2 0).rep (e s))
    rw [← run_coe, ← run_coe]
    rcases eq_or_lt_of_le s.2.1 with hs | hs
    · obtain rfl : s = 0 := Subtype.ext hs.symm
      rw [show e 0 = 0 from e.map_bot]
      show (p'.2 0).start = dl (p.2 0).start
      rw [R.lift.start, R'.lift.start]
      show pt 0 = pt _
      simp [mulChart]
    · rcases eq_or_lt_of_le s.2.2 with hs' | hs'
      · obtain rfl : s = 1 := Subtype.ext hs'
        rw [show e 1 = 1 from e.map_top]
        show (p'.2 0).finish = dl (p.2 0).finish
        rw [R.lift.finish, R'.lift.finish]
        rfl
      · obtain ⟨h4, h5⟩ := hiso s ⟨hs, hs'⟩
        rw [h3 _ h4, h3' _ ⟨hs, hs'⟩, h5]
        exact hBB _ (interior_subset (h2' ▸ mem_image_of_mem _ (show (s : ℝ) ∈ Ioo (0 : ℝ) 1 from ⟨hs, hs'⟩)))

end MoT.S27UB
