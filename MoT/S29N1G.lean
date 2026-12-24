import MoT.S29N1F

/-!
# Piece 29.N1, part G: the boundary of a disk and the time of its jump (deterministic)

`Idx.late`: at contour times before the jump `v` the whole boundary of the disk of `v` is still to be visited. `Idx.started`: after the jump `v` this is no
longer so.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal

namespace MoT.S29N1

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1 MoT.S33J1

/-- Good boundary points are dense. -/
theorem dense_real {G : SphereMap} {V : Region} (hG : Extended G half V) {a b : ℝ} (hab : a < b) :
    ∃ y ∈ Ioo a b, G (realPt y) ≠ pt 0 ∧ G (realPt y) ≠ pole := by
  have key : ∀ {a b : ℝ}, a < b → ∀ p, ∃ y ∈ Ioo a b, G (realPt y) ≠ p := fun hab p => by
    have := N77_3Fin.Sup.ext_const hG hab p; push Not at this; exact this
  obtain ⟨y, hy, h1⟩ := key hab (pt 0)
  have hc : Continuous fun y : ℝ => G (realPt y) := by
    rw [← continuousOn_univ]
    exact hG.2.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn fun y _ => N9_8.realPt_mem_closure_half y
  obtain ⟨a', b', hy', hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 (((isOpen_compl_singleton (x := pt 0)).preimage hc |>.inter isOpen_Ioo).mem_nhds ⟨h1, hy⟩)
  obtain ⟨y2, h3, h4⟩ := key (hy'.1.trans hy'.2) pole
  exact ⟨y2, (hs h3).2, (hs h3).1, h4⟩

variable {γ : ℝ} {x : HField × Curve} {t : ℝ≥0 → ℝ≥0} {d : CutData} {φ : Side → Pos → Pos}
  {n : ℕ} {l : ℝ} {g : HField} {b : Fin 1 → Curve} {U : Region} {s : Side} {v : ℝ≥0} {G : SphereMap}

/-- What the chord visits from the time `T` on, with its end. -/
def lateSet (c : Curve) (T : ℝ≥0) : Set Sph := insert pole (pt ∘ (capOf c).η '' Ici T)

theorem lateSet_closed {c : Curve} (h : Drives (capOf c) c) (T : ℝ≥0) : IsClosed (lateSet c T) := by
  have hc : Continuous (pt ∘ (capOf c).η) := OnePoint.continuous_coe.comp (S29N0.eta_cont h)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro q hq
  have hq1 : q ≠ pole := fun e => hq (.inl e)
  obtain ⟨O, O', hO, hO', h1, h2, h3⟩ := t2_separation hq1
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((h.gen.2.2.2 h.life).eventually (hO'.mem_nhds h2))
  have h4 : IsClosed (pt ∘ (capOf c).η '' Icc T (max T M)) := (isCompact_Icc.image hc).isClosed
  have h5 : q ∉ pt ∘ (capOf c).η '' Icc T (max T M) := fun ⟨r, hr, e⟩ => hq (.inr ⟨r, hr.1, e⟩)
  filter_upwards [hO.mem_nhds h1, h4.isOpen_compl.mem_nhds h5] with z hz1 hz2
  rintro (rfl | ⟨r, hr, rfl⟩)
  · exact disjoint_left.1 h3 hz1 h2
  · refine disjoint_left.1 h3 hz1 (hM r (not_lt.1 fun h => hz2 ⟨r, ⟨hr, h.le.trans (le_max_right _ _)⟩, rfl⟩))

/-- A boundary point of the closed disk which is a point of the filled forest is on the circle of the disk. -/
theorem disk_bdry {F : Forest γ s} (hv : v ∈ Lev.jumps F.path) (hx : IsCadlag F.path) {y : ℝ} (h : diskPt γ bare F v (realPt y) ∈ filled F) :
    ∃ H ∈ Icc 0 (Lev.jump F.path v), F.onCircle v H = realPt y := by
  have hc : ∀ r, (diskPt γ bare F v (realPt y)).2.2 s r = Function.update (F.vec v) v (realPt y) r := fun r => by
    simp only [diskPt, Function.update_self]
  rcases filled_cases h with h | ⟨u, h⟩ | ⟨v', hv', z, hz, h⟩
  · have h1 := hc v
    rw [h, Function.update_self] at h1
    exact absurd h1.symm (OnePoint.coe_ne_infty _)
  · have h1 := hc v
    rw [h, Function.update_self] at h1
    simp only [contourPt, Function.update_self, Forest.vec] at h1
    exact ⟨_, height_mem hx hv, h1⟩
  · exfalso
    have h1 := hc v'
    rw [h] at h1
    simp only [diskPt, Function.update_self] at h1
    have hz' : ∀ y : ℝ, pt z ≠ realPt y := fun y e => by
      rw [pt_inj e] at hz; simp at hz
    by_cases hvv : v' = v
    · rw [hvv, Function.update_self] at h1; exact hz' _ h1
    · rw [Function.update_of_ne hvv, Forest.vec, Forest.onCircle, ite_eq_left hv', bdryPt] at h1
      split_ifs at h1
      · exact hz' _ h1
      · exact OnePoint.coe_ne_infty _ h1

/-- The gluing at the points of the closed disk which are points of the forest. -/
theorem _root_.MoT.S33J1.Idx.on_filled (W : Glue γ x t d φ) (I : Idx γ x d φ U s v n l g b G) {y : ℝ}
    (h : diskPt γ bare (forestOf γ x s) v (realPt y) ∈ filled (forestOf γ x s)) :
    φ s (diskPt γ bare (forestOf γ x s) v (realPt y)) = beadPt (forget (mid γ (one x))) n (G (realPt y)) := by
  have hne : (𝓝[half] realPt y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (N9_8.realPt_mem_closure_half y)
  have h1 : Tendsto (fun q => φ s (diskPt γ bare (forestOf γ x s) v q)) (𝓝[half] realPt y) (𝓝 (φ s (diskPt γ bare (forestOf γ x s) v (realPt y)))) :=
    (W.weld.cont s _ h).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨((continuous_diskPt _ v).tendsto _).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun q ⟨z, hz, e⟩ => e ▸ disk_mem _ I.jump hz⟩)
  have h2 : Tendsto (fun q => beadPt (forget (mid γ (one x))) n (G q)) (𝓝[half] realPt y) (𝓝 (beadPt (forget (mid γ (one x))) n (G (realPt y)))) :=
    ((continuous_beadPt _ n).tendsto _).comp ((I.chart.2 _ (N9_8.realPt_mem_closure_half y)).tendsto.mono_left (nhdsWithin_mono _ subset_closure))
  refine tendsto_nhds_unique h1 (h2.congr' (eventually_nhdsWithin_of_forall ?_))
  rintro q ⟨z, hz, rfl⟩
  exact (I.disk z hz).symm

/-- The boundary of a disk lies in every closed set which contains the points of the chord at the passage times of the circle. -/
theorem _root_.MoT.S33J1.Idx.closure_sub (W : Glue γ x t d φ) (I : Idx γ x d φ U s v n l g b G) (hU : IsRegion U) (hx : IsCadlag (forestOf γ x s).path)
    (hc : Lev.IsLooptreeCore (forestOf γ x s).path) {K : Set Sph} (hcl : IsClosed K)
    (hK : ∀ H ∈ Icc 0 (Lev.jump (forestOf γ x s).path v), pt ((capOf x.2).η (t (Lev.circleTime (forestOf γ x s).path v H))) ∈ K) : closure U ⊆ U ∪ K := by
  have hE := I.extended W hU
  have hgood : ∀ y : ℝ, G (realPt y) ≠ pt 0 → G (realPt y) ≠ pole → (d.piece n).F (G (realPt y)) ∈ K := fun y h0 h1 => by
    obtain ⟨m1, m2⟩ := I.closed W h1
    obtain ⟨H, hH, e⟩ := disk_bdry I.jump hx m1
    have h2 := circle_contour hx hc I.jump hH
    rw [e] at h2
    rw [← h2] at m2
    rw [← W.run I.bead h0 h1 m2]; exact hK H hH
  have hreal : ∀ y : ℝ, (d.piece n).F (G (realPt y)) ∈ K := fun y => by
    have hc : Continuous fun y : ℝ => ((d.piece n).F ∘ G) (realPt y) := by
      rw [← continuousOn_univ]
      exact hE.2.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn fun y _ => N9_8.realPt_mem_closure_half y
    have hd : Dense {y : ℝ | G (realPt y) ≠ pt 0 ∧ G (realPt y) ≠ pole} := dense_iff_exists_between.2 fun a b hab => by
      obtain ⟨y, hy, h⟩ := dense_real I.chart hab; exact ⟨y, h, hy⟩
    have h1 : closure {y : ℝ | G (realPt y) ≠ pt 0 ∧ G (realPt y) ≠ pole} ⊆ (fun y : ℝ => ((d.piece n).F ∘ G) (realPt y)) ⁻¹' K :=
      closure_minimal (fun y hy => hgood y hy.1 hy.2) (hcl.preimage hc)
    exact h1 (hd y)
  rw [N77_3Fin.closure_eq hE]
  rintro _ ⟨q, hq, rfl⟩
  by_cases hqh : q ∈ half
  · exact .inl (hE.1.2.2.1.mapsTo hqh)
  · right
    induction q using OnePoint.rec with
    | infty =>
      have h1 : Tendsto (fun y : ℝ => realPt y) atTop (𝓝 pole) := by
        have : Tendsto (fun y : ℝ => (y : ℂ)) atTop (coclosedCompact ℂ) := by
          rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
          simpa using tendsto_abs_atTop_atTop
        exact OnePoint.tendsto_coe_infty.comp this
      have h2 := (hE.2 _ hq).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun y => N9_8.realPt_mem_closure_half y⟩)
      exact hcl.mem_of_tendsto h2 (Eventually.of_forall hreal)
    | coe z =>
      have h1 := N1_1.mem_closure_half hq
      have h2 : z.im = 0 := le_antisymm (not_lt.1 fun h => hqh ⟨z, h, rfl⟩) h1
      have h3 : (z : Sph) = realPt z.re := by
        show pt z = pt (z.re : ℂ); congr 1; exact Complex.ext rfl (by simp [h2])
      rw [h3]; exact hreal _

/-- **Before the jump** the boundary of the disk is still to be visited. -/
theorem _root_.MoT.S33J1.Idx.late (W : Glue γ x t d φ) (I : Idx γ x d φ U s v n l g b G) (hU : IsRegion U) (hx : IsCadlag (forestOf γ x s).path)
    (hc : Lev.IsLooptreeCore (forestOf γ x s).path) {u : ℝ≥0} (huv : u ≤ v) : closure U ⊆ U ∪ lateSet x.2 (t u) :=
  I.closure_sub W hU hx hc (lateSet_closed W.drives _) fun _ hH => .inr ⟨_, W.time.mono.monotone (huv.trans (pass hc I.jump hH).le), rfl⟩

theorem _root_.MoT.Sk28.ContourTime.surj (h : ContourTime γ x t) : Function.Surjective t := h.cont.surjective h.top (by
  rw [show (atBot : Filter ℝ≥0) = pure 0 from OrderBot.atBot_eq ℝ≥0, tendsto_pure_left]
  intro s hs; rw [h.zero]; exact hs)

theorem circle_cases (F : Forest γ s) (v : ℝ≥0) (H : ℝ) : F.onCircle v H = pole ∨ ∃ y, F.onCircle v H = realPt y := by
  unfold Forest.onCircle bdryPt
  split_ifs
  · exact .inr ⟨_, rfl⟩
  · exact .inl rfl
  · exact .inl rfl

/-- **After the jump** a part of the boundary of the disk is visited and does not come back. -/
theorem _root_.MoT.S33J1.Idx.started (W : Glue γ x t d φ) (I : Idx γ x d φ U s v n l g b G) (hU : IsRegion U) (hs : NoSimplePiece x.2)
    (hO : ∀ v w : ℝ≥0, v < w → ∃ q ∈ Ioo v w, OneVisit (forestOf γ x) q) (hg : Lev.IsGoodPath (forestOf γ x s).path)
    (hc : Lev.IsLooptreeCore (forestOf γ x s).path)
    (h1 : ∀ᵐ H ∂volume.restrict (Ioo 0 (Lev.jump (forestOf γ x s).path v)), OneVisit (forestOf γ x) (Lev.circleTime (forestOf γ x s).path v H))
    {u : ℝ≥0} (hvu : v < u) : ¬ closure U ⊆ U ∪ lateSet x.2 (t u) := by
  intro hcon
  set X := (forestOf γ x s).path with hX
  have hE := I.extended W hU
  have hj : 0 < Lev.jump X v := I.jump
  have hjv : Function.leftLim X v + Lev.jump X v = X v := by unfold Lev.jump; ring
  obtain ⟨w, hvw, hwu⟩ := exists_between hvu
  have hm : Lev.infOn X v w < X v := by
    have := hg.fall v I.jump (w - v) (tsub_pos_of_lt hvw)
    rwa [add_tsub_cancel_of_le hvw.le] at this
  set H0 := max 0 (Lev.infOn X v w - Function.leftLim X v)
  have hH0 : H0 < Lev.jump X v := max_lt hj (by linarith)
  have htime : ∀ H ∈ Ioo H0 (Lev.jump X v), Lev.circleTime X v H < u := fun H hH => by
    have h2 : Lev.infOn X v w < Function.leftLim X v + H := by linarith [(le_max_right 0 (Lev.infOn X v w - Function.leftLim X v)).trans_lt hH.1]
    obtain ⟨_, ⟨q, hq, rfl⟩, h3⟩ := exists_lt_of_csInf_lt (s := X '' Icc v w) ⟨_, v, ⟨le_rfl, hvw.le⟩, rfl⟩ h2
    exact (csInf_le (OrderBot.bddBelow _) (show q ∈ {t | v ≤ t ∧ X t < Function.leftLim X v + H} from ⟨hq.1, h3⟩)).trans_lt (hq.2.trans_lt hwu)
  let A : Set ℝ := {H | H ∈ Ioo H0 (Lev.jump X v) ∧ OneVisit (forestOf γ x) (Lev.circleTime X v H)}
  have hAicc : ∀ H ∈ A, H ∈ Icc 0 (Lev.jump X v) := fun H hH => ⟨(le_max_left _ _).trans hH.1.1.le, hH.1.2.le⟩
  have hA : A.Infinite := fun hf => by
    have h2 : ∀ᵐ H ∂volume.restrict (Ioo H0 (Lev.jump X v)), OneVisit (forestOf γ x) (Lev.circleTime X v H) :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left (le_max_left _ _)) h1
    rw [ae_restrict_iff' measurableSet_Ioo] at h2
    have h3 : volume (Ioo H0 (Lev.jump X v)) ≤ volume A := measure_mono_ae (by filter_upwards [h2] with H h hH using ⟨hH, h hH⟩)
    rw [hf.measure_zero, Real.volume_Ioo] at h3
    exact absurd h3 (not_le.2 (by simpa using hH0))
  have P := W.pre hs
  have hcp : ∀ H ∈ A, contourPt γ bare (forestOf γ x s) (Lev.circleTime X v H) = diskPt γ bare (forestOf γ x s) v ((forestOf γ x s).onCircle v H) := fun H hH =>
    circle_contour hg.cadlag hc I.jump (hAicc H hH)
  have hinj : ∀ H ∈ A, ∀ H' ∈ A, φ s (contourPt γ bare (forestOf γ x s) (Lev.circleTime X v H)) = φ s (contourPt γ bare (forestOf γ x s) (Lev.circleTime X v H')) →
      H = H' := fun H hH H' hH' e => by
    have h2 := hH.2 _ (P.same e)
    have h3 := (hc.circle_passage v I.jump H (hAicc H hH)).2
    have h4 := (hc.circle_passage v I.jump H' (hAicc H' hH')).2
    rw [h2, h3] at h4; linarith
  have hphi : ∀ H ∈ A, ∀ y, (forestOf γ x s).onCircle v H = realPt y →
      φ s (contourPt γ bare (forestOf γ x s) (Lev.circleTime X v H)) = beadPt (forget (mid γ (one x))) n (G (realPt y)) := fun H hH y e => by
    have h2 := contour_mem (forestOf γ x s) (Lev.circleTime X v H)
    have h3 := hcp H hH
    rw [e] at h3
    rw [h3] at h2 ⊢
    exact I.on_filled W h2
  have b1 : {H ∈ A | (forestOf γ x s).onCircle v H = pole}.Subsingleton := fun H hH H' hH' => hinj H hH.1 H' hH'.1 (by
    rw [hcp H hH.1, hcp H' hH'.1, hH.2, hH'.2])
  have b2 : ∀ q : Sph, {H ∈ A | ∃ y, (forestOf γ x s).onCircle v H = realPt y ∧ G (realPt y) = q}.Subsingleton := fun q H hH H' hH' => by
    obtain ⟨hHA, y, e1, e2⟩ := hH
    obtain ⟨hHA', y', e1', e2'⟩ := hH'
    exact hinj H hHA H' hHA' (by rw [hphi H hHA y e1, hphi H' hHA' y' e1', e2, e2'])
  obtain ⟨H, hHA, hHn⟩ := (hA.sdiff ((b1.finite.union (b2 (pt 0)).finite).union (b2 pole).finite)).nonempty
  obtain ⟨y, hy⟩ := (circle_cases (forestOf γ x s) v H).resolve_left fun e => hHn (.inl (.inl ⟨hHA, e⟩))
  have g0 : G (realPt y) ≠ pt 0 := fun e => hHn (.inl (.inr ⟨hHA, y, hy, e⟩))
  have g1 : G (realPt y) ≠ pole := fun e => hHn (.inr ⟨hHA, y, hy, e⟩)
  have k1 := hphi H hHA y hy
  have k2 := W.run I.bead g0 g1 k1
  have k3 : yAt γ x φ n (Lev.circleTime X v H) = G (realPt y) := by
    rw [W.both] at k1
    have := congrArg (fun p : Pos => p.2.1 n) k1
    simp only [beadPt, ite_true] at this
    exact this
  have k4 : ((d.piece n).F ∘ G) (realPt y) ∈ closure U := by
    rw [N77_3Fin.closure_eq hE]; exact mem_image_of_mem _ (N9_8.realPt_mem_closure_half y)
  have k5 : ((d.piece n).F ∘ G) (realPt y) ∉ U := N77_3Fin.Sup.ext_out hE (N9_8.realPt_mem_closure_half y) (by
    rintro ⟨z, hz, e⟩
    have h2 : 0 < z.im := hz
    rw [pt_inj e, Complex.ofReal_im] at h2; exact lt_irrefl _ h2)
  have hbs : (mid γ (one x) n).isSome := by rw [I.bead]; rfl
  rcases (hcon k4).resolve_left k5 with e | ⟨r, hr, e⟩
  · exact OnePoint.coe_ne_infty _ (k2.trans e)
  · obtain ⟨w', rfl⟩ := W.time.surj r
    have k6 : (capOf x.2).η (t w') = (capOf x.2).η (t (Lev.circleTime X v H)) := pt_inj (e.trans k2.symm)
    have k7 := hHA.2 _ (W.inj hs hO hbs (by rw [k3]; exact g0) (by rw [k3]; exact g1) k6)
    have k8 : u ≤ w' := W.time.mono.le_iff_le.1 hr
    rw [k7] at k8
    exact not_lt.2 k8 (htime H hHA.1)

end MoT.S29N1
