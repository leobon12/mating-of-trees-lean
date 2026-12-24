import IGBlueprint.S35TargetsData
import IGBlueprint.Lib.N36_2FinTarAbs
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N15_1Simple

/-!
# 19.N19.8 (F): a boundary point visited twice lies on a branch to another boundary point

`a` fills the closed half plane in blocks and `b` is its branch to an interior point `v`. If two
boundary points are each visited before and after `v`, then the one visited first lies on every curve
which agrees with `b` up to the separation of `v` from a suitable rational boundary point near the
other one.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric

namespace MoT.Pf.S19_N19_8fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N36_2Fin

local notation "I" => unitInterval

theorem continuous_pt : Continuous pt := OnePoint.continuous_coe

theorem isOpen_pt_image {s : Set ℂ} (hs : IsOpen s) : IsOpen (pt '' s) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap s hs

theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

theorem isOpen_H' : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

/-- The curve leaves the real line at a dense set of times. -/
def Dips (a : Curve) : Prop :=
  ∀ p q : ℝ, 0 ≤ p → p < q → q ≤ 1 → ∃ t ∈ Ioo p q, a.run t ∈ half

/-- Near a time of `[0,1]` at which the curve is in a half disk about `z`, it is in the upper part. -/
theorem near_visit {a : Curve} (hd : Dips a) {z : ℂ} {r t0 ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (ht0 : t0 ∈ I) (e : a.run t0 ∈ pt '' ball z r) :
    ∃ t ∈ I, |t - t0| < ε ∧ a.run t ∈ pt '' (ball z r ∩ H) := by
  have hO : IsOpen (a.run ⁻¹' (pt '' ball z r)) :=
    (isOpen_pt_image isOpen_ball).preimage (N17_2Window.continuous_run a)
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hO t0 e
  set η := min δ ε with hη
  have hη0 : 0 < η := lt_min hδ hε
  obtain ⟨t, ht, hH⟩ := hd (max 0 (t0 - η)) (min 1 (t0 + η)) (le_max_left _ _) (by
    refine max_lt (lt_min one_pos (by linarith [ht0.1])) (lt_min (by linarith [ht0.2]) (by linarith)))
    (min_le_left _ _)
  have h1 : t0 - η < t := (le_max_right _ _).trans_lt ht.1
  have h2 : t < t0 + η := ht.2.trans_le (min_le_right _ _)
  have h3 : |t - t0| < η := abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨t, ⟨(le_max_left _ _).trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩,
    h3.trans_le (min_le_right _ _), ?_⟩
  have h4 : a.run t ∈ pt '' ball z r := hsub (by
    rw [mem_ball, Real.dist_eq]; exact h3.trans_le (min_le_left _ _))
  obtain ⟨w, hw, e1⟩ := h4
  obtain ⟨w', hw', e2⟩ := hH
  have : w' = w := pt_inj (e2.trans e1.symm)
  exact ⟨w, ⟨hw, this ▸ hw'⟩, e1⟩

/-- **The half disk.** Before the first visit of the boundary point `x`, which is visited again
after `v`, a half disk about `x` is in the component of `v`. -/
theorem disk_in_comp {a : Curve} (hbl : a.blocks half) (hd : Dips a)
    {x : ℝ} {v : Sph} (hv : v ∈ half) {τ s t1 t2 : ℝ} (hτ : a.run τ = v)
    (huniq : ∀ t ∈ I, a.run t = v → t = τ)
    (hs : s ∈ I) (h1τ : t1 < τ) (hτ2 : τ < t2) (hst : s < t1) (ht1 : t1 ∈ I) (ht2 : t2 ∈ I)
    (e1 : a.run t1 = realPt x) (e2 : a.run t2 = realPt x) (hx : realPt x ∉ Past a s) :
    ∃ r > 0, (∀ w : ℂ, w ∈ ball (x : ℂ) r → pt w ∉ Past a s) ∧
      pt '' (ball (x : ℂ) r ∩ H) ⊆ connectedComponentIn (half \ Past a s) v := by
  have hcl : IsOpen (Past a s)ᶜ := (isClosed_past a s).isOpen_compl
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (hcl.preimage continuous_pt) (x : ℂ) hx
  refine ⟨r, hr, fun w hw => hsub hw, ?_⟩
  set N : Set Sph := pt '' (ball (x : ℂ) r ∩ H) with hN
  have hNsub : N ⊆ half \ Past a s := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw.2, rfl⟩, hsub hw.1⟩
  have hHc : Convex ℝ H := by
    show Convex ℝ {z : ℂ | 0 < z.im}
    exact convex_halfSpace_im_gt 0
  have hNpre : IsPreconnected N :=
    (((convex_ball (x : ℂ) r).inter hHc).isPreconnected).image _ continuous_pt.continuousOn
  have hx1 : a.run t1 ∈ pt '' ball (x : ℂ) r := e1 ▸ ⟨(x : ℂ), mem_ball_self hr, rfl⟩
  have hx2 : a.run t2 ∈ pt '' ball (x : ℂ) r := e2 ▸ ⟨(x : ℂ), mem_ball_self hr, rfl⟩
  obtain ⟨u, -, -, hu⟩ := near_visit hd hr one_pos ht1 hx1
  set n0 := a.run u with hn0
  set V := connectedComponentIn (half \ Past a s) n0 with hV
  have hNV : N ⊆ V := hNpre.subset_connectedComponentIn hu hNsub
  have eP : (a.part 0 s).trace = Past a s := N15_1.trace_part a le_rfl hs.1 hs.2
  have erem : a.remaining half s = half \ Past a s := by unfold Curve.remaining; rw [eP]
  have hcompV : IsComp (a.remaining half s) V := by
    rw [erem]; exact ⟨n0, hNsub hu, rfl⟩
  obtain ⟨⟨-, hclos, -⟩, hdis⟩ := hbl s hs V hcompV
  have hin : ∀ t ∈ I, a.run t ∈ pt '' ball (x : ℂ) r → t ∈ Icc (a.firstIn V) (a.lastIn V) := by
    intro t ht he
    rw [← hclos]
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨t', ht', hlt, hmem⟩ := near_visit hd hr hε ht he
    refine ⟨t', ⟨ht', hNV hmem⟩, ?_⟩
    rw [Real.dist_eq, abs_sub_comm]; exact hlt
  have h1 := hin t1 ht1 hx1
  have h2 := hin t2 ht2 hx2
  have hτV : τ ∈ Ioo (a.firstIn V) (a.lastIn V) := ⟨h1.1.trans_lt h1τ, hτ2.trans_le h2.2⟩
  have hτ0 : 0 < τ := ht1.1.trans_lt h1τ
  have hτ1 : τ < 1 := hτ2.trans_le ht2.2
  have hvP : v ∉ Past a s := by
    rintro ⟨t, ht, e⟩
    have := huniq t ⟨ht.1, ht.2.trans hs.2⟩ e
    linarith [ht.2]
  set W := connectedComponentIn (half \ Past a s) v with hW
  have hτW : τ ∈ Ioo (a.firstIn W) (a.lastIn W) := by
    obtain ⟨w0, hw0, ew⟩ := hv
    have hO : IsOpen (H ∩ pt ⁻¹' (Past a s)ᶜ) := isOpen_H'.inter (hcl.preimage continuous_pt)
    obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1 hO w0 ⟨hw0, show pt w0 ∉ Past a s by rw [ew]; exact hvP⟩
    have hBW : pt '' ball w0 ρ ⊆ W := by
      refine (((convex_ball w0 ρ).isPreconnected).image _ continuous_pt.continuousOn).subset_connectedComponentIn
        ⟨w0, mem_ball_self hρ, ew⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨w, (hρs hw).1, rfl⟩, (hρs hw).2⟩
    have hO' : IsOpen (a.run ⁻¹' (pt '' ball w0 ρ)) :=
      (isOpen_pt_image isOpen_ball).preimage (N17_2Window.continuous_run a)
    obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 hO' τ (by
      show a.run τ ∈ pt '' ball w0 ρ
      rw [hτ, ← ew]; exact ⟨w0, mem_ball_self hρ, rfl⟩)
    set η := min (δ / 2) (min τ (1 - τ)) with hη
    have hη0 : 0 < η := lt_min (half_pos hδ) (lt_min hτ0 (by linarith))
    have hη1 : η ≤ τ := (min_le_right _ _).trans (min_le_left _ _)
    have hη2 : η ≤ 1 - τ := (min_le_right _ _).trans (min_le_right _ _)
    have hηδ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hmem : ∀ t ∈ I, |t - τ| < δ → t ∈ a.inRegion W := fun t ht h =>
      ⟨ht, hBW (hδs (by rw [mem_ball, Real.dist_eq]; exact h))⟩
    have hm : τ - η ∈ a.inRegion W := hmem _ ⟨by linarith, by linarith⟩ (by
      rw [show τ - η - τ = -η by ring, abs_neg, abs_of_pos hη0]; exact hηδ)
    have hp : τ + η ∈ a.inRegion W := hmem _ ⟨by linarith, by linarith⟩ (by
      rw [show τ + η - τ = η by ring, abs_of_pos hη0]; exact hηδ)
    have hb1 : BddBelow (a.inRegion W) := ⟨0, fun t ht => ht.1.1⟩
    have hb2 : BddAbove (a.inRegion W) := ⟨1, fun t ht => ht.1.2⟩
    exact ⟨(csInf_le hb1 hm).trans_lt (by linarith), (show τ < τ + η by linarith).trans_le (le_csSup hb2 hp)⟩
  have hWV : W = V := by
    by_contra hne
    have hcompW : IsComp (a.remaining half s) W := by
      rw [erem]; exact ⟨v, ⟨hv, hvP⟩, rfl⟩
    exact (hdis W hcompW hne).le_bot ⟨hτV, hτW⟩
  rw [hWV]; exact hNV

variable {a b : Curve} {v : Sph} {τ : ℝ} {Q : ℝ → ℝ}

/-- The branch has visited, at the time `Q s`, nothing which `a` had not visited at the time `s`. -/
theorem past_branch (P : Prj a b v τ Q) {s : ℝ} (hs : s ∈ Icc 0 τ) : Past b (Q s) ⊆ Past a s := by
  have h0 : Q 0 = 0 := by
    have h00 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, P.pos.le⟩
    obtain ⟨t, ht, e⟩ : (0 : ℝ) ∈ Q '' Icc 0 τ := by rw [P.img]; exact ⟨le_rfl, zero_le_one⟩
    exact le_antisymm (e ▸ P.mono h00 ht ht.1) (P.mapsQ h00).1
  rintro _ ⟨σ, hσ, rfl⟩
  have hsub : Icc 0 s ⊆ Icc 0 τ := Icc_subset_Icc_right hs.2
  obtain ⟨t, ht, e⟩ : σ ∈ Q '' Icc 0 s :=
    intermediate_value_Icc hs.1 (P.contQ.mono hsub) (by rw [h0]; exact hσ)
  set K : Set ℝ := Icc 0 τ ∩ Q ⁻¹' {σ} with hK
  have hKc : IsClosed K := P.contQ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hKb : BddBelow K := ⟨0, fun u hu => hu.1.1⟩
  have htK : t ∈ K := ⟨hsub ht, e⟩
  have h1 := hKc.csInf_mem ⟨t, htK⟩ hKb
  set t0 := sInf K with ht0
  have h2 : t0 ≤ s := (csInf_le hKb htK).trans ht.2
  have h3 : a.run t0 = b.run (Q t0) := by
    refine P.run t0 h1.1 fun u hu w hw hut htw e' => ?_
    have m1 := P.mono hu h1.1 hut.le
    have m2 := P.mono h1.1 hw htw.le
    have eu : Q u = σ := by
      have : Q u = Q t0 := le_antisymm m1 (e' ▸ m2)
      exact this.trans h1.2
    exact absurd (csInf_le hKb ⟨hu, eu⟩) (not_le.2 hut)
  have e0 : Q t0 = σ := h1.2
  rw [← e0, ← h3]
  exact mem_past a h1.1.1 h2

/-- **The boundary point visited first is on the other branches.** -/
theorem branch_meets (P : Prj a b v τ Q) (hbl : a.blocks half) (hd : Dips a) (hv : v ∈ half)
    (huniq : ∀ t ∈ I, a.run t = v → t = τ)
    {x x' t1 t1' t2 t2' : ℝ} (hx' : x' ≠ 0) (hxx : x ≠ x')
    (ht1 : t1 ∈ I) (h11 : t1 < t1') (h1τ : t1' < τ) (hτ2 : τ < t2) (hτ2' : τ < t2')
    (ht2 : t2 ∈ I) (ht2' : t2' ∈ I)
    (e1 : a.run t1 = realPt x) (e1' : a.run t1' = realPt x')
    (e2 : a.run t2 = realPt x) (e2' : a.run t2' = realPt x')
    (first : ∀ u, 0 ≤ u → u < t1 → a.run u ≠ realPt x)
    (first' : ∀ u, 0 ≤ u → u < t1' → a.run u ≠ realPt x') :
    ∃ y : ℚ, y ≠ 0 ∧ (y : ℝ) ≠ x ∧
      ∀ c : Curve, b.toSplit half (realPt y) v = c.toSplit half (realPt y) v → realPt x ∈ c.trace := by
  have hτ1 : τ ≤ 1 := P.le
  have ht1' : t1' ∈ I := ⟨ht1.1.trans h11.le, h1τ.le.trans hτ1⟩
  set s : ℝ := (t1 + t1') / 2 with hsdef
  have h1s : t1 < s := by rw [hsdef]; linarith
  have hs1 : s < t1' := by rw [hsdef]; linarith
  have hsI : s ∈ I := ⟨ht1.1.trans h1s.le, hs1.le.trans ht1'.2⟩
  have hsτ : s ∈ Icc 0 τ := ⟨hsI.1, (hs1.trans h1τ).le⟩
  have hnot : ∀ (z u t : ℝ), 0 ≤ u → u < t → (∀ w, 0 ≤ w → w < t → a.run w ≠ realPt z) →
      realPt z ∉ Past a u := by
    rintro z u t hu hut h ⟨w, hw, e⟩
    exact h w hw.1 (hw.2.trans_lt hut) e
  -- the half disk about `x'`
  obtain ⟨r, hr, hoff, hsub⟩ := disk_in_comp hbl hd hv P.at_ huniq hsI h1τ hτ2' hs1 ht1' ht2' e1' e2'
    (hnot x' s t1' hsI.1 hs1 first')
  set δ := min r (min |x - x'| |x'|) with hδ
  have hδ0 : 0 < δ := lt_min hr (lt_min (abs_pos.2 (sub_ne_zero.2 hxx)) (abs_pos.2 hx'))
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show x' < x' + δ by linarith)
  have hd1 : |(y : ℝ) - x'| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, zero_sub, abs_neg] at hd1
    exact absurd (hd1.trans_le ((min_le_right _ _).trans (min_le_right _ _))) (lt_irrefl _)
  have hyx : (y : ℝ) ≠ x := by
    intro h
    rw [h] at hd1
    exact absurd (hd1.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (lt_irrefl _)
  have hyball : ((y : ℝ) : ℂ) ∈ ball (x' : ℂ) r := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hd1.trans_le (min_le_left _ _)
  refine ⟨y, hy0, hyx, fun c hc => ?_⟩
  -- `b` is at `x` at the time `Q t1`
  have ht1τ : t1 ∈ Icc 0 τ := ⟨ht1.1, (h11.trans h1τ).le⟩
  have hb : a.run t1 = b.run (Q t1) := by
    refine P.run t1 ht1τ fun p hp q hq hpt htq e => ?_
    have hsv := (P.inj p hp q hq).1 e
    have hpI : p ∈ I := ⟨hp.1, hp.2.trans hτ1⟩
    have hxp := hnot x p t1 hp.1 hpt first
    obtain ⟨ρ, hρ, -, hsubp⟩ := disk_in_comp hbl hd hv P.at_ huniq hpI (h11.trans h1τ) hτ2 hpt ht1 ht2
      e1 e2 hxp
    have hx1 : a.run t1 ∈ pt '' ball (x : ℂ) ρ := e1 ▸ ⟨(x : ℂ), mem_ball_self hρ, rfl⟩
    obtain ⟨t, htI, hlt, hmem⟩ := near_visit hd hρ (sub_pos.2 htq) ht1 hx1
    have htq' : t ≤ q := by
      have := (abs_lt.1 hlt).2
      linarith
    have hvp : v ∉ Past a p := P.not_mem (hpt.trans (h11.trans h1τ))
    have hcc := hsubp hmem
    have h1 : a.run t ∈ Sv (Past a p) v := by
      unfold Sv activeRegion
      rw [ite_eq_right hvp]
      refine ⟨connectedComponentIn_subset _ _ hcc, subset_closure ?_⟩
      rw [← connectedComponentIn_eq hcc]
      exact mem_connectedComponentIn ⟨hv, hvp⟩
    rw [hsv] at h1
    unfold Sv activeRegion at h1
    split_ifs at h1
    · exact h1
    · exact h1.1.2 (mem_past a htI.1 htq')
  have hmemQ := P.mapsQ hsτ
  have hQ1 := P.mapsQ ht1τ
  have hQle : Q t1 ≤ Q s := P.mono ht1τ hsτ h1s.le
  have hpast := past_branch P hsτ
  have eB : (b.part 0 (Q s)).trace = Past b (Q s) := N15_1.trace_part b le_rfl hmemQ.1 hmemQ.2
  have hvs : v ∉ Past a s := P.not_mem (hs1.trans h1τ)
  have hys : realPt y ∉ Past a s := hoff _ hyball
  have hav : availableTogether half (realPt y) v b (Q s) := by
    unfold availableTogether
    simp only [eB]
    refine ⟨fun h => hys (hpast h), fun h => hvs (hpast h),
      connectedComponentIn (half \ Past b (Q s)) v, ⟨v, ⟨hv, fun h => hvs (hpast h)⟩, rfl⟩, ?_,
      subset_closure (mem_connectedComponentIn ⟨hv, fun h => hvs (hpast h)⟩)⟩
    have h1 : pt '' (ball (x' : ℂ) r ∩ H) ⊆ connectedComponentIn (half \ Past b (Q s)) v :=
      hsub.trans (connectedComponentIn_mono _ (sdiff_subset_sdiff_right hpast))
    refine closure_mono h1 (image_closure_subset_closure_image continuous_pt ⟨_, ?_, rfl⟩)
    refine isOpen_ball.inter_closure ⟨hyball, ?_⟩
    show ((y : ℝ) : ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOfPred_lt_im]
    show (0 : ℝ) ≤ ((y : ℝ) : ℂ).im
    simp
  set S : Set ℝ := insert 0 {t ∈ I | availableTogether half (realPt y) v b t} with hS
  have hSb : BddAbove S := ⟨1, by
    rintro t (rfl | ht)
    exacts [zero_le_one, ht.1.2]⟩
  have hle : Q s ≤ sSup S := le_csSup hSb (Or.inr ⟨hmemQ, hav⟩)
  have h1 : sSup S ≤ 1 := csSup_le ⟨0, Or.inl rfl⟩ (by
    rintro t (rfl | ht)
    exacts [zero_le_one, ht.1.2])
  have hmem : realPt x ∈ (b.toSplit half (realPt y) v).trace := by
    unfold Curve.toSplit
    rw [← hS, N15_1.trace_part b le_rfl (hQ1.1.trans (hQle.trans hle)) h1]
    exact ⟨Q t1, ⟨hQ1.1, hQle.trans hle⟩, hb.symm.trans e1⟩
  rw [hc] at hmem
  unfold Curve.toSplit at hmem
  set S' : Set ℝ := insert 0 {t ∈ I | availableTogether half (realPt y) v c t} with hS'
  have h0' : (0 : ℝ) ≤ sSup S' := le_csSup ⟨1, by
    rintro t (rfl | ht)
    exacts [zero_le_one, ht.1.2]⟩ (Or.inl rfl)
  have h1' : sSup S' ≤ 1 := csSup_le ⟨0, Or.inl rfl⟩ (by
    rintro t (rfl | ht)
    exacts [zero_le_one, ht.1.2])
  rw [N15_1.trace_part c le_rfl h0' h1'] at hmem
  obtain ⟨t, ht, e⟩ := hmem
  exact ⟨t, ⟨ht.1, ht.2.trans h1'⟩, e⟩

end MoT.Pf.S19_N19_8fo
