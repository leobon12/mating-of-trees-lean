import MoT.Pf.S19_N1a
import IGBlueprint.Lib.N15_1Gaps
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N27_1ShortTail
import IGBlueprint.Lib.N34_3_BranchEnds
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N34_4NoStall

/-!
# 19.N19.1, part d: the bank of a lens chart runs along the plane branch

A lens of the library has walls which are lines in the logarithmic coordinate. The plane branch of the
ray is the image of such a line under the exponential, up to an increasing change of time. So each bank
of the chart of the lens, moved to the plane, runs along a plane branch.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N1

open MoT IGBlueprint.Lib.N34_3

local notation "I01" => unitInterval

lemma run_mem (c : Curve) {t : ℝ} (h : t ∈ unitInterval) : c.run t = c.rep ⟨t, h⟩ := by
  unfold Curve.run
  exact dite_eq_left h

/-- A curve given by an injective path is the path, up to an increasing change of time. -/
lemma run_ofRaw_of_nowhereConstant {p : RawCurve}
    (hp : ∀ a b : unitInterval, a < b → ¬ ∀ t ∈ Icc a b, p t = p a)
    (hn : (Curve.ofRaw p).Nontrivial) :
    ∃ φ : I01 ≃o I01, ∀ u : I01, (Curve.ofRaw p).run (φ u) = p u := by
  set c := Curve.ofRaw p with hc
  have h0 : matchCost p c.rep = 0 :=
    IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq (IGBlueprint.Lib.N17_2Chart.ofRaw_rep c).symm
  have hns := IGBlueprint.Lib.N34_4.noStall_of_nontrivial hn
  have hq : ∀ a b : unitInterval, a < b → ¬ ∀ t ∈ Icc a b, c.rep t = c.rep a := by
    intro a b hab h
    refine hns a b a.2.1 hab b.2.2 fun t ht => ?_
    have htI : t ∈ unitInterval := ⟨a.2.1.trans ht.1, ht.2.trans b.2.2⟩
    rw [run_mem c htI, run_mem c a.2]
    exact h ⟨t, htI⟩ ⟨ht.1, ht.2⟩
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N27_1.Q025.Items.Transfer.exists_orderIso_of_matchCost h0 hp hq
  refine ⟨φ, fun u => ?_⟩
  rw [run_mem c (φ u).2]
  exact hφ u

lemma expPacked_packed (w : ℂ) : expPacked (packed w) = pt (Complex.exp w) := by
  have h1 : packed w ≠ pt (-1) := by
    simpa using packed_ne_pt w (s := -1) (by norm_num)
  have h2 : packed w ≠ pt 1 := by
    simpa using packed_ne_pt w (s := 1) (by norm_num)
  unfold expPacked
  rw [ite_eq_right h1, ite_eq_right h2, unpack_packed]

/-- The plane branch of a ray is the exponential of its lifted line, in another time. -/
lemma run_planeBranch {a : Passage} (ha : ProperLine a) {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    (hexp : ∀ t, Complex.exp (a.pos t) = e.η t) :
    ∃ φ : I01 ≃o I01, ∀ t : I01,
      (planeBranch 0 e.sequence).run (φ t) = expPacked (a.packedLine.run t) := by
  have hraw : ∀ t : I01, branchRaw hg ht 0 t = expPacked (lineRaw a ha t) := by
    intro t
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · have : t = 0 := Subtype.ext h0.symm
      subst this
      rw [branchRaw_zero]
      show pt 0 = expPacked (lineFun a 0)
      rw [lineFun_zero]
      unfold expPacked
      rw [ite_eq_left rfl]
    rcases eq_or_lt_of_le t.2.2 with h1 | h1
    · have : t = 1 := Subtype.ext h1
      subst this
      rw [branchRaw_one]
      show pole = expPacked (lineFun a 1)
      rw [lineFun_one]
      unfold expPacked
      rw [ite_eq_right pt_neg_one_ne.symm, ite_eq_left rfl]
    · rw [branchRaw_interior hg ht 0 h0 h1, add_zero, lineRaw_apply,
        lineFun_mid a ⟨h0, h1⟩, expPacked_packed, hexp]
      rfl
  have hL : ∀ x y : I01, x < y → ¬ ∀ t ∈ Icc x y, lineRaw a ha t = lineRaw a ha x := by
    intro x y hxy h
    exact hxy.ne' (lineRaw_injective ha (h y ⟨hxy.le, le_rfl⟩))
  have hB : ∀ x y : I01, x < y → ¬ ∀ t ∈ Icc x y, branchRaw hg ht 0 t = branchRaw hg ht 0 x := by
    intro x y hxy h
    have hxy' : (x : ℝ) < y := hxy
    set w := branchRaw hg ht 0 x with hw
    set S : Set ℝ := Ioo (x : ℝ) y with hS
    have hS1 : ∀ t ∈ S, t ∈ Ioo (0 : ℝ) 1 := fun t ht' =>
      ⟨x.2.1.trans_lt ht'.1, ht'.2.trans_le y.2.2⟩
    set f : ℝ → ℂ := fun t => a.pos (logit t) with hf
    have hfi : InjOn f S := fun s hs t ht' h' => logit_injOn (hS1 s hs) (hS1 t ht') (ha.inj h')
    have hcount : (Complex.exp ⁻¹' (pt ⁻¹' {w})).Countable := by
      have hsub : (pt ⁻¹' {w}).Countable :=
        (Set.Subsingleton.countable fun u hu v hv =>
          OnePoint.coe_injective ((mem_singleton_iff.1 hu).trans (mem_singleton_iff.1 hv).symm))
      rw [← biUnion_preimage_singleton]
      refine hsub.biUnion fun z _ => ?_
      by_cases hz : ∃ u, Complex.exp u = z
      · obtain ⟨u, rfl⟩ := hz
        refine (countable_range fun n : ℤ => u + n * (2 * π * Complex.I)).mono fun v hv => ?_
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hv
        exact ⟨n, hn.symm⟩
      · exact countable_empty.mono fun v hv => (hz ⟨v, hv⟩).elim
    have hmaps : MapsTo f S (Complex.exp ⁻¹' (pt ⁻¹' {w})) := by
      intro t ht'
      have htI : t ∈ unitInterval := ⟨(hS1 t ht').1.le, (hS1 t ht').2.le⟩
      have h1 := h ⟨t, htI⟩ ⟨ht'.1.le, ht'.2.le⟩
      rw [branchRaw_interior hg ht 0 (u := ⟨t, htI⟩) (hS1 t ht').1 (hS1 t ht').2, add_zero,
        ← hexp] at h1
      exact h1
    have hSc : S.Countable := hmaps.countable_of_injOn hfi hcount
    exact (Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hxy')) hSc
  have hLn : (Curve.ofRaw (lineRaw a ha)).Nontrivial := by
    refine ⟨pt (-1), ?_, pt 1, ?_, pt_neg_one_ne⟩
    · rw [IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw]
      exact ⟨0, lineFun_zero a⟩
    · rw [IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw]
      exact ⟨1, lineFun_one a⟩
  have hBn : (Curve.ofRaw (branchRaw hg ht 0)).Nontrivial := by
    refine ⟨pt 0, ?_, pole, ?_, OnePoint.coe_ne_infty _⟩
    · rw [IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw]
      exact ⟨0, branchRaw_zero hg ht 0⟩
    · rw [IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw]
      exact ⟨1, branchRaw_one hg ht 0⟩
  obtain ⟨φ, hφ⟩ := run_ofRaw_of_nowhereConstant hB hBn
  obtain ⟨ψ, hψ⟩ := run_ofRaw_of_nowhereConstant hL hLn
  refine ⟨ψ.symm.trans φ, fun t => ?_⟩
  rw [planeBranch_sequence hg ht 0, packedLine_eq ha]
  have e1 := hψ (ψ.symm t)
  rw [ψ.apply_symm_apply] at e1
  show (Curve.ofRaw (branchRaw hg ht 0)).run (φ (ψ.symm t)) = _
  rw [hφ, hraw, e1]

/-- **A bank of a lens runs along the plane branch of its wall.** -/
lemma bank_runs {a : Passage} (ha : ProperLine a) {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    (hexp : ∀ t, Complex.exp (a.pos t) = e.η t) {l : Lens} (hv : l.valid) (s : Side)
    (hprec : a.packedLine.precedes l.entry l.exit)
    (hbank : (a.packedLine.between l.entry l.exit).openTrace = bank l.chart s) :
    ∃ (x y : ℝ) (u : ℝ → ℝ),
      RunsAlong (expPacked ∘ l.chart) s (planeBranch 0 e.sequence) x y u ∧
        (planeBranch 0 e.sequence).run x = expPacked l.entry ∧
        (planeBranch 0 e.sequence).run y = expPacked l.exit := by
  obtain ⟨h, hh⟩ := run_planeBranch ha hg ht hexp
  set P := a.packedLine with hP
  have hPs : P.Simple := packedLine_simple ha
  have hPc : Continuous fun t : I01 => P.run t := by
    have : (fun t : I01 => P.run t) = fun t : I01 => P.rep t := funext fun t =>
      run_mem P t.2
    rw [this]
    exact P.rep.continuous
  have hPi : Function.Injective fun t : I01 => P.run t := fun s t h' =>
    Subtype.ext (hPs s.2 t.2 h')
  -- the chart on the line
  have hcl : ∀ x : ℝ, realPt x ∈ closure half := mem_closure_half
  have hpole : pole ∈ closure half := by
    have h1 : Tendsto (fun y : ℝ => pt ((y : ℂ) * Complex.I)) atTop (𝓝 pole) := by
      have h2 : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) atTop (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
          ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_abs_atTop_atTop.congr fun y => ?_
        simp
      exact OnePoint.tendsto_coe_infty.comp h2
    refine mem_closure_of_tendsto h1 ((eventually_gt_atTop 0).mono fun y hy => ?_)
    refine ⟨(y : ℂ) * Complex.I, ?_, rfl⟩
    show 0 < ((y : ℂ) * Complex.I).im
    simpa using hy
  have hinj : InjOn l.chart (closure half) := hv.2.2.2.1.injOn
  have h0p : pt (0 : ℂ) ≠ pole := OnePoint.coe_ne_infty _
  have h0c : pt (0 : ℂ) ∈ closure half := by
    have := hcl 0
    unfold realPt at this
    simpa using this
  have hne : l.entry ≠ l.exit := fun h' => h0p (hinj h0c hpole h')
  -- the two ends of the bank on the line
  have hat : ∀ z ∈ P.trace, ∃ τ : I01, P.run τ = z ∧ P.firstTime {z} = τ := by
    intro z hz
    obtain ⟨τ, hτ, rfl⟩ := hz
    refine ⟨⟨τ, hτ⟩, rfl, ?_⟩
    have : insert (1 : ℝ) {t | t ∈ unitInterval ∧ P.run t ∈ ({P.run τ} : Set Sph)} = {1, τ} := by
      ext t
      constructor
      · rintro (h' | ⟨htI, h'⟩)
        · exact Or.inl h'
        · exact Or.inr (hPs htI hτ h')
      · rintro (h' | h')
        · exact Or.inl h'
        · rw [mem_singleton_iff] at h'
          subst h'
          exact Or.inr ⟨hτ, rfl⟩
    unfold Curve.firstTime
    rw [this, csInf_pair]
    exact min_eq_right hτ.2
  obtain ⟨t0, ht0, hf0⟩ := hat _ hprec.1
  obtain ⟨t1, ht1, hf1⟩ := hat _ hprec.2.1
  have hlt : (t0 : ℝ) < t1 := by
    refine lt_of_le_of_ne (hf0 ▸ hf1 ▸ hprec.2.2) fun h' => hne ?_
    rw [← ht0, ← ht1, h']
  have hopen : (P.between l.entry l.exit).openTrace = P.run '' Ioo (t0 : ℝ) t1 := by
    unfold Curve.between
    rw [hf0, hf1]
    exact IGBlueprint.Lib.N15_1.openTrace_part' hPs t0.2.1 hlt t1.2.2
  have hbk : l.chart '' s.physicalRay = P.run '' Ioo (t0 : ℝ) t1 := by
    rw [← hopen, hbank]
    rfl
  -- the time on the line of the bank point
  set f : ℝ → Sph := fun x => l.chart (realPt (s.sign * x)) with hf
  have hfc : Continuous f := by
    refine hv.2.2.1.comp_continuous ?_ fun x => hcl _
    exact OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  have hsg : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have hray : ∀ x : ℝ, 0 < x → realPt (s.sign * x) ∈ s.physicalRay := fun x hx =>
    ⟨s.sign * x, by
      show 0 < s.sign * (s.sign * x)
      rw [← mul_assoc, hsg, one_mul]
      exact hx, rfl⟩
  have hf00 : f 0 = P.run t0 := by
    rw [ht0]
    simp [hf, Lens.entry, realPt]
  have hfpos : ∀ x : ℝ, 0 < x → ∃ τ : I01, (τ : ℝ) ∈ Ioo (t0 : ℝ) t1 ∧ P.run τ = f x := by
    intro x hx
    have : f x ∈ P.run '' Ioo (t0 : ℝ) t1 := hbk ▸ mem_image_of_mem _ (hray x hx)
    obtain ⟨τ, hτ, e1⟩ := this
    exact ⟨⟨τ, t0.2.1.trans hτ.1.le, hτ.2.le.trans t1.2.2⟩, hτ, e1⟩
  have hfr : ∀ x : Ici (0 : ℝ), f x ∈ range fun t : I01 => P.run t := by
    rintro ⟨x, hx⟩
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with h' | h'
    · refine ⟨t0, ?_⟩
      show P.run t0 = f x
      rw [← h']
      exact hf00.symm
    · obtain ⟨τ, -, e1⟩ := hfpos x h'
      exact ⟨τ, e1⟩
  set E := (hPc.isClosedEmbedding hPi).isEmbedding.toHomeomorph with hE
  set v : Ici (0 : ℝ) → I01 := fun x => E.symm ⟨f x, hfr x⟩ with hvdef
  have hvc : Continuous v :=
    E.symm.continuous.comp ((hfc.comp continuous_subtype_val).subtype_mk _)
  have hvf : ∀ x, P.run (v x) = f x := fun x => by
    have := congrArg Subtype.val (E.apply_symm_apply ⟨f x, hfr x⟩)
    exact this
  -- on the open ray
  set w : ℝ → I01 := fun q => v ⟨Real.exp q, (Real.exp_pos q).le⟩ with hw
  have hwc : Continuous w := hvc.comp (Real.continuous_exp.subtype_mk _)
  have hwf : ∀ q, P.run (w q) = f (Real.exp q) := fun q => hvf _
  have hwinj : Function.Injective w := by
    intro q q' h'
    have h1 : f (Real.exp q) = f (Real.exp q') := by rw [← hwf, ← hwf, h']
    have h2 := hinj (hcl _) (hcl _) h1
    have h3 : s.sign * Real.exp q = s.sign * Real.exp q' :=
      Complex.ofReal_injective (OnePoint.coe_injective h2)
    have h4 := congrArg (s.sign * ·) h3
    simp only [← mul_assoc, hsg, one_mul] at h4
    exact Real.exp_injective h4
  have hwI : ∀ q, (w q : ℝ) ∈ Ioo (t0 : ℝ) t1 := fun q => by
    obtain ⟨τ, hτ, e1⟩ := hfpos _ (Real.exp_pos q)
    have : w q = τ := hPi (by
      show P.run (w q) = P.run τ
      rw [hwf, e1])
    rw [this]; exact hτ
  have hwsurj : ∀ τ : I01, (τ : ℝ) ∈ Ioo (t0 : ℝ) t1 → ∃ q, w q = τ := by
    intro τ hτ
    have : P.run τ ∈ l.chart '' s.physicalRay := hbk ▸ mem_image_of_mem _ hτ
    obtain ⟨_, ⟨y, hy, rfl⟩, e1⟩ := this
    have hy' : 0 < s.sign * y := hy
    refine ⟨Real.log (s.sign * y), hPi ?_⟩
    show P.run (w (Real.log (s.sign * y))) = P.run τ
    rw [hwf, Real.exp_log hy', ← e1, hf]
    show l.chart (realPt (s.sign * (s.sign * y))) = l.chart (realPt y)
    rw [← mul_assoc, hsg, one_mul]
  have hmono : StrictMono w := by
    rcases hwc.strictMono_of_inj hwinj with h' | h'
    · exact h'
    exfalso
    -- at `0` the bank starts at the entry
    have hlim : Tendsto w atBot (𝓝 t0) := by
      have h1 : Tendsto (fun q => (⟨Real.exp q, (Real.exp_pos q).le⟩ : Ici (0 : ℝ))) atBot
          (𝓝 ⟨0, self_mem_Ici⟩) := tendsto_subtype_rng.2 Real.tendsto_exp_atBot
      have h2 : v ⟨0, self_mem_Ici⟩ = t0 := hPi (by
        show P.run (v ⟨0, self_mem_Ici⟩) = P.run t0
        rw [hvf]; exact hf00)
      exact h2 ▸ (hvc.tendsto _).comp h1
    have h1 : w 0 ≤ t0 :=
      ge_of_tendsto hlim ((eventually_le_atBot 0).mono fun q hq => h'.antitone hq)
    exact absurd (Subtype.coe_le_coe.2 h1) (not_le.2 (hwI 0).1)
  set u : ℝ → ℝ := fun x => if hx : 0 < x then (h (w (Real.log x)) : ℝ) else 0 with hu
  have hux : ∀ x : ℝ, 0 < x → u x = h (w (Real.log x)) := fun x hx => by simp only [hu, dite_eq_left hx]
  refine ⟨h t0, h t1, u, ⟨(h t0).2.1, Subtype.coe_lt_coe.2 (h.strictMono (Subtype.coe_lt_coe.1 hlt)),
    (h t1).2.2, ?_, ?_, ?_, ?_⟩, by rw [hh, ht0], by rw [hh, ht1]⟩
  · have : ContinuousOn (fun x => (h (w (Real.log x)) : ℝ)) (Ioi 0) :=
      continuous_subtype_val.comp_continuousOn (h.continuous.comp_continuousOn
        (hwc.comp_continuousOn (Real.continuousOn_log.mono fun x hx => ne_of_gt hx)))
    exact this.congr fun x hx => hux x hx
  · intro x hx y hy hxy
    rw [hux x hx, hux y hy]
    exact h.strictMono (hmono (Real.log_lt_log hx hxy))
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hux x hx]
      have h1 := hwI (Real.log x)
      exact ⟨h.strictMono (Subtype.coe_lt_coe.1 h1.1), h.strictMono (Subtype.coe_lt_coe.1 h1.2)⟩
    · intro hz
      have hzI : z ∈ unitInterval := ⟨(h t0).2.1.trans hz.1.le, hz.2.le.trans (h t1).2.2⟩
      have h1 : t0 < h.symm ⟨z, hzI⟩ := by
        rw [← h.lt_iff_lt, h.apply_symm_apply]
        exact hz.1
      have h2 : h.symm ⟨z, hzI⟩ < t1 := by
        rw [← h.lt_iff_lt, h.apply_symm_apply]
        exact hz.2
      obtain ⟨q, hq⟩ := hwsurj _ ⟨h1, h2⟩
      refine ⟨Real.exp q, Real.exp_pos q, ?_⟩
      rw [hux _ (Real.exp_pos q), Real.log_exp, hq, h.apply_symm_apply]
  · intro x hx
    rw [hux x hx, hh, hwf, Real.exp_log hx]
    rfl

end MoT.Pf.S19_N1
