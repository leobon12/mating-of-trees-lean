import MoT.Pf.S22_G1
import InteractingSLE.Foundations.Loewner.Capacity
import InteractingSLE.Spec.ZhanGT4.D9Clear
import InteractingSLE.Spec.Supplement.GW2RootI30Mobius
import InteractingSLE.Spec.Supplement.RLCG8DetRelBoundary
import InteractingSLE.Spec.Supplement.GW2NuConv
import InteractingSLE.Spec.Sec7.Lemma76EJunction
import InteractingSLE.Spec.Sec2.T2426Cert
import InteractingSLE.Spec.RealContact.TermK2Ends
import InteractingSLE.Spec.RealContact.TermEntryChart

/-! 22.G1, the Loewner chain: each hull is a hull at `0` with connected closure, and the flow continues the
mapping-out map at the real points which are not yet swallowed. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex Function
open QuantumZipper (H swallowTime fwdHull fwdMap IsForwardSol)
open InteractingSLE (IsHPHull IsMapOut)

namespace MoT.Pf.S22_G1l

/-- A decreasing sequence of compact connected sets has a preconnected intersection. -/
lemma isPreconnected_iInter_of_antitone {M : ℕ → Set ℂ} (hM : Antitone M) (hc : ∀ n, IsCompact (M n))
    (hp : ∀ n, IsPreconnected (M n)) : IsPreconnected (⋂ n, M n) := by
  have hNc : IsCompact (⋂ n, M n) :=
    (hc 0).of_isClosed_subset (isClosed_iInter fun n => (hc n).isClosed) (iInter_subset _ _)
  refine (isPreconnected_iff_subset_of_fully_disjoint_closed hNc.isClosed).2 fun u v hu hv huv hd => ?_
  obtain ⟨U, V, hU, hV, hsU, hsV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact (hNc.inter_right hu)
    (hNc.inter_right hv) (hd.mono inter_subset_right inter_subset_right)
  have hsub : (⋂ n, M n) ⊆ U ∪ V := fun z hz => (huv hz).imp (fun h => hsU ⟨hz, h⟩) fun h => hsV ⟨hz, h⟩
  obtain ⟨n, hn⟩ : ∃ n, M n ⊆ U ∪ V := by
    by_contra h
    have hne : ∀ n, (M n \ (U ∪ V)).Nonempty := fun n => sdiff_nonempty.2 fun h' => h ⟨n, h'⟩
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => M n \ (U ∪ V)) (fun n => sdiff_subset_sdiff_left (hM n.le_succ)) hne
      ((hc 0).diff (hU.union hV)) fun n => (hc n).isClosed.sdiff (hU.union hV)
    rw [mem_iInter] at hz
    exact (hz 0).2 (hsub (mem_iInter.2 fun n => (hz n).1))
  rcases (hp n).subset_or_subset hU hV hUV hn with h | h
  · refine Or.inl fun z hz => (huv hz).resolve_right fun hzv => ?_
    exact hUV.le_bot ⟨h (mem_iInter.1 hz n), hsV ⟨hz, hzv⟩⟩
  · refine Or.inr fun z hz => (huv hz).resolve_left fun hzu => ?_
    exact hUV.le_bot ⟨hsU ⟨hz, hzu⟩, h (mem_iInter.1 hz n)⟩

/-- A hull with a conformal map onto `ℍ` whose closure meets the line in an interval around `0` has a
connected closure. -/
lemma isConnected_closure_of_star {A : Set ℂ} (hA : IsHPHull A) {g : ℂ → ℂ} (hg : IsMapOut A g)
    (h0 : (0 : ℂ) ∈ closure A)
    (hstar : ∀ x y : ℝ, y ∈ uIcc 0 x → (x : ℂ) ∈ closure A → (y : ℂ) ∈ closure A) :
    IsConnected (closure A) := by
  have hAH : A ⊆ H := hA.1
  have hHA : IsOpen (H \ A) := hA.2.2.1
  have hHo : IsOpen H := isOpen_lt continuous_const continuous_im
  set f : ℂ → ℂ := invFunOn g (H \ A) with hf
  have hfm : ∀ w ∈ H, f w ∈ H \ A := fun w hw => invFunOn_mem (hg.1.2.surjOn hw)
  have hgf : ∀ w ∈ H, g (f w) = w := fun w hw => invFunOn_eq (hg.1.2.surjOn hw)
  have hfg : ∀ z ∈ H \ A, f (g z) = z := fun z hz => hg.1.2.injOn.leftInvOn_invFunOn hz
  have hfc : ∀ w ∈ H, ContinuousAt f w := fun w hw => by
    have := MoT.Pf.S22_G1.differentiableAt_invFunOn hHA hg.1.1 hg.1.2.injOn (hfm w hw)
    rw [hgf w hw] at this
    exact this.continuousAt
  obtain ⟨M, hM⟩ := InteractingSLE.IsMapOut.exists_norm_sub_le hA hg
  obtain ⟨C, hC⟩ := (hA.2.1.closure).exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 h0)
  have hM0 : 0 ≤ M := by
    have h := hfm I (by show (0 : ℝ) < I.im; simp)
    exact (norm_nonneg _).trans (hM _ h)
  have hfb : ∀ w ∈ H, ‖f w‖ ≤ ‖w‖ + M := fun w hw => by
    have h1 := hM _ (hfm w hw)
    rw [hgf w hw] at h1
    have h2 := norm_sub_norm_le (f w) w
    rw [norm_sub_rev] at h2
    linarith
  set R : ℝ := C + M + 3 with hR
  set S : ℕ → Set ℂ := fun n => {w | 0 < w.im} ∩ {w | w.im < 1 / (n + 1)} ∩ ball 0 R with hS
  have hSH : ∀ n, S n ⊆ H := fun n w hw => hw.1.1
  have hSne : ∀ n, (S n).Nonempty := fun n => by
    have h1 : (0 : ℝ) < 1 / (n + 1) := by positivity
    have h2 : (1 : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left n.cast_nonneg
    refine ⟨((1 / (n + 1) / 2 : ℝ) : ℂ) * I, ⟨?_, ?_⟩, ?_⟩
    · show 0 < (((1 / (n + 1) / 2 : ℝ) : ℂ) * I).im
      rw [im_ofReal_mul, I_im, mul_one]
      positivity
    · show (((1 / (n + 1) / 2 : ℝ) : ℂ) * I).im < 1 / (n + 1)
      rw [im_ofReal_mul, I_im, mul_one]
      linarith
    · rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
  have hSconv : ∀ n, Convex ℝ (S n) := fun n =>
    ((convex_halfSpace_gt imLm.isLinear 0).inter (convex_halfSpace_lt imLm.isLinear _)).inter (convex_ball _ _)
  set Mn : ℕ → Set ℂ := fun n => closure (f '' S n) with hMn
  have hMa : Antitone Mn := fun a b hab => by
    refine closure_mono (image_mono fun w hw => ⟨⟨hw.1.1, ?_⟩, hw.2⟩)
    have h : w.im < 1 / (b + 1) := hw.1.2
    exact h.trans_le (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1))
  have hMc : ∀ n, IsCompact (Mn n) := fun n => by
    refine Bornology.IsBounded.isCompact_closure ?_
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := R + M)).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_closedBall_zero_iff]
    have := mem_ball_zero_iff.1 hw.2
    linarith [hfb w (hSH n hw)]
  have hMp : ∀ n, IsPreconnected (Mn n) := fun n =>
    ((hSconv n).isPreconnected.image f fun w hw => (hfc w (hSH n hw)).continuousWithinAt).closure
  set N : Set ℂ := ⋂ n, Mn n with hN
  have hNp : IsPreconnected N := isPreconnected_iInter_of_antitone hMa hMc hMp
  have hNim : ∀ z ∈ N, 0 ≤ z.im := fun z hz => by
    refine closure_minimal ?_ (isClosed_le continuous_const continuous_im) (mem_iInter.1 hz 0)
    rintro _ ⟨w, hw, rfl⟩
    exact le_of_lt (show (0 : ℝ) < (f w).im from (hfm w (hSH 0 hw)).1)
  have hNA : ∀ z ∈ N, z.im ≠ 0 → z ∈ closure A := by
    intro z hz hzi
    have hzH : z ∈ H := lt_of_le_of_ne (hNim z hz) hzi.symm
    by_contra h
    have hzHA : z ∈ H \ A := ⟨hzH, fun h' => h (subset_closure h')⟩
    have hgz : 0 < (g z).im := hg.1.2.mapsTo hzHA
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hgz)
    have hgc : ContinuousAt (fun u => (g u).im) z :=
      continuous_im.continuousAt.comp (hg.1.1.differentiableAt (hHA.mem_nhds hzHA)).continuousAt
    have hev : ∀ᶠ u in 𝓝 z, (g z).im / 2 < (g u).im := hgc.eventually (eventually_gt_nhds (half_lt_self hgz))
    obtain ⟨_, hu, w, hw, rfl⟩ := mem_closure_iff_nhds.1 (mem_iInter.1 hz n) _ hev
    have h1 : (g z).im / 2 < (g (f w)).im := hu
    rw [hgf w (hSH n hw)] at h1
    have h2 : w.im < 1 / (n + 1) := hw.1.2
    linarith
  have hbd : ∀ z ∈ closure (H \ A), z ∉ H \ A → ‖z‖ ≤ C + 1 → z ∈ N := by
    intro z hz hzn hzC
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hz
    have hwb : ∀ k, g (u k) ∈ closedBall (g (u k) - u k + u k) 0 := fun k => by simp
    have hub : Bornology.IsBounded (range u) := isBounded_range_of_tendsto u hlim
    obtain ⟨B, hB⟩ := hub.exists_norm_le
    have hgb : ∀ k, g (u k) ∈ closedBall (0 : ℂ) (B + M) := fun k => by
      rw [mem_closedBall_zero_iff]
      have h1 := hM _ (hu k)
      have h2 := norm_sub_norm_le (g (u k)) (u k)
      linarith [hB _ (mem_range_self k)]
    obtain ⟨w, -, φ, hφ, hw⟩ := tendsto_subseq_of_bounded isBounded_closedBall hgb
    have hlim' : Tendsto (u ∘ φ) atTop (𝓝 z) := hlim.comp hφ.tendsto_atTop
    have hwim : 0 ≤ w.im :=
      ge_of_tendsto' ((continuous_im.tendsto w).comp hw) fun k =>
        le_of_lt (show (0 : ℝ) < (g (u (φ k))).im from hg.1.2.mapsTo (hu _))
    have hw0 : w.im = 0 := by
      refine le_antisymm (le_of_not_gt fun hwp => hzn ?_) hwim
      have h1 : Tendsto (fun k => f (g (u (φ k)))) atTop (𝓝 (f w)) := (hfc w hwp).tendsto.comp hw
      have h2 : Tendsto (u ∘ φ) atTop (𝓝 (f w)) := h1.congr fun k => hfg _ (hu _)
      rw [tendsto_nhds_unique hlim' h2]
      exact hfm w hwp
    refine mem_iInter.2 fun n => ?_
    refine mem_closure_of_tendsto hlim' ?_
    have h1 : ∀ᶠ k in atTop, (g (u (φ k))).im < 1 / (n + 1) := by
      have h : Tendsto (fun k => (g (u (φ k))).im) atTop (𝓝 w.im) := (continuous_im.tendsto w).comp hw
      rw [hw0] at h
      exact h.eventually (eventually_lt_nhds (by positivity))
    have h2 : ∀ᶠ k in atTop, ‖u (φ k)‖ < C + 2 :=
      hlim'.norm.eventually (eventually_lt_nhds (by linarith))
    filter_upwards [h1, h2] with k hk1 hk2
    have hgH : g (u (φ k)) ∈ H := hg.1.2.mapsTo (hu _)
    refine ⟨g (u (φ k)), ⟨⟨hgH, hk1⟩, ?_⟩, hfg _ (hu _)⟩
    rw [mem_ball_zero_iff]
    have h3 := hM _ (hu (φ k))
    have h4 := norm_sub_norm_le (g (u (φ k))) (u (φ k))
    linarith
  -- the trace on the line is an interval
  set T : Set ℝ := {x : ℝ | (x : ℂ) ∈ closure A} with hT
  have hTc : IsCompact T := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_closure.preimage continuous_ofReal) ?_
    refine (isBounded_closedBall (x := (0 : ℝ)) (r := C)).subset fun x hx => ?_
    have := hC _ (show (x : ℂ) ∈ closure A from hx)
    simpa using this
  have hT0 : (0 : ℝ) ∈ T := by simpa [hT] using h0
  set xm := sInf T with hxm
  set xp := sSup T with hxp
  have hxmT : xm ∈ T := hTc.sInf_mem ⟨0, hT0⟩
  have hxpT : xp ∈ T := hTc.sSup_mem ⟨0, hT0⟩
  have hxm0 : xm ≤ 0 := csInf_le hTc.bddBelow hT0
  have hxp0 : 0 ≤ xp := le_csSup hTc.bddAbove hT0
  have hTI : ∀ x, x ∈ T ↔ x ∈ Icc xm xp := fun x => by
    refine ⟨fun h => ⟨csInf_le hTc.bddBelow h, le_csSup hTc.bddAbove h⟩, fun h => ?_⟩
    rcases le_total x 0 with hx | hx
    · exact hstar xm x (mem_uIcc.2 (Or.inr ⟨h.1, hx⟩)) hxmT
    · exact hstar xp x (mem_uIcc.2 (Or.inl ⟨hx, h.2⟩)) hxpT
  set cl : ℝ → ℝ := fun x => max xm (min xp x) with hcl
  have hclI : ∀ x, cl x ∈ Icc xm xp := fun x =>
    ⟨le_max_left _ _, max_le (hxm0.trans hxp0) (min_le_left _ _)⟩
  have hclid : ∀ x ∈ Icc xm xp, cl x = x := fun x hx => by
    simp only [hcl, min_eq_right hx.2, max_eq_right hx.1]
  have hofre : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z h => Complex.ext rfl (by simp [h])
  set r : ℂ → ℂ := fun z => if z.im = 0 then (cl z.re : ℂ) else z with hr
  have hrA : ∀ z ∈ closure A, r z = z := fun z hz => by
    by_cases h : z.im = 0
    · have h1 : z.re ∈ T := by rw [hT, mem_setOf_eq, ← hofre z h]; exact hz
      simp only [hr, if_pos h, hclid _ ((hTI _).1 h1)]
      exact (hofre z h).symm
    · exact if_neg h
  have hrc : ContinuousOn r N := by
    have hNc : IsClosed N := isClosed_iInter fun n => isClosed_closure
    have h1 : ContinuousOn r (N ∩ closure A) := continuousOn_id.congr fun z hz => hrA z hz.2
    have h2 : ContinuousOn r (N ∩ {z | z.im = 0}) := by
      have : Continuous fun z : ℂ => ((cl z.re : ℝ) : ℂ) := by
        simp only [hcl]
        fun_prop
      exact this.continuousOn.congr fun z hz => if_pos hz.2
    refine (h1.union_of_isClosed h2 (hNc.inter isClosed_closure)
      (hNc.inter (isClosed_eq continuous_im continuous_const))).mono fun z hz => ?_
    by_cases h : z.im = 0
    · exact Or.inr ⟨hz, h⟩
    · exact Or.inl ⟨hz, hNA z hz h⟩
  set Q : Set ℂ := r '' N ∪ ((↑) : ℝ → ℂ) '' Icc xm xp with hQ
  have hQA : Q ⊆ closure A := by
    rintro z (⟨u, hu, rfl⟩ | ⟨x, hx, rfl⟩)
    · by_cases h : u.im = 0
      · simp only [hr, if_pos h]
        exact (hTI _).2 (hclI _)
      · rw [hrA u (hNA u hu h)]
        exact hNA u hu h
    · exact (hTI _).2 hx
  set p : ℂ := ((C + 1 : ℝ) : ℂ) with hp
  have hpN : p ∈ N := by
    refine hbd p ?_ (fun h => ?_) ?_
    · have hlim : Tendsto (fun k : ℕ => p + ((1 / (k + 1) : ℝ) : ℂ) * I) atTop (𝓝 p) := by
        have h := ((continuous_ofReal.tendsto (0 : ℝ)).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const I
        rw [ofReal_zero, zero_mul] at h
        simpa using h.const_add p
      refine mem_closure_of_tendsto hlim (Eventually.of_forall fun k => ⟨?_, fun h => ?_⟩)
      · show 0 < (p + ((1 / (k + 1) : ℝ) : ℂ) * I).im
        rw [add_im, im_ofReal_mul, I_im, mul_one, hp, ofReal_im, zero_add]
        positivity
      · have h1 := hC _ (subset_closure h)
        have h2 := re_le_norm (p + ((1 / (k + 1) : ℝ) : ℂ) * I)
        rw [add_re, re_ofReal_mul, I_re, mul_zero, add_zero, hp, ofReal_re] at h2
        linarith
    · have : (0 : ℝ) < p.im := h.1
      simp [hp] at this
    · rw [hp, norm_real, Real.norm_of_nonneg (by linarith)]
  have hQc : IsPreconnected Q := by
    refine IsPreconnected.union (r p) (mem_image_of_mem r hpN) ?_ (hNp.image r hrc)
      (isPreconnected_Icc.image _ continuous_ofReal.continuousOn)
    have hpim : p.im = 0 := by simp [hp]
    simp only [hr, if_pos hpim]
    exact mem_image_of_mem _ (hclI _)
  have hfr : ∀ z ∈ closure A, z ∈ closure (closure A)ᶜ → z ∈ Q := by
    intro z hz hzc
    by_cases h : z.im = 0
    · have h1 : z.re ∈ T := by rw [hT, mem_setOf_eq, ← hofre z h]; exact hz
      exact Or.inr ⟨z.re, (hTI _).1 h1, (hofre z h).symm⟩
    have hzH : z ∈ H := lt_of_le_of_ne
      (closure_minimal (fun w hw => le_of_lt (show (0 : ℝ) < w.im from hAH hw))
        (isClosed_le continuous_const continuous_im) hz) (Ne.symm h)
    refine Or.inl ⟨z, hbd z ?_ (fun h' => ?_) ((hC z hz).trans (by linarith)), hrA z hz⟩
    · refine mem_closure_iff.2 fun o ho hzo => ?_
      obtain ⟨u, ⟨huo, huH⟩, huA⟩ := mem_closure_iff.1 hzc _ (ho.inter hHo) ⟨hzo, hzH⟩
      exact ⟨u, huo, huH, fun h' => huA (subset_closure h')⟩
    · obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.1 hz _ hHA h'
      exact hu1.2 hu2
  refine ⟨⟨0, h0⟩, isPreconnected_of_forall (r p) fun z hz => ?_⟩
  have hrpQ : r p ∈ Q := Or.inl (mem_image_of_mem r hpN)
  set σ : ℝ → ℂ := fun t => (z.re : ℂ) + ((t * z.im : ℝ) : ℂ) * I with hσ
  have hσc : Continuous σ := by simp only [hσ]; fun_prop
  have hσ1 : σ 1 = z := by simp only [hσ, one_mul]; exact re_add_im z
  -- a piece of the vertical segment joins `z` to `Q` inside the closure
  have key : ∃ s ∈ Icc (0 : ℝ) 1, σ s ∈ Q ∧ σ '' Icc s 1 ⊆ closure A := by
    set B : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ σ t ∉ closure A} with hB
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · have hall : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ closure A := fun t ht => by
        by_contra h
        exact (show t ∉ B by rw [hBe]; exact notMem_empty t) ⟨ht, h⟩
      refine ⟨0, left_mem_Icc.2 zero_le_one, ?_, image_subset_iff.2 hall⟩
      have h1 : σ 0 = (z.re : ℂ) := by simp [hσ]
      have h2 : z.re ∈ T := by
        rw [hT, mem_setOf_eq, ← h1]; exact hall 0 (left_mem_Icc.2 zero_le_one)
      rw [h1]
      exact Or.inr ⟨z.re, (hTI _).1 h2, rfl⟩
    have hBb : BddAbove B := ⟨1, fun t ht => ht.1.2⟩
    set s := sSup B with hs
    have hs1 : s ≤ 1 := csSup_le hBne fun t ht => ht.1.2
    have hs0 : 0 ≤ s := by
      obtain ⟨t, ht⟩ := hBne
      exact ht.1.1.trans (le_csSup hBb ht)
    have hgt : ∀ t, s < t → t ≤ 1 → σ t ∈ closure A := fun t hst ht1 => by
      by_contra h
      exact not_le.2 hst (le_csSup hBb ⟨⟨hs0.trans hst.le, ht1⟩, h⟩)
    have hsA : σ s ∈ closure A := by
      rcases hs1.eq_or_lt with h | h
      · rw [h, hσ1]; exact hz
      have : σ s ∈ closure (σ '' Ioc s 1) :=
        image_closure_subset_closure_image hσc (mem_image_of_mem σ (by
          rw [closure_Ioc h.ne]; exact left_mem_Icc.2 hs1))
      refine closure_minimal ?_ isClosed_closure this
      rintro _ ⟨t, ht, rfl⟩
      exact hgt t ht.1 ht.2
    have hsc : σ s ∈ closure (closure A)ᶜ := by
      have : σ s ∈ closure (σ '' B) :=
        image_closure_subset_closure_image hσc (mem_image_of_mem σ (csSup_mem_closure hBne hBb))
      exact closure_mono (image_subset_iff.2 fun t ht => ht.2) this
    refine ⟨s, ⟨hs0, hs1⟩, hfr _ hsA hsc, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; exact hsA
    · exact hgt t h ht.2
  obtain ⟨s, hs, hsQ, hsA⟩ := key
  refine ⟨Q ∪ σ '' Icc s 1, union_subset hQA hsA, Or.inl hrpQ, Or.inr ⟨1, right_mem_Icc.2 hs.2, hσ1⟩, ?_⟩
  exact hQc.union (σ s) hsQ (mem_image_of_mem σ (left_mem_Icc.2 hs.2))
    (isPreconnected_Icc.image _ hσc.continuousOn)

/-- Reflection of the real flow. -/
lemma isForwardSol_neg {W : ℝ → ℝ} {x T : ℝ} {v : ℝ → ℂ} (hv : IsForwardSol W (x : ℂ) T v) :
    IsForwardSol (fun s => -W s) ((-x : ℝ) : ℂ) T (fun s => -v s) := by
  refine ⟨hv.1.neg, fun s hs => ⟨neg_ne_zero.2 (hv.2 s hs).1, ?_⟩⟩
  have h := (hv.2 s hs).2
  simp only [div_neg, intervalIntegral.integral_neg, ofReal_neg]
  rw [h]
  ring

/-- A real point to the right of one which is not swallowed is not swallowed. -/
lemma sol_of_le {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t x y : ℝ} (ht : 0 ≤ t) (hy : 0 < y)
    (hyx : y ≤ x) {v : ℝ → ℂ} (hv : IsForwardSol W (y : ℂ) t v) : ∃ u, IsForwardSol W (x : ℂ) t u := by
  have h1 := InteractingSLE.Sec7.Lemma76E.alive_of_isForwardSol hW ht (by rwa [hW0]) hv
  obtain ⟨X, hX⟩ := InteractingSLE.Theorem14.GW2Nu.alive_of_le_point hW ht h1 hyx
  exact ⟨_, InteractingSLE.Certify2426.isForwardSol_ofReal_of_isPosSol hX⟩

/-- 22.G1 for the Loewner chain. -/
theorem loewner_hull {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 < t) :
    IsHPHull (fwdHull W t) ∧ IsConnected (closure (fwdHull W t)) ∧ (0 : ℂ) ∈ closure (fwdHull W t) ∧
      IsMapOut (fwdHull W t) (fun z => fwdMap W t z + W t) ∧
      ∀ x : ℝ, x ≠ 0 → ENNReal.ofReal t < swallowTime W (x : ℂ) →
        (x : ℂ) ∉ closure (fwdHull W t) ∧
          ∀ G : ℂ → ℂ, EqOn G (fun z => fwdMap W t z + W t) (H \ fwdHull W t) → ContinuousAt G (x : ℂ) →
            G (x : ℂ) = fwdMap W t (x : ℂ) + W t := by
  have hA := InteractingSLE.isHPHull_fwdHull hW ht.le
  have hg := InteractingSLE.ZhanGT4.isMapOut_fwdMap_gen hW ht.le
  have h0 : (0 : ℂ) ∈ closure (fwdHull W t) := by
    have := InteractingSLE.Theorem14.GW2TipSystem.RootI30.initial_mem_closure_fwdHull hW ht
    rwa [hW0, ofReal_zero] at this
  have hoff : ∀ y : ℝ, y ≠ 0 → (y : ℂ) ∉ closure (fwdHull W t) → ∃ v, IsForwardSol W (y : ℂ) t v :=
    fun y hy h => InteractingSLE.RLC.G8Det.alive_of_notMem_closure hW (by rwa [hW0]) ht.le h
  have hstar : ∀ x y : ℝ, y ∈ uIcc 0 x → (x : ℂ) ∈ closure (fwdHull W t) →
      (y : ℂ) ∈ closure (fwdHull W t) := by
    intro x y hy hx
    rcases eq_or_ne y 0 with rfl | hy0
    · simpa using h0
    by_contra h
    obtain ⟨v, hv⟩ := hoff y hy0 h
    refine absurd hx (InteractingSLE.RealContact.Term.notMem_closure_fwdHull_of_alive hW ht.le ?_)
    rcases mem_uIcc.1 hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact sol_of_le hW hW0 ht.le (lt_of_le_of_ne h1 hy0.symm) h2 hv
    · obtain ⟨u, hu⟩ := sol_of_le (W := fun s => -W s) hW.neg (by simp [hW0]) ht.le
        (neg_pos.2 (lt_of_le_of_ne h2 hy0)) (neg_le_neg h1) (isForwardSol_neg hv)
      have h3 := isForwardSol_neg hu
      simp only [neg_neg] at h3
      exact ⟨_, h3⟩
  refine ⟨hA, isConnected_closure_of_star hA hg h0 hstar, h0, hg, fun x _ hlt => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, IsForwardSol W (x : ℂ) t u := by
    obtain ⟨_, ⟨T, ⟨-, u, hu⟩, rfl⟩, hT⟩ := lt_sSup_iff.1 hlt
    exact ⟨u, InteractingSLE.Aux25.isForwardSol_mono hu (ENNReal.ofReal_lt_ofReal_iff'.1 hT).1.le⟩
  have hx := InteractingSLE.RealContact.Term.notMem_closure_fwdHull_of_alive hW ht.le ⟨u, hu⟩
  refine ⟨hx, fun G hG hGc => ?_⟩
  have hne : (𝓝[H] (x : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    show (x : ℂ) ∈ closure {w : ℂ | 0 < w.im}
    rw [Complex.closure_setOfPred_lt_im]
    exact (ofReal_im x).ge
  have h1 : Tendsto G (𝓝[H] (x : ℂ)) (𝓝 (G x)) := hGc.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto G (𝓝[H] (x : ℂ)) (𝓝 (fwdMap W t x + W t)) := by
    have h3 : ContinuousAt (fun z => fwdMap W t z + (W t : ℂ)) x :=
      (InteractingSLE.RealContact.Term.continuousAt_fwdMap_of_alive hW ht.le hu).add continuousAt_const
    refine (h3.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hx)] with w hwH hw
    exact (hG ⟨hwH, fun h => hw (subset_closure h)⟩).symm
  exact tendsto_nhds_unique h1 h2

end MoT.Pf.S22_G1l
