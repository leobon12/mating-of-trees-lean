import MoT.Pf.S18_N5Ra
import MoT.Pf.S18_N5Rb

/-!
# 18.N18.5: from claim R to the reference statement

`GateNullChart γ` from `LineLengthNull γ`, with three clauses of Section 3 taken as named premises.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT MoT.Sfc MoT.Anc

namespace MoT.Pf.S18_N5

/-- The chart of the line at a point of `J` at which `F` reads the line `Γ`. -/
lemma local_chart {Γ : ℝ → ℂ} (hΓc : ContinuousOn Γ (Ico 0 1)) (hΓi : InjOn Γ (Ico 0 1)) {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) (hpast : MapsTo Γ (Ioc 0 q) (points hWin)) {f : ℂ → ℂ}
    (hfd : DifferentiableOn ℂ f (points hWin)) (hfi : InjOn f (points hWin))
    (hfim : f '' points hWin = points hWin \ Γ '' Ioc 0 q)
    (hfc : ContinuousOn f {z | 0 ≤ z.im})
    (htop : Tendsto f (cocompact ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cocompact ℂ))
    (hfib : ∀ w : ℂ, {y : ℝ | f y = w}.Finite)
    {V : Window} {ψ F : ℂ → ℂ} (hψd : DifferentiableOn ℂ ψ (points V)) (hψi : InjOn ψ (points V))
    {J : Set ℝ} {u : ℝ → ℝ} (hFd : DifferentiableOn ℂ F (points hWin)) (hFi : InjOn F (points hWin))
    (hFc : ContinuousOn F (points hWin ∪ onLine J)) (hJ : IsOpen J) (huc : ContinuousOn u J)
    (hui : InjOn u J) (huI : MapsTo u J (Ioo 0 1))
    (hF : ∀ x ∈ J, Γ (u x) ∈ points V ∧ F x = ψ (Γ (u x)))
    {x : ℝ} (hx : x ∈ J) (hxq : u x < q)
    (hnc : ∃ N ∈ 𝓝 (x : ℂ), ∃ I ∈ 𝓝 (u x), ∀ z ∈ N ∩ points hWin, F z ∉ ψ '' (Γ '' I ∩ points V))
    {O : Set ℂ} (hO : IsOpen O) (hxO : Γ (u x) ∈ O) (hOV : O ⊆ points V) :
    ∃ (N : ℂ → ℂ) (g : ℝ → ℝ) (a b : ℚ), (0 : ℝ) < b ∧ DifferentiableOn ℂ N (points hWin) ∧
      InjOn N (points hWin) ∧ MapsTo N (points hWin) (points hWin) ∧
      (∀ y ∈ seg, g y ∈ J ∧ Tendsto N (𝓝[points hWin] (y : ℂ)) (𝓝 (g y : ℂ))) ∧
      (∀ w ∈ points hWin, f (diskChart a b w) ∈ O ∧ F (N w) = ψ (f (diskChart a b w))) ∧
      ∀ᶠ x' in 𝓝 x, ∃ y ∈ seg, g y = x' ∧ f (diskChart a b y) = Γ (u x') := by
  have hHo : IsOpen (points hWin) := hWin.isOpen
  set s := u x with hs
  have hsI : s ∈ Ioo (0 : ℝ) 1 := huI hx
  have hsH : Γ s ∈ points hWin := hpast ⟨hsI.1, hxq.le⟩
  have hcl : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  -- the inverse of `ψ` near `Γ s`
  set O' := O ∩ points hWin with hO'
  have hO'o : IsOpen O' := hO.inter hHo
  have hO'V : O' ⊆ points V := inter_subset_left.trans hOV
  set ψi := Function.invFunOn ψ (points V) with hψidef
  have hψl : ∀ z ∈ points V, ψi (ψ z) = z := fun z hz => hψi.leftInvOn_invFunOn hz
  have hWo : IsOpen (ψ '' O') := isOpen_image_of_injOn hO'o (hψd.mono hO'V) (hψi.mono hO'V)
  have hψid : DifferentiableOn ℂ ψi (ψ '' O') :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv hO'o (hψd.mono hO'V) (hψi.mono hO'V)
      fun z hz => hψl z (hO'V hz)
  have hψiO : ∀ w ∈ ψ '' O', ψi w ∈ O' ∧ ψ (ψi w) = w := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hψl z (hO'V hz)]
    exact ⟨hz, rfl⟩
  set G : ℂ → ℂ := fun z => ψi (F z) with hG
  have hxW : F x ∈ ψ '' O' := ⟨Γ s, ⟨hxO, hsH⟩, (hF x hx).2.symm⟩
  have hGx : G x = Γ s := by
    show ψi (F x) = Γ s
    rw [(hF x hx).2, hψl _ (hF x hx).1]
  -- the neighbourhood of `x`
  obtain ⟨N₁, hN₁, I, hI, hI'⟩ := hnc
  obtain ⟨I₁, hI₁I, hI₁o, hsI₁⟩ := mem_nhds_iff.1 hI
  set K1 : Set ℂ := Γ '' (Icc 0 q \ I₁) with hK1
  have hIccq : Icc (0 : ℝ) q ⊆ Ico 0 1 := fun t ht => ⟨ht.1, ht.2.trans_lt hq.2⟩
  have hK1c : IsCompact K1 :=
    (isCompact_Icc.diff hI₁o).image_of_continuousOn (hΓc.mono (sdiff_subset.trans hIccq))
  have hsK1 : Γ s ∉ K1 := by
    rintro ⟨t, ht, e⟩
    have : t = s := hΓi (hIccq ht.1) ⟨hsI.1.le, hsI.2⟩ e
    exact ht.2 (this ▸ hsI₁)
  set D := points hWin ∪ onLine J with hD
  have hxD : (x : ℂ) ∈ D := Or.inr ⟨x, hx, rfl⟩
  have hFx : ContinuousWithinAt F D x := hFc x hxD
  have h1 : ∀ᶠ z in 𝓝[D] (x : ℂ), F z ∈ ψ '' O' := hFx (hWo.mem_nhds hxW)
  have hGc : ContinuousWithinAt G D x := by
    have h2 : ContinuousAt ψi (F x) := (hψid.differentiableAt (hWo.mem_nhds hxW)).continuousAt
    exact h2.comp_continuousWithinAt hFx
  have h3 : ∀ᶠ z in 𝓝[D] (x : ℂ), G z ∉ K1 := by
    refine hGc (hK1c.isClosed.isOpen_compl.mem_nhds ?_)
    rw [hGx]
    exact hsK1
  have h4 : ∀ᶠ z in 𝓝 (x : ℂ), z.re ∈ J ∧ u z.re < q := by
    have h5 : ∀ᶠ t in 𝓝 x, t ∈ J ∧ u t < q :=
      (show ∀ᶠ t in 𝓝 x, t ∈ J from hJ.mem_nhds hx).and ((huc.continuousAt (hJ.mem_nhds hx)).eventually_lt_const hxq)
    have h6 : Tendsto Complex.re (𝓝 (x : ℂ)) (𝓝 x) := by
      simpa using Complex.continuous_re.tendsto (x : ℂ)
    exact h6.eventually h5
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ z ∈ Metric.ball (x : ℂ) δ, 0 ≤ z.im →
      z ∈ D ∧ F z ∈ ψ '' O' ∧ (0 < z.im → G z ∉ Γ '' Ioc 0 q) ∧ (z.im = 0 → z.re ∈ J ∧ u z.re < q) := by
    rw [eventually_nhdsWithin_iff] at h1 h3
    have h7 := ((h1.and h3).and h4).and (show ∀ᶠ z in 𝓝 (x : ℂ), z ∈ N₁ from hN₁)
    obtain ⟨δ, hδ, h8⟩ := Metric.eventually_nhds_iff_ball.1 h7
    refine ⟨δ, hδ, fun z hz hzi => ?_⟩
    obtain ⟨⟨⟨e1, e3⟩, e4⟩, e5⟩ := h8 z hz
    have hzD : z ∈ D := by
      rcases hzi.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨z.re, e4.1, Complex.ext (by simp) (by simpa using h)⟩
    refine ⟨hzD, e1 hzD, fun hzp => ?_, fun _ => e4⟩
    rintro ⟨t, ht, e⟩
    by_cases htI : t ∈ I₁
    · refine hI' z ⟨e5, hzp⟩ ⟨G z, ⟨⟨t, hI₁I htI, e⟩, hO'V (hψiO _ (e1 hzD)).1⟩, (hψiO _ (e1 hzD)).2⟩
    · exact e3 hzD ⟨t, ⟨⟨ht.1.le, ht.2⟩, htI⟩, e⟩
  set B := points hWin ∩ Metric.ball (x : ℂ) δ with hB
  have hBo : IsOpen B := hHo.inter Metric.isOpen_ball
  have hBD : B ⊆ D := inter_subset_left.trans subset_union_left
  have hBW : ∀ z ∈ B, F z ∈ ψ '' O' := fun z hz => (hball z hz.2 ((show (0 : ℝ) ≤ z.im from le_of_lt hz.1))).2.1
  have hGim : ∀ z ∈ B, G z ∈ f '' points hWin := by
    intro z hz
    rw [hfim]
    exact ⟨(hψiO _ (hBW z hz)).1.2, (hball z hz.2 ((show (0 : ℝ) ≤ z.im from le_of_lt hz.1))).2.2.1 hz.1⟩
  have hGd : DifferentiableOn ℂ G B := hψid.comp (hFd.mono inter_subset_left) hBW
  have hGi : InjOn G B := by
    intro z hz w hw e
    refine hFi hz.1 hw.1 ?_
    rw [← (hψiO _ (hBW z hz)).2, ← (hψiO _ (hBW w hw)).2]
    exact congrArg ψ e
  -- the map `M`
  set fi := Function.invFunOn f (points hWin) with hfidef
  have hfid : DifferentiableOn ℂ fi (f '' points hWin) :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv hHo hfd hfi fun z hz => hfi.leftInvOn_invFunOn hz
  set M : ℂ → ℂ := fun z => fi (G z) with hM
  have hfM : ∀ z ∈ B, f (M z) = G z := fun z hz => Function.invFunOn_eq (hGim z hz)
  have hMm : MapsTo M B (points hWin) := fun z hz => Function.invFunOn_mem (hGim z hz)
  have hMd : DifferentiableOn ℂ M B := hfid.comp hGd hGim
  have hMi : InjOn M B := fun z hz w hw e => hGi hz hw (by rw [← hfM z hz, ← hfM w hw, e])
  have hGreal : ∀ x' : ℝ, (x' : ℂ) ∈ Metric.ball (x : ℂ) δ → G x' = Γ (u x') ∧ x' ∈ J ∧ u x' < q ∧
      0 < u x' := by
    intro x' hx'
    obtain ⟨-, hW', -, h0⟩ := hball x' hx' (by simp)
    have h0' := h0 (by simp)
    rw [Complex.ofReal_re] at h0'
    refine ⟨?_, h0'.1, h0'.2, (huI h0'.1).1⟩
    show ψi (F x') = Γ (u x')
    rw [(hF x' h0'.1).2, hψl _ (hF x' h0'.1).1]
  have hlim : ∀ x' : ℝ, (x' : ℂ) ∈ Metric.ball (x : ℂ) δ →
      ∃ y : ℝ, f y = Γ (u x') ∧ Tendsto M (𝓝[points hWin] (x' : ℂ)) (𝓝 (y : ℂ)) := by
    intro x' hx'
    obtain ⟨hGx', hx'J, hx'q, hx'0⟩ := hGreal x' hx'
    have hxD' : (x' : ℂ) ∈ D := Or.inr ⟨x', hx'J, rfl⟩
    refine tendsto_of_chart (G := G) (x := x) (δ := δ) hfc htop (hfib _) ?_ hMm hMd.continuousOn hx' hfM ?_
    · rw [hfim]
      exact fun h => h.2 ⟨u x', ⟨hx'0, hx'q.le⟩, rfl⟩
    have hW' : F x' ∈ ψ '' O' := (hball x' hx' (by simp)).2.1
    have h2 : ContinuousAt ψi (F x') := (hψid.differentiableAt (hWo.mem_nhds hW')).continuousAt
    have h5 : Tendsto G (𝓝[points hWin] (x' : ℂ)) (𝓝 (G x')) :=
      (h2.comp_continuousWithinAt ((hFc x' hxD').mono subset_union_left)).tendsto
    rwa [hGx'] at h5
  -- the extension to the diameter
  set K := Metric.ball (x : ℂ) δ ∩ {z : ℂ | 0 ≤ z.im} with hK
  set Mb := extendFrom B M with hMb
  have hKcl : K ⊆ closure B := by
    intro z hz
    rw [hB, inter_comm]
    refine Metric.isOpen_ball.inter_closure ⟨hz.1, ?_⟩
    show z ∈ closure {y : ℂ | 0 < y.im}
    rw [Complex.closure_setOfPred_lt_im]
    exact hz.2
  have hnB : ∀ z ∈ Metric.ball (x : ℂ) δ, 𝓝[B] z = 𝓝[points hWin] z := fun z hz =>
    nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hz))
  have hreal : ∀ z : ℂ, z.im = 0 → ((z.re : ℝ) : ℂ) = z := fun z h =>
    Complex.ext (by simp) (by simp [h])
  have hex : ∀ z ∈ K, ∃ y, Tendsto M (𝓝[B] z) (𝓝 y) := by
    intro z hz
    rcases (show (0 : ℝ) ≤ z.im from hz.2).lt_or_eq with h | h
    · exact ⟨M z, hMd.continuousOn z ⟨h, hz.1⟩⟩
    · have e := hreal z h.symm
      obtain ⟨y, -, hy⟩ := hlim z.re (e ▸ hz.1)
      rw [e] at hy
      exact ⟨y, hnB z hz.1 ▸ hy⟩
  have hMbc : ContinuousOn Mb K := continuousOn_extendFrom hKcl hex
  have hMbB : ∀ z ∈ B, Mb z = M z := fun z hz =>
    extendFrom_eq (subset_closure hz) (hMd.continuousOn z hz)
  have hMbR : ∀ x' : ℝ, (x' : ℂ) ∈ Metric.ball (x : ℂ) δ → (Mb x').im = 0 ∧ f (Mb x') = Γ (u x') := by
    intro x' hx'
    obtain ⟨y, hy, hT⟩ := hlim x' hx'
    have e : Mb x' = (y : ℂ) := extendFrom_eq (hKcl ⟨hx', by simp⟩) (by rw [hnB _ hx']; exact hT)
    rw [e]
    exact ⟨Complex.ofReal_im y, hy⟩
  have hBK : B ⊆ K := fun z hz => ⟨hz.2, (show (0 : ℝ) ≤ z.im from le_of_lt hz.1)⟩
  have hcase : ∀ z ∈ K, z ∈ B ∨ (((z.re : ℝ) : ℂ) = z ∧ ((z.re : ℝ) : ℂ) ∈ Metric.ball (x : ℂ) δ) := by
    intro z hz
    rcases (show (0 : ℝ) ≤ z.im from hz.2).lt_or_eq with h | h
    · exact Or.inl ⟨h, hz.1⟩
    · have e := hreal z h.symm
      exact Or.inr ⟨e, e.symm ▸ hz.1⟩
  have hMbim : ∀ z ∈ K, (z ∈ B → 0 < (Mb z).im) ∧ (z.im = 0 → (Mb z).im = 0) := by
    intro z hz
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hMbB z h]
      exact hMm h
    · have e := hreal z h
      have := (hMbR z.re (e.symm ▸ hz.1)).1
      rwa [e] at this
  have hMbi : InjOn Mb K := by
    intro z hz w hw e
    rcases hcase z hz with h | ⟨hz1, hz2⟩ <;> rcases hcase w hw with h' | ⟨hw1, hw2⟩
    · exact hMi h h' (by rw [← hMbB z h, ← hMbB w h', e])
    · have h5 := (hMbim z hz).1 h
      rw [e, ← hw1, (hMbR w.re hw2).1] at h5
      exact absurd h5 (lt_irrefl _)
    · have h5 := (hMbim w hw).1 h'
      rw [← e, ← hz1, (hMbR z.re hz2).1] at h5
      exact absurd h5 (lt_irrefl _)
    · have h5 := (hMbR z.re hz2).2
      have h6 := (hMbR w.re hw2).2
      rw [hz1] at h5
      rw [hw1] at h6
      rw [e, h6] at h5
      obtain ⟨-, hzJ, hzq, hz0⟩ := hGreal z.re hz2
      obtain ⟨-, hwJ, hwq, hw0⟩ := hGreal w.re hw2
      have h7 := hΓi ⟨hw0.le, hwq.trans hq.2⟩ ⟨hz0.le, hzq.trans hq.2⟩ h5
      rw [← hz1, ← hw1, hui hzJ hwJ h7.symm]
  -- a half disk in the image
  set δ₁ := δ / 2 with hδ₁
  have hδ₁0 : 0 < δ₁ := half_pos hδ
  set Kc := Metric.closedBall (x : ℂ) δ₁ ∩ {z : ℂ | 0 ≤ z.im} with hKc
  have hKcc : IsCompact Kc := (isCompact_closedBall _ _).inter_right hcl
  have hcb : Metric.closedBall (x : ℂ) δ₁ ⊆ Metric.ball (x : ℂ) δ :=
    Metric.closedBall_subset_ball (half_lt_self hδ)
  have hKcK : Kc ⊆ K := inter_subset_inter_left _ hcb
  set X := Mb x with hX
  have hxK : (x : ℂ) ∈ K := ⟨Metric.mem_ball_self hδ, by simp⟩
  have hXim : X.im = 0 := (hMbR x (Metric.mem_ball_self hδ)).1
  set R := Metric.sphere (x : ℂ) δ₁ ∩ {z : ℂ | 0 ≤ z.im} with hR
  have hRKc : R ⊆ Kc := inter_subset_inter_left _ Metric.sphere_subset_closedBall
  have hRc : IsCompact (Mb '' R) :=
    ((isCompact_sphere _ _).inter_right hcl).image_of_continuousOn (hMbc.mono (hRKc.trans hKcK))
  have hXR : X ∉ Mb '' R := by
    rintro ⟨z, hz, e⟩
    have := hMbi (hKcK (hRKc hz)) hxK e
    have h5 := hz.1
    rw [this, Metric.mem_sphere, dist_self] at h5
    exact hδ₁0.ne h5
  obtain ⟨d, hd, hdR⟩ := Metric.isOpen_iff.1 hRc.isClosed.isOpen_compl X hXR
  set B₁ := points hWin ∩ Metric.ball (x : ℂ) δ₁ with hB₁
  have hB₁B : B₁ ⊆ B := inter_subset_inter_right _ (Metric.ball_subset_ball (half_le_self hδ.le))
  have hB₁o : IsOpen B₁ := hHo.inter Metric.isOpen_ball
  have hB₁Kc : B₁ ⊆ Kc := fun z hz =>
    ⟨Metric.ball_subset_closedBall hz.2, (show (0 : ℝ) ≤ z.im from le_of_lt hz.1)⟩
  set W := M '' B₁ with hW
  have hWopen : IsOpen W := isOpen_image_of_injOn hB₁o (hMd.mono hB₁B) (hMi.mono hB₁B)
  have hWKc : closure W ⊆ Mb '' Kc := by
    refine closure_minimal ?_ (hKcc.image_of_continuousOn (hMbc.mono hKcK)).isClosed
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hB₁Kc hz, hMbB z (hB₁B hz)⟩
  have hsph : ∀ z ∈ Kc, Mb z ∈ Metric.ball X d → z ∈ Metric.ball (x : ℂ) δ₁ := by
    intro z hz h
    rcases (Metric.mem_closedBall.1 hz.1).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (mem_image_of_mem Mb (show z ∈ R from ⟨h', hz.2⟩)) (hdR h)
  set A := Metric.ball X d ∩ points hWin with hA
  have hAne : (A ∩ W).Nonempty := by
    have hne : (𝓝[B₁] (x : ℂ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      rw [hB₁, inter_comm]
      refine Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self hδ₁0, ?_⟩
      show (x : ℂ) ∈ closure {y : ℂ | 0 < y.im}
      rw [Complex.closure_setOfPred_lt_im]
      simp
    have h5 : Tendsto Mb (𝓝[B₁] (x : ℂ)) (𝓝 X) :=
      (hMbc x hxK).mono_left (nhdsWithin_mono _ (hB₁B.trans hBK))
    obtain ⟨z, hz1, hz2⟩ := ((h5.eventually (Metric.ball_mem_nhds X hd)).and self_mem_nhdsWithin).exists
    rw [hMbB z (hB₁B hz2)] at hz1
    exact ⟨M z, ⟨hz1, hMm (hB₁B hz2)⟩, mem_image_of_mem M hz2⟩
  have hAW : A ⊆ W := by
    have hAp : IsPreconnected A :=
      ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hsub : A ⊆ W ∪ (closure W)ᶜ := by
      intro a ha
      by_cases h : a ∈ closure W
      swap
      · exact Or.inr h
      left
      obtain ⟨z, hz, e⟩ := hWKc h
      have hzb := hsph z hz (e ▸ ha.1)
      have hzH : z ∈ points hWin := by
        refine lt_of_le_of_ne (show (0 : ℝ) ≤ z.im from hz.2) fun h0 => ?_
        have h5 := (hMbim z (hKcK hz)).2 h0.symm
        rw [e] at h5
        have h9 : 0 < a.im := ha.2
        rw [h5] at h9
        exact absurd h9 (lt_irrefl _)
      exact ⟨z, ⟨hzH, hzb⟩, by rw [← hMbB z (hB₁B ⟨hzH, hzb⟩), e]⟩
    exact hAp.subset_left_of_subset_union hWopen isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hsub hAne
  set Ko := Metric.ball (x : ℂ) δ₁ ∩ {z : ℂ | 0 ≤ z.im} with hKo
  have hKoK : Ko ⊆ K := inter_subset_inter_left _ (Metric.ball_subset_ball (half_le_self hδ.le))
  set Dd := Metric.ball X d ∩ {z : ℂ | 0 ≤ z.im} with hDd
  have hsur : ∀ a ∈ Dd, ∃ z ∈ Ko, Mb z = a := by
    intro a ha
    have hcl' : a ∈ closure A := by
      rw [hA]
      refine Metric.isOpen_ball.inter_closure ⟨ha.1, ?_⟩
      show a ∈ closure {y : ℂ | 0 < y.im}
      rw [Complex.closure_setOfPred_lt_im]
      exact ha.2
    obtain ⟨z, hz, e⟩ := hWKc (closure_mono hAW hcl')
    exact ⟨z, ⟨hsph z hz (e ▸ ha.1), hz.2⟩, e⟩
  -- the inverse
  set P := Function.invFunOn Mb Ko with hP
  have hPm : ∀ a ∈ Dd, P a ∈ Ko ∧ Mb (P a) = a := fun a ha =>
    ⟨Function.invFunOn_mem (hsur a ha), Function.invFunOn_eq (hsur a ha)⟩
  have hPl : ∀ z ∈ Ko, P (Mb z) = z := fun z hz => (hMbi.mono hKoK).leftInvOn_invFunOn hz
  have hPc : ContinuousOn P Dd := by
    intro a ha
    have hKoKc : Ko ⊆ Kc := inter_subset_inter_left _ Metric.ball_subset_closedBall
    refine hKcc.tendsto_nhds_of_unique_mapClusterPt ?_ fun z hz hc => ?_
    · exact eventually_nhdsWithin_of_forall fun b hb => hKoKc (hPm b hb).1
    have hne' : (𝓝[Dd] a ⊓ comap P (𝓝 z)).NeBot := by
      rw [inf_comm]
      exact neBot_inf_comap_iff_map'.2 hc
    set l' := 𝓝[Dd] a ⊓ comap P (𝓝 z) with hl'
    have hmem : ∀ᶠ b in l', b ∈ Dd := eventually_inf_principal.2 (by simp) |>.filter_mono inf_le_left
    have h1 : Tendsto P l' (𝓝[K] z) := tendsto_nhdsWithin_iff.2
      ⟨tendsto_comap.mono_left inf_le_right, hmem.mono fun b hb => hKoK (hPm b hb).1⟩
    have h2 : Tendsto (fun b => Mb (P b)) l' (𝓝 (Mb z)) := (hMbc z (hKcK hz)).tendsto.comp h1
    have h3 : Tendsto (fun b => Mb (P b)) l' (𝓝 a) := by
      have : Tendsto (fun b : ℂ => b) l' (𝓝 a) :=
        tendsto_id.mono_left (inf_le_left.trans nhdsWithin_le_nhds)
      exact this.congr' (hmem.mono fun b hb => (hPm b hb).2.symm)
    have h4 : Mb z = a := tendsto_nhds_unique h2 h3
    exact hMbi (hKcK hz) (hKoK (hPm a ha).1) (by rw [h4, (hPm a ha).2])
  have hPW : ∀ a ∈ A, P a ∈ B₁ ∧ M (P a) = a := by
    intro a ha
    obtain ⟨z, hz, e⟩ := hAW ha
    have h5 : Mb z = a := by rw [hMbB z (hB₁B hz), e]
    have h6 : P a = z := by
      rw [← h5]
      exact hPl z ⟨hz.2, (show (0 : ℝ) ≤ z.im from le_of_lt hz.1)⟩
    rw [h6]
    exact ⟨hz, e⟩
  have hPd : DifferentiableOn ℂ P W :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv hB₁o (hMd.mono hB₁B) (hMi.mono hB₁B) fun z hz => by
      rw [← hMbB z (hB₁B hz)]
      exact hPl z ⟨hz.2, (show (0 : ℝ) ≤ z.im from le_of_lt hz.1)⟩
  -- the rational half disk
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show X.re - d / 8 < X.re + d / 8 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show d / 8 < d / 4 by linarith)
  have hb0 : (0 : ℝ) < b := lt_trans (by positivity) hb1
  have hXe : ((X.re : ℝ) : ℂ) = X := hreal X hXim
  have haX : |(a : ℝ) - X.re| < d / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hmd : ∀ w ∈ halfDom, diskChart a b w ∈ Metric.ball X d := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm]
    have h5 := norm_diskChart_sub (a : ℝ) hb0 hw
    have h6 : ‖((a : ℝ) : ℂ) - X‖ < d / 8 := by
      rw [← hXe, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact haX
    have := norm_sub_le_norm_sub_add_norm_sub (diskChart a b w) ((a : ℝ) : ℂ) X
    linarith
  have hmA : MapsTo (diskChart a b) (points hWin) A := fun w hw =>
    ⟨hmd w (Or.inl hw), mapsTo_diskChart _ hb0 hw⟩
  have hmD : ∀ w ∈ halfDom, diskChart a b w ∈ Dd := by
    rintro w hw
    refine ⟨hmd w hw, ?_⟩
    rcases hw with hw | ⟨t, ht, rfl⟩
    · have h9 : 0 < (diskChart a b w).im := mapsTo_diskChart _ hb0 hw
      exact h9.le
    · exact (diskChart_real (a : ℝ) (b := b) ht).ge
  set N : ℂ → ℂ := fun w => P (diskChart a b w) with hN
  have hMN : ∀ w ∈ points hWin, N w ∈ B₁ ∧ M (N w) = diskChart a b w := fun w hw => hPW _ (hmA hw)
  have hNy : ∀ y ∈ seg, N y ∈ Ko ∧ Mb (N y) = diskChart a b y ∧ (((N y).re : ℝ) : ℂ) = N y := by
    intro y hy
    have h5 := hPm _ (hmD y (Or.inr ⟨y, hy, rfl⟩))
    refine ⟨h5.1, h5.2, hreal _ ?_⟩
    rcases (show (0 : ℝ) ≤ (N y).im from h5.1.2).lt_or_eq with h | h
    swap
    · exact h.symm
    have h6 : N y ∈ B := hB₁B ⟨h, h5.1.1⟩
    have h7 := (hMbim _ (hKoK h5.1)).1 h6
    rw [show Mb (N y) = diskChart a b y from h5.2, diskChart_real (a : ℝ) (b := b) hy] at h7
    exact absurd h7 (lt_irrefl _)
  refine ⟨N, fun y => (N y).re, a, b, hb0, ?_, ?_, fun w hw => (hMN w hw).1.1, ?_, ?_, ?_⟩
  · exact (hPd.mono hAW).comp (differentiableOn_diskChart (a : ℝ)) hmA
  · intro v hv w hw e
    refine injOn_diskChart (a : ℝ) hb0 hv hw ?_
    rw [← (hMN v hv).2, ← (hMN w hw).2, e]
  · intro y hy
    obtain ⟨h5, -, h7⟩ := hNy y hy
    have hyD : (y : ℂ) ∈ halfDom := Or.inr ⟨y, hy, rfl⟩
    refine ⟨(hGreal (N y).re (h7.symm ▸ (Metric.ball_subset_ball (half_le_self hδ.le) h5.1))).2.1, ?_⟩
    show Tendsto N (𝓝[points hWin] (y : ℂ)) (𝓝 (((N y).re : ℝ) : ℂ))
    rw [h7]
    have h8 : Tendsto (diskChart a b) (𝓝[points hWin] (y : ℂ)) (𝓝[Dd] (diskChart a b y)) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuousAt_diskChart (a : ℝ) hyD).continuousWithinAt,
        eventually_nhdsWithin_of_forall fun w hw => hmD w (Or.inl hw)⟩
    exact (hPc _ (hmD y hyD)).tendsto.comp h8
  · intro w hw
    obtain ⟨h5, h6⟩ := hMN w hw
    have h7 := hfM _ (hB₁B h5)
    rw [h6] at h7
    have h8 := hψiO _ (hBW _ (hB₁B h5))
    refine ⟨h7 ▸ h8.1.1, ?_⟩
    rw [h7]
    exact h8.2.symm
  · have h5 : ∀ᶠ x' : ℝ in 𝓝 x, (x' : ℂ) ∈ Metric.ball (x : ℂ) δ₁ :=
      Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ₁0)
    have h6 : ContinuousAt (fun x' : ℝ => (Mb x').re) x := by
      have h7 : ContinuousOn (fun x' : ℝ => Mb x') {x' : ℝ | (x' : ℂ) ∈ Metric.ball (x : ℂ) δ} :=
        hMbc.comp Complex.continuous_ofReal.continuousOn fun x' hx' => ⟨hx', by simp⟩
      exact Complex.continuous_re.continuousAt.comp (h7.continuousAt
        ((Metric.isOpen_ball.preimage Complex.continuous_ofReal).mem_nhds (Metric.mem_ball_self hδ)))
    have h8 : ∀ᶠ x' : ℝ in 𝓝 x, (Mb x').re ∈ Ioo ((a : ℝ) - b) (a + b) := by
      refine h6.preimage_mem_nhds (isOpen_Ioo.mem_nhds ?_)
      have := abs_lt.1 haX
      constructor <;> [skip; skip] <;> show _ < _ <;> linarith [this.1, this.2]
    filter_upwards [h5, h8] with x' hx' hx'I
    have hx'δ : (x' : ℂ) ∈ Metric.ball (x : ℂ) δ := Metric.ball_subset_ball (half_le_self hδ.le) hx'
    obtain ⟨h9, h10⟩ := hMbR x' hx'δ
    obtain ⟨y, hy, e⟩ := diskChart_surj (a : ℝ) hb0 hx'I
    have e' : diskChart a b y = Mb x' := e.trans (hreal _ h9)
    refine ⟨y, hy, ?_, by rw [e', h10]⟩
    show (P (diskChart a b y)).re = x'
    rw [e', hPl _ ⟨hx', by simp⟩, Complex.ofReal_re]

end MoT.Pf.S18_N5
