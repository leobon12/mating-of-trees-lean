/- 19.N19.5, the bank length of a block at time `0`: the length of the root walk up to its merger is the total bank
length of the earlier blocks and the length of the bank of the block chart up to the point filled. It is 19.N19.1 (the pieces and their
wall lengths), 19.N19.3 (the order of the blocks) and 19.N19.4 (the parameter of the merger), with the premise that a
block chart and the chart of its piece differ by a dilation (`MarkedCharts`, the row `n19_8_marks` of 19.N19.8). -/
import MoT.Sec19N1
import MoT.Sec19N3
import MoT.AncLen
import MoT.Pf.S19_N19_4
import MoT.Pf.S19_N1a

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N5bank

open MoT MoT.Sfc MoT.Anc MoT.S19
open MoT.Pf.S19_N19_4 (MarkedCharts)

variable {Ω : Type} [MeasurableSpace Ω]

lemma pole_mem : (pole : Sph) ∈ closure half := by
  have h : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) atTop (cocompact ℂ) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 (tendsto_abs_atTop_atTop.congr fun t => ?_)
    simp
  have h' : Tendsto (fun t : ℝ => pt ((t : ℂ) * Complex.I)) atTop (𝓝 pole) := by
    rw [← coclosedCompact_eq_cocompact] at h
    exact OnePoint.tendsto_coe_infty.comp h
  refine mem_closure_of_tendsto h' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact ⟨(t : ℂ) * Complex.I, by show 0 < ((t : ℂ) * Complex.I).im; simpa using ht, rfl⟩

/-- A chart which is the chart of a piece after a dilation is again a chart of this piece. -/
lemma reparam {K : Region} {A : Side → Curve} {p : Piece} (hp : IsPiece K A p) {f : SphereMap} {x y : Sph}
    (hf : ChordChart f p.U x y) {c : ℝ} (hc : 0 < c) (he : EqOn f (p.F ∘ dilation c) (closure half)) :
    IsPiece K A ⟨p.U, f, p.a, p.b, fun s t => p.u s (c * t)⟩ := by
  refine ⟨hp.1, fun s => ?_⟩
  obtain ⟨⟨-, h0, h1⟩, ha, hab, hb, hcont, hmono, himg, hval⟩ := hp.2 s
  have hmaps : MapsTo (fun t : ℝ => c * t) (Ioi 0) (Ioi 0) := fun t ht => mul_pos hc ht
  have hsurj : (fun t : ℝ => c * t) '' Ioi 0 = Ioi 0 := by
    refine Subset.antisymm hmaps.image_subset fun t ht => ⟨t / c, div_pos ht hc, ?_⟩
    exact mul_div_cancel₀ t hc.ne'
  have hreal : ∀ t : ℝ, realPt t ∈ closure half := fun t => MoT.Pf.S19_N1.mem_closure_half t
  have hdil : ∀ t : ℝ, dilation c (realPt t) = realPt (c * t) := fun t => by
    show OnePoint.map (fun z => (c : ℂ) * z) ((t : ℂ) : Sph) = (((c * t : ℝ) : ℂ) : Sph)
    rw [OnePoint.map_some]; push_cast; rfl
  refine ⟨⟨hf.1, ?_, ?_⟩, ha, hab, hb, ?_, ?_, ?_, fun t ht => ?_⟩
  · have h00 : pt 0 ∈ closure half := by simpa using MoT.Pf.S19_N1.mem_closure_half 0
    show f (pt 0) = (A s).run (p.a s)
    rw [he h00, Function.comp_apply]
    have : dilation c (pt 0) = pt 0 := by
      show OnePoint.map (fun z => (c : ℂ) * z) ((0 : ℂ) : Sph) = ((0 : ℂ) : Sph)
      rw [OnePoint.map_some, mul_zero]
    rw [this, h0]
  · show f pole = (A s).run (p.b s)
    rw [he pole_mem, Function.comp_apply]
    have : dilation c pole = pole := rfl
    rw [this, h1]
  · exact hcont.comp (continuous_const_mul c).continuousOn hmaps
  · exact fun t ht t' ht' htt => hmono (hmaps ht) (hmaps ht') (mul_lt_mul_of_pos_left htt hc)
  · show (p.u s ∘ fun t => c * t) '' Ioi 0 = Ioo (p.a s) (p.b s)
    rw [image_comp, hsurj, himg]
  · show f (realPt (s.sign * t)) = (A s).run (p.u s (c * t))
    rw [he (hreal _), Function.comp_apply, hdil, show c * (s.sign * t) = s.sign * (c * t) by ring]
    exact hval _ (mul_pos hc ht)

/-- Blocks are told apart by the parameter at which the outward curve opens them. -/
lemma firstIn_inj {A : Curve} {W : Region}
    (hsingle : ∀ U, IsComp W U → A.singleBlock U)
    (hdis : ∀ U U', IsComp W U → IsComp W U' → U ≠ U' →
      Disjoint (Ioo (A.firstIn U) (A.lastIn U)) (Ioo (A.firstIn U') (A.lastIn U')))
    {U U' : Region} (hU : IsComp W U) (hU' : IsComp W U') (hn : U.Nontrivial) (hn' : U'.Nontrivial)
    (he : A.firstIn U = A.firstIn U') : U = U' := by
  have hlt : ∀ V, IsComp W V → V.Nontrivial → A.firstIn V < A.lastIn V := by
    intro V hV hVn
    obtain ⟨hne, hcl, htr⟩ := hsingle V hV
    have hle : A.firstIn V ≤ A.lastIn V := nonempty_Icc.1 (hcl ▸ hne.closure)
    refine lt_of_le_of_ne hle fun heq => ?_
    unfold Curve.inBlock at htr
    rw [MoT.Pf.S19_N19_4.trace_part A hle, ← heq, Icc_self, image_singleton] at htr
    have hsub : V ⊆ {A.run (A.firstIn V)} := htr ▸ subset_closure
    exact hVn.not_subset_singleton hsub
  by_contra hne
  have h1 := hlt U hU hn
  have h2 := hlt U' hU' hn'
  obtain ⟨t, ht1, ht2⟩ := exists_between (lt_min h1 (he ▸ h2))
  exact Set.disjoint_left.1 (hdis U U' hU hU' hne) ⟨ht1, ht2.trans_le (min_le_left _ _)⟩
    ⟨he ▸ ht1, ht2.trans_le (min_le_right _ _)⟩

lemma nontrivial_of_chart {f : SphereMap} {U : Region} {x y : Sph} (h : ChordChart f U x y) : U.Nontrivial := by
  have hb : BijOn f half U := h.1.1.2.2.1
  have h1 : pt Complex.I ∈ half := ⟨Complex.I, by show 0 < Complex.I.im; simp, rfl⟩
  have h2 : pt (2 * Complex.I) ∈ half := ⟨2 * Complex.I, by show 0 < (2 * Complex.I).im; simp, rfl⟩
  refine ⟨_, hb.mapsTo h1, _, hb.mapsTo h2, fun he => ?_⟩
  have := OnePoint.coe_injective (hb.injOn h1 h2 he)
  have := congrArg Complex.im this
  norm_num at this

/-- **The bank length of a block at time 0.** -/
theorem banko_zero (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (hM : MarkedCharts γ P h ξ) (e : Side) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ r, IsHalf γ (h x) η 0 e r → ∀ (n : ℕ) (l : ℝ) (p : Dec hWin 1) (V : Region), r n = some (l, p) →
        IsComp (onSphere (win (halfImage η 0 e))) V → l = (outward η 0 e).firstIn V →
        ∀ (f : SphereMap) (b : Curve), BlockChart (outward η 0 e) V f b → ∀ i : Side,
        ∀ᵐ s : ℝ, 0 < s → pt (η.η (e.sign * s)) ∈ V →
          ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (e.sign * s)) →
            let B := walk (γ ^ 2) η (e.sign * s) i
            let B₀ := walk (γ ^ 2) η 0 i
            let m := B.merger B₀
            let σ := chartSide e i
            let own := bankLen γ (chg γ hWin (localCoord f) (h x)) σ (Ioc 0 (axisEnd b u σ))
            IsLeast (B.tailPairs B₀) m ∧ B ≠ B₀ ∧ prefixLen γ (forget r) σ n ≠ ⊤ ∧ own ≠ ⊤ ∧
              wallLen γ (h x) B₀ (Icc 0 m.2) = prefixLen γ (forget r) σ n + own := by
  have hGW := (lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 0).1
  filter_upwards [hGW, n19_1_pieces γ hγ P h ξ hC, n19_3_order γ hγ P h ξ hC 0, n19_3_blocks γ hγ P h ξ hC 0,
    n19_4_walk γ hγ P h ξ hC, hM] with x hg h1 hord hblk h4 hmk
  intro η r hr n l p V hrn hV hl f b hfb i
  obtain ⟨s0, hG⟩ := hg.exists
  set S := markTimes (quantumCurve γ (h x) (ξ x)) (fun _ => 0) ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range s0 with hS
  have h0S : (0 : ℝ) ∈ S := Or.inl (Or.inr ⟨0, rfl⟩)
  have hr' := hr
  obtain ⟨V', hV', huniq⟩ := hr'
  set q := rootWalls γ (h x) η with hq
  set σ := chartSide e i with hσ
  set B₀ := walk (γ ^ 2) η 0 i with hB₀
  have hW : halfWalls e q.2 = fun s => walk (γ ^ 2) η 0 (e.select s.opp s) := by
    funext s
    cases e <;> cases s <;> rfl
  have hWσ : halfWalls e q.2 σ = B₀ := by
    rw [hW, hσ, hB₀]
    cases e <;> cases i <;> rfl
  obtain ⟨-, hsb⟩ := h1
  obtain ⟨⟨d₀, hd₀⟩, hall⟩ := hsb e
  have hcomp := (hall d₀ hd₀).1
  obtain ⟨hsing, hdisj, -, -⟩ := hblk e
  have hsing' : ∀ U, IsComp (onSphere (win (halfImage η 0 e))) U → (outward η 0 e).singleBlock U :=
    fun U hU => (hsing U hU).1
  -- the block of the entry `n` is `V`
  have hchartV : ∃ x y, ChordChart f V x y := hfb.1
  have hV'n : V' n = V := by
    obtain ⟨hVn, hln, f', x', y', hf', -⟩ := hV' n l p hrn
    obtain ⟨x1, y1, hf1⟩ := hchartV
    exact firstIn_inj hsing' hdisj hVn hV (nontrivial_of_chart hf') (nontrivial_of_chart hf1) (hln.symm.trans hl)
  -- the pieces of the blocks, in the charts of the blocks
  have key : ∀ j, (r j).isSome → ∃ Q : Piece, IsPiece planeRegion (halfWalls e q.2) Q ∧ Q.U = V' j ∧
      (j = n → Q.F = f) ∧ (j ≠ n → ∀ l' p', r j = some (l', p') → p'.1 = chg γ hWin (localCoord Q.F) (h x)) := by
    intro j hj
    obtain ⟨⟨lj, pj⟩, hrj⟩ := Option.isSome_iff_exists.1 hj
    obtain ⟨hVj, -, fj, xj, yj, hfj, hfield, hb0, hb1, hb2, hb3⟩ := hV' j lj pj hrj
    obtain ⟨m, hm, hmU⟩ := (hcomp (V' j)).1 hVj
    obtain ⟨⟨lm, gm⟩, hom⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l1, h1', c1, hc1, hpiece, -⟩ := hd₀.1 m lm gm hom
    have hc : c1 = q.2 := by
      unfold RawChain.single at hc1
      split at hc1
      · exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hc1)).2).2.symm
      · cases hc1
    rw [hc] at hpiece
    set P0 := d₀.piece m with hP0
    have hP0W : IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) P0 := hW ▸ hpiece
    have hP0c : IsComp (onSphere (win (halfImage η 0 e))) P0.U := hmU ▸ hVj
    have make : ∀ (g : SphereMap) (bg : Curve), BlockChart (outward η 0 e) (V' j) g bg →
        ∃ Q : Piece, IsPiece planeRegion (halfWalls e q.2) Q ∧ Q.U = V' j ∧ Q.F = g := by
      intro g bg hg
      obtain ⟨c, hc0, heq⟩ := hmk e P0 g bg hP0W hP0c (hmU.symm ▸ hg)
      obtain ⟨x2, y2, hg2⟩ := hg.1
      exact ⟨_, reparam hpiece (hmU.symm ▸ hg2) hc0 heq, hmU, rfl⟩
    by_cases hjn : j = n
    · have hfb' : BlockChart (outward η 0 e) (V' j) f b := by rw [hjn, hV'n]; exact hfb
      obtain ⟨Q, hQ1, hQ2, hQ3⟩ := make f b hfb'
      exact ⟨Q, hQ1, hQ2, fun _ => hQ3, fun h => absurd hjn h⟩
    · obtain ⟨Q, hQ1, hQ2, hQ3⟩ := make fj (pj.2 0) ⟨⟨xj, yj, hfj⟩, hb0, hb1, hb2, hb3⟩
      refine ⟨Q, hQ1, hQ2, fun h => absurd h hjn, fun _ l' p' hr2 => ?_⟩
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (hrj.symm.trans hr2))
      rw [hQ3]; exact hfield
  choose! Q hQp hQU hQf hQg using key
  -- the list of pieces indexed like the half
  set d : CutData := ⟨fun _ => 0, Q,
    Function.update (forget r) n (some (l, chg γ hWin (localCoord f) (h x)))⟩ with hd
  have hfr : ∀ j, forget r j = (r j).map fun a => (a.1, a.2.1) := fun j => rfl
  have hsome : ∀ j, (d.out j).isSome = (r j).isSome := by
    intro j
    by_cases hj : j = n
    · subst hj; simp [hd, hrn]
    · simp [hd, Function.update_of_ne hj, hfr]
  have hlabr : ∀ j, lab (forget r) j = lab r j := by
    intro j
    unfold lab
    rw [hfr]
    cases r j <;> rfl
  have hlab : ∀ j, lab d.out j = lab r j := by
    intro j
    by_cases hj : j = n
    · subst hj; simp [lab, hd, hrn]
    · rw [← hlabr]
      simp [lab, hd, Function.update_of_ne hj]
  have hlabV : ∀ j, (r j).isSome → lab r j = (outward η 0 e).firstIn (V' j) := by
    intro j hj
    obtain ⟨⟨lj, pj⟩, hrj⟩ := Option.isSome_iff_exists.1 hj
    have := (hV' j lj pj hrj).2.1
    simp [lab, hrj, this]
  have hVc : ∀ j, (r j).isSome → IsComp (onSphere (win (halfImage η 0 e))) (V' j) := by
    intro j hj
    obtain ⟨⟨lj, pj⟩, hrj⟩ := Option.isSome_iff_exists.1 hj
    exact (hV' j lj pj hrj).1
  have hVn : ∀ j, (r j).isSome → (V' j).Nontrivial := by
    intro j hj
    obtain ⟨⟨lj, pj⟩, hrj⟩ := Option.isSome_iff_exists.1 hj
    obtain ⟨-, -, f', x', y', hf', -⟩ := hV' j lj pj hrj
    exact nontrivial_of_chart hf'
  have hVinj : ∀ j k, (r j).isSome → (r k).isSome → V' j = V' k → j = k := by
    intro j k hj hk he
    exact (huniq (V' k) (hVc k hk)).unique ⟨hj, he⟩ ⟨hk, rfl⟩
  have hsingle0 : RawChain.single q 0 = some (0, q) := rfl
  have hdcut : IsHalfCut γ q e d := by
    refine ⟨fun m l' g hm => ?_, fun m m' hm hm' _ hU => ?_, fun i' l' h' c' hi p' hp' => ?_,
      fun m m' hm hm' => ?_⟩
    · have hrm : (r m).isSome := by rw [← hsome, hm]; rfl
      refine ⟨0, q.1, q.2, hsingle0, hQp m hrm, ?_⟩
      show g = chg γ hWin (localCoord (Q m).F) (h x)
      by_cases hmn : m = n
      · subst hmn
        rw [hQf m hrm rfl]
        simp only [hd, Function.update_self] at hm
        exact (Prod.mk.inj (Option.some.inj hm)).2.symm
      · simp only [hd, Function.update_of_ne hmn, hfr] at hm
        obtain ⟨⟨lm, pm⟩, hrm', he⟩ := Option.map_eq_some_iff.1 hm
        rw [← (Prod.mk.inj he).2]
        exact hQg m hrm hmn lm pm hrm'
    · rw [hsome] at hm hm'
      exact hVinj m m' hm hm' ((hQU m hm).symm.trans (hU.trans (hQU m' hm')))
    · unfold RawChain.single at hi
      split at hi
      next h0 =>
        have hc : c' = q.2 := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hi)).2).2.symm
        rw [hc] at hp'
        obtain ⟨m, hm, -, hmU⟩ := hd₀.2.2.1 0 0 q.1 q.2 hsingle0 p' hp'
        have hUc : IsComp (onSphere (win (halfImage η 0 e))) p'.U := (hcomp p'.U).2 ⟨m, hm, hmU⟩
        obtain ⟨j, ⟨hj, hjU⟩, -⟩ := huniq p'.U hUc
        refine ⟨j, by rw [hsome]; exact hj, h0.symm, ?_⟩
        show (Q j).U = p'.U
        rw [hQU j hj, hjU]
      next => cases hi
    · rw [hsome] at hm hm'
      have h00 : ¬ lab (RawChain.single q) 0 < lab (RawChain.single q) 0 := lt_irrefl _
      show lab d.out m < lab d.out m' ↔ lab (RawChain.single q) 0 < lab (RawChain.single q) 0 ∨
        ((0 : ℕ) = 0 ∧ (Q m).a .left < (Q m').a .left)
      rw [hlab, hlab, or_iff_right h00, and_iff_right rfl]
      by_cases hmm : m = m'
      · subst hmm
        exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      have hne : (Q m).U ≠ (Q m').U := by
        rw [hQU m hm, hQU m' hm']
        exact fun he => hmm (hVinj m m' hm hm' he)
      have := hord e (Q m) (Q m') (hW ▸ hQp m hm) (hW ▸ hQp m' hm')
        (by rw [hQU m hm]; exact hVc m hm) (by rw [hQU m' hm']; exact hVc m' hm') hne
      rw [this, hQU m hm, hQU m' hm', hlabV m hm, hlabV m' hm']
  obtain ⟨-, hshore, hlen⟩ := hall d hdcut
  -- the length on the wall of this colour
  set ν := wallLen γ (h x) B₀ with hν
  have hcommon := hG.common 0 h0S i
  obtain ⟨hcl, hat, hpos, hfin, -⟩ := hcommon
  have hIio : ν (Iio 0) = 0 := by
    refine measure_mono_null ?_ (hcl i).1
    intro t ht htm
    exact absurd (seen_subset _ _ htm).1 (not_lt.2 (le_of_lt ht))
  have hn : (r n).isSome := by rw [hrn]; rfl
  have hRA : ∀ j, (r j).isSome → RunsAlong (Q j).F σ B₀ ((Q j).a σ) ((Q j).b σ) ((Q j).u σ) := by
    intro j hj
    have := ((hQp j hj).2 σ).2
    rwa [hWσ] at this
  have hIic : ∀ j, (r j).isSome → ν (Iic ((Q j).a σ)) = prefixLen γ d.out σ j ∧
      ν (Iic ((Q j).b σ)) = prefixLen γ d.out σ j + bankTotal γ (fieldAt d.out j) σ := by
    intro j hj
    have := hlen σ j (by rw [hsome]; exact hj)
    rwa [hWσ] at this
  have hafin : ∀ j, (r j).isSome → ν (Iic ((Q j).a σ)) ≠ ⊤ := by
    intro j hj
    obtain ⟨-, hab, hb1, -⟩ := hRA j hj
    exact (hfin _ (hab.trans_le hb1)).ne
  have hbefore : ∀ j k, (r j).isSome → (r k).isSome → lab r j < lab r k → (Q j).b σ ≤ (Q k).a σ := by
    intro j k hj hk hjk
    have hsum : prefixLen γ d.out σ j + bankTotal γ (fieldAt d.out j) σ ≤ prefixLen γ d.out σ k := by
      unfold prefixLen
      rw [← tsum_ite_eq j (fun _ => bankTotal γ (fieldAt d.out j) σ), ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun a => ?_
      by_cases ha : a = j
      · subst ha
        rw [ite_eq_right (fun h => lt_irrefl _ h.2), zero_add, ite_eq_left rfl,
          ite_eq_left ⟨by rw [hsome]; exact hj, by rw [hlab, hlab]; exact hjk⟩]
      · rw [ite_eq_right ha, add_zero]
        split_ifs with h2 h3
        · exact le_rfl
        · exact absurd ⟨h2.1, h2.2.trans (by rw [hlab, hlab]; exact hjk)⟩ h3
        · exact bot_le
        · exact le_rfl
    rw [← (hIic j hj).2, ← (hIic k hk).1] at hsum
    by_contra hcon
    push Not at hcon
    obtain ⟨hak, hakb, hbk, -⟩ := hRA k hk
    obtain ⟨-, -, hbj, -⟩ := hRA j hj
    have h0 := hpos _ _ hak hcon hbj
    have hle : ν (Iic ((Q k).a σ)) + ν (Ioo ((Q k).a σ) ((Q j).b σ)) ≤ ν (Iic ((Q j).b σ)) := by
      rw [← measure_union ((Iic_disjoint_Ioc (le_refl ((Q k).a σ))).mono_right
        Ioo_subset_Ioc_self) measurableSet_Ioo]
      exact measure_mono (union_subset (Iic_subset_Iic.2 hcon.le) (Ioo_subset_Iio_self.trans Iio_subset_Iic_self))
    exact absurd ((ENNReal.lt_add_right (hafin k hk) h0.ne').trans_le (hle.trans hsum)) (lt_irrefl _)
  have hlabne : ∀ j, (r j).isSome → j ≠ n → lab r j ≠ lab r n := by
    intro j hj hjn he
    rw [hlabV j hj, hlabV n hn] at he
    exact hjn (hVinj j n hj hn
      (firstIn_inj hsing' hdisj (hVc j hj) (hVc n hn) (hVn j hj) (hVn n hn) he))
  have hdisjI : ∀ j, (r j).isSome → j ≠ n →
      Disjoint (Ioo ((Q j).a σ) ((Q j).b σ)) (Ioo ((Q n).a σ) ((Q n).b σ)) := by
    intro j hj hjn
    rw [Set.disjoint_left]
    intro t ht ht'
    rcases lt_or_gt_of_ne (hlabne j hj hjn) with hlt | hlt
    · exact absurd (ht.2.trans_le ((hbefore j n hj hn hlt).trans ht'.1.le)) (lt_irrefl _)
    · exact absurd (ht'.2.trans_le ((hbefore n j hn hj hlt).trans ht.1.le)) (lt_irrefl _)
  -- the parameter of the merger
  obtain ⟨τ, hτm, hτ, hae⟩ := h4 e V f b hV hfb i
  filter_upwards [hae] with s hs
  intro hs0 hsV u hu z hz hbu hfz B B₀' m σ' own
  obtain ⟨-, hX, hleast, hm2, -⟩ := hs hs0 hsV u hu z hz hbu hfz
  set X := axisEnd b u σ with hXdef
  change IsLeast (B.tailPairs B₀) m at hleast
  change m.2 = τ X at hm2
  obtain ⟨ha0, hab, hb1, hcont, hmono, himg, hval⟩ := hRA n hn
  set a := (Q n).a σ with ha
  set bb := (Q n).b σ with hbb
  set w := (Q n).u σ with hw
  have hwmem : ∀ t, 0 < t → w t ∈ Ioo a bb := fun t ht => himg ▸ mem_image_of_mem w ht
  have hwI : ∀ t, 0 < t → w t ∈ unitInterval := fun t ht =>
    ⟨ha0.trans (hwmem t ht).1.le, (hwmem t ht).2.le.trans hb1⟩
  have hrun : ∀ t, 0 < t → B₀.run (τ t) = B₀.run (w t) := by
    intro t ht
    rw [(hτ t ht.le).2, ← hval t ht, hQf n hn rfl]
  have hτX : τ X = w X := by
    by_contra hcon
    have hI : ∃ p r' : ℝ, 0 < p ∧ p < r' ∧ ∀ t ∈ Ioo p r', τ t ≠ w t := by
      have hcX : ContinuousAt w X := hcont.continuousAt (Ioi_mem_nhds hX)
      rcases lt_or_gt_of_ne hcon with hlt | hlt
      · have hev : ∀ᶠ t in 𝓝 X, τ X < w t ∧ 0 < t :=
          (hcX.eventually_const_lt hlt).and (Ioi_mem_nhds hX)
        obtain ⟨p, r', hXI, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
        obtain ⟨p', hp1, hp2⟩ := exists_between hXI.1
        obtain ⟨p'', hp3, hp4⟩ := exists_between hp2
        have hp' : p' ∈ Ioo p r' := ⟨hp1, hp2.trans hXI.2⟩
        refine ⟨p', p'', (hsub hp').2, hp3, fun t ht => ne_of_lt ?_⟩
        have htX : t < X := ht.2.trans hp4
        have htm : t ∈ Ioo p r' := ⟨hp1.trans ht.1, htX.trans hXI.2⟩
        exact (hτm (hsub htm).2.le hX.le htX).trans (hsub htm).1
      · have hev : ∀ᶠ t in 𝓝 X, w t < τ X ∧ 0 < t :=
          (hcX.eventually_lt_const hlt).and (Ioi_mem_nhds hX)
        obtain ⟨p, r', hXI, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
        obtain ⟨p', hp1, hp2⟩ := exists_between hXI.2
        obtain ⟨p'', hp3, hp4⟩ := exists_between hp1
        refine ⟨p'', p', hX.trans hp3, hp4, fun t ht => ne_of_gt ?_⟩
        have hXt : X < t := hp3.trans ht.1
        have htm : t ∈ Ioo p r' := ⟨hXI.1.trans hXt, ht.2.trans hp2⟩
        exact (hsub htm).1.trans (hτm hX.le (hsub htm).2.le hXt)
    obtain ⟨p, r', hp, hpr, hne⟩ := hI
    have hr0 : 0 < r' := hp.trans hpr
    have h0 := hpos (w p) (w r') (hwI p hp).1 (hmono hp hr0 hpr) (hwI r' hr0).2
    refine h0.ne' (measure_mono_null (fun t ht => ?_) (hG.simple 0 h0S i))
    have htab : t ∈ w '' Ioi 0 := by
      rw [himg]
      exact ⟨(hwmem p hp).1.trans ht.1, ht.2.trans (hwmem r' hr0).2⟩
    obtain ⟨c, hc, rfl⟩ := htab
    have hcpr : c ∈ Ioo p r' := ⟨(hmono.lt_iff_lt hp hc).1 ht.1, (hmono.lt_iff_lt hc hr0).1 ht.2⟩
    refine ⟨hwI c hc, ?_⟩
    show 1 < B₀.visits (B₀.run (w c))
    unfold Curve.visits
    rw [Set.one_lt_encard_iff]
    exact ⟨τ c, w c, ⟨(hτ c (le_of_lt hc)).1, hrun c hc⟩, ⟨hwI c hc, rfl⟩, hne c hcpr⟩
  have hm2' : m.2 = w X := hm2.trans hτX
  have hwX := hwmem X hX
  -- the two parts of the wall
  have hown : ν (Ioc a (w X)) = bankLen γ (chg γ hWin (localCoord f) (h x)) σ (Ioc 0 X) := by
    have hfield : fieldAt d.out n = chg γ hWin (localCoord f) (h x) := by simp [fieldAt, hd]
    have hsh : shoreLen γ d σ = ν := by rw [hshore σ, hWσ]
    have hmeas : ∀ j, (r j).isSome → AEMeasurable ((Q j).u σ) (bankLen γ (fieldAt d.out j) σ) := by
      intro j hj
      exact (hRA j hj).2.2.2.1.aemeasurable measurableSet_Ioi
    have happ : ∀ j, (r j).isSome → ∀ A : Set ℝ, MeasurableSet A →
        (bankLen γ (fieldAt d.out j) σ).map ((Q j).u σ) A =
          bankLen γ (fieldAt d.out j) σ ((Q j).u σ ⁻¹' A ∩ Ioi 0) := by
      intro j hj A hA
      rw [Measure.map_apply₀ (hmeas j hj) hA.nullMeasurableSet]
      unfold bankLen
      rw [Measure.restrict_apply' measurableSet_Ioi, Measure.restrict_apply' measurableSet_Ioi, inter_assoc,
        inter_self]
    rw [← hsh]
    unfold shoreLen
    rw [Measure.sum_apply _ measurableSet_Ioc, tsum_eq_single n]
    · rw [ite_eq_left (by rw [hsome]; exact hn)]
      show (bankLen γ (fieldAt d.out n) σ).map w (Ioc a (w X)) = _
      rw [happ n hn _ measurableSet_Ioc, hfield]
      congr 1
      ext t
      constructor
      · rintro ⟨ht, ht0⟩
        exact ⟨ht0, (hmono.le_iff_le ht0 hX).1 ht.2⟩
      · rintro ⟨ht0, htX⟩
        exact ⟨⟨(hwmem t ht0).1, (hmono.le_iff_le ht0 hX).2 htX⟩, ht0⟩
    · intro j hjn
      split_ifs with hj
      swap
      · rfl
      rw [hsome] at hj
      show (bankLen γ (fieldAt d.out j) σ).map ((Q j).u σ) (Ioc a (w X)) = 0
      rw [happ j hj _ measurableSet_Ioc]
      have : (Q j).u σ ⁻¹' Ioc a (w X) ∩ Ioi 0 = ∅ := by
        refine eq_empty_of_forall_notMem fun t ht => ?_
        have h1 : (Q j).u σ t ∈ Ioo ((Q j).a σ) ((Q j).b σ) :=
          (hRA j hj).2.2.2.2.2.1 ▸ mem_image_of_mem _ ht.2
        exact Set.disjoint_left.1 (hdisjI j hj hjn) h1 ⟨ht.1.1, ht.1.2.trans_lt hwX.2⟩
      rw [this, measure_empty]
  have hpref : ν (Iic a) = prefixLen γ (forget r) σ n := by
    rw [(hIic n hn).1]
    unfold prefixLen
    refine tsum_congr fun j => ?_
    by_cases hj : j = n
    · subst hj
      rw [ite_eq_right (fun h => lt_irrefl _ h.2), ite_eq_right (fun h => lt_irrefl _ h.2)]
    · have h1 : d.out j = forget r j := by simp [hd, Function.update_of_ne hj]
      have h2 : fieldAt d.out j = fieldAt (forget r) j := by unfold fieldAt; rw [h1]
      rw [h1, h2, hlab, hlab, hlabr, hlabr]
  have hsplit : ν (Icc 0 (w X)) = ν (Iic a) + ν (Ioc a (w X)) := by
    have h1 : ν (Iic (w X)) = ν (Iio 0) + ν (Icc 0 (w X)) := by
      have hd : Disjoint (Iio (0 : ℝ)) (Icc 0 (w X)) :=
        Set.disjoint_left.2 fun t (ht : t < 0) ht' => absurd (ht'.1.trans_lt ht) (lt_irrefl _)
      rw [← measure_union hd measurableSet_Icc, Iio_union_Icc_eq_Iic (hwI X hX).1]
    rw [hIio, zero_add] at h1
    rw [← h1, ← measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
      Iic_union_Ioc_eq_Iic hwX.1.le]
  have hwfin : ν (Iic (w X)) < ⊤ := hfin _ (hwX.2.trans_le hb1)
  refine ⟨hleast, fun hBB => ?_, ?_, ?_, ?_⟩
  · change B = B₀ at hBB
    rw [hBB] at hleast
    obtain ⟨⟨hm1, -, -⟩, hlow⟩ := hleast
    have hhalf : m.1 / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hm1.1], by linarith [hm1.1, hm1.2]⟩
    have h2 : ((m.1 / 2, m.1 / 2) : ℝ × ℝ) ∈ B₀.tailPairs B₀ := ⟨hhalf, hhalf, rfl⟩
    have := (hlow h2).1
    simp only at this
    linarith [hm1.1]
  · rw [← hpref]
    exact hafin n hn
  · show bankLen γ (chg γ hWin (localCoord f) (h x)) σ (Ioc 0 X) ≠ ⊤
    rw [← hown]
    exact ((measure_mono (Ioc_subset_Iic_self)).trans_lt hwfin).ne
  · show ν (Icc 0 m.2) = prefixLen γ (forget r) σ n + bankLen γ (chg γ hWin (localCoord f) (h x)) σ (Ioc 0 X)
    rw [hm2', hsplit, hpref, hown]

end MoT.Pf.S19_N5bank
