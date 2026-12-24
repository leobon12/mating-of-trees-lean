import MoT.S35S4AC
import MoT.S33M1A

/-!
# Piece 35.S4a, part D: the space of one side on one sample (deterministic)

`disk_space`: good forests, good banks, nice disks, and the size and root of each disk (35.J2) give `Sk35.DiskSpace`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S4A

open MoT.For MoT.S34J1 MoT.Sk33 MoT.Anc MoT.Zip

variable {γ : ℝ} {ch : RawChain HField} {e : Side} {X : Forest γ e} {G : Forest γ e.opp}

/-- One sample of one side. -/
structure One (γ : ℝ) (ch : RawChain HField) (X : Forest γ e) (G : Forest γ e.opp) : Prop where
  up : ForOK X
  dn : ForOK G
  bank : ∀ t, BankOK γ ch t
  nice : ∀ k, Is ch X G k → Nice γ (fld ch X G k)

/-! ## The contour -/

theorem skel_pos (t : ℝ≥0) : skel γ ch X G t = contourPt γ ch X t := by
  unfold skel; rw [ite_eq_left t.coe_nonneg, Real.toNNReal_coe]

theorem skel_neg (S : One γ ch X G) (t : ℝ≥0) : skel γ ch X G (-(t : ℝ)) = contourPt γ ch G t := by
  rcases eq_or_ne t 0 with rfl | h
  · rw [NNReal.coe_zero, neg_zero, ← NNReal.coe_zero, skel_pos, contour_zero ch S.up.good S.up.le, contour_zero ch S.dn.good S.dn.le]
  · have : ¬ (0 : ℝ) ≤ -(t : ℝ) := by simpa using pos_iff_ne_zero.2 h
    unfold skel; rw [ite_eq_right this, neg_neg, Real.toNNReal_coe]

theorem skel_cont (S : One γ ch X G) : Continuous (skel γ ch X G) := by
  obtain ⟨i, hi, -⟩ := (S.bank .left).unb 0
  have h1 := contour_cont hi S.up (S.bank _)
  have h2 := contour_cont hi S.dn (S.bank _)
  have h3 : skel γ ch X G = fun t => if 0 ≤ t then contourPt γ ch X t.toNNReal else contourPt γ ch G (-t).toNNReal := rfl
  rw [h3]
  refine Continuous.if_le (h1.comp continuous_real_toNNReal) (h2.comp (continuous_real_toNNReal.comp continuous_neg)) continuous_const continuous_id
    fun t ht => ?_
  subst ht
  simp only [neg_zero, Real.toNNReal_zero]
  rw [contour_zero ch S.up.good S.up.le, contour_zero ch S.dn.good S.dn.le]

/-- Every point of the two banks of the chain is on the contour. -/
theorem bank_mem (S : One γ ch X G) (t : Side) {y : ℝ} (hy : 0 ≤ y) : ((0, bankVec γ ch t y, fun _ _ => pole) : Pos) ∈ range (skel γ ch X G) := by
  obtain ⟨i, hi, -⟩ := (S.bank .left).unb 0
  rcases (by cases e <;> cases t <;> simp [Side.opp] : t = e.opp ∨ t = e.opp.opp) with rfl | rfl
  · exact ⟨_, (skel_pos _).trans (line_at hi S.up hy)⟩
  · exact ⟨_, (skel_neg S _).trans (line_at hi S.dn hy)⟩

theorem cut_mem (S : One γ ch X G) {A : Set ℕ} (hA : IsPrefix ch A) : cutPt ch A ∈ range (skel γ ch X G) := by
  obtain ⟨y, hy, h⟩ := (S.bank .left).cut_pt hA
  exact h ▸ bank_mem S _ hy

theorem bead_mem (S : One γ ch X G) {i : ℕ} (hi : (ch i).isSome) (x : ℝ) : beadPt ch i (realPt x) ∈ range (skel γ ch X G) := by
  have key : ∀ (t : Side) {y : ℝ}, 0 < y → beadPt ch i (realPt (t.sign * y)) ∈ range (skel γ ch X G) := fun t y hy =>
    (S.bank t).bank_pt hi hy ▸ bank_mem S _ ENNReal.toReal_nonneg
  rcases lt_trichotomy x 0 with h | rfl | h
  · simpa [Side.sign] using key .left (neg_pos.2 h)
  · obtain ⟨h1, h2⟩ := bead_zero hi
    rw [show realPt 0 = pt 0 by simp [realPt], h2]
    exact cut_mem S h1
  · simpa [Side.sign] using key .right h

theorem two_cases {s : Side} {F : Forest γ s} (h : twoForests e X G s = some F) :
    (∃ hs : s = e, hs ▸ F = X) ∨ ∃ hs : s = e.opp, hs ▸ F = G := by
  rcases (by cases e <;> cases s <;> simp [Side.opp] : s = e ∨ s = e.opp) with rfl | rfl
  · rw [twoForests_self] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · rw [twoForests_opp] at h; exact .inr ⟨rfl, (Option.some.inj h).symm⟩

/-- **The side is contour and open disks.** -/
theorem side_eq (S : One γ ch X G) :
    sideSpace γ ch X G = range (skel γ ch X G) ∪ {w | ∃ r φ g, ∃ z ∈ IGBlueprint.H, DiskAt γ ch X G r φ g ∧ w = φ (pt z)} := by
  apply Subset.antisymm
  · rintro x (rfl | (((⟨i, z, hi, hz, rfl⟩ | ⟨A, hA, rfl⟩) | ⟨s, F, t, hF, rfl⟩) | ⟨s, F, v, z, hF, hv, hz, rfl⟩))
    · exact .inl ⟨((0 : ℝ≥0) : ℝ), (skel_pos 0).trans (contour_zero ch S.up.good S.up.le)⟩
    · rcases hz.lt_or_eq with h | h
      · exact .inr ⟨_, _, _, z, h, .bead i hi, rfl⟩
      · have : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h.symm)
        rw [this]; exact .inl (bead_mem S hi z.re)
    · exact .inl (cut_mem S hA)
    · rcases two_cases hF with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · subst h; exact .inl ⟨_, skel_pos t⟩
      · subst h; exact .inl ⟨_, skel_neg S t⟩
    · rcases two_cases hF with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · subst h; exact .inr ⟨_, _, _, z, hz, .circle v hv, rfl⟩
      · subst h; exact .inr ⟨_, _, _, z, hz, .below v hv, rfl⟩
  · rintro x (⟨t, rfl⟩ | ⟨r, φ, g, z, hz, hD, rfl⟩)
    · exact skel_mem ch X G t
    · have hz' : 0 < z.im := hz
      rcases hD with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨i, hi⟩
      · exact .inr (.inr ⟨e.opp, G, v, z, twoForests_opp X G, hv, hz', rfl⟩)
      · exact .inr (.inr ⟨e, X, v, z, twoForests_self X G, hv, hz', rfl⟩)
      · exact .inr (.inl (.inl (.inl ⟨i, z, hi, hz'.le, rfl⟩)))

/-! ## Properness -/

/-- The line coordinate tends to infinity along the contour. -/
theorem coord_top {x : ℝ≥0 → ℝ} (hx : Lev.IsGoodPath x) (M : ℝ) : ∃ t₀ : ℝ≥0, ∀ t, t₀ ≤ t → M < Lev.lineCoord x t := by
  by_contra hne
  push Not at hne
  refine hx.unbdd ⟨-M, ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨t', h1, h2⟩ := hne t
  have h3 : Lev.infOn x 0 t' ≤ x t := S33J1.inf_le hx.cadlag ⟨zero_le, h1⟩
  have h4 : Lev.lineCoord x t' = -Lev.infOn x 0 t' := rfl
  linarith

/-- At every point of the side some bead is still ahead: its closing point is not reached. -/
theorem some_ahead (S : One γ ch X G) {x : Pos} (hx : x ∈ sideSpace γ ch X G) : ∃ i, (ch i).isSome ∧ x.2.1 i ≠ pole := by
  have h0 : pt 0 ≠ pole := OnePoint.coe_ne_infty _
  have hb : ∀ (t : Side) (y : ℝ), ∃ i, (ch i).isSome ∧ (onBank γ ch t y).2 i ≠ pole := fun t y => by
    obtain ⟨i, hi, h⟩ := (S.bank t).unb y
    refine ⟨i, hi, ?_⟩
    rw [bank_chain hi]
    show bankVec γ ch t y i ≠ pole
    rw [ahead fun _ => h]; exact h0
  rcases hx with rfl | (((⟨i, z, hi, hz, rfl⟩ | ⟨A, ⟨-, i, hi, hn⟩, rfl⟩) | ⟨s, F, t, hF, rfl⟩) | ⟨s, F, v, z, hF, hv, hz, rfl⟩)
  · obtain ⟨i, hi, -⟩ := (S.bank .left).unb 0; exact ⟨i, hi, h0⟩
  · exact ⟨i, hi, by simp only [beadPt, ite_true]; exact OnePoint.coe_ne_infty _⟩
  · exact ⟨i, hi, by simp only [cutPt, hn, and_false, ite_false]; exact h0⟩
  · exact hb _ _
  · exact hb _ _

/-- **The contour is proper.** -/
theorem skel_proper (S : One γ ch X G) {K : Set Pos} (hK : K ⊆ sideSpace γ ch X G) (hc : IsCompact K) : IsCompact (skel γ ch X G ⁻¹' K) := by
  have hcl : IsClosed (skel γ ch X G ⁻¹' K) := hc.isClosed.preimage (skel_cont S)
  let U : {i // (ch i).isSome} → Set Pos := fun i => {x | x.2.1 i ≠ pole}
  have hU : ∀ i, IsOpen (U i) := fun i => isOpen_ne.preimage (by fun_prop : Continuous fun x : Pos => x.2.1 i)
  obtain ⟨I, hI⟩ := hc.elim_finite_subcover U hU fun x hx => by
    obtain ⟨i, hi, h⟩ := some_ahead S (hK hx); exact mem_iUnion.2 ⟨⟨i, hi⟩, h⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ i ∈ I, ∀ t, (endLen γ ch t i).toReal ≤ M := by
    refine ⟨∑ i ∈ I, ((endLen γ ch .left i).toReal + (endLen γ ch .right i).toReal), fun i hi t => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : {i // (ch i).isSome} => (endLen γ ch .left i).toReal + (endLen γ ch .right i).toReal)
      (fun j _ => add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hi)
    cases t
    · exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    · exact le_add_of_nonneg_left ENNReal.toReal_nonneg
  have key : ∀ {s : Side} (F : Forest γ s) (t : ℝ≥0), contourPt γ ch F t ∈ K → Lev.lineCoord F.path t ≤ M := fun {s} F t ht => by
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (hI ht)
    by_contra hlt
    refine h ?_
    show (contourPt γ ch F t).2.1 i = pole
    rw [contour_eq i.2]
    refine (S.bank _).passed i.2 ?_
    rw [← ENNReal.ofReal_toReal ((S.bank s.opp).fin i i.2).ne]
    exact ENNReal.ofReal_le_ofReal ((hM i hi _).trans (not_le.1 hlt).le)
  obtain ⟨a, ha⟩ := coord_top S.up.good M
  obtain ⟨b, hb⟩ := coord_top S.dn.good M
  refine isCompact_Icc.of_isClosed_subset hcl (fun t ht => ⟨?_, ?_⟩ : _ ⊆ Icc (-(b : ℝ)) a)
  · by_contra h
    have h1 : t < -(b : ℝ) := not_le.1 h
    have h2 : ((-t).toNNReal : ℝ) = -t := Real.coe_toNNReal _ (by linarith [b.2])
    have h3 : skel γ ch X G t = contourPt γ ch G (-t).toNNReal := by rw [← skel_neg S, h2, neg_neg]
    have h4 : contourPt γ ch G (-t).toNNReal ∈ K := h3 ▸ ht
    exact not_lt.2 (key G _ h4) (hb _ (NNReal.coe_le_coe.1 (by rw [h2]; linarith)))
  · by_contra h
    have h1 : (a : ℝ) < t := not_le.1 h
    have h2 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (by linarith [a.2])
    have h3 : skel γ ch X G t = contourPt γ ch X t.toNNReal := by rw [← skel_pos, h2]
    have h4 : contourPt γ ch X t.toNNReal ∈ K := h3 ▸ ht
    exact not_lt.2 (key X _ h4) (ha _ (NNReal.coe_le_coe.1 (by rw [h2]; linarith)))

/-! ## The space is metrizable -/

/-- Off the jumps every coordinate is constant. -/
theorem off_jumps {x : Pos} (hx : x ∈ sideSpace γ ch X G) (k : Lb) (hk : ¬ Is ch X G k) (hb : ∀ i, k ≠ .bead i) : co e k x = pole := by
  have hv : ∀ {s : Side} (F : Forest γ s) (t v : ℝ≥0), v ∉ Lev.jumps F.path → F.vec t v = pole := fun F t v h => ite_eq_right h
  have hc : ∀ t, co e k (skel γ ch X G t) = pole := fun t => by
    unfold skel
    split_ifs
    · cases k with
      | bead i => exact absurd rfl (hb i)
      | circ v => simpa [co, contourPt] using hv X _ v hk
      | low v => simp [co, contourPt, opp_ne]
    · cases k with
      | bead i => exact absurd rfl (hb i)
      | circ v => simp [co, contourPt, (opp_ne e).symm]
      | low v => simpa [co, contourPt] using hv G _ v hk
  have hd : ∀ k₀ w, Is ch X G k₀ → co e k (chart γ ch X G k₀ w) = pole := fun k₀ w h₀ => by
    have hne : k ≠ k₀ := fun h => hk (h ▸ h₀)
    cases k with
    | bead i => exact absurd rfl (hb i)
    | circ v =>
      cases k₀ with
      | bead i => rfl
      | circ v' =>
        have : v ≠ v' := fun h => hne (congrArg _ h)
        simpa [co, chart, diskPt, this] using hv X _ v hk
      | low v' => simp [co, chart, diskPt, (opp_ne e).symm]
    | low v =>
      cases k₀ with
      | bead i => rfl
      | circ v' => simp [co, chart, diskPt, opp_ne]
      | low v' =>
        have : v ≠ v' := fun h => hne (congrArg _ h)
        simpa [co, chart, diskPt, this] using hv G _ v hk
  rcases hx with rfl | (((⟨i, z, hi, hz, rfl⟩ | ⟨A, hA, rfl⟩) | ⟨s, F, t, hF, rfl⟩) | ⟨s, F, v, z, hF, hj, hz, rfl⟩)
  · cases k with
    | bead i => exact absurd rfl (hb i)
    | circ v => rfl
    | low v => rfl
  · exact hd (.bead i) _ hi
  · cases k with
    | bead i => exact absurd rfl (hb i)
    | circ v => rfl
    | low v => rfl
  · rcases two_cases hF with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · subst h; rw [← skel_pos (G := G)]; exact hc _
    · subst h
      cases k with
      | bead i => exact absurd rfl (hb i)
      | circ v => simp [co, contourPt, (opp_ne e).symm]
      | low v => simpa [co, contourPt] using hv _ _ v hk
  · rcases two_cases hF with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · subst h; exact hd (.circ v) _ hj
    · subst h; exact hd (.low v) _ hj

theorem side_metr (S : One γ ch X G) : TopologicalSpace.MetrizableSpace (sideSpace γ ch X G) := by
  have := Lib.CurveBorel.sph_secondCountable
  have : Countable (Lev.jumps X.path) := (S33M1.countable_jumps S.up.good.cadlag).to_subtype
  have : Countable (Lev.jumps G.path) := (S33M1.countable_jumps S.dn.good.cadlag).to_subtype
  let Z := ℝ × (ℕ → Sph) × (Lev.jumps X.path → Sph) × (Lev.jumps G.path → Sph)
  let f : sideSpace γ ch X G → Z := fun x => (x.1.1, x.1.2.1, fun v => x.1.2.2 e v, fun v => x.1.2.2 e.opp v)
  let g : Z → Pos := fun q => (q.1, q.2.1, fun e' v =>
    if e' = e then (if h : v ∈ Lev.jumps X.path then q.2.2.1 ⟨v, h⟩ else pole) else if h : v ∈ Lev.jumps G.path then q.2.2.2 ⟨v, h⟩ else pole)
  have hf : Continuous f := by
    have h0 : Continuous fun x : sideSpace γ ch X G => (x : Pos) := continuous_subtype_val
    refine (continuous_fst.comp h0).prodMk ((continuous_fst.comp (continuous_snd.comp h0)).prodMk (Continuous.prodMk ?_ ?_))
    · exact continuous_pi fun v => (by fun_prop : Continuous fun p : Pos => p.2.2 e v).comp h0
    · exact continuous_pi fun v => (by fun_prop : Continuous fun p : Pos => p.2.2 e.opp v).comp h0
  have hg : Continuous g := by
    refine continuous_fst.prodMk ((by fun_prop : Continuous fun q : Z => q.2.1).prodMk (continuous_pi fun e' => continuous_pi fun v => ?_))
    split_ifs <;> fun_prop
  have hgf : g ∘ f = Subtype.val := by
    funext x
    refine Prod.ext rfl (Prod.ext rfl (funext fun e' => funext fun v => ?_))
    show (if e' = e then (if h : v ∈ Lev.jumps X.path then x.1.2.2 e v else pole) else if h : v ∈ Lev.jumps G.path then x.1.2.2 e.opp v else pole) = x.1.2.2 e' v
    rcases (by cases e <;> cases e' <;> simp [Side.opp] : e' = e ∨ e' = e.opp) with rfl | rfl
    · rw [ite_eq_left rfl]
      split_ifs with h
      · rfl
      · exact (off_jumps x.2 (.circ v) h fun i hi => by cases hi).symm
    · rw [ite_eq_right (opp_ne e)]
      split_ifs with h
      · rfl
      · exact (off_jumps x.2 (.low v) h fun i hi => by cases hi).symm
  have hE : IsEmbedding f := .of_comp hf hg (hgf ▸ IsEmbedding.subtypeVal)
  have : TopologicalSpace.MetrizableSpace Z := TopologicalSpace.metrizableSpace_of_t3_secondCountable Z
  exact hE.metrizableSpace

/-! ## All clauses -/

/-- **35.S4a on one sample.** -/
theorem disk_space (S : One γ ch X G) (s : SideCode γ)
    (hJ : ∀ r φ g, DiskAt γ ch X G r φ g → perim γ g = -Lev.jump s.path r ∧ φ pole = skel γ ch X G r) :
    Sk35.DiskSpace γ e s (sideSpace γ ch X G) (skel γ ch X G) (DiskAt γ ch X G) where
  cont := skel_cont S
  proper _ hK hc := skel_proper S hK hc
  union := side_eq S
  metr := side_metr S
  closed r φ g hD := by
    obtain ⟨k, hk, -, h2, -⟩ := disk_iff.1 hD
    refine ⟨fun w hw => ?_, (h2 ▸ chart_cont k : Continuous φ).continuousOn⟩
    rcases S35S4B.closed_cases hw with ⟨z, hz, rfl⟩ | ⟨x, rfl⟩ | rfl
    · rw [side_eq S]; exact .inr ⟨r, φ, g, z, hz, hD, rfl⟩
    · rw [side_eq S]
      refine .inl ?_
      subst h2
      cases k with
      | bead i => exact bead_mem S hk x
      | circ v =>
        obtain ⟨t, ht⟩ := disk_real ch S.up hk x
        exact ⟨t, (skel_pos t).trans ht.symm⟩
      | low v =>
        obtain ⟨t, ht⟩ := disk_real ch S.dn hk x
        exact ⟨_, (skel_neg S t).trans ht.symm⟩
    · rw [(hJ r φ g hD).2]; exact skel_mem ch X G r
  open_inj r φ g hD := by
    obtain ⟨k, -, -, rfl, -⟩ := disk_iff.1 hD
    refine ⟨fun w _ w' _ h => ?_, disjoint_left.2 ?_⟩
    · have := congrArg (co e k) h
      rwa [co_own, co_own] at this
    · rintro _ ⟨w, hw, rfl⟩ ⟨t, ht⟩
      have h1 := skel_off (X := X) (G := G) (ch := ch) k t
      rw [ht, co_own] at h1
      exact h1 hw
  open_disj r φ g r' φ' g' hD hD' hr := by
    obtain ⟨k, -, h1, rfl, -⟩ := disk_iff.1 hD
    obtain ⟨k', -, h1', rfl, -⟩ := disk_iff.1 hD'
    have hne : k ≠ k' := fun h => hr (by rw [h1, h1', h])
    refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨w', -, h⟩
    have h2 := co_off (X := X) (G := G) (ch := ch) hne w'
    rw [h, co_own] at h2
    exact h2 hw
  uniq r φ g φ' g' hD hD' := by
    obtain ⟨k, hk, h1, rfl, rfl⟩ := disk_iff.1 hD
    obtain ⟨k', hk', h1', rfl, rfl⟩ := disk_iff.1 hD'
    obtain rfl := time_inj S.up (S.bank _) hk hk' (h1.symm.trans h1')
    exact ⟨rfl, rfl⟩
  bdry r φ g hD := by
    obtain ⟨k, hk, -, -, h4⟩ := disk_iff.1 hD
    rw [← (hJ r φ g hD).1]
    exact z_bdry (h4 ▸ S.nice k hk) e
  chart r φ g hD a b ha z := by
    obtain ⟨k, hk, -, -, h4⟩ := disk_iff.1 hD
    exact z_chart (h4 ▸ S.nice k hk) e b ha z
  shrink r φ g w hr hD _ x := by
    choose k hk h1 h2 h3 using fun n => disk_iff.1 (hD n)
    have hinj : Function.Injective k := fun m n h => hr (by rw [h1, h1, h])
    rw [tendsto_iff e, tendsto_iff e]
    refine and_congr (tendsto_congr fun n => ?_) (forall_congr' fun k' => tendsto_congr' ?_)
    · rw [h2]; exact chart_fst _ _ _
    · have : ∀ᶠ n in atTop, k n ≠ k' := by
        rw [← Nat.cofinite_eq_atTop]
        exact hinj.tendsto_cofinite.eventually (mem_cofinite.2 (by rw [show {x | x ≠ k'}ᶜ = {k'} by ext; simp]; exact finite_singleton k'))
      filter_upwards [this] with n hn
      rw [h2]; exact co_other hn.symm _ _

end MoT.S35S4A
