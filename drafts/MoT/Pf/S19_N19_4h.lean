import MoT.Pf.S19_N19_4f
import IGBlueprint.ContourCells
import IGBlueprint.Lib.N34_4BandAssembly
import IGBlueprint.Lib.N34_3_SepTools

/-!
# The chart of a lens, read from the closed lens

The inverse of the chart of a lens takes the closed lens into the closed half-plane, the first wall to the positive
ray and the second one to the negative ray (or to the two ends). For a bounded lens this uses its two corners
(`room_corners`, `corner`); for a lens which is a whole strip the two ends are the ends of the lines.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology IGBlueprint
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N34_4 (RoomCorners room_corners)

open private line_arc packed_inj packed_cont from IGBlueprint.Lib.N34_4RoomCorners

namespace MoT.Pf.S19_N19_4h

/-- What the walk needs of the chart of a lens on the walls `a`, `c`. -/
structure LensChart (a c : Passage) (D : Set ℂ) (f : SphereMap) (g : ℂ → Sph) : Prop where
  cont : ContinuousOn g (closure D)
  maps : MapsTo g (closure D) (closure half)
  val : ∀ w ∈ closure D, f (g w) = pt (Complex.exp w)
  onA : ∀ p ∈ closure D, p ∈ range a.pos →
    g p = pt 0 ∨ g p = pole ∨ ∃ r : ℝ, 0 < r ∧ g p = realPt (Side.right.sign * r)
  onC : ∀ p ∈ closure D, p ∈ range c.pos →
    g p = pt 0 ∨ g p = pole ∨ ∃ r : ℝ, 0 < r ∧ g p = realPt (Side.left.sign * r)
  arcA : ∀ t, a.pos t ∈ closure D → g (a.pos t) ≠ pt 0 → g (a.pos t) ≠ pole → ∀ᶠ t' in 𝓝 t, a.pos t' ∈ closure D
  arcC : ∀ t, c.pos t ∈ closure D → g (c.pos t) ≠ pt 0 → g (c.pos t) ≠ pole → ∀ᶠ t' in 𝓝 t, c.pos t' ∈ closure D

/-- A chart which differs by a dilation. -/
theorem LensChart.dilate {a c : Passage} {D : Set ℂ} {f f0 : SphereMap} {g : ℂ → Sph} (H : LensChart a c D f0 g)
    {k : ℝ} (hk : 0 < k) (hf : ∀ x ∈ closure half, f0 x = f (dilation k x)) :
    LensChart a c D f (dilation k ∘ g) := by
  have h0 : dilation k (pt 0) = pt 0 := by
    show pt ((k : ℂ) * 0) = pt 0
    rw [mul_zero]
  have hp : dilation k pole = pole := rfl
  have hr : ∀ x, dilation k (realPt x) = realPt (k * x) := fun x => by
    show pt ((k : ℂ) * (x : ℂ)) = pt ((k * x : ℝ) : ℂ)
    rw [Complex.ofReal_mul]
  have hcont : Continuous (dilation k) :=
    (Homeomorph.onePointCongr (Homeomorph.mulLeft₀ (k : ℂ) (Complex.ofReal_ne_zero.2 hk.ne'))).continuous
  have hmaps : MapsTo (dilation k) (closure half) (closure half) := by
    intro x hx
    rw [IGBlueprint.Lib.N29_5.closure_half] at hx ⊢
    rcases hx with rfl | ⟨z, hz, rfl⟩
    · exact mem_insert _ _
    · refine mem_insert_of_mem _ ⟨(k : ℂ) * z, ?_, rfl⟩
      simpa [Complex.mul_im] using mul_nonneg hk.le hz
  have zero : ∀ w, g w = pt 0 → (dilation k ∘ g) w = pt 0 := fun w h => by rw [Function.comp_apply, h, h0]
  have inf : ∀ w, g w = pole → (dilation k ∘ g) w = pole := fun w h => by rw [Function.comp_apply, h, hp]
  have wall : ∀ (σ : Side) w, (g w = pt 0 ∨ g w = pole ∨ ∃ r : ℝ, 0 < r ∧ g w = realPt (σ.sign * r)) →
      (dilation k ∘ g) w = pt 0 ∨ (dilation k ∘ g) w = pole ∨
        ∃ r : ℝ, 0 < r ∧ (dilation k ∘ g) w = realPt (σ.sign * r) := by
    rintro σ w (h | h | ⟨r, hr0, h⟩)
    · exact Or.inl (zero w h)
    · exact Or.inr (Or.inl (inf w h))
    · refine Or.inr (Or.inr ⟨k * r, mul_pos hk hr0, ?_⟩)
      rw [Function.comp_apply, h, hr, mul_left_comm]
  exact ⟨hcont.comp_continuousOn H.cont, hmaps.comp H.maps,
    fun w hw => (hf _ (H.maps hw)).symm.trans (H.val w hw),
    fun p hp' h => wall .right p (H.onA p hp' h), fun p hp' h => wall .left p (H.onC p hp' h),
    fun t ht h1 h2 => H.arcA t ht (fun h => h1 (zero _ h)) (fun h => h2 (inf _ h)),
    fun t ht h1 h2 => H.arcC t ht (fun h => h1 (zero _ h)) (fun h => h2 (inf _ h))⟩

/-- A point on both walls goes to `0` or to `∞`. -/
theorem LensChart.bad {a c : Passage} {D : Set ℂ} {f : SphereMap} {g : ℂ → Sph} (H : LensChart a c D f g) :
    ∀ p ∈ closure D, p ∈ range a.pos → p ∈ range c.pos → g p = pt 0 ∨ g p = pole := by
  intro p hp h1 h2
  rcases H.onA p hp h1 with h | h | ⟨r, hr, h⟩
  · exact Or.inl h
  · exact Or.inr h
  rcases H.onC p hp h2 with h' | h' | ⟨s, hs, h'⟩
  · exact Or.inl h'
  · exact Or.inr h'
  have := Complex.ofReal_injective (OnePoint.coe_injective (h.symm.trans h'))
  simp only [Side.sign] at this
  linarith

/-- The inverse of the chart, on the closed lens. -/
theorem inverse_chart (l : Lens) (hv : l.valid) :
    ∃ g : ℂ → Sph, ContinuousOn g (closure (points l.dom)) ∧ MapsTo g (closure (points l.dom)) (closure half) ∧
      (∀ w ∈ closure (points l.dom), l.chartAt 0 (g w) = pt (Complex.exp w)) ∧
      (∀ w ∈ closure (points l.dom), l.chart (g w) = packed w) ∧
      ∀ w, ∀ x ∈ closure half, l.chart x = packed w → w ∈ closure (points l.dom) → g w = x := by
  have hb := hv.2.2.2.1
  have hcont := hv.2.2.1
  have hmem : ∀ w ∈ closure (points l.dom), packed w ∈ closure l.room := fun w hw =>
    map_mem_closure packed_cont hw fun q hq => mem_image_of_mem _ hq
  set g : ℂ → Sph := fun w => Function.invFunOn l.chart (closure half) (packed w) with hg
  have hgm : ∀ w ∈ closure (points l.dom), g w ∈ closure half ∧ l.chart (g w) = packed w := fun w hw =>
    Function.invFunOn_pos (hb.surjOn (hmem w hw))
  have huniq : ∀ w, ∀ x ∈ closure half, l.chart x = packed w → w ∈ closure (points l.dom) → g w = x :=
    fun w x hx h hw => hb.injOn (hgm w hw).1 hx ((hgm w hw).2.trans h.symm)
  refine ⟨g, ?_, fun w hw => (hgm w hw).1, fun w hw => ?_, fun w hw => (hgm w hw).2, huniq⟩
  · refine continuousOn_iff_isClosed.2 fun C hC => ?_
    have hK : IsCompact (C ∩ closure half) := (isClosed_closure.isCompact).inter_left hC
    have himg : IsClosed (l.chart '' (C ∩ closure half)) :=
      (hK.image_of_continuousOn (hcont.mono inter_subset_right)).isClosed
    refine ⟨packed ⁻¹' (l.chart '' (C ∩ closure half)), himg.preimage packed_cont, ?_⟩
    ext w
    refine ⟨fun ⟨h, hw⟩ => ⟨⟨g w, ⟨h, (hgm w hw).1⟩, (hgm w hw).2⟩, hw⟩, fun ⟨⟨x, hx, e⟩, hw⟩ => ⟨?_, hw⟩⟩
    show g w ∈ C
    rw [huniq w x hx.2 e hw]
    exact hx.1
  · show translate 0 (expPacked (l.chart (g w))) = pt (Complex.exp w)
    rw [(hgm w hw).2, IGBlueprint.Lib.N34_4.translate_expPacked_packed, add_zero]

private lemma zero_mem : pt 0 ∈ closure half := by
  rw [IGBlueprint.Lib.N29_5.closure_half]
  exact mem_insert_of_mem _ (mem_image_of_mem _ (by simp))

private lemma pole_mem : pole ∈ closure half := by
  rw [IGBlueprint.Lib.N29_5.closure_half]
  exact mem_insert _ _

private lemma real_mem (x : ℝ) : realPt x ∈ closure half := by
  rw [IGBlueprint.Lib.N29_5.closure_half]
  exact mem_insert_of_mem _ (mem_image_of_mem _ (by simp))

/-- A wall point on a bank goes to the ray of the bank. -/
private lemma on_bank {l : Lens} {g : ℂ → Sph} {D : Set ℂ} {s : Side} {p : ℂ} (hp : p ∈ closure D)
    (huniq : ∀ w, ∀ x ∈ closure half, l.chart x = packed w → w ∈ closure D → g w = x)
    (h : packed p ∈ bank l.chart s) : ∃ r : ℝ, 0 < r ∧ g p = realPt (s.sign * r) := by
  obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h
  have hs : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  refine ⟨s.sign * x, hx, ?_⟩
  rw [← mul_assoc, hs, one_mul]
  exact huniq p _ (real_mem x) e hp

/-- **The chart of a bounded lens.** -/
theorem chart_bounded (l : Lens) (a c : Passage) (ha : a.line) (hc : c.line) (hl : l.incident a c)
    (hcpt : IsCompact (closure (points l.dom))) (hac : range a.pos ⊆ closure (downSet c.pos))
    (hca : range c.pos ⊆ closure (upSet a.pos))
    (norun_a : ∀ p q, p < q → ¬ a.pos '' Icc p q ⊆ range c.pos)
    (norun_c : ∀ p q, p < q → ¬ c.pos '' Icc p q ⊆ range a.pos) :
    ∃ g : ℂ → Sph, LensChart a c (points l.dom) (l.chartAt 0) g := by
  have hpa := IGBlueprint.Lib.N29_5.properLine_of_line ha
  have hpc := IGBlueprint.Lib.N29_5.properLine_of_line hc
  obtain ⟨c0, c1, s0, s1, t0, t1, e0, e1, R⟩ := room_corners l a c ha hc hl hcpt
  obtain ⟨hv, hcomp, hprea, hprec, hoa, hoc⟩ := hl
  obtain ⟨g, hg, hgm, hfg, hch, huniq⟩ := inverse_chart l hv
  obtain ⟨u0, -, hD⟩ := hcomp
  rw [e0, e1] at hprea hprec hoa hoc
  have hne : c0 ≠ c1 := by
    intro h
    have : l.chart (pt 0) = l.chart pole := show l.entry = l.exit by rw [e0, e1, h]
    exact OnePoint.coe_ne_infty (0 : ℂ) (hv.2.2.2.1.injOn zero_mem pole_mem this)
  obtain ⟨p0, p1, hp, a0, a1, haop⟩ := line_arc ha hne hprea
  obtain ⟨q0, q1, hq, b0, b1, hcop⟩ := line_arc hc hne hprec
  have hbankR : bank l.chart .right = packed '' (a.pos '' Ioo p0 p1) := hoa.symm.trans haop
  have hbankL : bank l.chart .left = packed '' (c.pos '' Ioo q0 q1) := hoc.symm.trans hcop
  -- the two ends of the chart
  have hc0 : c0 ∈ closure (points l.dom) := by
    have h1 : a.pos s0 ∈ closure (a.pos '' Ioo s0 s1) :=
      image_closure_subset_closure_image hpa.cont
        (mem_image_of_mem _ (by rw [closure_Ioo R.s_lt.ne]; exact ⟨le_rfl, R.s_lt.le⟩))
    rw [R.a0] at h1
    exact closure_minimal R.a_mem isClosed_closure h1
  have hc1 : c1 ∈ closure (points l.dom) := by
    have h1 : a.pos s1 ∈ closure (a.pos '' Ioo s0 s1) :=
      image_closure_subset_closure_image hpa.cont
        (mem_image_of_mem _ (by rw [closure_Ioo R.s_lt.ne]; exact ⟨R.s_lt.le, le_rfl⟩))
    rw [R.a1] at h1
    exact closure_minimal R.a_mem isClosed_closure h1
  have g0 : g c0 = pt 0 := huniq c0 _ zero_mem e0 hc0
  have g1 : g c1 = pole := huniq c1 _ pole_mem e1 hc1
  -- the walls are off the open lens
  have hDo : IsOpen (points l.dom) := l.dom.isOpen
  have hsub : points l.dom ⊆ upSet a.pos ∩ downSet c.pos := hD ▸ connectedComponentIn_subset _ _
  have offa : ∀ p ∈ range a.pos, p ∉ upSet a.pos := fun p h h' =>
    (Set.ext_iff.1 hpa.sides'.2.2.2.1 p).1 (Or.inl h') h
  have offc : ∀ p ∈ range c.pos, p ∉ downSet c.pos := fun p h h' =>
    (Set.ext_iff.1 hpc.sides'.2.2.2.1 p).1 (Or.inr h') h
  have key : ∀ p ∈ closure (points l.dom), p ∉ points l.dom →
      p ∈ a.pos '' Icc s0 s1 ∨ p ∈ c.pos '' Icc t0 t1 := fun p h h' =>
    R.front (by rw [hDo.frontier_eq]; exact ⟨h, h'⟩)
  have cor : ∀ p ∈ closure (points l.dom), p ∈ range a.pos → p ∈ range c.pos → g p = pt 0 ∨ g p = pole :=
    fun p h h1 h2 => by
      rcases MoT.Pf.S19_N19_4f.corner hpa hpc hD R hac hca norun_a norun_c h h1 h2 with rfl | rfl
      · exact Or.inl g0
      · exact Or.inr g1
  have arcA : ∀ t, a.pos t ∈ closure (points l.dom) → g (a.pos t) ≠ pt 0 → g (a.pos t) ≠ pole →
      ∀ᶠ t' in 𝓝 t, a.pos t' ∈ closure (points l.dom) := by
    intro t ht h0 h1
    have hpD : a.pos t ∉ points l.dom := fun h => offa _ (mem_range_self t) (hsub h).1
    rcases key _ ht hpD with ⟨s, hs, h⟩ | h
    · obtain rfl := hpa.inj h
      have l0 : s0 < s := lt_of_le_of_ne hs.1 fun e => h0 (by rw [← e, R.a0, g0])
      have l1 : s < s1 := lt_of_le_of_ne hs.2 fun e => h1 (by rw [e, R.a1, g1])
      filter_upwards [Ioo_mem_nhds l0 l1] with t' ht'
      exact R.a_mem (mem_image_of_mem _ ht')
    · rcases cor _ ht (mem_range_self t) (image_subset_range _ _ h) with h | h
      exacts [absurd h h0, absurd h h1]
  have arcC : ∀ t, c.pos t ∈ closure (points l.dom) → g (c.pos t) ≠ pt 0 → g (c.pos t) ≠ pole →
      ∀ᶠ t' in 𝓝 t, c.pos t' ∈ closure (points l.dom) := by
    intro t ht h0 h1
    have hpD : c.pos t ∉ points l.dom := fun h => offc _ (mem_range_self t) (hsub h).2
    rcases key _ ht hpD with h | ⟨s, hs, h⟩
    · rcases cor _ ht (image_subset_range _ _ h) (mem_range_self t) with h | h
      exacts [absurd h h0, absurd h h1]
    · obtain rfl := hpc.inj h
      have l0 : t0 < s := lt_of_le_of_ne hs.1 fun e => h0 (by rw [← e, R.b0, g0])
      have l1 : s < t1 := lt_of_le_of_ne hs.2 fun e => h1 (by rw [e, R.b1, g1])
      filter_upwards [Ioo_mem_nhds l0 l1] with t' ht'
      exact R.b_mem (mem_image_of_mem _ ht')
  refine ⟨g, hg, hgm, hfg, fun p hp h1 => ?_, fun p hp h2 => ?_, arcA, arcC⟩
  · have hpD : p ∉ points l.dom := fun h => offa p h1 (hsub h).1
    rcases key p hp hpD with ⟨s, hs, rfl⟩ | h
    · rcases eq_or_lt_of_le hs.1 with h | h
      · exact Or.inl (by rw [← h, R.a0, g0])
      rcases eq_or_lt_of_le hs.2 with h' | h'
      · exact Or.inr (Or.inl (by rw [h', R.a1, g1]))
      refine Or.inr (Or.inr (on_bank hp huniq ?_))
      have h3 : l.chart (g (a.pos s)) = packed (a.pos s) := hch _ hp
      -- the segment of the wall between the marks is the one of the corners
      have hm : a.pos s ∈ a.pos '' Ioo p0 p1 := by
        have hinj := hpa.inj
        have i0 : s0 = p0 := hinj (R.a0.trans a0.symm)
        have i1 : s1 = p1 := hinj (R.a1.trans a1.symm)
        exact mem_image_of_mem _ (i0 ▸ i1 ▸ ⟨h, h'⟩)
      rw [hbankR]
      exact mem_image_of_mem _ hm
    · rcases cor _ hp h1 (image_subset_range _ _ h) with h | h
      exacts [Or.inl h, Or.inr (Or.inl h)]
  · have hpD : p ∉ points l.dom := fun h => offc p h2 (hsub h).2
    rcases key p hp hpD with h | ⟨s, hs, rfl⟩
    · rcases cor _ hp (image_subset_range _ _ h) h2 with h | h
      exacts [Or.inl h, Or.inr (Or.inl h)]
    · rcases eq_or_lt_of_le hs.1 with h | h
      · exact Or.inl (by rw [← h, R.b0, g0])
      rcases eq_or_lt_of_le hs.2 with h' | h'
      · exact Or.inr (Or.inl (by rw [h', R.b1, g1]))
      refine Or.inr (Or.inr (on_bank hp huniq ?_))
      have hm : c.pos s ∈ c.pos '' Ioo q0 q1 := by
        have hinj := hpc.inj
        have i0 : t0 = q0 := hinj (R.b0.trans b0.symm)
        have i1 : t1 = q1 := hinj (R.b1.trans b1.symm)
        exact mem_image_of_mem _ (i0 ▸ i1 ▸ ⟨h, h'⟩)
      rw [hbankL]
      exact mem_image_of_mem _ hm

/-- The whole line between its two ends. -/
private lemma whole_line {a : Passage} (ha : a.line) :
    packed '' range a.pos ⊆ (a.packedLine.between (pt (-1)) (pt 1)).openTrace := by
  have hp := IGBlueprint.Lib.N29_5.properLine_of_line ha
  have hf := IGBlueprint.Lib.N29_5.line_facts hp
  obtain ⟨-, -, -, -, hop⟩ := IGBlueprint.Lib.N29_5.curve_facts hf.1 hf.2
  have e0 : IGBlueprint.Lib.N29_5.packedPath a.pos 0 = pt (-1) := by
    unfold IGBlueprint.Lib.N29_5.packedPath IGBlueprint.Lib.N29_5.phi
    rw [if_pos le_rfl]
  have e1 : IGBlueprint.Lib.N29_5.packedPath a.pos 1 = pt 1 := by
    unfold IGBlueprint.Lib.N29_5.packedPath IGBlueprint.Lib.N29_5.phi
    rw [if_neg (not_le.2 one_pos), if_pos le_rfl]
  rw [IGBlueprint.Lib.N29_5.packedLine_eq, ← e0, ← e1,
    hop 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ one_pos]
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
  have hw := IGBlueprint.Lib.N29_5.logistic_mem s
  refine ⟨_, hw, ?_⟩
  rw [IGBlueprint.Lib.N29_5.packed_eq]
  show pt (IGBlueprint.Lib.N29_5.phi a.pos _) = pt _
  rw [IGBlueprint.Lib.N29_5.phi_of_mem _ hw, IGBlueprint.Lib.N29_5.logit_logistic]

/-- **The chart of a lens which is a strip.** -/
theorem chart_strip (l : Lens) (a c : Passage) (ha : a.line) (hc : c.line) (hl : l.incident a c) {V : Region}
    (hs : StripChart (l.chartAt 0) V (pt 0) pole) :
    ∃ g : ℂ → Sph, LensChart a c (points l.dom) (l.chartAt 0) g := by
  obtain ⟨hv, -, hprea, hprec, hoa, hoc⟩ := hl
  obtain ⟨g, hg, hgm, hfg, hch, huniq⟩ := inverse_chart l hv
  -- the two ends of the chart are the ends of the lines
  have ends : ∀ x : Sph, translate 0 (expPacked x) = pt 0 → x = pt (-1) := by
    intro x hx
    unfold expPacked at hx
    split_ifs at hx with h1 h2
    · exact h1
    · exact absurd hx.symm (OnePoint.coe_ne_infty (0 : ℂ))
    · have : Complex.exp (unpack x) + 0 = 0 := OnePoint.coe_injective hx
      rw [add_zero] at this
      exact absurd this (Complex.exp_ne_zero _)
  have ends' : ∀ x : Sph, translate 0 (expPacked x) = pole → x = pt 1 := by
    intro x hx
    unfold expPacked at hx
    split_ifs at hx with h1 h2
    · exact absurd hx (OnePoint.coe_ne_infty _)
    · exact h2
    · exact absurd hx (OnePoint.coe_ne_infty _)
  have e0 : l.entry = pt (-1) := ends _ hs.1.2.1
  have e1 : l.exit = pt 1 := ends' _ hs.1.2.2
  rw [e0, e1] at hoa hoc
  have inD : ∀ (s : Side) (q : Passage), packed '' range q.pos ⊆ bank l.chart s → ∀ t, q.pos t ∈ closure (points l.dom) := by
    intro s q h t
    obtain ⟨_, ⟨x, -, rfl⟩, e⟩ := h (mem_image_of_mem _ (mem_range_self t))
    refine IGBlueprint.Lib.N34_3.mem_closure_of_packed ?_
    change packed (q.pos t) ∈ closure l.room
    rw [← e]
    exact hv.2.2.2.1.mapsTo (real_mem x)
  have hA : packed '' range a.pos ⊆ bank l.chart .right := hoa ▸ whole_line ha
  have hC : packed '' range c.pos ⊆ bank l.chart .left := hoc ▸ whole_line hc
  exact ⟨g, hg, hgm, hfg,
    fun p hp h1 => Or.inr (Or.inr (on_bank hp huniq (hA (mem_image_of_mem _ h1)))),
    fun p hp h2 => Or.inr (Or.inr (on_bank hp huniq (hC (mem_image_of_mem _ h2)))),
    fun t _ _ _ => Eventually.of_forall (inD _ _ hA), fun t _ _ _ => Eventually.of_forall (inD _ _ hC)⟩

end MoT.Pf.S19_N19_4h
