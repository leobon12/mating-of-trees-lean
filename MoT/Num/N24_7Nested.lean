import MoT.Num.N24_7Cap

/-!
# 24.7: caps of one passage at one access; they are nested and have the continuation of the passage
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open InteractingSLE.WangWu InteractingSLE.Foundations.ThetaCurve LQGMetric.JordanMap
open N11_4Tfe (Cut loop Bel mem_seg)

namespace MoT.Num.N24_7

/-- The passage `p`, whose part before `s` is far from the bank point `x = p u`. -/
structure Ctx (p : ℝ → ℂ) (x s u u' R : ℝ) : Prop where
  s0 : 0 ≤ s
  su : s < u
  uu : u < u'
  c : ContinuousOn p (Icc 0 u')
  i : InjOn p (Icc 0 u')
  H : ∀ t ∈ Icc 0 u', 0 ≤ (p t).im
  pu : p u = x
  ord : StrictMonoOn (fun t => (p t).re) {t ∈ Icc s u' | (p t).im = 0}
  far : ∀ t ∈ Icc 0 s, p t ∉ Metric.closedBall (x : ℂ) R

/-- The data of one cap at the access `p v`. -/
structure CD (p : ℝ → ℂ) (x s u R v w ζ : ℝ) (S : Set ℂ) : Prop where
  sw : s < w
  wv : w < v
  vu : v ≤ u
  pos : ∀ t ∈ Ico w v, 0 < (p t).im
  p0 : (p v).im = 0
  xz : x < ζ
  Sc : IsClosed S
  Sp : IsPreconnected S
  SB : S ⊆ Metric.closedBall (x : ℂ) R
  SH : ∀ z ∈ S, z = ζ ∨ 0 < z.im
  zS : (ζ : ℂ) ∈ S
  wS : p w ∈ S
  hit : ∀ a ∈ Icc 0 u, p a ∈ S → a = w
  cut : ∃ U, Cut U (p v).re ζ ∧ arc U = p '' Icc w v ∪ S
  FB : p '' Icc w v ⊆ Metric.closedBall (x : ℂ) R

/-- The closed curve and the cap. -/
def Jc (p : ℝ → ℂ) (v w ζ : ℝ) (S : Set ℂ) : Set ℂ := p '' Icc w v ∪ S ∪ (fun x : ℝ => (x : ℂ)) '' Icc (p v).re ζ
def Cp (p : ℝ → ℂ) (v w ζ : ℝ) (S : Set ℂ) : Set ℂ := jordanIn (Jc p v w ζ S)

theorem bel_ball {U : ℝ → ℂ} {y₀ y₁ x R : ℝ} (C : Cut U y₀ y₁) (h : arc U ⊆ Metric.closedBall (x : ℂ) R) :
    loop U y₀ y₁ ⊆ Metric.closedBall (x : ℂ) R ∧ Bel U y₀ y₁ ⊆ Metric.closedBall (x : ℂ) R := by
  have b : (fun x : ℝ => (x : ℂ)) '' Icc y₀ y₁ ⊆ Metric.closedBall (x : ℂ) R := by
    have h0 := h ⟨0, ⟨le_rfl, zero_le_one⟩, C.isArc.2.2.1⟩
    have h1 := h ⟨1, ⟨zero_le_one, le_rfl⟩, C.isArc.2.2.2⟩
    rintro _ ⟨a, ha, rfl⟩
    simp only [Metric.mem_closedBall, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at *
    rw [abs_le] at *
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have l : loop U y₀ y₁ ⊆ Metric.closedBall (x : ℂ) R := by rw [loop_eq C]; exact union_subset h b
  refine ⟨l, union_subset (jordanIn_ball l) fun z hz => b ⟨z.re, Ioo_subset_Icc_self hz.2, Complex.ext rfl (by rw [Complex.ofReal_im, hz.1])⟩⟩

variable {p : ℝ → ℂ} {x s u u' R v w ζ : ℝ} {S : Set ℂ} (K : Ctx p x s u u' R)
include K

namespace CD
variable (D : CD p x s u R v w ζ S)
include D

theorem w0 : 0 ≤ w := K.s0.trans D.sw.le
theorem vu' : v ≤ u' := D.vu.trans K.uu.le
set_option linter.unusedSectionVars false in
theorem zpv : (((p v).re : ℝ) : ℂ) = p v := Complex.ext rfl (by rw [Complex.ofReal_im, D.p0])

set_option linter.unusedSectionVars false in
theorem ex : ∃ U, Cut U (p v).re ζ ∧ arc U = p '' Icc w v ∪ S ∧ Jc p v w ζ S = loop U (p v).re ζ ∧ IsJordanCurve (Jc p v w ζ S) := by
  obtain ⟨U, C, e⟩ := D.cut
  have h : Jc p v w ζ S = loop U (p v).re ζ := by rw [loop_eq C, e]; rfl
  exact ⟨U, C, e, h, h ▸ C.jordan⟩

theorem ball : Cp p v w ζ S ⊆ Metric.closedBall (x : ℂ) R := by
  obtain ⟨U, C, e, h, J⟩ := D.ex K
  rw [Cp, h]; exact jordanIn_ball (bel_ball C (by rw [e]; exact union_subset D.FB D.SB)).1

theorem im_pos {z : ℂ} (hz : z ∈ Cp p v w ζ S) : 0 < z.im := by
  obtain ⟨U, C, e, h, J⟩ := D.ex K
  rw [Cp, h] at hz; exact C.inn_pos hz

theorem base_ball {a : ℝ} (ha : a ∈ Icc (p v).re ζ) : (a : ℂ) ∈ Metric.closedBall (x : ℂ) R := by
  obtain ⟨U, C, e, h, J⟩ := D.ex K
  exact (bel_ball C (by rw [e]; exact union_subset D.FB D.SB)).1 (h ▸ Or.inr ⟨a, ha, rfl⟩)

/-- The history does not enter the cap. -/
theorem hist {a : ℝ} (ha : a ∈ Icc 0 v) : p a ∉ Cp p v w ζ S := by
  obtain ⟨U, C, e, h, J⟩ := D.ex K
  rcases le_or_gt w a with k | k
  · exact fun h => h.1 (Or.inl (Or.inl ⟨a, ⟨k, ha.2⟩, rfl⟩))
  have w0 := D.w0 K
  have hsub : Ico 0 w ⊆ Icc 0 u' := fun b hb => ⟨hb.1, hb.2.le.trans (D.wv.le.trans (D.vu' K))⟩
  have hY : IsPreconnected (p '' Ico 0 w) := isPreconnected_Ico.image _ (K.c.mono hsub)
  have hd : p '' Ico 0 w ⊆ (Jc p v w ζ S)ᶜ := by
    rintro _ ⟨b, hb, rfl⟩ ((⟨c, hc, e⟩ | h) | ⟨c, hc, e⟩)
    · have := K.i ⟨w0.trans hc.1, hc.2.trans (D.vu' K)⟩ (hsub hb) e
      rw [this] at hc; exact absurd hc.1 (not_le.2 hb.2)
    · exact hb.2.ne (D.hit b ⟨hb.1, hb.2.le.trans (D.wv.le.trans D.vu)⟩ h)
    · have hb' := D.base_ball K hc
      simp only at e
      rw [e] at hb'
      have sb : s < b := by by_contra k; exact K.far b ⟨hb.1, not_lt.1 k⟩ hb'
      have := K.ord (a := b) (b := v) ⟨⟨sb.le, (hsub hb).2⟩, by rw [← e]; exact Complex.ofReal_im _⟩ ⟨⟨(D.sw.trans D.wv).le, D.vu' K⟩, D.p0⟩ (hb.2.trans D.wv)
      simp only [← e, Complex.ofReal_re] at this
      exact absurd hc.1 (not_le.2 this)
  intro hin
  have := InteractingSLE.WangWu.IsPreconnected.subset_jordanIn J hY (subset_compl_iff_disjoint_right.1 hd) ⟨p a, ⟨a, ⟨ha.1, k⟩, rfl⟩, hin⟩
  exact K.far 0 ⟨le_rfl, K.s0⟩ (D.ball K (this ⟨0, ⟨le_rfl, K.s0.trans_lt D.sw⟩, rfl⟩))

set_option linter.unusedSectionVars false in
theorem zlt : (p v).re < ζ := by obtain ⟨U, C, -⟩ := D.cut; exact C.lt

/-- Over the forward interval one is in the cap. -/
theorem near {y : ℝ} (hy : y ∈ Ioo (p v).re ζ) : ∃ ε > 0, ∀ z ∈ Metric.ball (y : ℂ) ε, 0 < z.im → z ∈ Cp p v w ζ S := by
  obtain ⟨U, C, e, h, J⟩ := D.ex K
  obtain ⟨ε, hε, k⟩ := C.near hy
  exact ⟨ε, hε, by rwa [Cp, h]⟩

/-- **The cap and its open crosscut are in the open side** after each history which does not meet them. -/
theorem side {q : ℝ → ℂ} {B : Set ℂ} (qv : q v = p v) (hq : ∀ a ∈ Icc 0 v, q a ∉ Cp p v w ζ S ∪ S \ {p w, (ζ : ℂ)}) (hB : Disjoint B (Metric.closedBall (x : ℂ) R)) :
    Cp p v w ζ S ∪ S \ {p w, (ζ : ℂ)} ⊆ forwardSide q B v := by
  obtain ⟨U, C, e, h, J⟩ := D.ex K
  have cl := closure_jordanIn J
  have sub : Cp p v w ζ S ∪ S \ {p w, (ζ : ℂ)} ⊆ H \ (q '' Icc 0 v ∪ B) := by
    intro z hz
    refine ⟨?_, ?_⟩
    · rcases hz with k | k
      · exact D.im_pos K k
      · exact (D.SH z k.1).resolve_left fun e => k.2 (Or.inr e)
    · rintro (⟨a, ha, rfl⟩ | k)
      · exact hq a ha hz
      · exact disjoint_left.1 hB k (hz.elim (fun k => D.ball K k) fun k => D.SB k.1)
  intro z hz
  have hzc : z ∈ closure (Cp p v w ζ S) := by
    rw [Cp, cl]; exact hz.imp id fun k => Or.inl (Or.inr k.1)
  have hp : IsPreconnected (insert z (Cp p v w ζ S)) :=
    (isPreconnected_jordanIn J).subset_closure (subset_insert _ _) (insert_subset hzc subset_closure)
  have hc := hp.subset_connectedComponentIn (mem_insert _ _) (insert_subset (sub hz) (subset_union_left.trans sub))
  refine ⟨sub hz, ζ - (p v).re, sub_pos.2 (D.zlt K), fun y hy => ?_⟩
  rw [qv] at hy
  refine closure_mono ((subset_insert _ _).trans hc) ?_
  rw [Cp, cl]
  exact Or.inr (Or.inr ⟨y, ⟨hy.1.le, by linarith [hy.2]⟩, rfl⟩)

/-- **It is a cap** in the sense of `IsCap`. -/
theorem isCap {ψ : ℂ → ℂ} (hc : RatCrosscut (ψ '' S) (ψ (p w)) (ψ ζ)) : IsCap ψ p v w ζ S (Cp p v w ζ S) := by
  obtain ⟨U, C, e, h, J⟩ := D.ex K
  refine ⟨⟨D.wv, D.pos⟩, D.zlt K, by rw [Cp, h]; exact disk C, hc, fun z hz => ⟨(D.SH z hz.1).resolve_left fun e => hz.2 (Or.inr e), ?_⟩, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact hz.2 (Or.inl (by rw [D.hit a ⟨(D.w0 K).trans ha.1, ha.2.trans D.vu⟩ hz.1]))
  · rw [Cp, frontier_jordanIn J, Jc, union_comm S]

/-- **The passage goes on in the cap**, through `x` and beyond. -/
theorem goes (hout : ∀ r > 0, ∀ᶠ t in 𝓝[>] v, p t ∈ forwardSector p v r ∨ (p t).im = 0 ∧ (p v).re < (p t).re) :
    ∃ t₁ ∈ Ioo u u', p '' Ioc v t₁ ⊆ Cp p v w ζ S ∪ (fun x : ℝ => (x : ℂ)) '' Ioo (p v).re ζ := by
  obtain ⟨U, C, e, h, J⟩ := D.ex K
  have w0 := D.w0 K
  have v0 : 0 < v := w0.trans_lt D.wv
  have cu : ContinuousAt p u := K.c.continuousAt (Icc_mem_nhds (K.s0.trans_lt K.su) K.uu)
  have cv : ContinuousAt p v := K.c.continuousAt (Icc_mem_nhds v0 (D.vu.trans_lt K.uu))
  have uS : p u ∉ S := fun k => (D.wv.trans_le D.vu).ne' (D.hit u ⟨(K.s0.trans_lt K.su).le, le_rfl⟩ k)
  have vS : p v ∉ S := fun k => D.wv.ne' (D.hit v ⟨v0.le, D.vu⟩ k)
  obtain ⟨ε, hε, hu⟩ := Metric.mem_nhds_iff.1 (cu.preimage_mem_nhds (D.Sc.isOpen_compl.mem_nhds uS))
  let t₁ := min (u + ε / 2) ((u + u') / 2)
  have t1 : u < t₁ := lt_min (by linarith) (by linarith [K.uu])
  have t2 : t₁ < u' := (min_le_right _ _).trans_lt (by linarith [K.uu])
  have t3 : t₁ ≤ u + ε / 2 := min_le_left _ _
  have sb : Ioc v t₁ ⊆ Icc 0 u' := fun a ha => ⟨v0.le.trans ha.1.le, ha.2.trans t2.le⟩
  have hd : Disjoint (p '' Ioc v t₁) (arc U) := by
    rw [e, disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ (⟨b, hb, k⟩ | k)
    · have := K.i ⟨w0.trans hb.1, hb.2.trans (D.vu' K)⟩ (sb ha) k
      rw [this] at hb; exact absurd hb.2 (not_le.2 ha.1)
    · rcases le_or_gt a u with m | m
      · have := D.hit a ⟨(sb ha).1, m⟩ k; linarith [ha.1, D.wv]
      · exact hu (show a ∈ Metric.ball u ε by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith [ha.2]) k
  have hBel : Cp p v w ζ S ∪ (fun x : ℝ => (x : ℂ)) '' Ioo (p v).re ζ = Bel U (p v).re ζ := by
    rw [Bel, Cp, h]; congr 1; ext z
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨Complex.ofReal_im _, by rwa [Complex.ofReal_re]⟩
    · rintro ⟨h1, h2⟩; exact ⟨z.re, h2, Complex.ext rfl (by rw [Complex.ofReal_im, h1])⟩
  refine ⟨t₁, ⟨t1, t2⟩, ?_⟩
  rw [hBel]
  refine sep' C (isPreconnected_Ioc.image _ (K.c.mono sb)) (by rintro _ ⟨a, ha, rfl⟩; exact K.H a (sb ha)) hd ?_
  -- one time shortly after `v`
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 D.Sc.isOpen_compl _ vS
  have ev1 : ∀ᶠ t in 𝓝[>] v, t ∈ Ioc v t₁ := Ioc_mem_nhdsGT (D.vu.trans_lt t1)
  have ev2 : ∀ᶠ t in 𝓝[>] v, (p t).re < ζ := nhdsWithin_le_nhds ((Complex.continuous_re.continuousAt.comp cv).preimage_mem_nhds (Iio_mem_nhds (D.zlt K)))
  obtain ⟨t, ht, ht1, ht2⟩ := ((hout r hr).and (ev1.and ev2)).exists
  refine ⟨p t, ⟨t, ht1, rfl⟩, ?_⟩
  rcases ht with ⟨hz, ε', hε', hcl⟩ | ⟨h1, h2⟩
  · set G := (H ∩ Metric.ball (p v) r) \ p '' Icc 0 v with hG
    have kG : connectedComponentIn G (p t) ⊆ G := connectedComponentIn_subset _ _
    refine sep' C (Y := connectedComponentIn G (p t)) isPreconnected_connectedComponentIn (fun z hz => le_of_lt (kG hz).1.1) ?_ ?_ (mem_connectedComponentIn hz)
    · rw [e, disjoint_left]
      rintro z hz (⟨a, ha, k⟩ | k)
      · exact (kG hz).2 ⟨a, ⟨w0.trans ha.1, ha.2⟩, k⟩
      · exact hrS (kG hz).1.2 k
    · obtain ⟨y, y1, y2⟩ := exists_between (lt_min (by linarith : (p v).re < (p v).re + ε') (D.zlt K))
      obtain ⟨η, hη, hn⟩ := D.near K ⟨y1, y2.trans_le (min_le_right _ _)⟩
      obtain ⟨z, z1, z2⟩ := mem_closure_iff.1 (hcl y ⟨y1, y2.trans_le (min_le_left _ _)⟩) _ Metric.isOpen_ball (Metric.mem_ball_self hη)
      exact ⟨z, z2, hBel ▸ Or.inl (hn z z1 (kG z2).1.1)⟩
  · exact Or.inr ⟨h1, h2, ht2⟩

end CD

/-- **Two caps at one access are nested.** -/
theorem nest {w' ζ' : ℝ} {S' : Set ℂ} (D : CD p x s u R v w ζ S) (D' : CD p x s u R v w' ζ' S') (hw : w < w') (hS : Disjoint S S') :
    ζ' < ζ ∧ Cp p v w' ζ' S' ⊆ Cp p v w ζ S ∧ Disjoint (closure (Cp p v w' ζ' S')) S := by
  obtain ⟨U, C, e, h, J⟩ := D.ex K
  obtain ⟨U', C', e', h', J'⟩ := D'.ex K
  have w0 := D.w0 K
  -- the outer crosscut does not enter the inner cap
  have key : ¬ (S ∩ Bel U' (p v).re ζ').Nonempty := fun hm => by
    have := sep' C' D.Sp (fun z hz => (D.SH z hz).elim (fun k => by rw [k]; exact (Complex.ofReal_im _).ge) le_of_lt) (by
      rw [e', disjoint_left]
      rintro z hz (⟨a, ha, rfl⟩ | k)
      · have := D.hit a ⟨(D'.w0 K).trans ha.1, ha.2.trans D.vu⟩ hz
        rw [this] at ha; exact absurd ha.1 (not_le.2 hw)
      · exact disjoint_left.1 hS hz k) hm D.wS
    rcases this with k | k
    · rw [← h'] at k; exact D'.hist K ⟨w0, D.wv.le⟩ k
    · exact absurd k.1 (D.pos w ⟨le_rfl, D.wv⟩).ne'
  have hz : ζ' < ζ := by
    by_contra k
    rcases (not_lt.1 k).eq_or_lt with k | k
    · exact disjoint_left.1 hS D.zS (k ▸ D'.zS)
    · exact key ⟨ζ, D.zS, Or.inr ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact ⟨D.zlt K, k⟩⟩⟩
  have hSC : ∀ z ∈ S, z ∉ Cp p v w' ζ' S' := fun z hz k => key ⟨z, hz, Or.inl (by rwa [← h'])⟩
  refine ⟨hz, ?_, ?_⟩
  · have hd : Cp p v w' ζ' S' ⊆ (Jc p v w ζ S)ᶜ := by
      rintro z k ((⟨a, ha, rfl⟩ | m) | ⟨a, ha, rfl⟩)
      · exact D'.hist K ⟨w0.trans ha.1, ha.2⟩ k
      · exact hSC z m k
      · exact (D'.im_pos K k).ne' (Complex.ofReal_im _)
    refine (subset_jordanIn_or_subset_jordanOut J (isPreconnected_jordanIn J') hd).resolve_right fun hO => ?_
    obtain ⟨y, y1, y2⟩ := exists_between (D'.zlt K)
    obtain ⟨ε, hε, n1⟩ := D.near K ⟨y1, y2.trans hz⟩
    obtain ⟨ε', hε', n2⟩ := D'.near K ⟨y1, y2⟩
    have hm := lt_min hε hε'
    have im : 0 < (⟨y, min ε ε' / 2⟩ : ℂ).im := half_pos hm
    have hb : dist (⟨y, min ε ε' / 2⟩ : ℂ) y < min ε ε' := by
      rw [Complex.dist_of_re_eq (by simp)]; simp only [Complex.ofReal_im, Real.dist_eq, sub_zero]; rw [abs_of_pos im]; exact half_lt_self hm
    exact disjoint_left.1 (disjoint_jordanIn_jordanOut _) (n1 _ (hb.trans_le (min_le_left _ _)) im) (hO (n2 _ (hb.trans_le (min_le_right _ _)) im))
  · rw [Cp, closure_jordanIn J', disjoint_left]
    rintro z (k | (⟨a, ha, rfl⟩ | k) | ⟨a, ha, rfl⟩) hz'
    · exact hSC z hz' k
    · have := D.hit a ⟨(D'.w0 K).trans ha.1, ha.2.trans D.vu⟩ hz'
      rw [this] at ha; exact absurd ha.1 (not_le.2 hw)
    · exact disjoint_left.1 hS hz' k
    · rcases D.SH _ hz' with k | k
      · have := Complex.ofReal_injective k; linarith [ha.2]
      · exact absurd (Complex.ofReal_im a) k.ne'

end MoT.Num.N24_7
