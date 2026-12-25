import QuantumZipper.Proofs.Complex.TopoJaniszewski
import QuantumZipper.Proofs.Complex.TopoSep
import Mathlib

/-!
# A compact, uniformly locally connected set cuts out only finitely many large domains

`finite_big`: let `E` be compact and uniformly locally connected. Disjoint connected open sets off `E` with frontier in `E`, all in one ball and all of
diameter at least `r`, are finitely many. Infinitely many of them would cross one circle; the arcs of the late ones are short, so their ends are joined by
small continua in `E`, and Janiszewski's theorem gives a passage where there is none.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric QuantumZipper.CA.Topo

namespace MoT.N30

/-- The circle of centre `p` and radius `R`. -/
def circ (p : ℂ) (R t : ℝ) : ℂ := p + R * Complex.exp (t * Complex.I)

theorem circ_cont (p : ℂ) (R : ℝ) : Continuous (circ p R) := by unfold circ; fun_prop

theorem circ_dist (p : ℂ) {R : ℝ} (hR : 0 < R) (t : ℝ) : dist (circ p R t) p = R := by
  simp [circ, dist_eq_norm, Complex.norm_exp_ofReal_mul_I, abs_of_pos hR]

theorem circ_lip (p : ℂ) {R : ℝ} (hR : 0 < R) (s t : ℝ) : dist (circ p R s) (circ p R t) ≤ R * |s - t| := by
  have h : circ p R s - circ p R t = R * (Complex.exp (t * Complex.I) * (Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1)) := by
    unfold circ
    rw [mul_sub, ← Complex.exp_add]; push_cast; ring_nf
  rw [dist_eq_norm, h, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  exact mul_le_mul_of_nonneg_left (Real.norm_exp_I_mul_ofReal_sub_one_le) hR.le

theorem circ_onto (p : ℂ) {R : ℝ} {w : ℂ} (h : dist w p = R) : ∃ t : ℝ, circ p R t = w := by
  refine ⟨(w - p).arg, ?_⟩
  unfold circ
  rw [← h, dist_eq_norm, Complex.norm_mul_exp_arg_mul_I]; ring

theorem circ_per (p : ℂ) (R t : ℝ) (n : ℤ) : circ p R (t + n * (2 * Real.pi)) = circ p R t := by
  unfold circ
  congr 2
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

/-- The outside of a disk is connected. -/
theorem out_conn (p : ℂ) (R : ℝ) : IsPreconnected (closedBall p R)ᶜ := by
  rcases lt_or_ge R 0 with h | h
  · rw [closedBall_eq_empty.2 h, compl_empty]; exact isPreconnected_univ
  have e : (closedBall p R)ᶜ = (fun q : ℝ × ℝ => circ p q.1 q.2) '' (Ioi R ×ˢ univ) := by
    ext w
    simp only [mem_compl_iff, mem_closedBall, not_le, mem_image, mem_prod, mem_Ioi, mem_univ, and_true, Prod.exists]
    constructor
    · intro hw
      obtain ⟨t, ht⟩ := circ_onto p (w := w) rfl
      exact ⟨_, t, hw, ht⟩
    · rintro ⟨s, t, hs, rfl⟩
      rwa [circ_dist p (h.trans_lt hs)]
  rw [e]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by unfold circ; fun_prop)

theorem mem_cc {F S : Set ℂ} {a b : ℂ} (hS : IsPreconnected S) (h : S ⊆ F) (ha : a ∈ S) (hb : b ∈ S) : b ∈ connectedComponentIn F a :=
  hS.subset_connectedComponentIn ha h hb

variable {E U : Set ℂ}

/-- One arc of the circle in `U`. -/
structure Arc (E U : Set ℂ) (p : ℂ) (R κ : ℝ) (q : ℝ × ℝ) : Prop where
  le : q.1 ≤ q.2
  short : q.2 - q.1 ≤ κ
  left : circ p R q.1 ∈ E
  right : circ p R q.2 ∈ E
  inU : ∀ t ∈ Ioo q.1 q.2, circ p R t ∈ U

/-- Every point of the circle in `U` lies in a short arc, if `U` contains no long arc. -/
theorem exists_arc (hU : IsOpen U) (hf : frontier U ⊆ E) {p : ℂ} {R κ : ℝ}
    (hn : ∀ s : ℝ, ¬ ∀ t ∈ Icc s (s + κ), circ p R t ∈ U) {θ : ℝ} (hθ : circ p R θ ∈ U) :
    ∃ q : ℝ × ℝ, Arc E U p R (2 * κ) q ∧ θ ∈ Ioo q.1 q.2 := by
  have hO : IsOpen {t | circ p R t ∈ U} := hU.preimage (circ_cont p R)
  have hu := hn (θ - κ)
  have hv := hn θ
  push Not at hu hv
  obtain ⟨u, ⟨hu1, hu2⟩, hu⟩ := hu
  obtain ⟨v, ⟨hv1, hv2⟩, hv⟩ := hv
  have hcl : IsClosed {t | circ p R t ∉ U} := hO.isClosed_compl
  have c1 : IsCompact (Icc (θ - κ) θ ∩ {t | circ p R t ∉ U}) := isCompact_Icc.inter_right hcl
  have c2 : IsCompact (Icc θ (θ + κ) ∩ {t | circ p R t ∉ U}) := isCompact_Icc.inter_right hcl
  obtain ⟨α, hα⟩ := c1.exists_isGreatest ⟨u, ⟨by linarith, by linarith⟩, hu⟩
  obtain ⟨β, hβ⟩ := c2.exists_isLeast ⟨v, ⟨by linarith, by linarith⟩, hv⟩
  have h1 : α < θ := lt_of_le_of_ne hα.1.1.2 fun h => hα.1.2 (h ▸ hθ)
  have h2 : θ < β := lt_of_le_of_ne hβ.1.1.1 fun h => hβ.1.2 (h ▸ hθ)
  have hin : ∀ t ∈ Ioo α β, circ p R t ∈ U := fun t ht => by
    by_contra h
    rcases le_total t θ with h3 | h3
    · exact absurd (hα.2 ⟨⟨by linarith [hα.1.1.1, ht.1], h3⟩, h⟩) (not_le.2 ht.1)
    · exact absurd (hβ.2 ⟨⟨h3, by linarith [hβ.1.1.2, ht.2]⟩, h⟩) (not_le.2 ht.2)
  have hαβ : α < β := h1.trans h2
  have hfr : ∀ s, circ p R s ∉ U → s ∈ closure (Ioo α β) → circ p R s ∈ E := fun s h hs => hf <| by
    rw [hU.frontier_eq]
    refine ⟨?_, h⟩
    exact map_mem_closure (circ_cont p R) hs hin
  rw [closure_Ioo hαβ.ne] at hfr
  exact ⟨(α, β), ⟨hαβ.le, by show β - α ≤ _; linarith [hα.1.1.1, hβ.1.1.2], hfr α hα.1.2 ⟨le_rfl, hαβ.le⟩,
    hfr β hβ.1.2 ⟨hαβ.le, le_rfl⟩, hin⟩, h1, h2⟩

/-- **The passage.** A connected open set off `E` with frontier in `E` cannot cross a circle in short arcs only. -/
theorem no_cross (hE : IsCompact E) (hU : IsOpen U) (hUc : IsPreconnected U) (hUE : Disjoint U E) (hf : frontier U ⊆ E) {p a b : ℂ}
    {R κ ε δ : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hδ : ∀ x ∈ E, ∀ y ∈ E, dist x y < δ → ∃ β ⊆ E, IsPreconnected β ∧ x ∈ β ∧ y ∈ β ∧ diam β ≤ ε)
    (hκδ : R * (2 * κ) < δ) (ha : a ∈ U) (hb : b ∈ U) (haR : dist a p + (R * (2 * κ) + ε) < R) (hbR : R + (R * (2 * κ) + ε) < dist b p) (hε : 0 < ε)
    (hn : ∀ s : ℝ, ¬ ∀ t ∈ Icc s (s + κ), circ p R t ∈ U) : False := by
  classical
  let J : ℝ × ℝ → Set ℂ := fun q => circ p R '' Ioo q.1 q.2
  let B : Finset (ℝ × ℝ) → Set ℂ := fun F => E ∪ ((E ∪ U) ∩ sphere p R) \ ⋃ q ∈ F, circ p R '' Ioo q.1 q.2
  have hEU : IsClosed (E ∪ U) := by
    have : E ∪ U = E ∪ closure U := by
      refine Subset.antisymm (union_subset_union_right _ subset_closure) (union_subset subset_union_left ?_)
      rw [closure_eq_self_union_frontier]
      exact union_subset subset_union_right (hf.trans subset_union_left)
    rw [this]; exact hE.isClosed.union isClosed_closure
  -- the open arcs are open in the circle
  have hJo : ∀ q : ℝ × ℝ, Arc E U p R (2 * κ) q → IsClosed (((E ∪ U) ∩ sphere p R) \ J q) := by
    intro q hq
    have hJ : J q ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hq.inU t ht
    have hk : IsClosed (circ p R '' {t | t ∈ Icc q.1 (q.1 + 2 * Real.pi) ∧ circ p R t ∈ E ∪ U ∧ t ∉ Ioo q.1 q.2}) := by
      refine IsCompact.isClosed (IsCompact.image ?_ (circ_cont p R))
      exact isCompact_Icc.inter_right ((hEU.preimage (circ_cont p R)).inter isOpen_Ioo.isClosed_compl)
    by_cases h2 : q.2 - q.1 < 2 * Real.pi
    · convert hk using 1
      ext w
      constructor
      · rintro ⟨⟨h1, h3⟩, h4⟩
        obtain ⟨t, rfl⟩ := circ_onto p (mem_sphere.1 h3)
        obtain ⟨n, hn1, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t q.1
        have he : circ p R (t + n • (2 * Real.pi)) = circ p R t := by rw [zsmul_eq_mul]; exact circ_per p R t n
        refine ⟨t + n • (2 * Real.pi), ⟨⟨hn1.1, hn1.2.le⟩, he ▸ h1, fun h => h4 ⟨_, h, he⟩⟩, he⟩
      · rintro ⟨t, ⟨h1, h3, h4⟩, rfl⟩
        refine ⟨⟨h3, circ_dist p hR t⟩, ?_⟩
        rintro ⟨s, hs, hst⟩
        unfold circ at hst
        have h5 : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) :=
          mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne') (add_left_cancel hst)
        obtain ⟨n, hn2⟩ := Complex.exp_eq_exp_iff_exists_int.1 h5
        have h6 : s = t + n * (2 * Real.pi) := by
          have := congrArg Complex.im hn2; simpa using this
        have h7 : n = 0 := by
          have hp := Real.pi_pos
          have l1 : (n : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hs.2, h1.1]
          have l2 : (-1 : ℝ) * (2 * Real.pi) < n * (2 * Real.pi) := by linarith [hs.1, h1.2]
          have l3 := lt_of_mul_lt_mul_right l1 (by positivity)
          have l4 := lt_of_mul_lt_mul_right l2 (by positivity)
          have l5 : n < 1 := by exact_mod_cast l3
          have l6 : -1 < n := by exact_mod_cast l4
          omega
        subst h7
        have h8 : s = t := by simpa using h6
        exact h4 (h8 ▸ hs)
    · exact absurd hq.short (by linarith [Real.pi_gt_three])
  have hBcl : ∀ F : Finset (ℝ × ℝ), (∀ q ∈ F, Arc E U p R (2 * κ) q) → IsClosed (((E ∪ U) ∩ sphere p R) \ ⋃ q ∈ F, J q) := by
    intro F hF
    have h0 : IsClosed ((E ∪ U) ∩ sphere p R) := hEU.inter isClosed_sphere
    have e : ((E ∪ U) ∩ sphere p R) \ ⋃ q ∈ F, J q = ((E ∪ U) ∩ sphere p R) ∩ ⋂ q ∈ F, ((E ∪ U) ∩ sphere p R) \ J q := by
      ext w
      exact ⟨fun h => ⟨h.1, mem_iInter₂.2 fun q hq => ⟨h.1, fun h' => h.2 (mem_iUnion₂.2 ⟨q, hq, h'⟩)⟩⟩, fun h => ⟨h.1, fun h' => by
        obtain ⟨q, hq, h2⟩ := mem_iUnion₂.1 h'; exact (mem_iInter₂.1 h.2 q hq).2 h2⟩⟩
    rw [e]
    exact h0.inter (isClosed_biInter fun q hq => hJo q (hF q hq))
  have hBc : ∀ F : Finset (ℝ × ℝ), (∀ q ∈ F, Arc E U p R (2 * κ) q) → IsCompact (B F) := fun F hF =>
    hE.union ((isCompact_sphere p R).of_isClosed_subset (hBcl F hF) fun w hw => hw.1.2)
  have haE : a ∉ E := fun h => hUE.le_bot ⟨ha, h⟩
  have hbE : b ∉ E := fun h => hUE.le_bot ⟨hb, h⟩
  have hρ : 0 < R * (2 * κ) := by positivity
  have hnB : ∀ (F : Finset (ℝ × ℝ)), a ∉ B F ∧ b ∉ B F := fun F => by
    refine ⟨?_, ?_⟩ <;> rintro (h | h)
    · exact haE h
    · have := mem_sphere.1 h.1.2; linarith
    · exact hbE h
    · have := mem_sphere.1 h.1.2; linarith
  -- one arc is filled in
  have step : ∀ (F : Finset (ℝ × ℝ)) (q : ℝ × ℝ), q ∉ F → (∀ q' ∈ insert q F, Arc E U p R (2 * κ) q') →
      b ∈ connectedComponentIn (B (insert q F))ᶜ a → b ∈ connectedComponentIn (B F)ᶜ a := by
    intro F q _ hF h
    have hq := hF q (Finset.mem_insert_self _ _)
    have hdist : dist (circ p R q.1) (circ p R q.2) < δ := by
      refine (circ_lip p hR _ _).trans_lt (lt_of_le_of_lt ?_ hκδ)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hq.le)]
      exact mul_le_mul_of_nonneg_left hq.short hR.le
    obtain ⟨β, hβE, hβc, h1, h2, hβd⟩ := hδ _ hq.left _ hq.right hdist
    have hβE' : closure β ⊆ E := closure_minimal hβE hE.isClosed
    let A : Set ℂ := circ p R '' Icc q.1 q.2 ∪ closure β
    have hA : IsCompact A := (isCompact_Icc.image (circ_cont p R)).union (hE.of_isClosed_subset isClosed_closure hβE')
    have hAB : B (insert q F) ∩ A = closure β := by
      refine Subset.antisymm ?_ fun w hw => ⟨Or.inl (hβE' hw), Or.inr hw⟩
      rintro w ⟨hw, ⟨t, ht, rfl⟩ | hw2⟩
      · rcases eq_or_lt_of_le ht.1 with e1 | e1
        · rw [← e1]; exact subset_closure h1
        rcases eq_or_lt_of_le ht.2 with e2 | e2
        · rw [e2]; exact subset_closure h2
        exfalso
        rcases hw with hw | hw
        · exact hUE.le_bot ⟨hq.inU t ⟨e1, e2⟩, hw⟩
        · exact hw.2 (mem_iUnion₂.2 ⟨q, Finset.mem_insert_self _ _, t, ⟨e1, e2⟩, rfl⟩)
      · exact hw2
    have hAb : A ⊆ closedBall (circ p R q.1) (R * (2 * κ) + ε) := by
      rintro w (⟨t, ht, rfl⟩ | hw)
      · refine mem_closedBall.2 ((circ_lip p hR _ _).trans ?_)
        rw [abs_of_nonneg (sub_nonneg.2 ht.1)]
        have : R * (t - q.1) ≤ R * (2 * κ) := mul_le_mul_of_nonneg_left (by linarith [ht.2, hq.short]) hR.le
        linarith
      · refine mem_closedBall.2 ?_
        have hbd : Bornology.IsBounded (closure β) := hE.isBounded.subset hβE'
        have := dist_le_diam_of_mem hbd hw (subset_closure h1)
        rw [diam_closure] at this
        linarith
    have hc := circ_dist p hR q.1
    have ha' : a ∉ closedBall (circ p R q.1) (R * (2 * κ) + ε) := fun h => by
      have h3 := mem_closedBall.1 h
      have h4 := dist_triangle_left (circ p R q.1) p a
      linarith
    have hb' : b ∉ closedBall (circ p R q.1) (R * (2 * κ) + ε) := fun h => by
      have h3 := mem_closedBall.1 h
      have h4 := dist_triangle b (circ p R q.1) p
      linarith
    have hsep : b ∈ connectedComponentIn Aᶜ a := mem_cc (out_conn _ _) (compl_subset_compl.2 hAb) ha' hb'
    have hj := janiszewski (hBc _ hF) hA (by rw [hAB]; exact hβc.closure)
      (by rintro (h | h); exacts [(hnB _).1 h, ha' (hAb h)]) (by rintro (h | h); exacts [(hnB _).2 h, hb' (hAb h)]) h hsep
    refine connectedComponentIn_mono _ (compl_subset_compl.2 ?_) hj
    rintro w (hw | hw)
    · exact Or.inl (Or.inl hw)
    · by_cases hwq : w ∈ J q
      · obtain ⟨t, ht, rfl⟩ := hwq
        exact Or.inr (Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
      · refine Or.inl (Or.inr ⟨hw.1, fun h => ?_⟩)
        obtain ⟨q', hq', h5⟩ := mem_iUnion₂.1 h
        rcases Finset.mem_insert.1 hq' with h6 | h6
        · exact hwq (h6 ▸ h5)
        · exact hw.2 (mem_iUnion₂.2 ⟨q', h6, h5⟩)
  have all : ∀ F : Finset (ℝ × ℝ), (∀ q' ∈ F, Arc E U p R (2 * κ) q') → b ∈ connectedComponentIn (B F)ᶜ a →
      b ∈ connectedComponentIn (B ∅)ᶜ a := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun _ h => h
    | insert q F hq ih => exact fun hF h => ih (fun q' h' => hF q' (Finset.mem_insert_of_mem h')) (step F q hq hF h)
  -- a path from `a` to `b` meets finitely many arcs
  obtain ⟨σ, hσ⟩ := (hU.isConnected_iff_isPathConnected.1 ⟨⟨a, ha⟩, hUc⟩).joinedIn a ha b hb
  have hK : IsCompact (Icc 0 (2 * Real.pi) ∩ circ p R ⁻¹' range σ) :=
    isCompact_Icc.inter_right ((isCompact_range σ.continuous).isClosed.preimage (circ_cont p R))
  have hcov : ∀ t : ℝ, ∃ q : ℝ × ℝ, circ p R t ∈ U → Arc E U p R (2 * κ) q ∧ t ∈ Ioo q.1 q.2 := fun t => by
    by_cases h : circ p R t ∈ U
    · obtain ⟨q, hq⟩ := exists_arc hU hf hn h; exact ⟨q, fun _ => hq⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose Q hQ using hcov
  have hKU : ∀ t ∈ Icc 0 (2 * Real.pi) ∩ circ p R ⁻¹' range σ, circ p R t ∈ U := by
    rintro t ⟨-, u, hu⟩; rw [← hu]; exact hσ u
  obtain ⟨T, hT, hTc⟩ := hK.elim_nhds_subcover (fun t => Ioo (Q t).1 (Q t).2) fun t ht =>
    Ioo_mem_nhds (hQ t (hKU t ht)).2.1 (hQ t (hKU t ht)).2.2
  have h0 : b ∈ connectedComponentIn (B (T.image Q))ᶜ a := by
    refine mem_cc (S := range σ) (isPreconnected_range σ.continuous) ?_ ⟨0, σ.source⟩ ⟨1, σ.target⟩
    rintro w ⟨u, rfl⟩ (h | h)
    · exact hUE.le_bot ⟨hσ u, h⟩
    · obtain ⟨t, ht⟩ := circ_onto p (mem_sphere.1 h.1.2)
      obtain ⟨n, hn1, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0
      have he : circ p R (t + n • (2 * Real.pi)) = σ u := by rw [zsmul_eq_mul, ← ht]; exact circ_per p R t n
      rw [zero_add] at hn1
      obtain ⟨t', ht', h'⟩ := mem_iUnion₂.1 (hTc ⟨⟨hn1.1, hn1.2.le⟩, u, he.symm⟩)
      exact h.2 (mem_iUnion₂.2 ⟨Q t', Finset.mem_image_of_mem _ ht', _, h', he⟩)
  have h1 := all _ (fun q hq => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq; exact (hQ t (hKU t (hT t ht))).1) h0
  -- but the full circle separates
  set C := connectedComponentIn (B ∅)ᶜ a with hCd
  have hCs : C ⊆ (B ∅)ᶜ := connectedComponentIn_subset _ _
  have hCp : IsPreconnected C := isPreconnected_connectedComponentIn
  have haC : a ∈ C := mem_connectedComponentIn (hnB ∅).1
  have hCU : C ⊆ U := hCp.subset_of_closure_inter_subset hU ⟨a, haC, ha⟩ fun z hz => by
    by_contra h
    exact hCs hz.2 (Or.inl (hf (by rw [hU.frontier_eq]; exact ⟨hz.1, h⟩)))
  obtain ⟨w, hw, hw'⟩ := hCp.intermediate_value haC h1 (f := fun w => dist w p) (by fun_prop) (show R ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  exact hCs hw (Or.inr ⟨⟨Or.inr (hCU hw), hw'⟩, by simp⟩)

/-- **Finitely many large domains.** -/
theorem finite_big (hE : IsCompact E) (hEu : ULC E) {r : ℝ} (hr : 0 < r) (M : ℝ) (F : Set (Set ℂ)) (hd : F.PairwiseDisjoint id)
    (ho : ∀ U ∈ F, IsOpen U) (hc : ∀ U ∈ F, IsPreconnected U) (hUE : ∀ U ∈ F, Disjoint U E) (hf : ∀ U ∈ F, frontier U ⊆ E)
    (hM : ∀ U ∈ F, U ⊆ closedBall 0 M) (hdi : ∀ U ∈ F, r ≤ diam U) : F.Finite := by
  classical
  by_contra hinf
  have h1 : ∀ U ∈ F, ∃ a ∈ U, ∃ b ∈ U, r / 2 < dist a b := fun U hU => by
    by_contra h
    push Not at h
    have := diam_le_of_forall_dist_le (by positivity) h
    linarith [hdi U hU]
  choose! a ha b hb hab using h1
  obtain ⟨P, -, hP⟩ := (isCompact_closedBall (0 : ℂ) M).elim_nhds_subcover (fun p => ball p (r / 16)) fun p _ => ball_mem_nhds p (by positivity)
  have h2 : ∃ p ∈ P, {U ∈ F | a U ∈ ball p (r / 16)}.Infinite := by
    by_contra h
    push Not at h
    refine hinf ((P.finite_toSet.biUnion fun p hp => h p hp).subset fun U hU => ?_)
    obtain ⟨p, hp, h3⟩ := mem_iUnion₂.1 (hP (hM U hU (ha U hU)))
    exact mem_biUnion hp ⟨hU, h3⟩
  obtain ⟨p, -, hp⟩ := h2
  obtain ⟨δ, hδ, hδ'⟩ := hEu (r / 16) (by positivity)
  obtain ⟨κ, hκ, hκ1, hκ2, hκ3⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ r / 4 * (2 * κ) < δ ∧ r / 4 * (2 * κ) < r / 16 := by
    refine ⟨min 1 (min (δ / r) (1 / 16)), by positivity, min_le_left _ _, ?_, ?_⟩
    · have h : min 1 (min (δ / r) (1 / 16)) ≤ δ / r := (min_le_right _ _).trans (min_le_left _ _)
      have := mul_le_mul_of_nonneg_left h hr.le
      rw [mul_div_cancel₀ _ hr.ne'] at this
      nlinarith
    · have h : min 1 (min (δ / r) (1 / 16)) ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
      nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / κ)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hstep : 2 * Real.pi / N < κ := by
    rw [div_lt_iff₀ hN0]; rw [div_lt_iff₀ hκ] at hN; linarith
  have h3 : ∀ U ∈ {U ∈ F | a U ∈ ball p (r / 16)}, ∃ j : Fin N, circ p (r / 4) (j * (2 * Real.pi / N)) ∈ U := by
    rintro U ⟨hU, hUp⟩
    have h4 := mem_ball.1 hUp
    have h5 := dist_triangle_right (a U) (b U) p
    have h6 := hab U hU
    by_contra hno
    refine no_cross (p := p) (a := a U) (b := b U) hE (ho U hU) (hc U hU) (hUE U hU) (hf U hU) (by positivity) hκ hκ1 hδ' hκ2 (ha U hU)
      (hb U hU) (by linarith) (by linarith) (by positivity) fun s hs => hno ?_
    have hx : 0 < 2 * Real.pi / N := by positivity
    set x := 2 * Real.pi / N with hxd
    have hNx : (N : ℝ) * x = 2 * Real.pi := by rw [hxd]; field_simp
    have hNz : (0 : ℤ) < N := by exact_mod_cast hN0
    let m : ℤ := ⌈s / x⌉
    have m1 : s ≤ m * x := by rw [← div_le_iff₀ hx]; exact Int.le_ceil _
    have m2 : m * x ≤ s + κ := by
      have : (m : ℝ) < s / x + 1 := Int.ceil_lt_add_one _
      have := mul_lt_mul_of_pos_right this hx
      rw [add_mul, div_mul_cancel₀ _ hx.ne', one_mul] at this
      linarith
    have hj0 := Int.emod_nonneg m hNz.ne'
    have hj1 := Int.emod_lt_of_pos m hNz
    refine ⟨⟨(m % N).toNat, by omega⟩, ?_⟩
    have e1 : (((m % N).toNat : ℕ) : ℝ) = ((m % N : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hj0]
    have e2 : (m : ℝ) * x = ((m % N : ℤ) : ℝ) * x + ((m / N : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [← hNx]
      have : (m : ℝ) = ((m % N : ℤ) : ℝ) + (N : ℝ) * ((m / N : ℤ) : ℝ) := by exact_mod_cast (Int.emod_add_mul_ediv m N).symm
      conv_lhs => rw [this]
      ring
    show circ p (r / 4) ((((m % N).toNat : ℕ) : ℝ) * x) ∈ U
    rw [e1, ← circ_per p (r / 4) _ (m / N), ← e2]
    exact hs _ ⟨m1, m2⟩
  have : Nonempty (Fin N) := ⟨⟨0, by exact_mod_cast hN0⟩⟩
  choose! j hj using h3
  refine hp (Set.Finite.of_injOn (f := j) (t := univ) (fun _ _ => mem_univ _) ?_ finite_univ)
  intro U hU V hV hUV
  by_contra hne
  have h7 := hj V hV
  rw [← hUV] at h7
  exact (hd hU.1 hV.1 hne).le_bot ⟨hj U hU, h7⟩

end MoT.N30
