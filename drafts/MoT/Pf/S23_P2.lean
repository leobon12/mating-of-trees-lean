import IGBlueprint.S32Contour
import IGBlueprint.S32Order
import IGBlueprint.S32Walls
import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.Lib.N28_4FinProp
import IGBlueprint.Lib.N31_7FinTr
import IGBlueprint.Lib.N32_1FinWorld
import IGBlueprint.Lib.N32_1FinAsm
import IGBlueprint.Lib.N32_1FinOrd
import IGBlueprint.Lib.N32_1FinWi
import IGBlueprint.Lib.N32_1FinIdx
import IGBlueprint.Lib.N32_3FinSi

/-!
P2 of Section 23 (the same statement as N20.1): the walk that joins two seeds lies in the image of the
space-filling contour between its visits to the two seeds.

The finite points of the walk lie on the four paths before they merge. A point of one of these paths is on the
common boundary of the past and the future of the contour at its seed. So, if it is not visited between the two
seeds, it is also on the common boundary at the other seed. Hence a path that left the interval image before the
merger would share an arc with a path from the other seed. The local rules of the flow lines forbid that: at the
same angle the two paths would have merged already, and paths of opposite angles share no arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace MoT.Pf.S23_P2

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N31_1Fin (Joined)
open IGBlueprint.Lib.N32_1Fin (World pth cv wlk rays worldStep least join_sub)
open IGBlueprint.Lib.N32_3Fin (trace_side)
open IGBlueprint.Lib.N31_7Fin (finite_crv)

/-- A nonempty open set of reals holds a nondegenerate closed interval. -/
lemma exists_Icc_sub {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) : ∃ p q, p < q ∧ Icc p q ⊆ U := by
  obtain ⟨r, hr⟩ := hne
  obtain ⟨d, hd, h⟩ := Metric.isOpen_iff.1 hU r hr
  refine ⟨r - d / 2, r + d / 2, by linarith, fun s hs => h ?_⟩
  rw [Real.ball_eq_Ioo]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- A finite cover of an interval by closed sets has a member that holds a smaller interval. -/
lemma pick_interval {ι : Type*} (F : Finset ι) (C : ι → Set ℝ) (hC : ∀ k ∈ F, IsClosed (C k)) {p q : ℝ}
    (hpq : p < q) (h : Ioo p q ⊆ ⋃ k ∈ F, C k) :
    ∃ k ∈ F, ∃ p' q', p' < q' ∧ Icc p' q' ⊆ C k ∧ Icc p' q' ⊆ Ioo p q := by
  classical
  induction F using Finset.induction_on generalizing p q with
  | empty =>
    obtain ⟨r, hr⟩ := nonempty_Ioo.2 hpq
    simpa using h hr
  | insert a F _ ih =>
    by_cases hs : Ioo p q ⊆ C a
    · obtain ⟨p', q', h1, h2⟩ := exists_Icc_sub isOpen_Ioo (nonempty_Ioo.2 hpq)
      exact ⟨a, Finset.mem_insert_self _ _, p', q', h1, h2.trans hs, h2⟩
    · obtain ⟨r, hr, hra⟩ := not_subset.1 hs
      obtain ⟨p', q', h1, h2⟩ := exists_Icc_sub (isOpen_Ioo.sdiff (hC a (Finset.mem_insert_self _ _)))
        ⟨r, hr, hra⟩
      obtain ⟨k, hk, p'', q'', h3, h4, h5⟩ := ih (fun k hk => hC k (Finset.mem_insert_of_mem hk)) h1
        (fun s hs' => by
          have h6 := h2 (Ioo_subset_Icc_self hs')
          have h7 := h h6.1
          rw [Finset.set_biUnion_insert] at h7
          exact h7.resolve_left h6.2)
      exact ⟨k, Finset.mem_insert_of_mem hk, p'', q'', h3, h4,
        h5.trans (Ioo_subset_Icc_self.trans (h2.trans sdiff_subset))⟩

/-- A locally simple path that runs along another one for a while has a common germ with it. -/
lemma germ_of_sub {x y : ℝ → ℂ} {b : ℂ} (hx : Continuous x) (hxl : ∀ s, LocArc x s) (hy : Ridge y b) {p q : ℝ}
    (hpq : p < q) (hb : ∀ s ∈ Icc p q, x s ≠ b) (hsub : ∀ s ∈ Icc p q, x s ∈ range y) :
    ∃ s ∈ Ioo p q, ∃ t, x s = y t ∧ (Co x y s t ∨ Co x (neg y) s (-t)) := by
  have hK : IsCompact (x '' Icc p q) := isCompact_Icc.image hx
  have hbK : b ∉ x '' Icc p q := fun ⟨s, hs, h⟩ => hb s hs h
  have h1 : ∀ᶠ t in atBot, y t ∉ x '' Icc p q := hy.bot (hK.isClosed.isOpen_compl.mem_nhds hbK)
  have h2 : ∀ᶠ t in atTop, y t ∉ x '' Icc p q := hy.top (Bornology.isBounded_def.1 hK.isBounded)
  obtain ⟨m, hm⟩ := eventually_atBot.1 h1
  obtain ⟨M, hM⟩ := eventually_atTop.1 h2
  have hin : ∀ s ∈ Icc p q, ∀ t, y t = x s → t ∈ Icc m M := by
    intro s hs t ht
    constructor
    · by_contra h
      exact hm t (le_of_not_ge h) ⟨s, hs, ht.symm⟩
    · by_contra h
      exact hM t (le_of_not_ge h) ⟨s, hs, ht.symm⟩
  have hd : ∀ t, ∃ d > 0, ContinuousOn y (Icc (t - d) (t + d)) ∧ InjOn y (Icc (t - d) (t + d)) := hy.arc
  choose d hd0 _ hdi using hd
  obtain ⟨F, -, hF⟩ := (isCompact_Icc (a := m) (b := M)).elim_nhds_subcover (fun t => Icc (t - d t) (t + d t))
    (fun t _ => Icc_mem_nhds (by linarith [hd0 t]) (by linarith [hd0 t]))
  have hcl : ∀ k : ℝ, IsClosed (x ⁻¹' (y '' Icc (k - d k) (k + d k))) := fun k =>
    ((isCompact_Icc.image hy.cont).isClosed).preimage hx
  obtain ⟨k, -, p₁, q₁, h3, h4, h5⟩ := pick_interval F _ (fun k _ => hcl k) hpq (fun s hs => by
    obtain ⟨t, ht⟩ := hsub s (Ioo_subset_Icc_self hs)
    have := hF (hin s (Ioo_subset_Icc_self hs) t ht)
    simp only [mem_iUnion] at this ⊢
    obtain ⟨k, hk, hk'⟩ := this
    exact ⟨k, hk, t, hk', ht⟩)
  obtain ⟨e, he, -, hei⟩ := hxl ((p₁ + q₁) / 2)
  set p₂ := max p₁ ((p₁ + q₁) / 2 - e) with hp₂
  set q₂ := min q₁ ((p₁ + q₁) / 2 + e) with hq₂
  have h6 : p₂ < q₂ := max_lt (lt_min h3 (by linarith)) (lt_min (by linarith) (by linarith))
  have h7 : Icc p₂ q₂ ⊆ Icc p₁ q₁ := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have h8 : InjOn x (Icc p₂ q₂) := hei.mono (Icc_subset_Icc (le_max_right _ _) (min_le_right _ _))
  set I := Icc (k - d k) (k + d k) with hI
  have hg : ∀ s ∈ Icc p₂ q₂, ∃ t ∈ I, y t = x s := fun s hs => h4 (h7 hs)
  choose! g hgI hgx using hg
  have hgc : ContinuousOn g (Icc p₂ q₂) := by
    rw [continuousOn_iff_isClosed]
    intro T hT
    refine ⟨x ⁻¹' (y '' (T ∩ I)), ((isCompact_Icc.inter_left hT).image hy.cont).isClosed.preimage hx, ?_⟩
    ext s
    constructor
    · rintro ⟨h, hs⟩
      exact ⟨⟨g s, ⟨h, hgI s hs⟩, hgx s hs⟩, hs⟩
    · rintro ⟨⟨t, ⟨htT, htI⟩, ht⟩, hs⟩
      have : t = g s := hdi k htI (hgI s hs) (ht.trans (hgx s hs).symm)
      exact ⟨show g s ∈ T from this ▸ htT, hs⟩
  have hgi : InjOn g (Icc p₂ q₂) := fun a ha c hc h => h8 ha hc (by rw [← hgx a ha, ← hgx c hc, h])
  set s := (p₂ + q₂) / 2 with hs_def
  have hs : s ∈ Icc p₂ q₂ := ⟨by rw [hs_def]; linarith, by rw [hs_def]; linarith⟩
  have hsq : s < q₂ := by rw [hs_def]; linarith
  have hss : Icc s q₂ ⊆ Icc p₂ q₂ := Icc_subset_Icc_left hs.1
  refine ⟨s, h5 (h7 hs), g s, (hgx s hs).symm, ?_⟩
  rcases hgc.strictMonoOn_of_injOn_Icc' h6.le hgi with hm | hm
  · exact Or.inl ⟨q₂, hsq, g, rfl, ⟨hgc.mono hss, hm.mono hss, fun r hr => hgx r (hss hr)⟩⟩
  · refine Or.inr ⟨q₂, hsq, fun r => -g r, rfl,
      ⟨(hgc.mono hss).neg, fun a ha c hc h => neg_lt_neg (hm (hss ha) (hss hc) h), fun r hr => ?_⟩⟩
    show y (- -g r) = x r
    rw [neg_neg]
    exact hgx r (hss hr)

/-- The points of the curve of a path with its seed form a closed set. -/
lemma isClosed_path {y : ℝ → ℂ} {b : ℂ} (hy : Ridge y b) : IsClosed (insert b (range y)) := by
  have h : (crv y b).finiteTrace = insert b (range y) := finite_crv hy
  rw [← h]
  exact ((isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run (crv y b))).isClosed).preimage OnePoint.continuous_coe

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S B : Set ℂ} {u v : ℂ}

/-- A path stays in `B` up to its merger with the path of the other seed, if every point of it outside of `B`
is on one of the two paths of that seed. -/
lemma mem_of_before (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (hB : IsClosed B) {s₀ : ℝ}
    (hl : ∀ s t, Mat (pth e u) (pth e v) s t → s₀ ≤ s)
    (hsub : ∀ s, pth e u s ∉ B → pth e u s ∈ range (pth e v) ∨ pth e u s ∈ range (pth e' v)) :
    ∀ s ≤ s₀, pth e u s ∈ B := by
  have hx := W.ridge hu
  have hy := W.ridge hv
  have hy' := W.sw.ridge hv
  have key : Iio s₀ ⊆ pth e u ⁻¹' B := by
    intro s hs
    by_contra hsB
    obtain ⟨p, q, hpq, hI⟩ := exists_Icc_sub (isOpen_Iio.sdiff (hB.preimage hx.cont)) ⟨s, hs, hsB⟩
    have hbL : ∀ r, pth e u r ≠ v := W.neL u hu v hv huv
    have hbR : ∀ r ∈ Icc p q, pth e u r ∈ range (pth e v) ∨ pth e u r ∈ range (pth e' v) :=
      fun r hr => hsub r (hI hr).2
    have hlt : ∀ r ∈ Icc p q, r < s₀ := fun r hr => (hI hr).1
    by_cases h : Ioo p q ⊆ pth e u ⁻¹' insert v (range (pth e v))
    · obtain ⟨p', q', h1, h2⟩ := exists_Icc_sub isOpen_Ioo (nonempty_Ioo.2 hpq)
      obtain ⟨r, hr, t, ht, hco⟩ := germ_of_sub hx.cont hx.arc hy h1 (fun r _ => hbL r)
        (fun r hr => (h (h2 hr)).resolve_left (hbL r))
      have hrs : r < s₀ := hlt r (Ioo_subset_Icc_self (h2 (Ioo_subset_Icc_self hr)))
      have hcr := W.cL u hu v hv r t ht
      have h3 : Co (pth e u) (pth e v) r t := hco.resolve_right hcr.norev
      have h4 := mat_of_co hx hy (fun a b hab => (W.cL u hu v hv a b hab).keep) h3
      exact absurd (hl _ _ h4) (not_le.2 hrs)
    · obtain ⟨r₀, hr₀, hr₀n⟩ := not_subset.1 h
      obtain ⟨p', q', h1, h2⟩ := exists_Icc_sub
        (isOpen_Ioo.sdiff ((isClosed_path hy).preimage hx.cont)) ⟨r₀, hr₀, hr₀n⟩
      obtain ⟨r, -, t, ht, hco⟩ := germ_of_sub hx.cont hx.arc hy' h1 (fun r _ => hbL r)
        (fun r hr => (hbR r (Ioo_subset_Icc_self (h2 hr).1)).resolve_left
          fun h => (h2 hr).2 (mem_insert_of_mem _ h))
      have hnr := W.oL u hu v hv r t ht
      exact hco.elim hnr.out hnr.rev
  intro s hs
  have h1 : closure (Iio s₀) ⊆ pth e u ⁻¹' B := closure_minimal key (hB.preimage hx.cont)
  rw [closure_Iio] at h1
  exact h1 hs

/-- The two paths of one angle are joined in `B`. -/
lemma joined_in (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (hB : IsClosed B)
    (h1 : ∀ s, pth e u s ∉ B → pth e u s ∈ range (pth e v) ∨ pth e u s ∈ range (pth e' v))
    (h2 : ∀ s, pth e v s ∉ B → pth e v s ∈ range (pth e u) ∨ pth e v s ∈ range (pth e' u)) :
    Joined (pth e u) (pth e v) B := by
  obtain ⟨s, t, hm, hlst⟩ := least W hu hv huv
  exact ⟨s, t, hm, mem_of_before W hu hv huv hB (fun a b h => (hlst a b h).1) h1,
    mem_of_before W hv hu huv.symm hB (fun a b h => (hlst b a h.symm).2) h2⟩

/-- The closed walk of two seeds lies in `B`, if the paths of each angle are joined in `B`. -/
lemma wlk_sub (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (hB : IsClosed B)
    (h : Joined (pth e u) (pth e v) B) (h' : Joined (pth e' v) (pth e' u) B) :
    (wlk e e' u v).finiteTrace ⊆ B := by
  obtain ⟨h1, -, h2⟩ := join_sub (W.ridge hu) (W.ridge hv) huv (W.neL u hu v hv huv) (W.neL v hv u hu huv.symm)
    hB h
  obtain ⟨h3, h4, -⟩ := join_sub (W.sw.ridge hv) (W.sw.ridge hu) huv.symm (W.neR v hv u hu huv.symm)
    (W.neR u hu v hv huv) hB h'
  intro p hp
  have h5 : pt p ∈ (wlk e e' u v).trace := hp
  unfold IGBlueprint.Lib.N32_1Fin.wlk at h5
  rw [IGBlueprint.Lib.N7_3Fin.trace_join (h2.trans h4.symm)] at h5
  obtain ⟨q, hq, h6⟩ := h5.elim (fun h => h1 h) fun h => h3 h
  exact OnePoint.coe_injective h6 ▸ hq

theorem P2_walk_subset {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω) (z : SeedList)
    (h : Ω → PlaneField) (L R : Ω → Tree) (ht : WholeTrees k P z h L R) :
    ∀ᵐ x ∂P, ∀ i j, leftOrder k z (L x) i j →
      (walkAround z (L x) (R x) i j).finiteTrace ⊆
        (planeContour k (reduceField (period k) (h x))).interval
          ((planeContour k (reduceField (period k) (h x))).through (z i))
          ((planeContour k (reduceField (period k) (h x))).through (z j)) := by
  have ht' := ht
  obtain ⟨hz, hl, hr⟩ := ht'
  have hk : flowing k := hl.1
  have hP : IsProbabilityMeasure P := hl.2.2.1
  have hl' : SameField (.plane (sd k).r) k P z (fun _ => π / 2) h L := by rw [sd_r hk]; exact hl
  have hr' : SameField (.plane (sd k).r) k P z (fun _ => -π / 2) h R := by rw [sd_r hk]; exact hr
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  have key := worldStep hk hF (range z) (countable_range z)
  have hh := hl'.2.2.2.1
  have hh' : P.map h = plaw (sd k) := hh.2
  rw [← hh'] at key
  have hrays : ∀ᵐ x ∂P, ∃ J J' : ℕ → ℤ, (∀ i, L x i = ((ray F (π / 2) (z i) (h x)).addIndex (J i)).sequence) ∧
      (∀ i, R x i = ((ray F (-π / 2) (z i) (h x)).addIndex (J' i)).sequence) := by
    filter_upwards [ae_all_iff.2 fun i => sample_ray hk hF hh (hl'.2.2.2.2 i),
      ae_all_iff.2 fun i => sample_ray hk hF hh (hr'.2.2.2.2 i)] with x eL eR
    choose J hJ using eL
    choose J' hJ' using eR
    exact ⟨J, J', hJ, hJ'⟩
  have h32 := (n32_2 k hk).1.2 P z h L R ht
  have h33 : ∀ᵐ x ∂P, ∀ i, (planeContour k (reduceField (period k) (h x))).commonBoundary (z i)
      (planeBranch (z i) (L x i)) (planeBranch (z i) (R x i)) :=
    ae_all_iff.2 fun i => (n32_3 k P (z i) h (fun x => L x i) (fun x => R x i) hk hP
      ⟨hl.2.1, hl.2.2.2.1, hl.2.2.2.2 i⟩ ⟨hr.2.1, hr.2.2.2.1, hr.2.2.2.2 i⟩).1
  filter_upwards [hrays, ae_of_ae_map hh.1 key, h32, h33] with x ⟨J, J', hL, hR⟩ W hreal hcb i j hij
  set c := planeContour k (reduceField (period k) (h x))
  set e := rays F (π / 2) (h x)
  set e' := rays F (-π / 2) (h x)
  have hij' : i ≠ j := hij.1
  obtain ⟨hA, -, hU, hM, -⟩ := hreal
  obtain ⟨-, T, -, -, hTr, hTz⟩ := hU.1
  have hth : ∀ m, c.through (z m) = T m := fun m => by
    have : T m ∈ c.η ⁻¹' {z m} := hTz m
    rw [hM m] at this
    exact this.symm
  have hlt : T i < T j := (hTr i j).1 hij
  rw [hth i, hth j]
  have hB : IsClosed (c.interval (T i) (T j)) := (isCompact_Icc.image hA.1.1).isClosed
  have hm : ∀ m, z m ∈ range z := fun m => mem_range_self m
  have hzij : z i ≠ z j := hz.2.ne hij'
  have bL : ∀ m, planeBranch (z m) (L x m) = cv e (z m) := fun m => by
    unfold planeBranch
    rw [hL m]
    exact (W.nL _ (hm m)).limitPath _ _
  have bR : ∀ m, planeBranch (z m) (R x m) = cv e' (z m) := fun m => by
    unfold planeBranch
    rw [hR m]
    exact (W.nR _ (hm m)).limitPath _ _
  have sideL : ∀ m, (c.side (z m) .left).trace = insert pole (pt '' (c.η '' Iic (T m))) := fun m => by
    rw [trace_side hA.1 hA.2.1, hth m]
    have : {t | 0 ≤ Side.left.sign * (t - T m)} = Iic (T m) := by
      ext t
      simp [Side.sign]
    rw [this]
  have sideR : ∀ m, (c.side (z m) .right).trace = insert pole (pt '' (c.η '' Ici (T m))) := fun m => by
    rw [trace_side hA.1 hA.2.1, hth m]
    have : {t | 0 ≤ Side.right.sign * (t - T m)} = Ici (T m) := by
      ext t
      simp [Side.sign]
    rw [this]
  -- the finite points of the common boundary at a seed
  have hS : ∀ m p, (p ∈ c.η '' Iic (T m) ∧ p ∈ c.η '' Ici (T m)) ↔
      (p ∈ insert (z m) (range (pth e (z m))) ∨ p ∈ insert (z m) (range (pth e' (z m)))) := by
    intro m p
    have h3 := (hcb m).2.2
    rw [bL m, bR m, sideL m, sideR m] at h3
    have h4 := Set.ext_iff.1 h3 (pt p)
    have hinj : Function.Injective pt := OnePoint.coe_injective
    have hne : pt p ≠ pole := OnePoint.coe_ne_infty p
    have e1 : (cv e (z m)).finiteTrace = insert (z m) (range (pth e (z m))) := finite_crv (W.ridge (hm m))
    have e2 : (cv e' (z m)).finiteTrace = insert (z m) (range (pth e' (z m))) := finite_crv (W.sw.ridge (hm m))
    rw [← e1, ← e2]
    simp only [mem_inter_iff, mem_insert_iff, mem_union, hne, false_or, hinj.mem_set_image] at h4
    exact h4
  have step : ∀ m n, (m = i ∧ n = j) ∨ (m = j ∧ n = i) → ∀ p, p ≠ z n →
      (p ∈ range (pth e (z m)) ∨ p ∈ range (pth e' (z m))) → p ∉ c.interval (T i) (T j) →
      p ∈ range (pth e (z n)) ∨ p ∈ range (pth e' (z n)) := by
    intro m n hmn p hpn hp hpB
    have h1 := (hS m p).2 (hp.imp (mem_insert_of_mem _) (mem_insert_of_mem _))
    have h2 : p ∈ c.η '' Iic (T n) ∧ p ∈ c.η '' Ici (T n) := by
      rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨image_mono (Iic_subset_Iic.2 hlt.le) h1.1, ?_⟩
        obtain ⟨t, ht, rfl⟩ := h1.2
        rcases le_or_gt t (T n) with h | h
        · exact (hpB ⟨t, ⟨ht, h⟩, rfl⟩).elim
        · exact ⟨t, h.le, rfl⟩
      · refine ⟨?_, image_mono (Ici_subset_Ici.2 hlt.le) h1.2⟩
        obtain ⟨t, ht, rfl⟩ := h1.1
        rcases lt_or_ge t (T n) with h | h
        · exact ⟨t, h.le, rfl⟩
        · exact (hpB ⟨t, ⟨h, ht⟩, rfl⟩).elim
    exact ((hS n p).1 h2).imp (fun h => h.resolve_left hpn) (fun h => h.resolve_left hpn)
  have J1 : Joined (pth e (z i)) (pth e (z j)) (c.interval (T i) (T j)) :=
    joined_in W (hm i) (hm j) hzij hB
      (fun s hs => step i j (Or.inl ⟨rfl, rfl⟩) _ (W.neL _ (hm i) _ (hm j) hzij s) (Or.inl ⟨s, rfl⟩) hs)
      (fun s hs => step j i (Or.inr ⟨rfl, rfl⟩) _ (W.neL _ (hm j) _ (hm i) hzij.symm s) (Or.inl ⟨s, rfl⟩) hs)
  have J2 : Joined (pth e' (z j)) (pth e' (z i)) (c.interval (T i) (T j)) :=
    joined_in W.sw (hm j) (hm i) hzij.symm hB
      (fun s hs => (step j i (Or.inr ⟨rfl, rfl⟩) _ (W.neR _ (hm j) _ (hm i) hzij.symm s)
        (Or.inr ⟨s, rfl⟩) hs).symm)
      (fun s hs => (step i j (Or.inl ⟨rfl, rfl⟩) _ (W.neR _ (hm i) _ (hm j) hzij s) (Or.inr ⟨s, rfl⟩) hs).symm)
  have hw : walkAround z (L x) (R x) i j = wlk e e' (z i) (z j) := by
    unfold walkAround treeJoin branches IGBlueprint.Lib.N32_1Fin.wlk
    rw [bL i, bL j, bR i, bR j]
  rw [hw]
  exact wlk_sub W (hm i) (hm j) hzij hB J1 J2

end MoT.Pf.S23_P2
