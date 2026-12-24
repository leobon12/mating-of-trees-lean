import MoT.Pf.S19_N19_8
import MoT.Pf.S19_N1a
import MoT.Pf.S19_N1b
import IGBlueprint.Lib.N11_4Push

/-!
# Node 19.N19.8, the bank points: good points of a root wall

A parameter `v` of the root walk of colour `i` is good for the window `I` if it is in `I` and the point of the walk at
`v` is visited by no other parameter of this walk and by no parameter of the walk of the other colour. Good parameters are
dense in every interval, by Baire's theorem, because neither wall has an arc of multiple points and neither has an arc
inside the other.

A good point of the bank of a piece has one preimage in the chart, and it is not a limit of the other points of the half,
once every component of the half is the set of a piece and the pieces of different components run along different
intervals of the walls.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N19_8

open MoT MoT.Sfc MoT.Pf.S19_N1

/-! ## Good parameters -/

/-- The point of the wall `i` at `v` is visited by no other parameter of the two walls. -/
def Lone (W : Side → Curve) (i : Side) (v : ℝ) : Prop :=
  ∀ k : Side, ∀ v' ∈ Icc (0 : ℝ) 1, (W k).run v' = (W i).run v → k = i ∧ v' = v

/-- The parameters of the wall `i` which have a second parameter at distance at least `δ` with the same point. -/
def apart (c : Curve) (δ : ℝ) : Set ℝ :=
  {t | t ∈ Icc (0 : ℝ) 1 ∧ ∃ t' ∈ Icc (0 : ℝ) 1, δ ≤ |t' - t| ∧ c.run t' = c.run t}

lemma isClosed_apart (c : Curve) (δ : ℝ) : IsClosed (apart c δ) := by
  have hc : Continuous c.run := IGBlueprint.Lib.N17_2Window.continuous_run c
  have hK : IsCompact {p : ℝ × ℝ | (p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1) ∧ δ ≤ |p.2 - p.1| ∧
      c.run p.2 = c.run p.1} := by
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ fun p hp => ⟨hp.1.1, hp.1.2⟩
    have h1 : IsClosed {p : ℝ × ℝ | δ ≤ |p.2 - p.1|} :=
      isClosed_le continuous_const (continuous_snd.sub continuous_fst).abs
    have h2 : IsClosed {p : ℝ × ℝ | c.run p.2 = c.run p.1} :=
      isClosed_eq (hc.comp continuous_snd) (hc.comp continuous_fst)
    exact ((isClosed_Icc.preimage continuous_fst).inter (isClosed_Icc.preimage continuous_snd)).inter (h1.inter h2)
  have himg : apart c δ = Prod.fst '' {p : ℝ × ℝ | (p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1) ∧
      δ ≤ |p.2 - p.1| ∧ c.run p.2 = c.run p.1} := by
    ext t
    constructor
    · rintro ⟨ht, t', ht', hd, he⟩
      exact ⟨(t, t'), ⟨⟨ht, ht'⟩, hd, he⟩, rfl⟩
    · rintro ⟨p, ⟨⟨h1, h2⟩, hd, he⟩, rfl⟩
      exact ⟨h1, p.2, h2, hd, he⟩
  rw [himg]
  exact (hK.image continuous_fst).isClosed

lemma mem_multiple_of_apart {c : Curve} {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ∈ apart c δ) :
    c.run t ∈ c.multiple := by
  obtain ⟨ht, t', ht', hd, he⟩ := ht
  have hne : t' ≠ t := by
    rintro rfl
    rw [sub_self, abs_zero] at hd
    exact absurd hd (not_le.2 hδ)
  have h2 : ({t, t'} : Set ℝ) ⊆ c.times (c.run t) := by
    intro x hx
    rcases hx with rfl | hx
    · exact ⟨ht, rfl⟩
    · rw [mem_singleton_iff] at hx
      subst hx
      exact ⟨ht', he⟩
  show 1 < c.visits (c.run t)
  have h3 : ({t, t'} : Set ℝ).encard = 2 := encard_pair hne.symm
  have h4 := encard_le_encard h2
  rw [h3] at h4
  exact lt_of_lt_of_le (by norm_num) h4

/-- Good parameters are dense. -/
lemma exists_lone {W : Side → Curve} (hsep : Separated W) (i : Side) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : ∃ v ∈ Ioo a b, Lone W i v := by
  have hcl : ∀ k, Continuous (W k).run := fun k => IGBlueprint.Lib.N17_2Window.continuous_run _
  -- the bad sets
  set K : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ (W i).run t ∈ (W i.opp).trace} with hK
  have htr : IsClosed (W i.opp).trace := by
    have : (W i.opp).trace = (W i.opp).run '' Icc (0 : ℝ) 1 := rfl
    rw [this]
    exact (isCompact_Icc.image (hcl _)).isClosed
  have hKc : IsClosed K := isClosed_Icc.inter (htr.preimage (hcl i))
  set F : Option ℕ → Set ℝ := fun o => o.elim K fun n => apart (W i) (1 / ((n : ℝ) + 1)) with hF
  have hFc : ∀ o, IsClosed (F o) := by
    rintro (_ | n)
    · exact hKc
    · exact isClosed_apart _ _
  have hdense : ∀ o, Dense (F o)ᶜ := by
    intro o
    refine dense_iff_inter_open.2 fun U hU hne => ?_
    by_contra hcon
    have hsubF : U ⊆ F o := fun y hy => by
      by_contra h
      exact hcon ⟨y, hy, h⟩
    have h01 : F o ⊆ Icc (0 : ℝ) 1 := by
      cases o with
      | none => exact fun t ht => ht.1
      | some n => exact fun t ht => ht.1
    obtain ⟨x, hx⟩ := hne
    obtain ⟨c, d, hcd, hsub⟩ := hU.exists_Ioo_subset ⟨x, hx⟩
    have hc0 : 0 ≤ c ∧ d ≤ 1 := by
      have h1 := closure_mono (hsub.trans (hsubF.trans h01))
      rw [closure_Ioo hcd.ne, isClosed_Icc.closure_eq] at h1
      exact ⟨(h1 (left_mem_Icc.2 hcd.le)).1, (h1 (right_mem_Icc.2 hcd.le)).2⟩
    cases o with
    | none =>
      exact hsep.common i c d hc0.1 hcd hc0.2 fun t ht => (hsubF (hsub ht)).2
    | some n =>
      exact hsep.multiple i c d hc0.1 hcd hc0.2 fun t ht =>
        mem_multiple_of_apart (by positivity) (hsubF (hsub ht))
  have hD : Dense (⋂ o, (F o)ᶜ) := dense_iInter_of_isOpen (fun o => (hFc o).isOpen_compl) hdense
  obtain ⟨v, hv, hvD⟩ := hD.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 hab) |>.imp fun v h => h
  have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hv.1.le, hv.2.le.trans hb⟩
  have hvF := mem_iInter.1 hvD
  refine ⟨v, hv, fun k v' hv' he => ?_⟩
  have hk : k = i := by
    by_contra hk
    have : k = i.opp := by cases i <;> cases k <;> first | rfl | exact absurd rfl hk
    subst this
    exact hvF none ⟨hv01, v', hv', he⟩
  subst hk
  refine ⟨rfl, ?_⟩
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hne))
  exact hvF (some n) ⟨hv01, v', hv', hn.le, he⟩

/-! ## The points of the boundary of a chart of a piece -/

section
variable {W : Side → Curve} {σ : Side → Side} {p : Piece}

lemma piece_notMem_trace (hσ : ∀ s, σ (σ s) = s) (hp : IsPiece planeRegion (fun s => W (σ s)) p) (k : Side)
    {q : Sph} (hq : q ∈ p.U) : q ∉ (W k).trace := by
  obtain ⟨z, -, hU⟩ := hp.1
  have h := connectedComponentIn_subset _ _ (hU ▸ hq)
  intro hk
  apply h.2
  obtain ⟨s, rfl⟩ : ∃ s, k = σ s := ⟨σ k, (hσ k).symm⟩
  cases s
  · exact Or.inl hk
  · exact Or.inr hk

lemma piece_a_lt (hp : IsPiece planeRegion (fun s => W (σ s)) p) (s : Side) :
    0 ≤ p.a s ∧ p.a s < p.b s ∧ p.b s ≤ 1 :=
  ⟨(hp.2 s).2.1, (hp.2 s).2.2.1, (hp.2 s).2.2.2.1⟩

lemma piece_run (hp : IsPiece planeRegion (fun s => W (σ s)) p) (s : Side) {x : ℝ} (hx : 0 < x) :
    p.F (realPt (s.sign * x)) = (W (σ s)).run (p.u s x) ∧ p.u s x ∈ Ioo (p.a s) (p.b s) := by
  obtain ⟨-, -, -, -, -, hu, hF⟩ := (hp.2 s).2
  exact ⟨hF x hx, hu ▸ mem_image_of_mem _ hx⟩

/-- A point of the closed half plane off the open one is `∞`, `0`, or a point of one of the two rays. -/
lemma cases_boundary {w : Sph} (hw : w ∈ closure half) (hw' : w ∉ half) :
    w = pole ∨ w = pt 0 ∨ ∃ (s : Side) (x : ℝ), 0 < x ∧ w = realPt (s.sign * x) := by
  rcases IGBlueprint.Lib.N11_4Pu.mem_closure_half hw with h | ⟨z, rfl, hz⟩
  · exact Or.inl h
  have hz0 : z.im = 0 := by
    rcases hz.lt_or_eq with h | h
    · exact absurd (IGBlueprint.Lib.N17_2Chart.mem_half.2 h) hw'
    · exact h.symm
  have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz0])
  rcases lt_trichotomy z.re 0 with h | h | h
  · refine Or.inr (Or.inr ⟨.left, -z.re, by linarith, ?_⟩)
    conv_lhs => rw [hzr]
    simp [realPt, Side.sign]
  · refine Or.inr (Or.inl ?_)
    rw [hzr, h, Complex.ofReal_zero]
  · refine Or.inr (Or.inr ⟨.right, z.re, h, ?_⟩)
    conv_lhs => rw [hzr]
    simp [realPt, Side.sign]

/-- The boundary of the block is on the two walls, inside the windows of the piece. -/
lemma boundary_on_walls (hp : IsPiece planeRegion (fun s => W (σ s)) p) {w : Sph} (hw : w ∈ closure half)
    (hw' : w ∉ half) : ∃ s : Side, ∃ v ∈ Icc (p.a s) (p.b s), p.F w = (W (σ s)).run v := by
  rcases cases_boundary hw hw' with rfl | rfl | ⟨s, x, hx, rfl⟩
  · exact ⟨.left, _, right_mem_Icc.2 (piece_a_lt hp .left).2.1.le, (hp.2 .left).1.2.2⟩
  · exact ⟨.left, _, left_mem_Icc.2 (piece_a_lt hp .left).2.1.le, (hp.2 .left).1.2.1⟩
  · exact ⟨s, _, Ioo_subset_Icc_self (piece_run hp s hx).2, (piece_run hp s hx).1⟩

/-- **A lone point of a bank has one preimage.** -/
lemma unique_preimage (hσ : ∀ s, σ (σ s) = s)
    (hp : IsPiece planeRegion (fun s => W (σ s)) p) (j : Side) {x : ℝ} (hx : 0 < x)
    (hl : Lone W (σ j) (p.u j x)) {w : Sph} (hw : w ∈ closure half)
    (he : p.F w = p.F (realPt (j.sign * x))) : w = realPt (j.sign * x) := by
  have hrun := piece_run hp j hx
  rw [hrun.1] at he
  have hinj : ∀ s s', σ s = σ s' → s = s' := fun s s' h => by rw [← hσ s, h, hσ s']
  have h01 : ∀ (s : Side), ∀ v ∈ Icc (p.a s) (p.b s), v ∈ Icc (0 : ℝ) 1 := fun s v hv =>
    Icc_subset_Icc (piece_a_lt hp s).1 (piece_a_lt hp s).2.2 hv
  have hopp : σ j.opp ≠ σ j := fun h => by
    have := hinj _ _ h
    cases j <;> exact absurd this (by decide)
  by_cases hwh : w ∈ half
  · have hq : p.F w ∈ p.U := (hp.2 j).1.1.1.2.2.1.mapsTo hwh
    rw [he] at hq
    refine absurd ?_ (piece_notMem_trace hσ hp (σ j) hq)
    exact ⟨_, h01 j _ (Ioo_subset_Icc_self hrun.2), rfl⟩
  rcases cases_boundary hw hwh with rfl | rfl | ⟨s, y, hy, rfl⟩
  · rw [(hp.2 j.opp).1.2.2] at he
    exact absurd (hl (σ j.opp) _ (h01 _ _ (right_mem_Icc.2 (piece_a_lt hp _).2.1.le)) he).1 hopp
  · rw [(hp.2 j.opp).1.2.1] at he
    exact absurd (hl (σ j.opp) _ (h01 _ _ (left_mem_Icc.2 (piece_a_lt hp _).2.1.le)) he).1 hopp
  · rw [(piece_run hp s hy).1] at he
    obtain ⟨hk, hv⟩ := hl (σ s) _ (h01 s _ (Ioo_subset_Icc_self (piece_run hp s hy).2)) he
    obtain rfl := hinj _ _ hk
    have hmono : StrictMonoOn (p.u s) (Ioi 0) := (hp.2 s).2.2.2.2.2.1
    rw [hmono.injOn hy hx hv]

end

/-! ## A lone point of a bank is not a limit of the rest of the half -/

/-- Pieces of two different components of the half `e` run along disjoint intervals of each wall. -/
def Apart (A : Side → Curve) (O : Set Sph) : Prop :=
  ∀ p p' : Piece, IsPiece planeRegion A p → IsPiece planeRegion A p' → IsComp O p.U → IsComp O p'.U → p.U ≠ p'.U →
    ∀ s, Disjoint (Ioo (p.a s) (p.b s)) (Ioo (p'.a s) (p'.b s))

lemma notMem_closure_rest {W : Side → Curve} {σ : Side → Side} {p : Piece} (hσ : ∀ s, σ (σ s) = s)
    (hp : IsPiece planeRegion (fun s => W (σ s)) p) {H : Set ℂ} (hreg : H = closure (interior H))
    (hV : IsComp (pt '' interior H) p.U)
    (hpieces : ∀ V, IsComp (pt '' interior H) V → ∃ p' : Piece, IsPiece planeRegion (fun s => W (σ s)) p' ∧ p'.U = V)
    (hapart : Apart (fun s => W (σ s)) (pt '' interior H)) (j : Side) {v : ℝ} (hv : v ∈ Ioo (p.a j) (p.b j))
    (hl : Lone W (σ j) v) (hpole : (W (σ j)).run v ≠ pole) :
    (W (σ j)).run v ∉ closure (pt '' H \ closure p.U) := by
  set q := (W (σ j)).run v with hq
  have he : IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
  set S : Set Sph := ⋃₀ {V | IsComp (pt '' interior H) V ∧ V ≠ p.U} with hS
  have h1 : pt '' H \ closure p.U ⊆ closure S := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzV⟩
    have hz' : pt z ∈ closure (pt '' interior H) := by
      rw [hreg] at hz
      exact image_closure_subset_closure_image he.continuous (mem_image_of_mem _ hz)
    refine closure_mono ?_ (isClosed_closure.isOpen_compl.inter_closure ⟨hzV, hz'⟩)
    rintro y ⟨hyV, hy⟩
    refine ⟨connectedComponentIn (pt '' interior H) y, ⟨⟨y, hy, rfl⟩, fun h => hyV ?_⟩, mem_connectedComponentIn hy⟩
    exact subset_closure (h ▸ mem_connectedComponentIn hy)
  intro hmem
  have hqS : q ∈ closure S := closure_minimal h1 isClosed_closure hmem
  -- the parts of the walls outside the windows of `p`
  set B : Set Sph := ⋃ s : Side, (W (σ s)).run '' (Icc 0 1 \ Ioo (p.a s) (p.b s)) with hB
  have hBc : IsClosed B := by
    have hfin : ∀ s : Side, IsClosed ((W (σ s)).run '' (Icc 0 1 \ Ioo (p.a s) (p.b s))) := fun s =>
      ((isCompact_Icc.diff isOpen_Ioo).image (IGBlueprint.Lib.N17_2Window.continuous_run _)).isClosed
    have : B = (W (σ .left)).run '' (Icc 0 1 \ Ioo (p.a .left) (p.b .left)) ∪
        (W (σ .right)).run '' (Icc 0 1 \ Ioo (p.a .right) (p.b .right)) := by
      ext x
      rw [hB, mem_iUnion]
      constructor
      · rintro ⟨(_ | _), h⟩
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
    rw [this]
    exact (hfin _).union (hfin _)
  have hqB : q ∈ closure B := by
    obtain ⟨q0, hq0⟩ := OnePoint.ne_infty_iff_exists.1 hpole
    change pt q0 = q at hq0
    have hq0S : q0 ∈ closure (pt ⁻¹' S) := by
      rw [← he.isOpenMap.preimage_closure_eq_closure_preimage he.continuous]
      show pt q0 ∈ closure S
      rw [hq0]
      exact hqS
    have hq0B : q0 ∈ closure (pt ⁻¹' B) := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨z, ⟨V, ⟨hVc, hVne⟩, hzV⟩, hd⟩ := Metric.mem_closure_iff.1 hq0S ε hε
      obtain ⟨p', hp', rfl⟩ := hpieces V hVc
      have hUo : IsOpen (pt ⁻¹' p'.U) := (isOpen_of_isComp isOpen_interior hVc).preimage he.continuous
      have hq0V : q0 ∉ pt ⁻¹' p'.U := fun h => by
        have h' : q ∈ p'.U := hq0 ▸ h
        refine piece_notMem_trace hσ hp' (σ j) h' ?_
        exact ⟨v, Icc_subset_Icc (piece_a_lt hp j).1 (piece_a_lt hp j).2.2 (Ioo_subset_Icc_self hv), rfl⟩
      obtain ⟨y, hyseg, hyf⟩ : ∃ y ∈ segment ℝ z q0, y ∈ closure (pt ⁻¹' p'.U) ∧ y ∉ pt ⁻¹' p'.U := by
        by_contra hcon
        refine hq0V ((convex_segment z q0).isPreconnected.subset_of_closure_inter_subset hUo
          ⟨z, left_mem_segment ℝ z q0, hzV⟩ (fun y hy => ?_) (right_mem_segment ℝ z q0))
        by_contra h
        exact hcon ⟨y, hy.2, hy.1, h⟩
      have hyd : dist q0 y ≤ dist q0 z := by
        have h := segment_subset_closedBall_right z q0 hyseg
        rw [Metric.mem_closedBall, dist_comm y, dist_comm z] at h
        exact h
      refine ⟨y, ?_, hyd.trans_lt hd⟩
      have hF : ContinuousOn p'.F (closure half) := (hp'.2 .left).1.1.2
      have hbij : BijOn p'.F half p'.U := (hp'.2 .left).1.1.1.2.2.1
      have hcl : closure p'.U ⊆ p'.F '' closure half := by
        refine closure_minimal (fun x hx => ?_) (isClosed_closure.isCompact.image_of_continuousOn hF).isClosed
        obtain ⟨w, hw, rfl⟩ := hbij.surjOn hx
        exact mem_image_of_mem _ (subset_closure hw)
      have hy1 : pt y ∈ closure p'.U :=
        map_mem_closure he.continuous hyf.1 fun x hx => hx
      obtain ⟨w, hw, hwy⟩ := hcl hy1
      have hwh : w ∉ half := fun h => hyf.2 (show pt y ∈ p'.U from hwy ▸ hbij.mapsTo h)
      obtain ⟨s, v', hv', hF'⟩ := boundary_on_walls hp' hw hwh
      refine mem_iUnion.2 ⟨s, v', ⟨?_, fun h => ?_⟩, hF'.symm.trans hwy⟩
      · exact Icc_subset_Icc (piece_a_lt hp' s).1 (piece_a_lt hp' s).2.2 hv'
      · have hd' := hapart p p' hp hp' hV hVc (fun h => hVne h.symm) s
        have hab := (piece_a_lt hp s).2.1
        have hab' := (piece_a_lt hp' s).2.1
        have hlt : max (p.a s) (p'.a s) < min (p.b s) (p'.b s) :=
          max_lt (lt_min hab (h.1.trans_le hv'.2)) (lt_min (hv'.1.trans_lt h.2) hab')
        obtain ⟨t, ht1, ht2⟩ := exists_between hlt
        exact hd'.le_bot ⟨⟨(le_max_left _ _).trans_lt ht1, ht2.trans_le (min_le_left _ _)⟩,
          (le_max_right _ _).trans_lt ht1, ht2.trans_le (min_le_right _ _)⟩
    have h := map_mem_closure he.continuous hq0B fun x (hx : x ∈ pt ⁻¹' B) => hx
    rwa [hq0] at h
  have hqB' : q ∈ B := hBc.closure_eq ▸ hqB
  obtain ⟨s, v', hv', hvq⟩ := mem_iUnion.1 hqB'
  obtain ⟨hk, hvv⟩ := hl (σ s) v' hv'.1 hvq
  have hinj : s = j := by rw [← hσ s, hk, hσ j]
  subst hinj
  exact hv'.2 (hvv ▸ hv)

end MoT.Pf.S19_N19_8
