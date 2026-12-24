import MoT.Pf.S21_F1a
import MoT.Pf.S21_F0
import MoT.Pf.S21_T1

/-!
# F3 of Section 21: the graph of cells at a point

`docs/reading/sections-21-22.md`, node F3. Three statements without chance, and F3 from them.

* `exists_regular_meet`: in an open set homeomorphic to the plane, any division of the cells which meet it has a
  regular point of the cuts where a cell of one group meets a cell of the other.
* `link_at_regular`: two cells which meet at a regular point are joined there by a scalar link.
* `isClosed_linkPoints`: the points which carry a link between two closed sets of times form a closed set.

`n21_F3_of`, `n21_F3_limit_of` (regular meeting points tending to a point give a link over it) and `n21_F3_open_of`
(connectivity of the cells in an open set like the plane) are F3 and its two clauses for 21.H3, from the statements of F1 and F2, the properness of the quantum curve, the Brownian law of the
lengths, and two clauses of Theorem 20.1: related times have the same point, and the cut is the union of the two
rootward walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint
open MoT MoT.Sfc

namespace MoT.Pf.S21_F3

theorem isClosed_cellTimes {m : ℕ} (t : Fin m → ℝ) (j : Fin (m + 1)) : IsClosed (cellTimes t j) := by
  have e : cellTimes t j = ⋂ i : Fin m, ({s | i.castSucc < j → t i ≤ s} ∩ {s | j ≤ i.castSucc → s ≤ t i}) := by
    ext s; simp only [cellTimes, mem_ofPred_eq, mem_iInter, mem_inter_iff]
  rw [e]
  refine isClosed_iInter fun i => IsClosed.inter ?_ ?_
  · by_cases h : i.castSucc < j
    · simp only [h, forall_const]; exact isClosed_Ici
    · simp [h]
  · by_cases h : j ≤ i.castSucc
    · simp only [h, forall_const]; exact isClosed_Iic
    · simp [h]

theorem exists_cellTimes {m : ℕ} {t : Fin m → ℝ} (ht : StrictMono t) (s : ℝ) : ∃ j, s ∈ cellTimes t j := by
  let S := Finset.univ.filter fun i : Fin m => t i < s
  have hS : S.card < m + 1 := by
    have h1 := S.card_le_univ
    rw [Fintype.card_fin] at h1
    omega
  have key : ∀ i : Fin m, i.val < S.card ↔ t i < s := by
    intro i
    constructor
    · intro h
      by_contra hn
      have h1 : S ⊆ Finset.Iio i := fun k hk => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_Iio.2 (ht.lt_iff_lt.1 (hk.trans_le (not_lt.1 hn)))
      have h2 := Finset.card_le_card h1
      rw [Fin.card_Iio] at h2
      omega
    · intro h
      have h1 : Finset.Iic i ⊆ S := fun k hk => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (ht.monotone (Finset.mem_Iic.1 hk)).trans_lt h
      have h2 := Finset.card_le_card h1
      rw [Fin.card_Iic] at h2
      omega
  refine ⟨⟨S.card, hS⟩, fun i => ⟨fun h => ((key i).1 h).le, fun h => ?_⟩⟩
  exact not_lt.1 fun h' => absurd ((key i).2 h') (not_lt.2 h)

/-- **Connectivity of the cells** in an open set homeomorphic to the plane. -/
theorem exists_regular_meet {k : ℝ} {c : Contour} {m : ℕ} {t : Fin m → ℝ} (hc : CellFacts k c t)
    (E : ℕ → Set ℂ) (hE : ∀ n, IsCompact (E n) ∧ IsTotallyDisconnected (E n))
    (hreg : ∀ p ∈ allCuts c t, ¬IsRegularPoint k c t p → p ∈ ⋃ i, E i)
    (D : Set ℂ) (hDo : IsOpen D) (hD : Nonempty (D ≃ₜ ℂ)) (G : Set (Fin (m + 1)))
    (ha : ∃ a ∈ G, (cell c t a ∩ D).Nonempty) (hb : ∃ b ∉ G, (cell c t b ∩ D).Nonempty) :
    ∃ a ∈ G, ∃ b ∉ G, ∃ q ∈ D, q ∈ cell c t a ∧ q ∈ cell c t b ∧ IsRegularPoint k c t q := by
  let U : Set (Fin (m + 1)) → Set ℂ := fun H => ⋃ j ∈ H, cell c t j
  have hU : ∀ H, IsClosed (U H) := fun H => (Set.toFinite H).isClosed_biUnion fun j _ => hc.closed j
  have hne : ∀ H : Set (Fin (m + 1)), (∃ b ∉ H, (cell c t b ∩ D).Nonempty) → D ∩ U H ≠ D := by
    rintro H ⟨b, hbH, w, hw, hwD⟩ heq
    rw [hc.regular b] at hw
    obtain ⟨v, hvD, hvb⟩ := mem_closure_iff.1 hw D hDo hwD
    have hv : v ∈ D ∩ U H := by rw [heq]; exact hvD
    obtain ⟨a, haH, hva⟩ := mem_iUnion₂.1 hv.2
    rw [hc.regular a] at hva
    obtain ⟨y, hyb, hya⟩ := mem_closure_iff.1 hva _ isOpen_interior hvb
    exact disjoint_left.1 (hc.disjoint (show a ≠ b from fun h => hbH (h ▸ haH))) hya hyb
  by_contra hcon
  have hZ : (D ∩ U G) ∩ (D ∩ U Gᶜ) ⊆ ⋃ n, E n := by
    rintro q ⟨⟨hqD, hqa⟩, _, hqb⟩
    obtain ⟨a, haG, hqa⟩ := mem_iUnion₂.1 hqa
    obtain ⟨b, hbG, hqb⟩ := mem_iUnion₂.1 hqb
    have hab : a ≠ b := fun h => hbG (h ▸ haG)
    have hcut : q ∈ allCuts c t := by
      by_contra h
      obtain ⟨j, -, huniq⟩ := hc.off q h
      exact hab ((huniq a hqa).trans (huniq b hqb).symm)
    exact hreg q hcut fun h => hcon ⟨a, haG, b, hbG, q, hqD, hqa, hqb, h⟩
  have hXY : (D ∩ U G) ∪ (D ∩ U Gᶜ) = D := by
    rw [← inter_union_distrib_left]
    refine inter_eq_left.2 fun q _ => ?_
    have hq : q ∈ ⋃ j, cell c t j := by rw [hc.cover]; exact mem_univ q
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    by_cases h : j ∈ G
    · exact Or.inl (mem_biUnion h hj)
    · exact Or.inr (mem_biUnion (show j ∈ Gᶜ from h) hj)
  have hcl : ∀ H, closure (D ∩ U H) ∩ D ⊆ D ∩ U H := fun H q hq =>
    ⟨hq.2, closure_minimal inter_subset_right (hU H) hq.1⟩
  obtain ⟨-, h | h⟩ := MoT.Pf.S21_T1.T1_totallyDisconnected D hD E (fun n => (hE n).1) (fun n => (hE n).2) _ _
    (hcl G) (hcl Gᶜ) hXY hZ
  · exact hne G hb h
  · obtain ⟨a, haG, ha⟩ := ha
    exact hne Gᶜ ⟨a, not_not.2 haG, ha⟩ h

/-- **The link at a regular point.** -/
theorem link_at_regular {k : ℝ} {c : Contour} {m : ℕ} {t : Fin m → ℝ} (ht : StrictMono t) (hc : CellFacts k c t)
    (Z : Side → ℝ → ℝ)
    (hlev : ∀ i, ∀ u h : ℝ, h < Z i u → ∃ a b : ℝ, u ∈ Ioo a b ∧
      connectedComponentIn {v | h < Z i v} u = Ioo a b ∧ Z i a = h ∧ Z i b = h ∧ (a, b) ∈ treeRel (Z i))
    (hglue : ∀ i s u, (s, u) ∈ treeRel (Z i) → c.η s = c.η u)
    (hcut : ∀ s, cut c s = ⋃ i, lengthWalk c.η (Z i) s '' Ici 0)
    {q : ℂ} (hq : IsRegularPoint k c t q) {a b : Fin (m + 1)} (hab : a ≠ b)
    (ha : q ∈ cell c t a) (hb : q ∈ cell c t b) :
    ∃ i : Side, ∃ u ∈ cellTimes t a, ∃ v ∈ cellTimes t b, (u, v) ∈ treeRel (Z i) ∧ c.η u = q ∧ c.η v = q := by
  have hon : q ∈ ⋃ j, cut c (t j) := hq.on_cut
  obtain ⟨j0, hj0⟩ := mem_iUnion.1 hon
  rw [hcut] at hj0
  obtain ⟨i, ℓ, hℓ, hqe⟩ := mem_iUnion.1 hj0
  have hℓ0 : 0 < ℓ := by
    refine lt_of_le_of_ne hℓ fun h => hq.ne_cut_point j0 ?_
    rw [← hqe, ← h, lengthWalk_zero]
  obtain ⟨α, β, hx, hcomp, hzα, -, hrel⟩ := hlev i (t j0) (Z i (t j0) - ℓ) (by linarith)
  have hlast : lastTime (Z i) (t j0) ℓ = α := by
    refine IsGreatest.csSup_eq ⟨⟨hx.1.le, hzα.le⟩, fun s hs => ?_⟩
    by_contra h
    have h1 : s ∈ Ioo α β := ⟨not_le.1 h, hs.1.trans_lt hx.2⟩
    rw [← hcomp] at h1
    have h2 := connectedComponentIn_subset _ (t j0) h1
    exact absurd h2 (not_lt.2 hs.2)
  have hα : c.η α = q := by rw [← hqe, lengthWalk, hlast]
  have hβ : c.η β = q := (hglue i α β hrel).symm.trans hα
  obtain ⟨ja, hja⟩ := exists_cellTimes ht α
  obtain ⟨jb, hjb⟩ := exists_cellTimes ht β
  have h1 : ja ≤ j0.castSucc := by
    by_contra h
    have := (hja j0).1 (not_le.1 h)
    linarith [hx.1]
  have h2 : j0.castSucc < jb := by
    by_contra h
    have := (hjb j0).2 (not_lt.1 h)
    linarith [hx.2]
  have hjab : ja ≠ jb := (h1.trans_lt h2).ne
  have hqa : q ∈ cell c t ja := ⟨α, hja, hα⟩
  have hqb : q ∈ cell c t jb := ⟨β, hjb, hβ⟩
  obtain ⟨U, -, hqU, -, -, j, l, -, -, -, -, hoth⟩ := hc.two q hq univ univ_mem
  have two : ∀ n, q ∈ cell c t n → n = j ∨ n = l := fun n hn => by
    by_contra h
    rw [not_or] at h
    exact disjoint_left.1 (hoth n h.1 h.2) hn hqU
  have key : (a = ja ∧ b = jb) ∨ (a = jb ∧ b = ja) := by
    have e1 := two a ha
    have e2 := two b hb
    have e3 := two ja hqa
    have e4 := two jb hqb
    simp only [Fin.ext_iff, ne_eq] at e1 e2 e3 e4 hab hjab ⊢
    omega
  rcases key with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨i, α, e1 ▸ hja, β, e2 ▸ hjb, hrel, hα, hβ⟩
  · exact ⟨i, β, e1 ▸ hjb, α, e2 ▸ hja, treeRel_symm hrel, hβ, hα⟩

/-- **The limit of links.** -/
theorem isClosed_linkPoints {η : ℝ → ℂ} (hη : Continuous η) (hp : ∀ K : Set ℂ, IsCompact K → IsCompact (η ⁻¹' K))
    (z : ℝ → ℝ) (hz : IsClosed (treeRel z)) {A B : Set ℝ} (hA : IsClosed A) (hB : IsClosed B) :
    IsClosed {p | ∃ u ∈ A, ∃ v ∈ B, (u, v) ∈ treeRel z ∧ η u = p ∧ η v = p} := by
  set K : Set (ℝ × ℝ) := (A ×ˢ B) ∩ treeRel z ∩ {w | η w.1 = η w.2} with hKd
  have hK : IsClosed K := ((hA.prod hB).inter hz).inter
    (isClosed_eq (hη.comp continuous_fst) (hη.comp continuous_snd))
  refine isClosed_of_closure_subset fun p hp' => ?_
  have hC := hp _ (isCompact_closedBall p 1)
  have h1 : IsClosed ((fun w : ℝ × ℝ => η w.1) ''
      (K ∩ (η ⁻¹' closedBall p 1) ×ˢ (η ⁻¹' closedBall p 1))) :=
    (((hC.prod hC).inter_left hK).image (hη.comp continuous_fst)).isClosed
  have h2 : p ∈ (fun w : ℝ × ℝ => η w.1) '' (K ∩ (η ⁻¹' closedBall p 1) ×ˢ (η ⁻¹' closedBall p 1)) := by
    refine h1.closure_subset (mem_closure_iff.2 fun V hV hpV => ?_)
    obtain ⟨q, ⟨hqV, hqb⟩, u, hu, v, hv, hr, hue, hve⟩ :=
      mem_closure_iff.1 hp' (V ∩ ball p 1) (hV.inter isOpen_ball) ⟨hpV, mem_ball_self one_pos⟩
    refine ⟨q, hqV, (u, v), ⟨⟨⟨⟨hu, hv⟩, hr⟩, hue.trans hve.symm⟩, ?_, ?_⟩, hue⟩
    · show η u ∈ closedBall p 1
      rw [hue]; exact ball_subset_closedBall hqb
    · show η v ∈ closedBall p 1
      rw [hve]; exact ball_subset_closedBall hqb
  obtain ⟨⟨u, v⟩, ⟨⟨⟨huv, hr⟩, he⟩, -⟩, hu⟩ := h2
  exact ⟨u, huv.1, v, huv.2, hr, hu, he.symm.trans hu⟩

theorem isCompact_preimage_of_proper {c : Contour} (h : c.proper) (K : Set ℂ) (hK : IsCompact K) :
    IsCompact (c.η ⁻¹' K) := by
  have ho : ((fun z : ℂ => (z : OnePoint ℂ)) '' K)ᶜ ∈ 𝓝 pole :=
    (OnePoint.isOpen_compl_image_coe.2 ⟨hK.isClosed, hK⟩).mem_nhds
      (fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz)
  have h1 := h.2.1.eventually ho
  have h2 := h.2.2.eventually ho
  rw [eventually_atBot] at h1
  rw [eventually_atTop] at h2
  obtain ⟨M, hM⟩ := h1
  obtain ⟨N, hN⟩ := h2
  refine (isCompact_Icc (a := M) (b := N)).of_isClosed_subset (hK.isClosed.preimage h.1) fun s hs => ⟨?_, ?_⟩
  · by_contra hn
    exact hM s (not_le.1 hn).le ⟨c.η s, hs, rfl⟩
  · by_contra hn
    exact hN s (not_le.1 hn).le ⟨c.η s, hs, rfl⟩

theorem ball_homeo (p : ℂ) {r : ℝ} (hr : 0 < r) : Nonempty (ball p r ≃ₜ ℂ) := by
  let e := OpenPartialHomeomorph.univBall p r
  have h1 : e.source = univ := OpenPartialHomeomorph.univBall_source p r
  have h2 : e.target = ball p r := OpenPartialHomeomorph.univBall_target p hr
  exact ⟨((Homeomorph.setCongr h2.symm).trans e.toHomeomorphSourceTarget.symm).trans
    ((Homeomorph.setCongr h1).trans (Homeomorph.Set.univ ℂ))⟩

theorem finite_side : Finite Side := Finite.of_surjective (fun b : Bool => bif b then Side.left else Side.right)
  (fun s => by cases s; exacts [⟨true, rfl⟩, ⟨false, rfl⟩])

/-- **21.F3, the limit of links**, from the statements it uses. -/
theorem n21_F3_limit_of {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ)
    (hF1 : ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, ∀ (m : ℕ) (t : Fin m → ℝ), StrictMono t →
      (∀ j, t j ∈ markTimes (quantumCurve γ (h x) (ξ x)) z ∪ range T ∪ range s) →
        CellFacts (γ ^ 2) (quantumCurve γ (h x) (ξ x)) t)
    (hF2 : ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, ∃ E : ℕ → Set ℂ, (∀ m, IsCompact (E m) ∧ IsTotallyDisconnected (E m)) ∧
      ∀ (m : ℕ) (t : Fin m → ℝ), StrictMono t →
        (∀ j, t j ∈ markTimes (quantumCurve γ (h x) (ξ x)) z ∪ range T ∪ range s) →
        ∀ p ∈ allCuts (quantumCurve γ (h x) (ξ x)) t,
          ¬ IsRegularPoint (γ ^ 2) (quantumCurve γ (h x) (ξ x)) t p → p ∈ ⋃ i, E i)
    (hproper : ∀ᵐ x ∂P, (quantumCurve γ (h x) (ξ x)).proper)
    (hZ : ∃ σ r : ℝ, 0 < σ ∧ BrownianPair σ r (fun t x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) P)
    (hglue : ∀ᵐ x ∂P, ∀ (i : Side) (s u : ℝ),
      (s, u) ∈ treeRel (fun r => coord i (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) r)) →
        (quantumCurve γ (h x) (ξ x)).η s = (quantumCurve γ (h x) (ξ x)).η u)
    (hcut : ∀ᵐ x ∂P, ∀ s : ℝ, cut (quantumCurve γ (h x) (ξ x)) s =
      ⋃ i : Side, lengthWalk (quantumCurve γ (h x) (ξ x)).η
        (fun r => coord i (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) r)) s '' Ici 0) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, ∀ (m : ℕ) (t : Fin m → ℝ), StrictMono t →
      (∀ j, t j ∈ markTimes (η x) z ∪ range T ∪ range s) →
      ∀ a b : Fin (m + 1), a ≠ b → ∀ p : ℂ,
        p ∈ closure {q | q ∈ cell (η x) t a ∧ q ∈ cell (η x) t b ∧ IsRegularPoint (γ ^ 2) (η x) t q} →
        ∃ u ∈ cellTimes t a, ∃ v ∈ cellTimes t b,
          (∃ i : Side, (u, v) ∈ treeRel (fun r => coord i (lengthPair γ (h x) (η x) r))) ∧
          (η x).η u = p ∧ (η x).η v = p := by
  intro η
  obtain ⟨σ, r, hσ, hBr⟩ := hZ
  filter_upwards [hF1, hF2, hproper, MoT.Pf.S21_F0.classes_scalar hσ hBr, hglue, hcut]
    with x h1 h2 hpr h0 h3 h4
  filter_upwards [h1, h2] with s h1 _
  intro m t ht hts a b hab p hp
  have hc := h1 m t ht hts
  have : Finite Side := finite_side
  set Z : Side → ℝ → ℝ := fun i r => coord i (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) r) with hZd
  set L : Side → Set ℂ := fun i =>
    {p | ∃ u ∈ cellTimes t a, ∃ v ∈ cellTimes t b, (u, v) ∈ treeRel (Z i) ∧ (η x).η u = p ∧ (η x).η v = p} with hLd
  have hL : IsClosed (⋃ i, L i) := isClosed_iUnion_of_finite fun i => isClosed_linkPoints hpr.1
    (isCompact_preimage_of_proper hpr) (Z i) (h0 i).2.2.2.2.2 (isClosed_cellTimes t _) (isClosed_cellTimes t _)
  have hsub : {q | q ∈ cell (η x) t a ∧ q ∈ cell (η x) t b ∧ IsRegularPoint (γ ^ 2) (η x) t q} ⊆ ⋃ i, L i := by
    rintro q ⟨hqa, hqb, hq⟩
    obtain ⟨i, u, hu, v, hv, hr, hue, hve⟩ := link_at_regular ht hc Z (fun i => (h0 i).2.2.2.2.1) h3 h4 hq hab hqa hqb
    exact mem_iUnion.2 ⟨i, u, hu, v, hv, hr, hue, hve⟩
  obtain ⟨i, u, hu, v, hv, hr, hue, hve⟩ := mem_iUnion.1 (closure_minimal hsub hL hp)
  exact ⟨u, hu, v, hv, ⟨i, hr⟩, hue, hve⟩

/-- **21.F3, inside an open set like the plane**, from F1 and F2. -/
theorem n21_F3_open_of {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ)
    (hF1 : ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, ∀ (m : ℕ) (t : Fin m → ℝ), StrictMono t →
      (∀ j, t j ∈ markTimes (quantumCurve γ (h x) (ξ x)) z ∪ range T ∪ range s) →
        CellFacts (γ ^ 2) (quantumCurve γ (h x) (ξ x)) t)
    (hF2 : ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, ∃ E : ℕ → Set ℂ, (∀ m, IsCompact (E m) ∧ IsTotallyDisconnected (E m)) ∧
      ∀ (m : ℕ) (t : Fin m → ℝ), StrictMono t →
        (∀ j, t j ∈ markTimes (quantumCurve γ (h x) (ξ x)) z ∪ range T ∪ range s) →
        ∀ p ∈ allCuts (quantumCurve γ (h x) (ξ x)) t,
          ¬ IsRegularPoint (γ ^ 2) (quantumCurve γ (h x) (ξ x)) t p → p ∈ ⋃ i, E i) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, ∀ (m : ℕ) (t : Fin m → ℝ), StrictMono t →
      (∀ j, t j ∈ markTimes (η x) z ∪ range T ∪ range s) →
      ∀ D : Set ℂ, IsOpen D → Nonempty (D ≃ₜ ℂ) → ∀ G : Set (Fin (m + 1)),
        (∃ a ∈ G, (cell (η x) t a ∩ D).Nonempty) → (∃ b ∉ G, (cell (η x) t b ∩ D).Nonempty) →
        ∃ a ∈ G, ∃ b ∉ G, ∃ q ∈ D, q ∈ cell (η x) t a ∧ q ∈ cell (η x) t b ∧
          IsRegularPoint (γ ^ 2) (η x) t q := by
  intro η
  filter_upwards [hF1, hF2] with x h1 h2
  filter_upwards [h1, h2] with s h1 h2
  intro m t ht hts D hDo hD G ha hb
  obtain ⟨E, hE, hreg⟩ := h2
  exact exists_regular_meet (h1 m t ht hts) E hE (hreg m t ht hts) D hDo hD G ha hb

/-- **21.F3**, from the statements it uses. -/
theorem n21_F3_of {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ)
    (hF1 : ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, ∀ (m : ℕ) (t : Fin m → ℝ), StrictMono t →
      (∀ j, t j ∈ markTimes (quantumCurve γ (h x) (ξ x)) z ∪ range T ∪ range s) →
        CellFacts (γ ^ 2) (quantumCurve γ (h x) (ξ x)) t)
    (hF2 : ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, ∃ E : ℕ → Set ℂ, (∀ m, IsCompact (E m) ∧ IsTotallyDisconnected (E m)) ∧
      ∀ (m : ℕ) (t : Fin m → ℝ), StrictMono t →
        (∀ j, t j ∈ markTimes (quantumCurve γ (h x) (ξ x)) z ∪ range T ∪ range s) →
        ∀ p ∈ allCuts (quantumCurve γ (h x) (ξ x)) t,
          ¬ IsRegularPoint (γ ^ 2) (quantumCurve γ (h x) (ξ x)) t p → p ∈ ⋃ i, E i)
    (hproper : ∀ᵐ x ∂P, (quantumCurve γ (h x) (ξ x)).proper)
    (hZ : ∃ σ r : ℝ, 0 < σ ∧ BrownianPair σ r (fun t x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) P)
    (hglue : ∀ᵐ x ∂P, ∀ (i : Side) (s u : ℝ),
      (s, u) ∈ treeRel (fun r => coord i (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) r)) →
        (quantumCurve γ (h x) (ξ x)).η s = (quantumCurve γ (h x) (ξ x)).η u)
    (hcut : ∀ᵐ x ∂P, ∀ s : ℝ, cut (quantumCurve γ (h x) (ξ x)) s =
      ⋃ i : Side, lengthWalk (quantumCurve γ (h x) (ξ x)).η
        (fun r => coord i (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) r)) s '' Ici 0) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, ∀ (m : ℕ) (t : Fin m → ℝ), StrictMono t →
      (∀ j, t j ∈ markTimes (η x) z ∪ range T ∪ range s) →
      ∀ p : ℂ, (∀ j, p ≠ (η x).η (t j)) → ∀ G : Set (Fin (m + 1)),
        (∃ a ∈ G, p ∈ cell (η x) t a) → (∃ b ∉ G, p ∈ cell (η x) t b) →
        ∃ a ∈ G, ∃ b ∉ G, ∃ u ∈ cellTimes t a, ∃ v ∈ cellTimes t b,
          (∃ i : Side, (u, v) ∈ treeRel (fun r => coord i (lengthPair γ (h x) (η x) r))) ∧
          (η x).η u = p ∧ (η x).η v = p := by
  intro η
  obtain ⟨σ, r, hσ, hBr⟩ := hZ
  filter_upwards [hF1, hF2, hproper, MoT.Pf.S21_F0.classes_scalar hσ hBr, hglue, hcut]
    with x h1 h2 hpr h0 h3 h4
  filter_upwards [h1, h2] with s h1 h2
  intro m t ht hts p _ G ha hb
  obtain ⟨E, hE, hreg⟩ := h2
  have hc := h1 m t ht hts
  have : Finite Side := finite_side
  set Z : Side → ℝ → ℝ := fun i r => coord i (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) r) with hZd
  set L : Side × Fin (m + 1) × Fin (m + 1) → Set ℂ := fun w =>
    {p | ∃ u ∈ cellTimes t w.2.1, ∃ v ∈ cellTimes t w.2.2,
      (u, v) ∈ treeRel (Z w.1) ∧ (η x).η u = p ∧ (η x).η v = p} with hLd
  have hL : IsClosed (⋃ w ∈ {w : Side × Fin (m + 1) × Fin (m + 1) | w.2.1 ∈ G ∧ w.2.2 ∉ G}, L w) :=
    (Set.toFinite _).isClosed_biUnion fun w _ => isClosed_linkPoints hpr.1
      (isCompact_preimage_of_proper hpr) (Z w.1) (h0 w.1).2.2.2.2.2
      (isClosed_cellTimes t _) (isClosed_cellTimes t _)
  have hp : p ∈ closure (⋃ w ∈ {w : Side × Fin (m + 1) × Fin (m + 1) | w.2.1 ∈ G ∧ w.2.2 ∉ G}, L w) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨a, haG, b, hbG, q, hqD, hqa, hqb, hq⟩ := exists_regular_meet hc E hE (hreg m t ht hts)
      (ball p ε) isOpen_ball (ball_homeo p hε) G
      (by obtain ⟨a, haG, hpa⟩ := ha; exact ⟨a, haG, p, hpa, mem_ball_self hε⟩)
      (by obtain ⟨b, hbG, hpb⟩ := hb; exact ⟨b, hbG, p, hpb, mem_ball_self hε⟩)
    obtain ⟨i, u, hu, v, hv, hr, hue, hve⟩ := link_at_regular ht hc Z (fun i => (h0 i).2.2.2.2.1) h3 h4 hq
      (show a ≠ b from fun h => hbG (h ▸ haG)) hqa hqb
    refine ⟨q, mem_biUnion (x := (i, a, b)) ⟨haG, hbG⟩ ⟨u, hu, v, hv, hr, hue, hve⟩, ?_⟩
    rw [dist_comm]; exact hqD
  obtain ⟨w, hw, u, hu, v, hv, hr, hue, hve⟩ := mem_iUnion₂.1 (hL.closure_subset hp)
  exact ⟨w.2.1, hw.1, w.2.2, hw.2, u, hu, v, hv, ⟨w.1, hr⟩, hue, hve⟩

end MoT.Pf.S21_F3
