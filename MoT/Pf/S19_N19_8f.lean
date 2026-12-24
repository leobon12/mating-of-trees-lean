import MoT.Pf.S19_N19_8e
import MoT.Pf.S19_N19_8c
import MoT.Pf.S19_N19_8d
import MoT.Pf.S19_N1b

/-!
# Node 19.N19.8, the clause (E)

`n19_8_marks_of`: a chart of a block of a half at time `0` in which the filling is seen differs on the closed half plane
from the chart of the piece by a dilation. Premises: `PiecesOfBlocks` and `PiecesApart` from 19.N19.1, `BlockStays` from
19.N19.3, and the clause (F) of 19.N19.8 (`FillingFacts`). Also used: 18.1 at the time `0` and at one further time,
17.N17.3.

The two charts differ by a Moebius map `M` of the half plane. The curve of the half visits the points of one ray of the
piece in their order, so `M` cannot move `∞` (else the far points of a ray would be seen late by the filling), and it
cannot move `0` (else the filling would see points near `0` of the piece in the wrong order).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib.CurveBorel MoT.Pf.S19_N19_U
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N19_8

open MoT MoT.Sfc MoT.Pf.S19_N1
open MoT.S19 (BlockChart axisSet axisEnd)
open MoT.Pf.S19_N19_4 (outward_raw run_coe continuous_run' FillingFacts)

lemma compact_visits {c : Contour} (hc : c.proper) (e : Side) (z : ℂ) :
    IsCompact {t : ℝ | 0 ≤ t ∧ outPt c e t = pt z} := by
  have hlim : Tendsto (outPt c e) atTop (𝓝 pole) := by
    cases e
    · have h : outPt c Side.left = (pt ∘ c.η) ∘ Neg.neg := by
        funext t; simp [outPt, Side.sign]
      rw [h]; exact hc.2.1.comp tendsto_neg_atTop_atBot
    · have h : outPt c Side.right = pt ∘ c.η := by
        funext t; simp [outPt, Side.sign]
      rw [h]; exact hc.2.2
  have hne : ∀ᶠ t in atTop, outPt c e t ≠ pt z :=
    hlim.eventually (isOpen_ne.mem_nhds (show pole ≠ pt z from OnePoint.infty_ne_coe z))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hne
  refine (isCompact_Icc (a := (0 : ℝ)) (b := N)).of_isClosed_subset
    (isClosed_Ici.inter (isClosed_singleton.preimage (continuous_outPt hc e))) fun t ht => ⟨ht.1, ?_⟩
  by_contra h
  exact hN t (not_le.1 h).le ht.2

/-- The clause (E) of 19.N19.8 for one curve and one block. -/
lemma marks_det {γ : ℝ} {h : PlaneField} {c : Contour} (hc : c.proper) (hsurj : Function.Surjective c.η)
    (hshape : MoT.ContourFacts c) (hnull : volume (c.η ⁻¹' MoT.Sfc.cut c 0) = 0)
    (hgood : ∀ᵐ t : ℝ, ∃ S : Set ℝ, (0 : ℝ) ∈ S ∧ t ∈ S ∧ GoodWalks γ h c S) (hB : BlockStays c) (e : Side)
    (hpieces : ∀ V : Region, IsComp (onSphere (win (halfImage c 0 e))) V →
      ∃ p : Piece, IsPiece planeRegion (fun s => walk (γ ^ 2) c 0 (e.select s.opp s)) p ∧ p.U = V)
    (hapart : Apart (fun s => walk (γ ^ 2) c 0 (e.select s.opp s)) (onSphere (win (halfImage c 0 e))))
    {p : Piece} {f : SphereMap} {b : Curve}
    (hp : IsPiece planeRegion (fun s => walk (γ ^ 2) c 0 (e.select s.opp s)) p)
    (hV : IsComp (onSphere (win (halfImage c 0 e))) p.U) (hb : BlockChart (outward c 0 e) p.U f b)
    (hfill : b.times pole = {1} ∧ RayStart b ∧ (∀ (σ : Side), ∀ u ∈ Ioo (0 : ℝ) 1, 0 < axisEnd b u σ) ∧
      ∀ (σ : Side), ∀ u ∈ Ioo (0 : ℝ) 1, ∀ r₁, 0 ≤ r₁ → r₁ < axisEnd b u σ →
        ∃ r ∈ Ioo r₁ (axisEnd b u σ), realPt (σ.sign * r) ∉ b.run '' Icc u 1) :
    ∃ a : ℝ, 0 < a ∧ EqOn f (p.F ∘ dilation a) (closure half) := by
  set sw : Side → Side := fun s => e.select s.opp s with hswdef
  set W : Side → Curve := fun i => walk (γ ^ 2) c 0 i with hW
  change IsPiece planeRegion (fun s => W (sw s)) p at hp
  have hsw : ∀ s, sw (sw s) = s := fun s => by cases e <;> cases s <;> rfl
  obtain ⟨-, S0, h0, -, G0⟩ := hgood.exists
  have hsep : Separated W := separated_walks G0 h0 (fun s => s) (fun _ => rfl)
  obtain ⟨⟨x0, y0, hf⟩, hbs, -, hbtr, hbmap⟩ := hb
  have hbf : b.run 1 = pole := by
    have : (1 : ℝ) ∈ b.times pole := by rw [hfill.1]; rfl
    exact this.2
  have hpole : pole ∉ p.U := by
    intro hmem
    obtain ⟨w, -, hU⟩ := hV
    obtain ⟨v, -, hv⟩ := connectedComponentIn_subset _ _ (hU ▸ hmem)
    exact OnePoint.coe_ne_infty v hv
  obtain ⟨χ⟩ := exists_change hpole hf (hp.2 .left).1
  obtain ⟨χ'⟩ := exists_change hpole (hp.2 .left).1 hf
  have hreg : halfImage c 0 e = closure (interior (halfImage c 0 e)) := by
    cases e
    · exact hshape.past_regular 0
    · exact hshape.future_regular 0
  -- the points of the rays of the piece with one preimage
  have hpt : ∀ (j : Side) (y : ℝ), 0 < y → Lone W (sw j) (p.u j y) →
      ∃ z ∈ closure half, χ.M z = realPt (j.sign * y) := by
    intro j y hy hl
    have hx := realPt_mem_closure_half (j.sign * y)
    have hz := χ'.maps hx
    refine ⟨_, hz, unique_preimage hsw hp j hy hl (χ.maps hz) ?_⟩
    rw [χ'.eq hx, Function.comp_apply, χ.eq hz, Function.comp_apply]
  have hgoodpt : ∀ (j : Side) (y1 y2 : ℝ), 0 < y1 → y1 < y2 → ∃ y ∈ Ioo y1 y2, Lone W (sw j) (p.u j y) := by
    intro j y1 y2 hy1 hy12
    have hy2 : 0 < y2 := hy1.trans hy12
    have hmono : StrictMonoOn (p.u j) (Ioi 0) := (hp.2 j).2.2.2.2.2.1
    have hcont : ContinuousOn (p.u j) (Ioi 0) := (hp.2 j).2.2.2.2.1
    have hu1 := (piece_run hp j hy1).2
    have hu2 := (piece_run hp j hy2).2
    have hab := piece_a_lt hp j
    obtain ⟨v, hv, hl⟩ := exists_lone hsep (sw j) (hab.1.trans hu1.1.le) (hmono hy1 hy2 hy12) (hu2.2.le.trans hab.2.2)
    obtain ⟨y', hy', huy⟩ := intermediate_value_Ioo hy12.le
      (hcont.mono fun t (ht : t ∈ Icc y1 y2) => show (0 : ℝ) < t from hy1.trans_le ht.1) hv
    exact ⟨y', hy', by rw [huy]; exact hl⟩
  have hbrun : ∀ v : unitInterval, b.run v ∈ closure half := fun v => hbtr ▸ mem_image_of_mem _ v.2
  -- the filling cannot see all of the later point of a ray before all of the earlier one
  have hM : ∀ (j : Side) (y1 y2 : ℝ), 0 < y1 → y1 < y2 → Lone W (sw j) (p.u j y1) → Lone W (sw j) (p.u j y2) →
      ∀ z1 z2 : Sph, z1 ∈ closure half → z2 ∈ closure half → χ.M z1 = realPt (j.sign * y1) →
      χ.M z2 = realPt (j.sign * y2) → (∀ u u' : unitInterval, b.run u = z1 → b.run u' = z2 → u' < u) → False := by
    intro j y1 y2 hy1 hy12 hl1 hl2 z1 z2 hz1 hz2 hM1 hM2 hord
    have hy2 : 0 < y2 := hy1.trans hy12
    set i := sw j with hi
    set v1 := p.u j y1 with hv1d
    set v2 := p.u j y2 with hv2d
    have hr1 := piece_run hp j hy1
    have hr2 := piece_run hp j hy2
    have hab := piece_a_lt hp j
    have hv12 : v1 < v2 := (hp.2 j).2.2.2.2.2.1 hy1 hy2 hy12
    set q1 := (W i).run v1 with hq1
    set q2 := (W i).run v2 with hq2
    have hv1I : v1 ∈ Ioo (0 : ℝ) 1 := ⟨hab.1.trans_lt hr1.2.1, hr1.2.2.trans_le hab.2.2⟩
    have hv2I : v2 ∈ Ioo (0 : ℝ) 1 := ⟨hab.1.trans_lt hr2.2.1, hr2.2.2.trans_le hab.2.2⟩
    have hnp : ∀ v : ℝ, v ∈ Ioo (0 : ℝ) 1 → (W i).run v ≠ pole := by
      intro v hv hp'
      have h3 : v ∈ (W i).times pole := ⟨⟨hv.1.le, hv.2.le⟩, hp'⟩
      rw [(G0.ends 0 h0 i).2.2] at h3
      exact hv.2.ne h3
    have hq12 : q1 ≠ q2 := fun heq =>
      hv12.ne' (hl1 i v2 ⟨hv2I.1.le, hv2I.2.le⟩ heq.symm).2
    -- the order of the two points in the chart of the filling
    have hfc : ContinuousOn f (closure half) := hf.1.2
    let F : RawCurve := ⟨fun v => f (b.run v),
      hfc.comp_continuous ((continuous_run' b).comp continuous_subtype_val) hbrun⟩
    have hFz : ∀ (w z : Sph) (y : ℝ) (q : Sph), 0 < y → Lone W (sw j) (p.u j y) → w ∈ closure half →
        z ∈ closure half → χ.M z = realPt (j.sign * y) → p.F (realPt (j.sign * y)) = q → f w = q → w = z := by
      intro w z y q hy hl hw hz hMz hq hfw
      refine χ.M.injective ?_
      rw [hMz]
      refine unique_preimage hsw hp j hy hl (χ.maps hw) ?_
      rw [hq, ← hfw, χ.eq hw, Function.comp_apply]
    have hF : ∀ u u' : unitInterval, F u = q1 → F u' = q2 → u' < u := fun u u' h1 h2 =>
      hord u u' (hFz _ z1 y1 q1 hy1 hl1 (hbrun u) hz1 hM1 hr1.1 h1)
        (hFz _ z2 y2 q2 hy2 hl2 (hbrun u') hz2 hM2 hr2.1 h2)
    -- the two curves of the block
    set A := outward c 0 e with hAd
    set α := A.firstIn p.U with hα
    set β := A.lastIn p.U with hβ
    let R : RawCurve := ⟨fun v => A.run (α + (β - α) * v), (continuous_run' A).comp (by fun_prop)⟩
    have heq : Curve.ofRaw F = Curve.ofRaw R := by
      have h1 : b.map f = Curve.ofRaw F := MoT.Pf.S19_N19_4.ofFun_eq F fun _ => rfl
      have h2 : A.inBlock p.U = Curve.ofRaw R := by
        show Curve.ofFun (fun x => A.run (α + (β - α) * x)) = _
        exact MoT.Pf.S19_N19_4.ofFun_eq R fun _ => rfl
      rw [← h1, ← h2]; exact hbmap
    obtain ⟨e2, he2⟩ := exists_matched_of_matchCost
      (matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact heq.symm))
    have hR : ∀ u u' : unitInterval, R u = q1 → R u' = q2 → u' < u :=
      later_of_matched he2 R.continuous F.continuous hF
    obtain ⟨pG, hA, hpG, hpG1⟩ := outward_raw hc e
    obtain ⟨e1, he1⟩ := exists_matched_of_matchCost (matchCost_eq_zero_of_eqvGen
      (Quot.eqvGen_exact ((IGBlueprint.Lib.CurveMeas.ofRaw_rep A).trans hA)))
    obtain ⟨e3, he3⟩ := exists_matched_of_matchCost (matchCost_eq_zero_of_eqvGen
      (Quot.eqvGen_exact (hA.symm.trans (IGBlueprint.Lib.CurveMeas.ofRaw_rep A).symm)))
    -- visits of the two points
    have htime : ∀ (w : unitInterval) (v : ℝ), v ∈ Ioo (0 : ℝ) 1 → pG w = (W i).run v →
        (w : ℝ) < 1 ∧ outPt c e (w / (1 - w)) = (W i).run v := by
      intro w v hv hw
      have h1 : (w : ℝ) < 1 := by
        by_contra h1
        exact hnp v hv (hw.symm.trans (hpG1 w h1))
      exact ⟨h1, (hpG w h1).symm.trans hw⟩
    have hpos : ∀ (v : ℝ), v ∈ Ioo (0 : ℝ) 1 → Lone W i v → ∀ t, 0 ≤ t → outPt c e t = (W i).run v → 0 < t := by
      intro v hv hl t ht htq
      refine lt_of_le_of_ne ht fun h => ?_
      have hs : (W i).run 0 = (W i).run v := by
        rw [← htq, ← h]
        have := (G0.ends 0 h0 i).1
        rw [show outPt c e 0 = pt (c.η 0) by simp [outPt]]
        exact this
      exact hv.1.ne (hl i 0 ⟨le_rfl, zero_le_one⟩ hs).2
    have hmk : ∀ (y : ℝ), 0 < y → Lone W i (p.u j y) → (W i).run (p.u j y) ∉
        closure (pt '' halfImage c 0 e \ closure p.U) := fun y hy hl =>
      notMem_closure_rest hsw hp hreg hV hpieces hapart j (piece_run hp j hy).2 hl
        (hnp _ ⟨hab.1.trans_lt (piece_run hp j hy).2.1, (piece_run hp j hy).2.2.trans_le hab.2.2⟩)
    have hvis : ∀ (v : ℝ), v ∈ Ioo (0 : ℝ) 1 → Lone W i v →
        (W i).run v ∉ closure (pt '' halfImage c 0 e \ closure p.U) →
        ∀ u0 : unitInterval, A.rep u0 = (W i).run v → α ≤ u0 ∧ (u0 : ℝ) ≤ β := by
      intro v hv hl hm u0 hu0
      have H : ∀ w : unitInterval, pG w = (W i).run v →
          (∃ w', w < w' ∧ pG w' ∈ p.U) ∧ (∃ w', w' < w ∧ pG w' ∈ p.U) := by
        intro w hw
        obtain ⟨hw1, hwq⟩ := htime w v hv hw
        set t := (w : ℝ) / (1 - w) with ht
        have ht0 : 0 < t := hpos v hv hl t (div_nonneg w.2.1 (by linarith)) hwq
        have htw : t / (1 + t) = w := by
          have h2 : (1 : ℝ) - w ≠ 0 := by linarith
          have h3 : 1 + t = (1 - (w : ℝ))⁻¹ := by rw [ht]; field_simp; ring
          rw [h3, ht, div_inv_eq_mul, div_mul_cancel₀ _ h2]
        have lift : ∀ s : ℝ, 0 < s → outPt c e s ∈ p.U → ∃ w' : unitInterval, (w' : ℝ) = s / (1 + s) ∧ pG w' ∈ p.U := by
          intro s hs hsV
          have h1 : s / (1 + s) < 1 := (div_lt_one (by linarith)).2 (by linarith)
          refine ⟨⟨_, div_nonneg hs.le (by linarith), h1.le⟩, rfl, ?_⟩
          rw [hpG _ h1]
          have h2 : (1 : ℝ) + s ≠ 0 := by linarith
          have h3 : s / (1 + s) / (1 - s / (1 + s)) = s := by field_simp; ring
          show outPt c e (s / (1 + s) / (1 - s / (1 + s))) ∈ p.U
          rw [h3]; exact hsV
        have order : ∀ q q' : ℝ, 0 ≤ q → q < q' → q / (1 + q) < q' / (1 + q') := fun q q' hq hqq => by
          rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
        constructor
        · obtain ⟨s, hs, hs0, hsV⟩ := visit_block hc hshape hnull e hV hm ht0 hwq le_rfl
            (show t ≤ t + 1 by linarith) (by linarith)
          obtain ⟨w', hw', hw'V⟩ := lift s hs0 hsV
          refine ⟨w', Subtype.coe_lt_coe.1 ?_, hw'V⟩
          rw [hw', ← htw]; exact order t s ht0.le hs.1
        · obtain ⟨s, hs, hs0, hsV⟩ := visit_block hc hshape hnull e hV hm ht0 hwq ht0.le le_rfl ht0
          obtain ⟨w', hw', hw'V⟩ := lift s hs0 hsV
          refine ⟨w', Subtype.coe_lt_coe.1 ?_, hw'V⟩
          rw [hw', ← htw]; exact order s t hs0.le hs.2
      obtain ⟨⟨u1, hu1, h1⟩, ⟨u2, hu2, h2⟩⟩ :=
        around_of_matched he1 A.rep.continuous pG.continuous H u0 hu0
      have hmem : ∀ u : unitInterval, A.rep u ∈ p.U → (u : ℝ) ∈ A.inRegion p.U := fun u hu =>
        ⟨u.2, by rw [run_coe]; exact hu⟩
      refine ⟨?_, ?_⟩
      · exact (csInf_le ⟨0, fun x (hx : x ∈ A.inRegion p.U) => hx.1.1⟩ (hmem u2 h2)).trans hu2
      · exact le_trans (show (u0 : ℝ) ≤ u1 from hu1)
          (le_csSup ⟨1, fun x (hx : x ∈ A.inRegion p.U) => hx.1.2⟩ (hmem u1 h1))
    have hAo : ∀ u u' : unitInterval, A.rep u = q1 → A.rep u' = q2 → u' < u := by
      intro u u' h1 h2
      obtain ⟨a1, a2⟩ := hvis v1 hv1I hl1 (hmk y1 hy1 hl1) u h1
      obtain ⟨a3, a4⟩ := hvis v2 hv2I hl2 (hmk y2 hy2 hl2) u' h2
      have par : ∀ x : ℝ, α ≤ x → x ≤ β → ∃ s : unitInterval, α + (β - α) * s = x := by
        intro x hx1 hx2
        rcases eq_or_lt_of_le (hx1.trans hx2) with h | h
        · exact ⟨0, by
            have : x = α := le_antisymm (h ▸ hx2) hx1
            simp [this]⟩
        have hb' : (x - α) / (β - α) ∈ unitInterval :=
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
        refine ⟨⟨_, hb'⟩, ?_⟩
        show α + (β - α) * ((x - α) / (β - α)) = x
        rw [mul_div_cancel₀ _ (by linarith : β - α ≠ 0)]; ring
      obtain ⟨s, hs⟩ := par u a1 a2
      obtain ⟨s', hs'⟩ := par u' a3 a4
      have h3 : R s = q1 := by
        show A.run (α + (β - α) * s) = q1
        rw [hs, run_coe]; exact h1
      have h4 : R s' = q2 := by
        show A.run (α + (β - α) * s') = q2
        rw [hs', run_coe]; exact h2
      have h5 : (s' : ℝ) < s := hR s s' h3 h4
      have h6 : (u' : ℝ) ≤ u := by
        rw [← hs, ← hs']
        have : 0 ≤ β - α := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h5.le this]
      refine lt_of_le_of_ne h6 fun h7 => hq12 ?_
      rw [← h1, ← h2, h7]
    have hG : ∀ w w' : unitInterval, pG w = q1 → pG w' = q2 → w' < w := later_of_matched he3 pG.continuous A.rep.continuous hAo
    have horder : ∀ t t' : ℝ, 0 ≤ t → 0 ≤ t' → outPt c e t = q1 → outPt c e t' = q2 → t' < t := by
      intro t t' ht ht' h1 h2
      have lift : ∀ s : ℝ, 0 ≤ s → ∃ w : unitInterval, (w : ℝ) = s / (1 + s) ∧ pG w = outPt c e s := by
        intro s hs
        have h1 : s / (1 + s) < 1 := (div_lt_one (by linarith)).2 (by linarith)
        refine ⟨⟨_, div_nonneg hs (by linarith), h1.le⟩, rfl, ?_⟩
        rw [hpG _ h1]
        have h2 : (1 : ℝ) + s ≠ 0 := by linarith
        have h3 : s / (1 + s) / (1 - s / (1 + s)) = s := by field_simp; ring
        show outPt c e (s / (1 + s) / (1 - s / (1 + s))) = _
        rw [h3]
      obtain ⟨w, hw, hwq⟩ := lift t ht
      obtain ⟨w', hw', hwq'⟩ := lift t' ht'
      have h3 : (w' : ℝ) < w := hG w w' (hwq.trans h1) (hwq'.trans h2)
      rw [hw, hw', div_lt_div_iff₀ (by linarith) (by linarith)] at h3
      nlinarith
    -- the last visit of the second point and the first visit of the first
    have hT : ∀ v : ℝ, v ∈ Ioo (0 : ℝ) 1 →
        IsCompact {t : ℝ | 0 ≤ t ∧ outPt c e t = (W i).run v} ∧
          {t : ℝ | 0 ≤ t ∧ outPt c e t = (W i).run v}.Nonempty := by
      intro v hv
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hnp v hv)
      have hzc : z ∈ MoT.Sfc.cut c 0 := mem_cut_of_walk G0 h0 i ⟨v, ⟨hv.1.le, hv.2.le⟩, hz.symm⟩
      have hzh : z ∈ halfImage c 0 e := by
        cases e
        · exact hzc.1
        · exact hzc.2
      obtain ⟨t, ht, htz⟩ := of_mem_half e hzh
      refine ⟨?_, t, ht, ?_⟩
      · rw [← hz]; exact compact_visits hc e z
      · rw [← hz, outPt, htz]; rfl
    set T1 := {t : ℝ | 0 ≤ t ∧ outPt c e t = q1} with hT1
    set T2 := {t : ℝ | 0 ≤ t ∧ outPt c e t = q2} with hT2
    have m1 : sInf T1 ∈ T1 := (hT v1 hv1I).1.sInf_mem (hT v1 hv1I).2
    have m2 : sSup T2 ∈ T2 := (hT v2 hv2I).1.sSup_mem (hT v2 hv2I).2
    set t1 := sInf T1 with ht1
    set t2 := sSup T2 with ht2
    have h21 : t2 < t1 := horder t1 t2 m1.1 m2.1 m1.2 m2.2
    have ht20 : 0 < t2 := hpos v2 hv2I hl2 t2 m2.1 m2.2
    obtain ⟨s1, hs1, -, hs1V⟩ := visit_block hc hshape hnull e hV (hmk y2 hy2 hl2) ht20 m2.2 le_rfl h21.le h21
    have hUo : IsOpen (p.U : Set Sph) := isOpen_of_isComp isOpen_interior hV
    have hJ : IsOpen (Ioo t2 t1 ∩ outPt c e ⁻¹' p.U) := isOpen_Ioo.inter (hUo.preimage (continuous_outPt hc e))
    have hgood' : ∀ᵐ s : ℝ, ∃ S : Set ℝ, (0 : ℝ) ∈ S ∧ e.sign * s ∈ S ∧ GoodWalks γ h c S := by
      have hq : Measure.QuasiMeasurePreserving (fun s : ℝ => e.sign * s) volume volume := by
        cases e
        · have : (fun s : ℝ => Side.left.sign * s) = Neg.neg := by funext s; simp [Side.sign]
          rw [this]; exact (Measure.measurePreserving_neg volume).quasiMeasurePreserving
        · have : (fun s : ℝ => Side.right.sign * s) = id := by funext s; simp [Side.sign]
          rw [this]; exact Measure.QuasiMeasurePreserving.id volume
      exact hq.ae hgood
    obtain ⟨s, hsJ, S, hS0, hsS, G⟩ : ∃ s ∈ Ioo t2 t1 ∩ outPt c e ⁻¹' p.U,
        ∃ S : Set ℝ, (0 : ℝ) ∈ S ∧ e.sign * s ∈ S ∧ GoodWalks γ h c S := by
      by_contra hcon
      push Not at hcon
      refine (hJ.measure_pos volume ⟨s1, hs1, hs1V⟩).ne' (measure_mono_null ?_ (ae_iff.1 hgood'))
      rintro s hs ⟨S, a1, a2, a3⟩
      exact hcon s hs S a1 a2 a3
    have hs0 : 0 < s := ht20.trans hsJ.1.1
    refine walk_sides G hc hsurj hshape hB hS0 e hV hs0 hsS hsJ.2 i hv1I ⟨hv12, hv2I.2⟩ hl1
      ⟨t1, hsJ.1.2, m1.2⟩ (fun t ht htq => ?_) (fun t ht htq => ?_)
    · have : t1 ≤ t := csInf_le (hT v1 hv1I).1.bddBelow (show t ∈ T1 from ⟨ht.1, htq⟩)
      linarith [ht.2, hsJ.1.2]
    · have : t ≤ t2 := le_csSup (hT v2 hv2I).1.bddAbove (show t ∈ T2 from ⟨hs0.le.trans ht, htq⟩)
      linarith [hsJ.1.1]
  -- `M` fixes `∞`
  have hMpole : χ.M pole = pole := by
    by_contra hne
    rcases χ.pole_case with ⟨-, h1⟩ | ⟨-, hMp, -⟩
    · exact hne h1
    set w1 : ℝ := χ.a / χ.c with hw1
    obtain ⟨j, hj⟩ : ∃ j : Side, j.sign * |w1| = w1 := by
      rcases le_total 0 w1 with h1 | h1
      · exact ⟨.right, by simp [Side.sign, abs_of_nonneg h1]⟩
      · exact ⟨.left, by simp [Side.sign, abs_of_nonpos h1]⟩
    have hjs : |j.sign| = 1 := by cases j <;> simp [Side.sign]
    obtain ⟨y2, hy2, hl2⟩ := hgoodpt j (|w1| + 1) (|w1| + 2) (by positivity) (by linarith)
    have hy20 : 0 < y2 := lt_trans (by positivity) hy2.1
    obtain ⟨z2, hz2, hM2⟩ := hpt j y2 hy20 hl2
    have hz2p : z2 ≠ pole := by
      intro h1
      rw [h1, hMp] at hM2
      have h2 : w1 = j.sign * y2 := by exact_mod_cast OnePoint.coe_injective hM2
      have h3 : |w1| = y2 := by rw [h2, abs_mul, hjs, one_mul, abs_of_pos hy20]
      linarith [hy2.1]
    obtain ⟨u0, hu00, hu01, hu0⟩ : ∃ u0 : ℝ, 0 < u0 ∧ u0 < 1 ∧ ∀ v ∈ Icc u0 1, b.run v ≠ z2 := by
      have ho : IsOpen {v : ℝ | b.run v ≠ z2} := isOpen_ne_fun (continuous_run' b) continuous_const
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho 1 (show b.run 1 ≠ z2 by rw [hbf]; exact hz2p.symm)
      refine ⟨max (1 - ε / 2) (1 / 2), lt_of_lt_of_le (by norm_num) (le_max_right _ _),
        max_lt (by linarith) (by norm_num), fun v hv => hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := (le_max_left (1 - ε / 2) (1 / 2 : ℝ)).trans hv.1
      exact ⟨by linarith, by linarith [hv.2]⟩
    set K := b.run '' Icc 0 u0 with hK
    have hKc : IsClosed K := (isCompact_Icc.image (continuous_run' b)).isClosed
    have hpK : pole ∉ K := by
      rintro ⟨v, hv, hvp⟩
      have h3 : v ∈ b.times pole := ⟨⟨hv.1, hv.2.trans hu01.le⟩, hvp⟩
      rw [hfill.1] at h3
      have : v = 1 := h3
      linarith [hv.2]
    have hcont : Continuous fun y : ℝ => χ.M.symm (realPt (j.sign * y)) :=
      χ.M.symm.continuous.comp (OnePoint.continuous_coe.comp
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
    set O := (fun y : ℝ => χ.M.symm (realPt (j.sign * y))) ⁻¹' Kᶜ with hO
    have hOo : IsOpen O := hKc.isOpen_compl.preimage hcont
    have hwO : |w1| ∈ O := by
      show χ.M.symm (realPt (j.sign * |w1|)) ∉ K
      rw [hj, show realPt w1 = χ.M pole from hMp.symm, χ.M.symm_apply_apply]
      exact hpK
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hOo _ hwO
    have hm0 : 0 < min δ 1 := lt_min hδ one_pos
    obtain ⟨y1, hy1, hl1⟩ := hgoodpt j (|w1| + min δ 1 / 2) (|w1| + min δ 1) (by positivity) (by linarith)
    have hy10 : 0 < y1 := lt_trans (by positivity) hy1.1
    obtain ⟨z1, hz1, hM1⟩ := hpt j y1 hy10 hl1
    have hz1K : z1 ∉ K := by
      have h1 : y1 ∈ O := by
        refine hball ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy1.1], by linarith [hy1.2, min_le_left δ (1 : ℝ)]⟩
      have h2 : χ.M.symm (realPt (j.sign * y1)) = z1 := by rw [← hM1, χ.M.symm_apply_apply]
      change χ.M.symm (realPt (j.sign * y1)) ∉ K at h1
      rwa [h2] at h1
    refine hM j y1 y2 hy10 (by linarith [hy1.2, hy2.1, min_le_right δ (1 : ℝ)]) hl1 hl2 z1 z2 hz1 hz2 hM1 hM2
      fun u u' h1 h2 => ?_
    have a1 : (u' : ℝ) < u0 := by
      by_contra h3
      exact hu0 u' ⟨not_lt.1 h3, u'.2.2⟩ h2
    have a2 : u0 < (u : ℝ) := by
      by_contra h3
      exact hz1K ⟨u, ⟨u.2.1, not_lt.1 h3⟩, h1⟩
    exact Subtype.coe_lt_coe.1 (a1.trans a2)
  have hc0 : χ.c = 0 := by
    rcases χ.pole_case with ⟨h1, -⟩ | ⟨-, hMp, -⟩
    · exact h1
    · exact absurd (hMpole.symm.trans hMp) (OnePoint.infty_ne_coe _)
  have hd : χ.d ≠ 0 := by
    intro h1
    have := χ.det
    rw [h1, hc0] at this
    simp at this
  set α : ℝ := χ.a / χ.d with hαd
  set β : ℝ := χ.b / χ.d with hβd
  have hα : 0 < α := by
    have h1 : 0 < χ.a * χ.d := by
      have := χ.det; rw [hc0, mul_zero, sub_zero] at this; exact this
    have h2 : α = χ.a * χ.d / χ.d ^ 2 := by rw [hαd]; field_simp
    rw [h2]; exact div_pos h1 (by positivity)
  have hMz : ∀ z : ℂ, χ.M (pt z) = pt (α * z + β) := by
    intro z
    have hd' : (χ.d : ℂ) ≠ 0 := by exact_mod_cast hd
    have h1 : (χ.c : ℂ) * z + χ.d ≠ 0 := by rw [hc0]; simpa using hd'
    rw [χ.apply z h1]
    congr 1
    unfold QuantumZipper.CA.realMobius
    rw [hc0, hαd, hβd]
    push_cast
    rw [zero_mul, zero_add, add_div, div_mul_eq_mul_div]
  have hMr : ∀ x : ℝ, χ.M (realPt x) = realPt (α * x + β) := fun x => by
    show χ.M (pt (x : ℂ)) = pt (((α * x + β : ℝ)) : ℂ)
    rw [hMz]; push_cast; rfl
  -- `M` fixes `0`
  have hβ0 : β = 0 := by
    by_contra hne
    have hβp : 0 < |β| := abs_pos.2 hne
    obtain ⟨j, hj⟩ : ∃ j : Side, j.sign * |β| = β := by
      rcases le_total 0 β with h1 | h1
      · exact ⟨.right, by simp [Side.sign, abs_of_nonneg h1]⟩
      · exact ⟨.left, by simp [Side.sign, abs_of_nonpos h1]⟩
    have hjs : |j.sign| = 1 := by cases j <;> simp [Side.sign]
    set r0 : ℝ := |β| / (4 * α) with hr0
    have hr0p : 0 < r0 := div_pos hβp (by positivity)
    have hαr0 : α * r0 = |β| / 4 := by rw [hr0]; field_simp
    set N : Set Sph := pt '' Metric.ball (0 : ℂ) r0 with hN
    have hNo : IsOpen N := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
    obtain ⟨u, hu, hsmall⟩ : ∃ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc 0 u, b.run v ∈ N := by
      have ho : IsOpen (b.run ⁻¹' N) := hNo.preimage (continuous_run' b)
      have h0N : (0 : ℝ) ∈ b.run ⁻¹' N := by
        show b.run 0 ∈ N
        rw [show b.run 0 = pt 0 from hbs]
        exact ⟨0, Metric.mem_ball_self hr0p, rfl⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho 0 h0N
      refine ⟨min (ε / 2) (1 / 2), ⟨lt_min (by linarith) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,
        fun v hv => hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hv.1]
      linarith [hv.2, min_le_left (ε / 2) (1 / 2 : ℝ)]
    have hnorm : ∀ x : ℝ, realPt x ∈ N → |x| < r0 := by
      rintro x ⟨w, hw, hwx⟩
      have : w = (x : ℂ) := OnePoint.coe_injective hwx
      rw [this, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hw
      exact hw
    set τ : Side := j.opp with hτ
    have hτs : τ.sign = -j.sign := by rw [hτ]; cases j <;> simp [Side.sign, Side.opp]
    have hτ1 : |τ.sign| = 1 := by rw [hτs, abs_neg, hjs]
    have hax : 0 < axisEnd b u τ := hfill.2.2.1 τ u hu
    have hend : axisEnd b u τ ≤ r0 := by
      refine Real.sSup_le (fun x hx => ?_) hr0p.le
      obtain ⟨v, hv, hvx⟩ := hx.2 x ⟨hx.1, le_rfl⟩
      have h1 := hnorm (τ.sign * x) (hvx ▸ hsmall v hv)
      rw [abs_mul, hτ1, one_mul, abs_of_nonneg hx.1] at h1
      exact h1.le
    obtain ⟨r, hr, hnot⟩ := hfill.2.2.2 τ u hu 0 le_rfl hax
    have ho : IsOpen {x : ℝ | realPt (τ.sign * x) ∉ b.run '' Icc u 1} :=
      (isCompact_Icc.image (continuous_run' b)).isClosed.isOpen_compl.preimage (OnePoint.continuous_coe.comp
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
    obtain ⟨δ0, hδ0, hball⟩ := Metric.isOpen_iff.1 ho r hnot
    set δ := min δ0 (min r (axisEnd b u τ - r)) with hδd
    have hδp : 0 < δ := lt_min hδ0 (lt_min hr.1 (sub_pos.2 hr.2))
    have hδr : δ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
    have hδe : δ ≤ axisEnd b u τ - r := (min_le_right _ _).trans (min_le_right _ _)
    have hr2 : α * (r + δ) ≤ |β| / 4 := by
      rw [← hαr0]; exact mul_le_mul_of_nonneg_left (by linarith) hα.le
    have hr1 : 0 ≤ α * (r - δ) := mul_nonneg hα.le (by linarith)
    have hlt : |β| - α * (r + δ) < |β| - α * (r - δ) := by
      have := mul_pos hα hδp
      nlinarith
    obtain ⟨y', hy', hl'⟩ := hgoodpt j (|β| - α * (r + δ)) (|β| - α * (r - δ)) (by linarith) hlt
    have hy'0 : 0 < y' := lt_trans (by linarith) hy'.1
    set r'' : ℝ := (|β| - y') / α with hr''
    have hαr'' : α * r'' = |β| - y' := by rw [hr'']; field_simp
    have hr''b : r'' ∈ Metric.ball r δ0 := by
      have h1 : r - δ < r'' := by
        rw [hr'', lt_div_iff₀ hα]; nlinarith [hy'.2]
      have h2 : r'' < r + δ := by
        rw [hr'', div_lt_iff₀ hα]; nlinarith [hy'.1]
      have h3 : δ ≤ δ0 := min_le_left _ _
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    set z' : Sph := realPt (τ.sign * r'') with hz'
    have hz'c : z' ∈ closure half := realPt_mem_closure_half _
    have hM' : χ.M z' = realPt (j.sign * y') := by
      rw [hz', hMr]
      congr 1
      have : α * (τ.sign * r'') = -j.sign * (α * r'') := by rw [hτs]; ring
      rw [this, hαr'']
      linear_combination -hj
    obtain ⟨y, hy, hl⟩ := hgoodpt j (|β| / 8) (|β| / 4) (by linarith) (by linarith)
    have hy0 : 0 < y := lt_trans (by linarith) hy.1
    obtain ⟨z, hzc, hM0⟩ := hpt j y hy0 hl
    have hzN : z ∉ N := by
      intro hzN
      obtain ⟨w, hw, hwz⟩ := hzN
      rw [← hwz, hMz] at hM0
      have h1 : (α : ℂ) * w + β = ((j.sign * y : ℝ) : ℂ) := OnePoint.coe_injective hM0
      have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
      have h2 : w = (((j.sign * y - β) / α : ℝ) : ℂ) := by
        push_cast
        rw [eq_div_iff hαc]
        push_cast at h1
        linear_combination h1
      have h3 : j.sign * y - β = j.sign * (y - |β|) := by linear_combination hj
      have h4 : |(j.sign * y - β) / α| = (|β| - y) / α := by
        rw [abs_div, abs_of_pos hα, h3, abs_mul, hjs, one_mul, abs_sub_comm, abs_of_nonneg (by linarith [hy.2])]
      rw [mem_ball_zero_iff, h2, Complex.norm_real, Real.norm_eq_abs, h4, div_lt_iff₀ hα] at hw
      nlinarith [hy.2]
    refine hM j y y' hy0 (by linarith [hy.2, hy'.1]) hl hl' z z' hzc hz'c hM0 hM' fun v v' h1 h2 => ?_
    have a1 : (v' : ℝ) < u := by
      by_contra h3
      exact hball hr''b ⟨v', ⟨not_lt.1 h3, v'.2.2⟩, h2⟩
    have a2 : u < (v : ℝ) := by
      by_contra h3
      exact hzN (h1 ▸ hsmall v ⟨v.2.1, not_lt.1 h3⟩)
    exact Subtype.coe_lt_coe.1 (a1.trans a2)
  refine ⟨α, hα, fun w hw => ?_⟩
  rw [χ.eq hw, Function.comp_apply, Function.comp_apply]
  congr 1
  induction w using OnePoint.rec with
  | infty => exact hMpole
  | coe z =>
    change χ.M (pt z) = pt (α * z)
    rw [hMz, hβ0]
    simp

variable {Ω : Type} [MeasurableSpace Ω]

/-- The walks are good at the time `0` and at almost every further time. -/
lemma ae_good_ae (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∀ᵐ t : ℝ, ∃ S : Set ℝ, (0 : ℝ) ∈ S ∧ t ∈ S ∧ GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x)) S := by
  have h1 := (MoT.SkB.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 1).1
  filter_upwards [h1] with x hx
  have h2 := (volume_preserving_funUnique (Fin 1) ℝ).symm (MeasurableEquiv.funUnique (Fin 1) ℝ)
  filter_upwards [h2.quasiMeasurePreserving.ae hx] with t ht
  refine ⟨_, Or.inl (Or.inr ⟨0, rfl⟩), Or.inr ⟨0, ?_⟩, ht⟩
  rfl

/-- **19.N19.8 (E)**, with the facts of 19.N19.1, 19.N19.3 and the clause (F) as premises. -/
theorem n19_8_marks_of (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (hA : PiecesOfBlocks γ P h ξ) (hB : PiecesApart γ P h ξ)
    (hS : ∀ᵐ x ∂P, BlockStays (quantumCurve γ (h x) (ξ x))) (hF : FillingFacts γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (p : Piece) (f : SphereMap) (b : Curve),
        IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p →
        IsComp (onSphere (win (halfImage η 0 e))) p.U → BlockChart (outward η 0 e) p.U f b →
        ∃ a : ℝ, 0 < a ∧ EqOn f (p.F ∘ dilation a) (closure half) := by
  filter_upwards [hA, hB, hS, hF, ae_good_ae γ hγ P h ξ hC, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC,
    MoT.Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC] with x ha hb hs hfill hg hclock harea
  intro η e p f b hp hV hbc
  have hproper : η.proper := hclock.2.1
  have hnull : volume (η.η ⁻¹' MoT.Sfc.cut η 0) = 0 := by
    have hshape : MoT.ContourFacts η := harea.2.1
    have hmeas : MeasurableSet (MoT.Sfc.cut η 0) := by
      rw [hshape.cut_past]; exact isClosed_frontier.measurableSet
    have h1 : planeArea γ (h x) (MoT.Sfc.cut η 0) = 0 := harea.2.2.2 0
    have h2 : planeArea γ (h x) = volume.map η.η := harea.1
    rw [h2, Measure.map_apply hproper.1.measurable hmeas] at h1
    exact h1
  exact marks_det hproper hclock.2.2.1 harea.2.1 hnull hg hs e (ha e) (hb e) hp hV hbc
    (hfill e p.U f b hV hbc)

end MoT.Pf.S19_N19_8
