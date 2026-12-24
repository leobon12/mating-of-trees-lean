import MoT.S28K1
import MoT.S28C5E
import MoT.S16C3AE
import MoT.S08S1

/-!
# Piece 28.K2, part H: the curve and its walls at almost every sample

`ae_runShape`: the curve has the geometry of part E (`RunShape`). `ae_two`: for `W > w` the two walls have no common arc (`S16C3A.Two`).
`swapped`: clause 3 of 28.K1 with the walls exchanged, so that the cut may begin with either wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped Real

namespace MoT.S28C5

open IGBlueprint IGBlueprint.Lib MoT.For MoT.S28K1
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (lt lt_strictMono)
open IGBlueprint.Lib.N74_3Fin (prs pairStep)
open IGBlueprint.Lib.N77_1Fin (curveAt curveAt_eq canonical_eq)
open IGBlueprint.Lib.N77_2Fin (pairComponents')
open MoT.S13C0 (GoodWalls)

variable {a b c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {e i ec ic ea ia : ℝ → ℝ}

/-- The path in the lenses gives the shape of the curve. -/
theorem runShape_of (D : Dat a c T B φ S e i ec ic ea ia) (hw : GoodWalls (wal a c)) : RunShape (out S) := by
  have H := D.run
  have hO := D.ock
  have e0 := coneWall_out H
  have fi : ∀ l ∈ T, (out S).firstIn (proj '' points l.dom) = oti e φ l 1 := fun l hl => firstIn_out H hO hl D.sec (D.grw l hl)
  have la : ∀ l ∈ T, (out S).lastIn (proj '' points l.dom) = oti e φ l 0 := fun l hl => lastIn_out H hO hl D.sec (D.grw l hl)
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have mle : ∀ {s t : ℝ} {l l' : Lens}, s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 → φ l' t ≤ φ l s → oti e φ l s ≤ oti e φ l' t := fun {s t l l'} _ _ h =>
    hO.me.monotoneOn (Ioo_subset_Icc_self (flip_mem' (sig_mem _))) (Ioo_subset_Icc_self (flip_mem' (sig_mem _)))
      (by have := Real.sigmoid_monotone h; linarith)
  refine ⟨D.coneCut, e0 ▸ hw, hO.run_zero, hO.run_one, fun p hp => ?_, fun p p' hp hp' hne => ?_, fun u v hu huv hv => ?_⟩
  · rw [e0] at hp
    obtain ⟨l, hl, hU⟩ := D.piece_of hp
    rw [hU, fi l hl, la l hl]
    exact oti_anti H hO hl i0 i1 zero_lt_one
  · rw [e0] at hp hp'
    obtain ⟨l, hl, hU⟩ := D.piece_of hp
    obtain ⟨l', hl', hU'⟩ := D.piece_of hp'
    have hll : l ≠ l' := fun h => hne (by rw [hU, hU', h])
    rw [hU, hU', fi l hl, la l hl, fi l' hl', la l' hl']
    by_contra! hn
    have k1 : φ l 0 < φ l' 1 := by by_contra! h; exact absurd (mle i0 i1 h) (not_le.2 hn.1)
    have k2 : φ l' 0 < φ l 1 := by by_contra! h; exact absurd (mle i0 i1 h) (not_le.2 hn.2)
    have k3 := H.mono l hl i0 i1 zero_lt_one
    have k4 := H.mono l' hl' i0 i1 zero_lt_one
    obtain ⟨x, h1, h2⟩ := exists_between (show max (φ l 0) (φ l' 0) < min (φ l 1) (φ l' 1) from
      max_lt (lt_min k3 k1) (lt_min k2 k4))
    have im : ∀ {l}, l ∈ T → φ l 0 < x → x < φ l 1 → x ∈ φ l '' Ioo 0 1 := fun {l} hl a1 a2 => by
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one (H.cont l hl) ⟨a1.le, a2.le⟩
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
      · rintro rfl; exact lt_irrefl _ a1
      · rintro rfl; exact lt_irrefl _ a2
    exact hll (H.disj l hl l' hl' ⟨x, im hl ((le_max_left _ _).trans_lt h1) (h2.trans_le (min_le_left _ _)),
      im hl' ((le_max_right _ _).trans_lt h1) (h2.trans_le (min_le_right _ _))⟩)
  · obtain ⟨u', h1, h2⟩ := exists_between huv
    obtain ⟨v', h3, h4⟩ := exists_between h2
    have mu : u' ∈ Ioo (0:ℝ) 1 := ⟨hu.trans_lt h1, h2.trans_le hv⟩
    have mv : v' ∈ Ioo (0:ℝ) 1 := ⟨mu.1.trans h3, h4.trans_le hv⟩
    have ni : ∀ {t : ℝ}, t ∈ Ioo (0:ℝ) 1 → i t ∈ Ioo (0:ℝ) 1 := fun {t} ht => by
      have ht' := Ioo_subset_Icc_self ht
      refine ⟨?_, ?_⟩
      · rw [← hO.i0]; exact hO.mi i0 ht' ht.1
      · rw [← hO.i1]; exact hO.mi ht' i1 ht.2
    have mi' := hO.mi (Ioo_subset_Icc_self mu) (Ioo_subset_Icc_self mv) h3
    obtain ⟨l, hl, s, ⟨hs1, hs2⟩, t, ht, rfl⟩ := H.dens (lt (1 - i v')) (lt (1 - i u'))
      (lt_strictMono (flip_mem' (ni mv)) (flip_mem' (ni mu)) (by linarith))
    obtain ⟨p, hp, hU, -⟩ := lens_isPiece D.sec D.cc D.ca (H.inc l hl)
    refine ⟨p, e0 ▸ hp, oti e φ l t, ⟨?_, ?_⟩, ?_, ?_⟩
    · refine h1.trans ?_
      have k : φ l t < lt (1 - i u') := hs2
      have k2 : Real.sigmoid (φ l t) < 1 - i u' := by
        rw [← sig_lt (flip_mem' (ni mu))]; exact Real.sigmoid_strictMono k
      have k3 := hO.me (hO.ti (Ioo_subset_Icc_self mu)) (Ioo_subset_Icc_self (flip_mem' (sig_mem (φ l t)))) (by linarith)
      rwa [hO.ei _ (Ioo_subset_Icc_self mu)] at k3
    · refine lt_trans ?_ h4
      have k2 : 1 - i v' < Real.sigmoid (φ l t) := by
        rw [← sig_lt (flip_mem' (ni mv))]; exact Real.sigmoid_strictMono hs1
      have k3 := hO.me (Ioo_subset_Icc_self (flip_mem' (sig_mem (φ l t)))) (hO.ti (Ioo_subset_Icc_self mv)) (by linarith)
      rwa [hO.ei _ (Ioo_subset_Icc_self mv)] at k3
    · rw [hU, fi l hl]; exact oti_anti H hO hl (Ioo_subset_Icc_self ht) i1 ht.2
    · rw [hU, la l hl]; exact oti_anti H hO hl i0 (Ioo_subset_Icc_self ht) ht.1

/-- The middle line leaves the outer one at a dense set of times, also in the projection. -/
theorem sparse_of (M : Mid a b) : S16C3A.Sparse (pj b) (pj a) := fun u v hu huv hv => by
  obtain ⟨e, i, hc⟩ := exists_clk M.ab.lc
  obtain ⟨ea, ia, ha⟩ := exists_clk M.ab.la
  obtain ⟨u', h1, h2⟩ := exists_between huv
  obtain ⟨v', h3, h4⟩ := exists_between h2
  have mu : u' ∈ Ioo (0:ℝ) 1 := ⟨hu.trans_lt h1, h2.trans_le hv⟩
  have mv : v' ∈ Ioo (0:ℝ) 1 := ⟨mu.1.trans h3, h4.trans_le hv⟩
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ni : ∀ {t : ℝ}, t ∈ Ioo (0:ℝ) 1 → i t ∈ Ioo (0:ℝ) 1 := fun {t} ht => by
    have ht' := Ioo_subset_Icc_self ht
    refine ⟨?_, ?_⟩
    · rw [← hc.i0]; exact hc.mi i0 ht' ht.1
    · rw [← hc.i1]; exact hc.mi ht' i1 ht.2
  have mi' := hc.mi (Ioo_subset_Icc_self mu) (Ioo_subset_Icc_self mv) h3
  obtain ⟨x, hx, hg⟩ := M.free (lt_strictMono (ni mu) (ni mv) mi')
  obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt x
  have k1 : i u' < s := (lt_strictMono.lt_iff_lt (ni mu) hs).1 hx.1
  have k2 : s < i v' := (lt_strictMono.lt_iff_lt hs (ni mv)).1 hx.2
  have j1 := hc.me (hc.ti (Ioo_subset_Icc_self mu)) (Ioo_subset_Icc_self hs) k1
  have j2 := hc.me (Ioo_subset_Icc_self hs) (hc.ti (Ioo_subset_Icc_self mv)) k2
  rw [hc.ei _ (Ioo_subset_Icc_self mu)] at j1
  rw [hc.ei _ (Ioo_subset_Icc_self mv)] at j2
  refine ⟨e s, ⟨h1.trans j1, j2.trans h4⟩, ?_⟩
  rw [run_mid hc hs, ha.trace_eq]
  rintro (h | h | h)
  · exact Complex.exp_ne_zero _ (OnePoint.coe_injective h)
  · exact OnePoint.coe_ne_infty _ h
  · exact (M.sec.proj_off hg).1 h

/-- Two walls with a background between them have no common arc. -/
theorem two_of (h : Str a c) (h' : Str c (a.translate 1)) (oa : S13C0.OnceDense (pj a)) (oc : S13C0.OnceDense (pj c)) :
    S16C3A.Two (pj a) (pj c) := by
  refine ⟨oa, oc, ?_, sparse_of ⟨h, h'⟩⟩
  have h2 : Str (a.translate 1) (c.translate 1) := h.deck (m := 1) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  have h3 := sparse_of (a := c) (b := a.translate 1) ⟨h', h2⟩
  rwa [pj_deck h.la 1] at h3

theorem wal_zero (h : Str a c) (s : Side) : (wal a c s).run 0 = pt 0 := by
  cases s with
  | left => obtain ⟨_, _, k⟩ := exists_clk h.lc; exact k.run_zero
  | right => obtain ⟨_, _, k⟩ := exists_clk h.la; exact k.run_zero

/-- The walls in the other order are those of the next sector. -/
theorem wal_next (h : Str a c) : (fun t : Side => wal a c t.opp) = wal c (a.translate 1) := by
  funext t
  cases t with
  | left => exact (pj_deck h.la 1).symm
  | right => rfl

/-- The order of the pieces between two lines is the same along both. -/
theorem sec_order (hS : Sec a c) {p p' : Piece} (hp : IsPiece planeRegion (wal a c) p) (hp' : IsPiece planeRegion (wal a c) p') :
    p.a .left < p'.a .left ↔ p.a .right < p'.a .right := by
  obtain ⟨ec, ic, hc⟩ := exists_clk hS.str.lc
  obtain ⟨ea, ia, ha⟩ := exists_clk hS.str.la
  obtain ⟨l, hi, hU⟩ := piece_lens hS hc ha hp
  obtain ⟨l', hi', hU'⟩ := piece_lens hS hc ha hp'
  obtain ⟨s₀, s₁, t₀, t₁, C⟩ := hS.str.cof hi
  obtain ⟨s₀', s₁', t₀', t₁', C'⟩ := hS.str.cof hi'
  obtain ⟨-, k1, -⟩ := piece_chart hS hc ha hp hi hU C
  obtain ⟨-, k2, -⟩ := piece_chart hS hc ha hp' hi' hU' C'
  have es : ∀ {f g : ℝ → ℂ} {s s' t t' : ℝ}, N29_5Fin.Cell f g s s' t t' → s ∈ Icc (0:ℝ) 1 ∧ t ∈ Icc (0:ℝ) 1 := fun k =>
    ⟨⟨k.s0, k.slt.le.trans k.s1⟩, ⟨k.t0, k.tlt.le.trans k.t1⟩⟩
  obtain ⟨a1, a2⟩ := es C.cell
  obtain ⟨a3, a4⟩ := es C'.cell
  have h1 := hS.str.lt_iff a1 a3 a2 a4 C.cell.opening C'.cell.opening
  rw [k1, k2, k1, k2]
  exact (hc.me.lt_iff_lt a2 a4).trans (h1.symm.trans (ha.me.lt_iff_lt a1 a3).symm)

variable {γ W : ℝ} {p : Seed}

/-- What is used of the two walls when there is a background: no common arc, and one order of the pieces of the background. -/
structure Banks (c : Curve) : Prop where
  two : S16C3A.Two (coneWall c .right) (coneWall c .left)
  order : ∀ p p', IsPiece planeRegion (fun t => coneWall c t.opp) p → IsPiece planeRegion (fun t => coneWall c t.opp) p' →
    (p.a .left < p'.a .left ↔ p.a .right < p'.a .right)

/-- The projection depends on the line only, and a line and its next sheet have the same one. -/
theorem pj_next (ha : ProperLine a.pos) (h : c.pos = IGBlueprint.deck 1 ∘ a.pos) : pj c = pj a := by
  refine Eq.trans ?_ (pj_deck ha 1)
  show (Passage.packedLine c).map expPacked = (Passage.packedLine (a.translate 1)).map expPacked
  unfold Passage.packedLine
  rw [h]; rfl

/-- **The shape of the curve and of its walls**, at almost every sample. -/
theorem ae_runShape (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) :
    ∀ᵐ c ∂curveLaw γ W, (RunShape c ∧ ∀ s, (coneWall c s).run 0 = pt 0) ∧ (midW γ < W → Banks c) := by
  obtain ⟨p, H⟩ := exists_param hγ hW
  have := N40_4Fin.prob_wp H.sec
  have hE := eta_law H
  have hγ0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have hw0 : 0 < midW γ := by unfold midW; nlinarith [hγ.2]
  have h1 : ∀ s, ∀ᵐ c ∂curveLaw γ W, S13C0.OnceDense (coneWall c s) := fun s => by
    have h2 := (banks_and_middle γ W hγ hW).2.1 s
    refine ae_of_ae_map h2.1 ?_
    rw [h2.2]
    exact S08S1.ae_onceDense (by positivity) (by nlinarith [hγ.2]) (hw0.trans_le hW)
  have h2 := fun s => ae_of_ae_map (f := eta (dual (γ ^ 2)) p) hE.1 (p := fun c => S13C0.OnceDense (coneWall c s)) (by rw [hE.2]; exact h1 s)
  rw [← hE.2]
  refine N26_1Fin.ae_push (N40_4Fin.stdAe_wp (N21_2.seed_r_pos H.sec.2.2.1)) hE.1
    (q := fun c => (RunShape c ∧ ∀ s, (coneWall c s).run 0 = pt 0) ∧ (midW γ < W → Banks c)) ?_
  filter_upwards [real_ae H.nar H.sec, sec_ae H.sec, h2 .left, h2 .right] with x ⟨T, φ, S, e, i, ec, ic, ea, ia, R⟩ hx ol or
  rw [R.eta_eq] at ol or ⊢
  have e0 := coneWall_out R.dat.run
  rw [e0] at ol or
  have oc : S13C0.OnceDense (pj (lnC p x.rep)) := ol
  have oa : S13C0.OnceDense (pj (lnA p x.rep)) := or
  have key : midW γ < W → S16C3A.Two (pj (lnA p x.rep)) (pj (lnC p x.rep)) := fun h =>
    two_of hx.1.str (hx.2.1 (by rw [H.r, H.s]; exact mul_lt_mul_of_pos_right h H.l)) oa oc
  refine ⟨⟨runShape_of R.dat ⟨fun s => ?_, ?_⟩, fun s => ?_⟩, fun h => ⟨by rw [e0]; exact key h, ?_⟩⟩
  · cases s with
    | left => exact oc
    | right => exact oa
  rotate_right 2
  · rw [e0]; exact wal_zero hx.1.str s
  · have h1 : Str (lnC p x.rep) ((lnA p x.rep).translate 1) := hx.2.1 (by rw [H.r, H.s]; exact mul_lt_mul_of_pos_right h H.l)
    have h2 : Str ((lnA p x.rep).translate 1) ((lnC p x.rep).translate 1) := hx.1.str.deck (m := 1) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    rw [e0, wal_next hx.1.str]
    exact fun p p' hp hp' => sec_order ⟨h1, .inl h2⟩ hp hp'
  · show S13C0.NoReverse (pj (lnC p x.rep)) (pj (lnA p x.rep))
    rcases hW.eq_or_lt with h | h
    · have h3 := hx.2.2 (by rw [H.r, H.s, h])
      rw [pj_next hx.1.str.la h3]; exact S13C0.noReverse_self oa
    · exact S13C0.noReverse_of_sparse (key h).offB

/-- The pair of the walls in the other order has the conditional laws of 77.1. -/
theorem srp_cond {K : ℝ} (hp : p.sector K) (hr : π * p.σ < p.r) :
    Conditional ((wpField p.r).map fun x => ((prs p x).2, (prs p x).1)) Prod.fst Prod.snd (pairComponents' ⟨p.q, p.r, p.r - π * p.σ⟩) := by
  obtain ⟨hg, hk, hσ, hl, hq, -⟩ := N74_3Fin.nums hp
  have hr0 : 0 < p.r := N21_2.seed_r_pos hg
  have hπ := Real.pi_pos
  have rr : ∀ (x : WPField p.r) (a b : ℝ), (x.raise a).raise b = x.raise (a+b) := fun x a b => N74_3Fin.raise_raise hr0 x a b
  have e : canonicalPair ⟨p.q, p.r, p.r - π*p.σ⟩ p.b = (wpField p.r).map fun x => ((prs p x).2, (prs p x).1) := by
    rw [canonical_eq, N74_3Fin.seed_eq hp]
    have e1 : (PairParameters.mk p.q p.r (p.r - π*p.σ)).d/p.σ = p.r / p.σ - π := by
      show (p.r - π*p.σ)/p.σ = _
      rw [sub_div, mul_div_cancel_right₀ _ hσ.ne']
    rw [e1]
    have hR := N29_1.measurable_modField_raise hr0 (3*π/2*p.σ)
    have hG : AEMeasurable (fun x : WPField p.r => ((curveAt p 0 x.rep, curveAt p (p.r / p.σ - π) x.rep) : DirectedPair)) (wpField p.r) :=
      (N74_0Fin.curve_law hg hk _).1.prodMk (N74_0Fin.curve_law hg hk _).1
    have hw := N29_1.wpField_map_raise hg (3*π/2*p.σ)
    conv_lhs => rw [← hw]
    rw [AEMeasurable.map_map_of_aemeasurable (by rw [hw]; exact hG) hR.aemeasurable]
    refine Measure.map_congr ?_
    have b0 := curveAt_eq hg hk 0
    have b1 := curveAt_eq hg hk (p.r / p.σ - π)
    rw [← hw] at b0 b1
    filter_upwards [ae_of_ae_map hR.aemeasurable b0, ae_of_ae_map hR.aemeasurable b1, curveAt_eq hg hk (π/2 + p.r / p.σ), curveAt_eq hg hk (3*π/2),
      next_eq hp, sec_ae hp] with x a0 a1 a2 a3 a4 a5
    refine Prod.ext ?_ ?_
    · show curveAt p 0 (x.raise _).rep = curveAt p (3*π/2) x.rep
      rw [a0, a3, rr]; congr 3; ring
    · show curveAt p (p.r / p.σ - π) (x.raise _).rep = curveAt p (π/2) x.rep
      have a6 : curveAt p (π/2 + p.r / p.σ) x.rep = curveAt p (π/2) x.rep :=
        pj_next (a := lnA p x.rep) (c := sheets p (π/2 + p.r / p.σ) (originRay p (π/2 + p.r / p.σ) x.rep).sequence 0) a5.1.str.la a4
      rw [← a6, a1, a2, rr]; congr 3; ring
  rw [← e]
  exact (N77_1Fin.pairStep ⟨p.q, p.r, p.r - π*p.σ⟩ ⟨hq, by show 0 < p.r - π*p.σ; linarith,
    by show p.r - π*p.σ < p.r; have := mul_pos hπ hσ; linarith⟩ p.b).2.2.1

/-- **The walls exchanged**: given the left wall `b` the right wall runs through the slit plane of `b` with independent chords
`SLE_k(w-2; W-w-2)`. -/
theorem swapped (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ < W) : Conditional (curveLaw γ W) (fun c => coneWall c .left) (fun c => coneWall c .right)
    fun a ν => ChordsIn (fun _ => a) (adjLaw (γ ^ 2) (midW γ - 2) (W - midW γ - 2)) ν := by
  obtain ⟨p, H⟩ := exists_param hγ hW.le
  have hp := H.sec
  have := N40_4Fin.prob_wp hp
  have hP : N22_1Fin.StdAe (wpField p.r) := N40_4Fin.stdAe_wp (N21_2.seed_r_pos hp.2.2.1)
  have hr : π * p.σ < p.r := by rw [H.s, H.r]; exact mul_lt_mul_of_pos_right hW H.l
  obtain ⟨κ, h1, h2⟩ := srp_cond hp hr
  have hE := eta_law H
  set T : Curve → DirectedPair := fun c => (coneWall c .left, coneWall c .right) with hT
  have hprs : AEMeasurable (fun x => ((prs p x).2, (prs p x).1)) (wpField p.r) := measurable_swap.comp_aemeasurable (pairStep exchange74 _ p hp).1
  have e1 : (fun x => T (eta (dual (γ ^ 2)) p x)) =ᵐ[wpField p.r] fun x => ((prs p x).2, (prs p x).1) := (wall_eta H.nar hp).mono fun x hx => by
    show (coneWall _ _, coneWall _ _) = _
    rw [hx]; rfl
  have h3 : HasLawOn (curveLaw γ W) T ((wpField p.r).map fun x => ((prs p x).2, (prs p x).1)) := by
    rw [← hE.2]
    exact N77_1Fin.law_of_comp hP hE.1 ⟨hprs.congr e1.symm, Measure.map_congr e1⟩
  rw [← h3.2] at h1 h2
  refine ⟨κ, N73_1Fin.given_pull (P := curveLaw γ W) (f := T) h3.1 h1, ?_⟩
  have h4 : (curveLaw γ W).map (fun c => coneWall c .left) = ((curveLaw γ W).map T).map Prod.fst :=
    (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h3.1).symm
  rw [h4]
  filter_upwards [h2, h1.2.2.2.1] with A a1 a2
  have h5 := chords_of_comp (P := ⟨p.q, p.r, p.r - π * p.σ⟩) hp.2.2.1.1 a1
  have e2 : chordal p.q (PairParameters.word ⟨p.q, p.r, p.r - π * p.σ⟩) = adjLaw (γ ^ 2) (midW γ - 2) (W - midW γ - 2) := by
    show chordal p.q (Word.adjacent ((p.r - (p.r - π * p.σ)) / lam p.q - 2) ((p.r - π * p.σ) / lam p.q - 2)) = _
    rw [H.q, sub_sub_cancel, H.r, H.s, ← sub_mul, mul_div_cancel_right₀ _ H.l.ne', mul_div_cancel_right₀ _ H.l.ne']; rfl
  exact e2 ▸ h5

end MoT.S28C5
