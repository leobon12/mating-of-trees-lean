import MoT.S28K1O

/-!
# Piece 28.K1, proof, part 15: the crossings are independent critical chords

`low_chords`: if a curve runs between two given walls through the lenses along independent critical chords (`N74_3Fin.Low`), then its
reversal crosses the pieces with independent critical chords, in any charts of the pieces.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped Real

namespace MoT.S28K1

open IGBlueprint IGBlueprint.Lib MoT.For
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N74_3Fin (crl crl_prob crl_chd fr law_fr meas_fr Low Joins phys ext fam ext_mem phys_eq joins_countable std_of)

variable {K : ℝ} {a c a' c' : Passage}

/-- The critical chord is in the open half-plane at a dense set of times. -/
theorem crl_grw (hK : 4 < K) : ∀ᵐ b ∂crl K, Grw b := by
  have hstd : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn _
  have hw : (criticalPair K).ordered := N3_2.ordered_adj _ _
  obtain ⟨h1, h2⟩ := N15_6.hasLawOn_graphPath (show 0 < K by linarith) hw
  have : IsProbabilityMeasure ((criticalPair K).field K) := by
    have := crl_prob hK
    exact (Measure.isProbabilityMeasure_map_iff h1).1 (h2 ▸ this)
  show ∀ᵐ b ∂chordal K (criticalPair K), Grw b
  rw [← h2]
  refine N26_1Fin.ae_push (std_of _) h1 (q := Grw) ?_
  filter_upwards [N50_2Fin.stg_ae hK] with g hg v₀ v₁ h0 h h3
  obtain ⟨v, hv, hvh⟩ := (N53_4Fin.own_of hg.good hg.path).grow v₀ v₁ h0 h h3
  exact ⟨v, hv, hvh.1⟩

/-- The two curves of a pair as walls: the first is the right wall. -/
def sides (x : DirectedPair) (s : Side) : Curve := s.select x.2 x.1

theorem sides_wal {x : DirectedPair} (h1 : pj a = x.1) (h2 : pj c = x.2) : sides x = wal a c := by
  funext s; cases s <;> [exact h2.symm; exact h1.symm]

/-- The relation of the walls to the next sheet holds for every pair of lifts. -/
theorem Sec.move (H : Sec a c) (H' : Str a' c') {n : ℤ} {o o' : ℝ ≃o ℝ} (ea : a'.pos = deck n ∘ a.pos ∘ o) (ec : c'.pos = deck n ∘ c.pos ∘ o') :
    Sec a' c' := by
  refine ⟨H', ?_⟩
  rcases H.nxt with h | ⟨u, hu⟩
  · left
    have h1 := h.deck (m := n) (a' := c.translate n) (c' := (a.translate 1).translate n) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    refine N74_3Fin.str_time h1 o' o ec ?_
    show deck 1 ∘ a'.pos = (deck n ∘ deck 1 ∘ a.pos) ∘ o
    rw [ea]
    refine funext fun t => ?_
    show deck 1 (deck n (a.pos (o t))) = deck n (deck 1 (a.pos (o t)))
    rw [N29_5Fin.deck_add, N29_5Fin.deck_add, add_comm]
  · right
    refine ⟨(o'.trans u).trans o.symm, funext fun t => ?_⟩
    rw [ec, ea, hu]
    show deck n (deck 1 (a.pos (u (o' t)))) = deck 1 (deck n (a.pos (o (o.symm (u (o' t))))))
    rw [o.apply_symm_apply, N29_5Fin.deck_add, N29_5Fin.deck_add, add_comm]

/-- The crossing in the scale of a given chart. -/
theorem Dat.crossing_at {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {e i ec ic ea ia : ℝ → ℝ}
    (D : Dat a c T B φ S e i ec ic ea ia) {p : Piece} {l : Lens} (hp : IsPiece planeRegion (wal a c) p) (hl : l ∈ T)
    (hU : p.U = proj '' points l.dom) {r : ℝ} (hr : 0 < r) (hF : ∀ z ∈ closure half, p.F z = prc l (dilation r z)) :
    crossing p (out S) = fr r⁻¹ (B l) := by
  obtain ⟨r', hr', hF', h⟩ := D.crossing_iff hp hl hU
  have hI : pt Complex.I ∈ half := ⟨Complex.I, by show 0 < Complex.I.im; simp, rfl⟩
  have h1 := (hF _ (subset_closure hI)).symm.trans (hF' _ (subset_closure hI))
  have h2 := (prc_ext D.sec (D.run.inc l hl)).1.2.2.1.injOn (dil_half hr hI) (dil_half hr' hI) h1
  have h3 : (r : ℂ) * Complex.I = (r' : ℂ) * Complex.I := OnePoint.coe_injective h2
  obtain rfl : r = r' := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h3)
  exact (h _).1 (Classical.epsilon_spec (p := IsCrossing p (out S)) ⟨_, (h _).2 rfl⟩)

/-- **Independent critical chords in the pieces.** -/
theorem low_chords (hK : narrow K) {x : DirectedPair} {ν : Measure Curve} (h : Low K x ν)
    (hN : ∀ a c : Passage, a.lifts x.1 → c.lifts x.2 → Str a c → Sec a c) : ChordsIn (sides x) (crl K) (ν.map Curve.rev) := by
  have := crl_prob hK.1
  obtain ⟨a, c, T, ha, hc, -, hm, hj, rfl⟩ := h
  obtain ⟨b₀, y₀, hb₀⟩ := hj.exists
  have hcT : Countable T := (joins_countable hb₀).to_subtype
  have mr := N15_8Fin.measurable_rev
  have hG : ∀ᵐ b ∂fam K T, ∀ l : T, Grw (b l) := ae_all_iff.2 fun l => by
    have h1 := crl_grw hK.1
    rw [← Measure.infinitePi_map_eval (fun _ : T => crl K) l] at h1
    exact ae_of_ae_map (measurable_pi_apply l).aemeasurable h1
  have hD : ∀ᵐ b ∂fam K T, ∃ φ S e i ec ic ea ia, Dat a c T (ext T b) φ S e i ec ic ea ia ∧ (phys a c T b).rev = out S := by
    filter_upwards [hj, hG] with b ⟨y, hy⟩ hg
    have h1 := phys_eq hy
    obtain ⟨φ, S, H, e⟩ := hy
    obtain ⟨e₁, i₁, ec, ic, ea, ia, D⟩ := exists_dat H (hN a c ha hc H.str) fun l hl => by
      rw [ext_mem b ⟨l, hl⟩]; exact hg ⟨l, hl⟩
    exact ⟨φ, S, e₁, i₁, ec, ic, ea, ia, D, by rw [h1, e]; rfl⟩
  obtain ⟨b₁, φ₁, S₁, e₁, i₁, ec, ic, ea, ia, D₁, -⟩ := hD.exists
  have hR : AEMeasurable (fun b => (phys a c T b).rev) (fam K T) := mr.comp_aemeasurable hm
  rw [AEMeasurable.map_map_of_aemeasurable mr.aemeasurable hm, sides_wal ha.2 hc.2]
  show ChordsIn (wal a c) (crl K) ((fam K T).map fun b => (phys a c T b).rev)
  -- the lens and the scale of a piece
  have key : ∀ p, IsPiece planeRegion (wal a c) p → ∃ (l : T) (r : ℝ), 0 < r ∧ p.U = proj '' points l.1.dom ∧
      ∀ᵐ b ∂fam K T, crossing p (phys a c T b).rev = fr r (b l) := fun p hp => by
    obtain ⟨l, hl, hU⟩ := D₁.piece_of hp
    have hi := D₁.run.inc l hl
    obtain ⟨s₀, s₁, t₀, t₁, hC⟩ := D₁.run.str.cof hi
    obtain ⟨⟨r, hr, hF⟩, -⟩ := piece_chart D₁.sec D₁.cc D₁.ca hp hi hU hC
    refine ⟨⟨l, hl⟩, r⁻¹, inv_pos.2 hr, hU, ?_⟩
    filter_upwards [hD] with b ⟨φ, S, e, i, ec, ic, ea, ia, D, he⟩
    rw [he, D.crossing_at hp hl hU hr hF, ext_mem b ⟨l, hl⟩]
  refine ⟨?_, fun p hp => ?_, fun n p hp hi => ?_⟩
  · refine N26_1Fin.ae_push (std_of _) hR (q := fun c' => ∀ p, IsPiece planeRegion (wal a c) p → ∃! b, IsCrossing p c' b) ?_
    filter_upwards [hD] with b ⟨φ, S, e, i, ec, ic, ea, ia, D, he⟩ p hp
    rw [he]; exact D.exists_crossing hp
  · obtain ⟨l, r, hr, -, h1⟩ := key p hp
    have m1 : Measurable fun b : T → Curve => fr r (b l) := (meas_fr hr).comp (measurable_pi_apply l)
    refine N77_1Fin.law_of_comp (std_of _) hR ⟨m1.aemeasurable.congr (h1.mono fun _ h => h.symm), ?_⟩
    rw [Measure.map_congr h1]
    show (fam K T).map (fr r ∘ Function.eval l) = _
    rw [← Measure.map_map (meas_fr hr) (measurable_pi_apply l), Measure.infinitePi_map_eval (fun _ : T => crl K) l]
    exact law_fr hK.1 hK.2.le hr
  · choose l r hr hU h1 using fun j => key (p j) (hp j)
    have hinj : Injective l := fun j j' h => hi (by show (p j).U = (p j').U; rw [hU, hU, h])
    have m1 : ∀ j, Measurable fun b : T → Curve => fr (r j) (b (l j)) := fun j => (meas_fr (hr j)).comp (measurable_pi_apply _)
    refine N77_1Fin.indep_of_comp (std_of _) hR (fun j => (m1 j).aemeasurable.congr ((h1 j).mono fun _ h => h.symm)) ?_
    refine iIndepFun.congr (fun j => (h1 j).mono fun _ h => h.symm) ?_
    have h2 : iIndepFun (fun (l : T) (b : T → Curve) => id (b l)) (fam K T) := iIndepFun_infinitePi fun _ => measurable_id
    exact (h2.precomp hinj).comp (fun j => fr (r j)) fun j => meas_fr (hr j)

end MoT.S28K1
