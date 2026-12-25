import MoT.Num.N23_5e_Chord
import MoT.Num.N23_5e_Laws
import MoT.S13C0D
import MoT.S16C3BB
import MoT.S11C3M

/-! # 23.5, step e: the capacity time at a given length is measurable

The zipper gives, for each length, a time at that length, and does not say that it is measurable. On a Borel set of full measure the chart of
the left piece is chosen in a Borel way. The pairs `(r, t)` such that the point at distance `r` in this chart has the length `s` and is the point
of capacity time `t` form a Borel set, written with rational test distances, and there is at most one such pair; so (Lusin and Souslin)
it is a Borel function of the field and the chord. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib.CurveBorel MoT.Sk11 MoT.S13C2

namespace MoT.N23.ChordChaos

/-- On each side of a nice chord there is one piece. -/
theorem piece_U {c : Curve} {t : Side} {p : Piece} (hc : S13K.Nice c) (hp : IsPiece half (walls (sideOf t) fun _ : Fin 1 => c) p) : p.U = S13K.part c t := by
  obtain ⟨q, hq, hs, e, -, -⟩ := S13C1.piece_pocket_times hc.good hp
  rw [← e, ← hs, hc.part_eq hq]

/-- The length of a bank after a dilation of the chart. -/
theorem bank_dil {γ : ℝ} {h : HField} (H : Pf.S18_N4g.Good γ h) {a : ℝ} (ha : 0 < a) (s : Side) (r : ℝ) :
    bankLen γ (chg γ hWin (mulChart (a : ℂ)) h) s (Ioc 0 r) = bankLen γ h s (Ioc 0 (a * r)) := by
  have h1 := S16C3B.bankLen_dil' (γ := γ) (h := h) ha (fun B hB hm => by
    have h2 := (H {0}ᶜ isOpen_compl_singleton Subset.rfl (fun _ => 0) continuousOn_const hWin (mulChart a) {0}ᶜ (fun x => a * x)
      (S16C3B.edgeChart_mul ha)).2.2 B hB hm
    have h0 : h + regular hWin (fun _ => (0 : ℝ)) = h := by rw [Anc.regular_zero, add_zero]
    rw [h0, Anc.edgeLen_half, Anc.edgeLen_half] at h2
    simpa [qLen] using h2) s
  rw [h1, Measure.map_apply (measurable_const_mul _) measurableSet_Ioc]
  congr 1
  ext x
  simp only [mem_preimage, mem_Ioc]
  rw [inv_mul_le_iff₀ ha]
  exact and_congr_left fun _ => ⟨fun h => by simpa [ha] using h, fun h => by positivity⟩

/-- Two charts of one piece differ by a dilation: same points and same lengths. -/
theorem same_len {γ : ℝ} {c : Curve} {t : Side} {p p' : Piece} (hc : S13K.Nice c) (h : HField) (hp : IsPiece half (walls (sideOf t) fun _ : Fin 1 => c) p)
    (hp' : IsPiece half (walls (sideOf t) fun _ : Fin 1 => c) p') (H : Pf.S18_N4g.Good γ (pieceField γ h p')) :
    ∃ α : ℝ, 0 < α ∧ (∀ r : ℝ, p.F (realPt r) = p'.F (realPt (α * r))) ∧
      ∀ s r, bankLen γ (pieceField γ h p) s (Ioc 0 r) = bankLen γ (pieceField γ h p') s (Ioc 0 (α * r)) := by
  have hW : S13C0.GoodWalls (walls (sideOf t) fun _ : Fin 1 => c) :=
    S13C0.goodWalls_chord (c := fun _ => c) hc.good.1 (S13C1.outwards hc.good) (sideOf t)
  obtain ⟨α, hα, h1, h2, -⟩ := S13C0.determined hW hp hp' ((piece_U hc hp).trans (piece_U hc hp').symm) Piece.pole_notMem_half
  refine ⟨α, hα, h2, fun s r => ?_⟩
  have e : pieceField γ h p = chg γ hWin (mulChart (α : ℂ)) (pieceField γ h p') := by
    unfold pieceField
    rw [chg_comp γ (S13G.half_chart (W := c) hp').1 (conf_mul_half hα)]
    exact Pf.S18_N4g.chg_congr γ (U := hWin) (V := hWin) (fun z (hz : z ∈ IGBlueprint.H) => congrArg value (h1 z hz)) h
  rw [e, bank_dil H hα]

attribute [local instance] sphMetric sph_secondCountable S11C3.polish_sph S11C3.borel_sph

variable {γ : ℝ}

/-- The point at distance `r` on the bank `s` of a coded chart. -/
def bpt (s : Side) (q : Code) (r : ℝ) : ℂ := value (q.2.2.1 ⟨realPt (s.sign * r), Lib.N34_4.OfChordMeas.real_mem_cl _⟩)

theorem meas_bpt (s : Side) : Measurable fun x : Code × ℝ => bpt s x.1 x.2 := by
  have h1 : Continuous fun r : ℝ => (⟨realPt (s.sign * r), Lib.N34_4.OfChordMeas.real_mem_cl _⟩ : closure half) :=
    Continuous.subtype_mk (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const_mul _))) _
  have h2 : Measurable fun x : Code × ℝ => (x.1.2.2.1,
      (⟨realPt (s.sign * x.2), Lib.N34_4.OfChordMeas.real_mem_cl _⟩ : closure half)) :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk (h1.measurable.comp measurable_snd)
  exact Lib.N34_4.OfChordMeas.measurable_value.comp ((continuous_eval (X := closure half) (Y := Sph)).measurable.comp h2)

/-- `r` is a distance at which the length `L` passes the value `a`, tested at rational points. -/
def Level (L : ℝ → ℝ≥0∞) (a : ℝ≥0∞) (r : ℝ) : Prop := ∀ q : ℚ, ((q : ℝ) < r → L q ≤ a) ∧ (r < q → a ≤ L q)

theorem level_unique {L : ℝ → ℝ≥0∞} {a : ℝ≥0∞} (hL : StrictMonoOn L (Ioi 0)) {r r' : ℝ} (h0 : 0 < r) (h0' : 0 < r')
    (h : Level L a r) (h' : Level L a r') : r = r' := by
  have key : ∀ {r r' : ℝ}, 0 < r → Level L a r → Level L a r' → ¬ r < r' := fun {r r'} h0 h h' hlt => by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    obtain ⟨q', h3, h4⟩ := exists_rat_btwn h2
    exact absurd (hL (h0.trans h1) (h0.trans (h1.trans h3)) h3) (not_lt.2 (((h' q').1 h4).trans ((h q).2 h1)))
  exact le_antisymm (not_lt.1 (key h0' h' h)) (not_lt.1 (key h0 h h'))

theorem meas_level {X : Type} [MeasurableSpace X] {L : X → ℝ → ℝ≥0∞} (hL : ∀ r, Measurable fun x => L x r) (a : ℝ≥0∞) :
    MeasurableSet {x : X × ℝ | Level (L x.1) a x.2} := by
  have e : {x : X × ℝ | Level (L x.1) a x.2} =
      ⋂ q : ℚ, ({x | (q : ℝ) < x.2}ᶜ ∪ {x | L x.1 q ≤ a}) ∩ ({x | x.2 < (q : ℝ)}ᶜ ∪ {x | a ≤ L x.1 q}) := by
    ext x
    simp only [Level, mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [e]
  refine MeasurableSet.iInter fun q => ((measurableSet_lt measurable_const measurable_snd).compl.union ?_).inter
    ((measurableSet_lt measurable_snd measurable_const).compl.union ?_)
  · exact measurableSet_le ((hL q).comp measurable_fst) measurable_const
  · exact measurableSet_le measurable_const ((hL q).comp measurable_fst)

/-- Lengths with finite initial parts and full support are strictly increasing. -/
theorem strict_len {ν : Measure ℝ} (hf : ∀ x : ℝ, ν (Ioc 0 x) < ⊤) (hd : diffuseSupport (Ioi 0) ν) :
    StrictMonoOn (fun r => ν (Ioc 0 r)) (Ioi 0) := by
  intro r hr r' _ h
  have h1 : 0 < ν (Ioo r r') := hd.2 _ (fun x hx => lt_trans hr hx.1) isOpen_Ioo (nonempty_Ioo.2 h)
  have h2 : ν (Ioc 0 r) + ν (Ioo r r') ≤ ν (Ioc 0 r') := by
    rw [← measure_union (disjoint_left.2 fun x hx hx' => absurd hx.2 (not_le.2 hx'.1)) measurableSet_Ioo]
    exact measure_mono (union_subset (Ioc_subset_Ioc_right h.le) fun x hx => ⟨lt_trans hr hx.1, hx.2.le⟩)
  exact (ENNReal.lt_add_right (hf r).ne h1.ne').trans_le h2

/-- **The time at a given length is measurable**, whatever choice `T` of it is given. -/
theorem aemeasurable_time (hγ : γ ∈ Ioo 0 2) {s : ℝ} {T : HField × Curve → ℝ≥0}
    (hT : ∀ᵐ x ∂wedgeChord γ, AtLength γ s x (T x)) : AEMeasurable T (wedgeChord γ) := by
  have h22 : γ ^ 2 / 2 < 2 := by nlinarith [hγ.1, hγ.2]
  have hP := prob_chord hγ
  obtain ⟨𝒢, hG⟩ := S11C3.exists_good hγ h22
  obtain ⟨S⟩ := S11C3.exists_pick γ hG.meas hG.walls hG.piece
  have h𝒢 : ∀ᵐ x ∂wedgeChord γ, x.2 ∈ 𝒢 := by
    rw [wedgeChord_eq]
    have h := hG.full
    norm_num at h
    exact Measure.quasiMeasurePreserving_snd.ae h
  obtain ⟨A, a1, a2, a3⟩ := ae_iff_exists_measurableSet_conull ((ae_fine hγ).and (h𝒢.and hT))
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i2 : StandardBorelSpace A := a2.standardBorel
  have hq : ∀ x ∈ A, ∃ p, IsPiece half (S11C3.wl .left x.2) p ∧ p.F = (S.q .left x.2).map := fun x hx => by
    obtain ⟨p, h1, h2, -⟩ := S.piece (a1 x hx).2.1 .left
    exact ⟨p, h1, h2⟩
  let L : A → ℝ → ℝ≥0∞ := fun x r => bankLen γ (S.Φ .left x.1) .right (Ioc 0 r)
  have hL : ∀ r, Measurable fun x => L x r := fun r =>
    (S13R3.measurable_bankLen γ .right measurableSet_Ioc).comp ((S.meas_Φ .left).comp measurable_subtype_coe)
  let ch : A → S29N0.Chords := fun x => ⟨x.1.2, (a1 _ x.2).1.drives⟩
  have hch : Measurable ch := (measurable_snd.comp measurable_subtype_coe).subtype_mk
  let R : Set (A × (ℝ × ℝ≥0)) := {z | 0 < z.2.1 ∧ Level (L z.1) (ENNReal.ofReal s) z.2.1 ∧
    bpt .right (S.q .left z.1.1.2) z.2.1 = tip z.1.1.2 z.2.2}
  have hR : MeasurableSet R := by
    refine (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter (MeasurableSet.inter ?_ ?_)
    · exact (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) (meas_level hL (ENNReal.ofReal s))
    · refine measurableSet_eq_fun ?_ ?_
      · exact (meas_bpt .right).comp ((((S.meas_q .left).comp (measurable_snd.comp measurable_subtype_coe)).comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd))
      · exact S29N0.meas_eta.comp ((hch.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  -- the chosen chart belongs to a family of pieces of the pair
  have hfam : ∀ x : A, ∃ q : Side → Piece, PiecesOf x.1.2 q ∧ (q .left).F = (S.q .left x.1.2).map ∧
      pieceField γ x.1.1 (q .left) = S.Φ .left x.1 := fun x => by
    obtain ⟨p, h1, h2⟩ := hq x.1 x.2
    obtain ⟨p', h3⟩ := hG.piece _ (a1 _ x.2).2.1 .right
    refine ⟨fun e => e.select p p', fun e => ?_, h2, ?_⟩
    · cases e
      exacts [h1, h3]
    · show chg γ hWin (localCoord p.F) x.1.1 = _
      rw [h2]; exact (S.field .left _ (a1 _ x.2).2.1 _).symm
  have hu : QuantumZipper.Thm14Determination.IsPartialGraph R := by
    rintro x ⟨r, t⟩ ⟨r', t'⟩ ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    obtain ⟨q, q1, -, q3⟩ := hfam x
    have hx := (a1 _ x.2).1
    have hm := hx.mat q q1
    have hst : StrictMonoOn (L x) (Ioi 0) := by
      have := strict_len hm.finL hm.diffuseL
      rw [q3] at this; exact this
    have hr : r = r' := level_unique hst h1 h1' h2 h2'
    subst hr
    obtain ⟨-, -, -, -, -, hinj, -⟩ := cap_time (Zip.capOf_spec hx.drives) hx.nice
    exact Prod.ext rfl (hinj (h3.symm.trans h3'))
  obtain ⟨σ, hσ, hσR⟩ := QuantumZipper.Thm14Determination.exists_measurable_of_partialGraph hR hu
  have key : ∀ x : A, (σ x).2 = T x.1 := fun x => by
    have hx := (a1 _ x.2).1
    obtain ⟨q', m1, -, m3⟩ := (a1 _ x.2).2.2
    obtain ⟨r, r0, r1, r2⟩ := m3 .left
    obtain ⟨q, q1, q2, q3⟩ := hfam x
    obtain ⟨α, hα, e1, e2⟩ := same_len (γ := γ) hx.nice x.1.1 (m1 .left) (q1 .left) (hx.edge q q1 .left)
    have h1 : L x (α * r) = ENNReal.ofReal s := by
      have h := e2 .right r
      rw [q3] at h
      exact h.symm.trans r1
    have hmono : Monotone (L x) := fun a b hab => measure_mono (Ioc_subset_Ioc_right hab)
    have h2 : bpt .right (S.q .left x.1.2) (α * r) = tip x.1.2 (T x.1) := by
      have h3 : (q' .left).F (realPt (Side.right.sign * r)) = x.1.2.run ((q' .left).u .right r) :=
        ((m1 .left).2 .right).2.2.2.2.2.2.2 r r0
      have h4 := (e1 (Side.right.sign * r)).symm.trans (h3.trans r2)
      rw [q2, show α * (Side.right.sign * r) = Side.right.sign * (α * r) by ring] at h4
      exact congrArg value (((S.q .left x.1.2).map_eq (Lib.N34_4.OfChordMeas.real_mem_cl _)).symm.trans h4)
    have h3 := hσR (x, (α * r, T x.1)) ⟨mul_pos hα r0, fun q => ⟨fun h => h1 ▸ hmono h.le, fun h => h1 ▸ hmono h.le⟩, h2⟩
    exact congrArg Prod.snd h3
  obtain ⟨g, hg, e⟩ := (MeasurableEmbedding.subtype_coe a2).exists_measurable_extend (measurable_snd.comp hσ) fun _ => ⟨0⟩
  exact ⟨g, hg, a3.mono fun x hx => (key ⟨x, hx⟩).symm.trans (congrFun e ⟨x, hx⟩).symm⟩

end MoT.N23.ChordChaos
