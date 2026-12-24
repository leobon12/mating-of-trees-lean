import MoT.S33P4A
import MoT.S33P4B
import MoT.S35S4BB
import MoT.Anc11Def

/-!
# Piece 33.P4, part C: the two charts of one exterior disk (deterministic)

An exterior disk has the chart `p.F` of the list of the exterior (opening mark `0`, closing mark `∞`) and the chart `b.F` with sweep (closing mark `∞`,
opening mark `b.op`). `charts`: they differ by `z ↦ α z + x₀`, `α > 0`, where `x₀` is the opening mark of the second. So the open bank of the sweep is
the real bank of the piece: same length (`openLen_eq`), free of the chord (`bank_free`), and it ends at the point of disconnection (`bank_close`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P4

open MoT.For MoT.S29N0 MoT.Zip MoT.S28C1

variable {γ : ℝ} {a : Stage} {c : Curve} {e : Side} {p : Piece} {b : Sweep} {o : ℝ}

/-! ## The piece -/

theorem ext_self (e : Side) (c : Curve) : extWalls e (fun _ => c) e = rayCurve e := ite_eq_left rfl

theorem ext_opp (e : Side) (c : Curve) : extWalls e (fun _ => c) e.opp = wall c e :=
  ite_eq_right (by cases e <;> simp [Side.opp])

/-- What is used of a piece of the exterior of side `e`. -/
structure Ext (c : Curve) (e : Side) (p : Piece) : Prop where
  shape : WallShape c
  piece : IsPiece half (extWalls e fun _ => c) p

theorem Ext.outer (h : Ext c e p) : Outer c e p.U := (S28C3.outer_piece h.shape e p.U).2 ⟨p, h.piece, rfl⟩

theorem Ext.sub (h : Ext c e p) : p.U ⊆ half := by
  obtain ⟨⟨z, -, e'⟩, -⟩ := h.outer; rw [e']; exact (connectedComponentIn_subset _ _).trans sdiff_subset

theorem Ext.no_pole (h : Ext c e p) : pole ∉ p.U := fun h1 => by
  obtain ⟨z, -, hz⟩ := h.sub h1; exact OnePoint.coe_ne_infty z hz

theorem Ext.bank (h : Ext c e p) {x : ℝ} (hx : 0 < x) : ∃ r, 0 < r ∧ p.F (realPt (e.sign * x)) = realPt (e.sign * r) := by
  obtain ⟨-, h0, -, h1, -, -, hi, hf⟩ := h.piece.2 e
  obtain ⟨y, -, hy⟩ := S13C0.ray_run e
  have hu : p.u e x ∈ Ioo (p.a e) (p.b e) := hi ▸ mem_image_of_mem _ hx
  have h2 := hy (p.u e x) ⟨h0.trans_lt hu.1, hu.2.trans_le h1⟩
  exact ⟨_, h2.1, by rw [hf x hx, ext_self, h2.2]⟩

theorem opp_sign (e : Side) : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]

theorem Ext.wall (h : Ext c e p) {x : ℝ} (hx : e.sign * x < 0) : p.F (realPt x) ∈ (For.wall c e).trace := by
  obtain ⟨-, h0, -, h1, -, -, hi, hf⟩ := h.piece.2 e.opp
  have h2 : 0 < e.opp.sign * x := by rw [opp_sign]; linarith
  have hu : p.u e.opp (e.opp.sign * x) ∈ Ioo (p.a e.opp) (p.b e.opp) := hi ▸ mem_image_of_mem _ h2
  have h3 := hf _ h2
  rw [sign_cancel, ext_opp] at h3
  rw [h3]
  exact ⟨_, ⟨h0.trans hu.1.le, hu.2.le.trans h1⟩, rfl⟩

theorem Ext.marks (h : Ext c e p) : p.F (pt 0) ∈ (For.wall c e).trace ∧ p.F pole ∈ (For.wall c e).trace := by
  obtain ⟨⟨-, h2, h3⟩, h0, h01, h1, -⟩ := h.piece.2 e.opp
  rw [ext_opp] at h2 h3
  exact ⟨h2 ▸ ⟨_, ⟨h0, h01.le.trans h1⟩, rfl⟩, h3 ▸ ⟨_, ⟨h0.trans h01.le, h1⟩, rfl⟩⟩

/-- The real points under the real bank of a piece. -/
def seen (p : Piece) (e : Side) : Set ℝ := Anc.outerImage p.F e (Ioi 0)

/-- **A free point of the ray on the boundary is on the real bank.** -/
theorem Ext.seen_of (h : Ext c e p) {v : ℝ} (hn : realPt v ∉ (For.wall c e).trace) (hc : realPt v ∈ closure p.U) : v ∈ seen p e := by
  have h1 : realPt v ∉ p.U := fun h1 => (N4_5B.realPt_mem_frontier v).2 (h.sub h1)
  obtain ⟨q, hq, rfl | ⟨x, rfl⟩⟩ := N77_3Fin.over_real (h.piece.2 e).1.1 ⟨hc, h1⟩
  · exact absurd (hq ▸ h.marks.2) hn
  · rcases lt_trichotomy (e.sign * x) 0 with h2 | h2 | h2
    · exact absurd (hq ▸ h.wall h2) hn
    · have h3 : x = 0 := by have := sign_cancel e x; rw [h2, mul_zero] at this; exact this.symm
      have h4 : realPt x = pt 0 := by rw [h3]; simp [realPt]
      rw [h4] at hq
      exact absurd (hq ▸ h.marks.1) hn
    · exact ⟨e.sign * x, h2, by rw [sign_cancel]; exact hq⟩

theorem Ext.seen_ray (h : Ext c e p) {v : ℝ} (hv : v ∈ seen p e) : v ∈ e.ray ∧ realPt v ∈ closure p.U := by
  obtain ⟨x, hx, hv⟩ := hv
  obtain ⟨r, hr, h1⟩ := h.bank hx
  obtain rfl := realPt_inj (hv.symm.trans h1)
  refine ⟨by show 0 < e.sign * (e.sign * r); rw [sign_cancel]; exact hr, ?_⟩
  rw [← hv, ← (h.piece.2 e).1.1.1.2.2.1.image_eq]
  exact (h.piece.2 e).1.1.2.image_closure (mem_image_of_mem _ (N9_8.realPt_mem_closure_half _))

/-! ## The two charts -/

theorem along_lt {e : Side} {x : ℝ} : ((o : EReal) < (along e x : ℝ) ↔ o < -e.sign * x) ∧ (((along e x : ℝ) : EReal) < o ↔ -e.sign * x < o) :=
  ⟨EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff⟩

theorem charts (hd : Drives a c) (h : Ext c e p) (hb : IsBubble a e (pt ⁻¹' p.U) b) (ho : b.op = (o : EReal))
    (hf : ∀ B : Set ℝ, IsOpen B → B.Nonempty → ∃ x ∈ B, b.op < (along e x : ℝ) → a.η (b.T x) ∈ IGBlueprint.H) :
    ∃ α : ℝ, 0 < α ∧ EqOn p.F (b.F ∘ atInfinity (affChart α (-e.sign * o))) (closure half) := by
  have hU := (comp_plane hd h.outer.1).1
  have hc1 := (h.piece.2 e).1
  have hc2 : ChordChart b.F p.U (b.F (pt 0)) (b.F pole) := ⟨hU ▸ hb.chart, rfl, rfl⟩
  obtain ⟨m, n, k, l, hdet, key, key'⟩ := S13C0.exists_mobius hc1 hc2 h.no_pole
  have hs : e.sign * e.sign = 1 := sign_sq e
  -- the wall is not on the open bank
  have s1 : ∀ t : ℝ, e.sign * t < 0 → k * t + l ≠ 0 → o ≤ -e.sign * ((m * t + n) / (k * t + l)) := fun t ht hne => by
    by_contra hlt
    obtain ⟨y, -, hy, hy'⟩ := hb.bank _ (ho ▸ along_lt.2.2 (not_le.1 hlt))
    have h1 := h.shape.inside e (h.wall ht)
    rw [key' t hne, hy] at h1
    exact hy' ((real_trace hd).1 h1)
  -- the real bank is not swept
  have s2 : ∀ t : ℝ, 0 < e.sign * t → k * t + l ≠ 0 → -e.sign * ((m * t + n) / (k * t + l)) ≤ o := fun t ht hne => by
    by_contra hlt
    let B : Set ℝ := {x | o < -e.sign * x} ∩ {x | 0 < e.sign * ((l * x - n) * (m - k * x))}
    have hB : IsOpen B := (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
    have hB' : (m * t + n) / (k * t + l) ∈ B := by
      refine ⟨not_le.1 hlt, ?_⟩
      obtain ⟨q, hq, e1⟩ := mobius_sign hdet hne
      show 0 < e.sign * _
      rw [e1, mul_left_comm]; exact mul_pos hq ht
    obtain ⟨x, hx, hx'⟩ := hf B hB ⟨_, hB'⟩
    have hx2 : 0 < e.sign * ((l * x - n) * (m - k * x)) := hx.2
    have hop : b.op < (along e x : ℝ) := ho ▸ along_lt.1.2 hx.1
    have hne' : m - k * x ≠ 0 := fun h0 => by rw [h0] at hx2; simp at hx2
    obtain ⟨hne2, e3⟩ := mobius_inv hdet hne'
    have e4 : 0 < e.sign * ((l * x - n) / (m - k * x)) := by
      have e5 : e.sign * ((l * x - n) / (m - k * x)) = e.sign * ((l * x - n) * (m - k * x)) / (m - k * x) ^ 2 := by field_simp
      rw [e5]; exact div_pos hx2 (by positivity)
    obtain ⟨r, -, hr⟩ := h.bank e4
    rw [sign_cancel, key' _ hne2, e3, hb.swept x hop] at hr
    have h1 : 0 < (a.η (b.T x)).im := hx' hop
    rw [pt_inj hr, Complex.ofReal_im] at h1
    exact lt_irrefl _ h1
  have hσ : e.sign = 1 ∨ e.sign = -1 := by cases e <;> simp [Side.sign]
  have hx₀ : e.sign * (-e.sign * o) = -o := by linear_combination (-o) * hs
  obtain ⟨g2, hl, g3, g1⟩ := mobius_affine (x₀ := -e.sign * o) hσ hdet
    (fun t ht hne => by have := s1 t ht hne; rw [hx₀]; linarith) (fun t ht hne => by have := s2 t ht hne; rw [hx₀]; linarith)
  refine ⟨m / l, g3, ?_⟩
  have h1 : EqOn p.F (b.F ∘ atInfinity (affChart (m / l) (-e.sign * o))) half := by
    rintro _ ⟨z, hz, rfl⟩
    refine (key z hz).trans (congrArg b.F (congrArg pt ?_))
    have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl
    have hn : (n : ℂ) = ((-e.sign * o : ℝ) : ℂ) * l := by exact_mod_cast g1
    simp only [affChart]
    rw [hn, g2, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_div, add_div, mul_div_cancel_right₀ _ hl']
    ring
  exact h1.of_subset_closure hc1.1.2 (hc2.1.2.comp (S35S4B.continuous_affSph _ g3).continuousOn (S35S4B.affSph_closed _ g3))
    subset_closure Subset.rfl

end MoT.S33P4
