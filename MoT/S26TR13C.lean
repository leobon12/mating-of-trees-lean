import MoT.S26TR13B
import MoT.S26B

/-!
# 26.Tr13, part C: links and positions in one bead of the prefix, read backwards in units `1/R`

`record_pos`: a record of the right coordinate inside a bead is on the right bank, and the bank beyond it has the length of the remaining decrease (22.C1).
`bead_facts`: the same in the centred chart of the timed disk of the bead, read backwards in units of length `R`; links are equalities (21.H1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR13

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.SkB MoT.For MoT.S22C1

variable {γ : ℝ} {h : PlaneField} {η : Contour} {Z : ℝ → ℝ × ℝ} {r : RawChain (Dec hWin 1)} {V : ℕ → Region} {F : ℕ → SphereMap}
  {β : ℕ → ℝ → Sph}

theorem halfZ_eq (i : Side) (u : ℝ) : halfZ Z 0 .right i u = coord i (Z u) - coord i (Z 0) := by
  show coord i (Z (0 + 1 * u) - Z 0) = _
  rw [zero_add, one_mul]; cases i <;> rfl

theorem link_eq (H : Half γ h η Z 0 .right r V F β) {n : ℕ} (hn : n ∈ occ r) (i : Side) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hun : u ∈ beadTimes η 0 .right (V n)) (hl : (u, v) ∈ treeRel fun t => coord i (Z t)) : β n u = β n v := by
  have h1 : (0 + Side.right.sign * u, 0 + Side.right.sign * v) ∈ treeRel fun t => coord i (Z t) := by
    simpa [Side.sign] using hl
  rcases H.link i u hu v hv h1 with h2 | ⟨m, hm, h2, -, h3⟩
  · rw [h2]
  · have hmn : m = n := by
      by_contra hmn
      exact Set.disjoint_left.1 (H.read.disjoint m n hm hn hmn) h2 hun
    subst hmn
    exact h3

theorem record_pos (H : Half γ h η Z 0 .right r V F β) (hk : 2 < γ ^ 2) {n : ℕ} {l : ℝ} {p : Dec hWin 1} (hp : r n = some (l, p)) {o c : ℝ}
    (ho : op η 0 .right V n = o) (hc : cl η 0 .right V n = c) {s : ℝ} (hs : s ∈ Ioo o c) (hr : ∀ w ∈ Icc 0 s, (Z s).2 ≤ (Z w).2) :
    ∃ X, 0 < X ∧ β n s = realPt X ∧ bankLen γ p.1 .right (Ioi X) = ENNReal.ofReal ((Z s).2 - (Z c).2) := by
  have hn : n ∈ occ r := by show (r n).isSome; rw [hp]; rfl
  have HI := read_ivl H.read hk
  have ho0 : 0 < o := ho ▸ HI.pos n hn
  have hrec : IsRecord (halfZ Z 0 .right .right) s := ⟨ho0.le.trans hs.1.le, fun w hw => by
    rw [halfZ_eq, halfZ_eq]; exact sub_le_sub_right (hr w hw) _⟩
  have hint : s ∈ interior (beadTimes η 0 .right (V n)) := by rw [read_int H.read hk hn, ho, hc]; exact hs
  obtain ⟨-, ⟨m, X, hm, h1, hX, h2, h3⟩ | ⟨h1, -⟩⟩ := H.rcd .right s hrec
  swap
  · exact absurd hint (h1 n hn)
  have hmn : m = n := by
    by_contra hmn
    exact Set.disjoint_left.1 (H.read.disjoint m n hm hn hmn) (interior_subset h1) (interior_subset hint)
  subst hmn
  refine ⟨X, hX, by rw [h2]; congr 1; show 1 * X = X; ring, ?_⟩
  have hf : fieldAt (forget r) m = p.1 := by simp [fieldAt, forget, RawChain.map, hp]
  have h4 := (H.res_record hk .right (HI.closing hn)).2
  rw [hc] at h4
  have h5 := HI.upto_closing (bk γ r .right) hn
  have h6 : bk γ r .right m = bankLen γ p.1 .right (Ioc 0 X) + bankLen γ p.1 .right (Ioi X) := by
    have h7 : bankLen γ p.1 .right (Iic 0) = 0 := by
      rw [bankLen, Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Ioc_self, measure_empty]
    show bankLen γ (fieldAt (forget r) m) .right univ = _
    rw [hf, ← measure_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi, Ioc_union_Ioi_eq_Ioi hX.le, ← Iic_union_Ioi (a := (0 : ℝ)),
      measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, h7, zero_add]
  change bankPos γ (forget r) .right m X = _ at h3
  rw [H.bankPos_eq hk _ hn, hf, ho] at h3
  rw [hc, ho, h6, ← add_assoc, h3] at h5
  have hfin : upto (occ r) (cl η 0 .right V) (bk γ r .right) c < ⊤ := H.upto_lt hk .right (ho0.le.trans (hs.1.trans hs.2).le)
  have h8 : 0 ≤ -halfZ Z 0 .right .right s := by
    have := hrec.2 0 ⟨le_rfl, hrec.1⟩
    rw [halfZ_eq (u := (0 : ℝ)), sub_self] at this
    linarith
  change _ = -(upto (occ r) (cl η 0 .right V) (bk γ r .right) c).toReal at h4
  have hT : bankLen γ p.1 .right (Ioi X) ≠ ⊤ := fun hT => by rw [h5, hT, add_top] at hfin; exact lt_irrefl _ hfin
  rw [h5, ENNReal.toReal_add ENNReal.ofReal_ne_top hT, ENNReal.toReal_ofReal h8] at h4
  rw [← ENNReal.ofReal_toReal hT]
  congr 1
  rw [halfZ_eq, halfZ_eq] at h4
  show _ = coord .right (Z s) - coord .right (Z c)
  linarith

theorem affH_inj {k t : ℝ} (hk : 0 < k) : Function.Injective (S26B.affH k t hk) := (S26B.affH k t hk).injective

/-- **One bead of the prefix**, read backwards in units of length `R`. -/
theorem bead_facts (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      ∀ o c : ℝ≥0, IsGap (simMin (futPath γ (h x) η)) o c → ∀ R : ℝ, 0 < R → ∀ q',
        IsTimedDisk γ (scaleF γ R⁻¹ (h x)) (turnC .left R⁻¹ η) (-(R⁻¹ ^ 2 * c)) (-(R⁻¹ ^ 2 * o)) q' →
        (∀ i, ∀ u v : ℝ≥0, (u : ℝ) ≤ R⁻¹ ^ 2 * (c - o) → (v : ℝ) ≤ R⁻¹ ^ 2 * (c - o) →
          ((c - R ^ 2 * u : ℝ), (c - R ^ 2 * v : ℝ)) ∈ treeRel (fun t => coord i (Z t)) → q'.2 u = q'.2 v) ∧
        (rootLen γ q'.1 ≠ 0 → ∀ u : ℝ≥0, 0 < u → (u : ℝ) < R⁻¹ ^ 2 * (c - o) → (∀ w ∈ Icc 0 (c - R ^ 2 * u : ℝ), (Z (c - R ^ 2 * u)).2 ≤ (Z w).2) →
          ∃ y, q'.2 u = realPt y ∧ rootLen γ q'.1 (Ioi y) = ENNReal.ofReal (R⁻¹ * ((Z (c - R ^ 2 * u)).2 - (Z c).2))) := by
  have hγ0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have hγ' : γ ∈ Ioo 0 2 := ⟨hγ0, hγ.2⟩
  have hk : 2 < γ ^ 2 := Real.lt_sq_of_sqrt_lt hγ.1
  filter_upwards [S22C1.ae_half hγ' hC 0 .right, ae_half_good hγ' hC 0 .right, MoT.S23BR.n23_T2 γ hγ' P h ξ hC] with x ⟨_, hL, hH⟩ ⟨r, hr, hgood⟩ hT
  obtain ⟨V, F, β, hl⟩ := exists_halfLift hL hr
  have H := hH _ _ _ _ hl
  intro η Z o c hg R hR q' hq'
  obtain ⟨n, hn, ho, hc⟩ := S26B.gap_bead H hk hg
  obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hn
  have hoc : (o : ℝ) < c := hg.lt
  have hV := S26B.region_eq H hk hn o.2 ho hc (hT.1 o c hoc).2.2.2.2.1 (hT.2 0).2.2.2.1
  obtain ⟨hf, hE⟩ := hgood n l p hp
  obtain ⟨L, -, hB⟩ := S26B.bead_lift H hk hp hoc ho hc hV hf.good
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have hRR : R ^ 2 * R⁻¹ ^ 2 = 1 := by field_simp
  have e1 : ∀ u : ℝ, Side.left.sign * (-(R⁻¹ ^ 2 * c) + u) / R⁻¹ ^ 2 = c - R ^ 2 * u := fun u => by
    show -1 * (-(R⁻¹ ^ 2 * c) + u) / R⁻¹ ^ 2 = _
    field_simp; ring
  have L' := L.turn hγ' .left hRi
  have h0 : β n (Side.left.sign * (Side.left.select (-(R⁻¹ ^ 2 * c)) (R⁻¹ ^ 2 * o)) / R⁻¹ ^ 2) = pole := by
    have := e1 0
    rw [add_zero, mul_zero, sub_zero] at this
    show β n (Side.left.sign * (-(R⁻¹ ^ 2 * c)) / R⁻¹ ^ 2) = _
    rw [this, hB]
  obtain ⟨k, t, hk0, hA, hq1⟩ := lift_transition hq' L' h0
  have hA' : ∀ u : ℝ≥0, (u : ℝ) ≤ R⁻¹ ^ 2 * (c - o) → β n (c - R ^ 2 * u) = S26B.affH k t hk0 (q'.2 u) := fun u hu => by
    rw [← hA u (hu.trans (by linarith)), ← e1]
  have hbt : beadTimes η 0 .right (V n) = Icc (o : ℝ) c := by rw [(read_times H.read hk hn).2.2, ho, hc]
  have hmem : ∀ u : ℝ≥0, (u : ℝ) ≤ R⁻¹ ^ 2 * (c - o) → (c - R ^ 2 * u : ℝ) ∈ Icc (o : ℝ) c := fun u hu => by
    have h1 := mul_le_mul_of_nonneg_left hu (sq_nonneg R)
    rw [← mul_assoc, hRR, one_mul] at h1
    have h2 : 0 ≤ R ^ 2 * (u : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun i u v hu hv hl => affH_inj (t := t) hk0 ?_, fun hne u hu0 hu hrec => ?_⟩
  · rw [← hA' u hu, ← hA' v hv]
    exact link_eq H hn i (o.2.trans (hmem u hu).1) (o.2.trans (hmem v hv).1) (hbt ▸ hmem u hu) hl
  · have hs : (c - R ^ 2 * u : ℝ) ∈ Ioo (o : ℝ) c := by
      have h1 := mul_lt_mul_of_pos_left hu (sq_pos_of_pos hR)
      rw [← mul_assoc, hRR, one_mul] at h1
      have h2 : 0 < R ^ 2 * (u : ℝ) := by positivity
      exact ⟨by linarith, by linarith⟩
    obtain ⟨X, hX, hb, hlen⟩ := record_pos H hk hp ho hc hs hrec
    have hy : k * ((X - t) / k) + t = X := by field_simp; ring
    refine ⟨(X - t) / k, affH_inj (t := t) hk0 ?_, ?_⟩
    · rw [← hA' u hu.le, hb, affH_real, hy]
    · rw [hq1] at hne ⊢
      rw [tail_len hγ' hE hk0 hRi hne (by rw [hy]; exact hX), hy, hlen, ← ENNReal.ofReal_mul hRi.le]

end MoT.S26TR13
