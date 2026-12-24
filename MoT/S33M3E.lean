import MoT.S33M3D
import MoT.S33M3C

/-!
# 33.M3, part E: good records, and the limit of the laws

`Gd p a` is a Borel set of records: the path is regular before the end, every point is a jump of its size, which is passed downwards before the
end, and every position of the line before `a` is passed. `Cn p a` is the Borel set of enlarged records whose passage times are those of the path
of the record inside.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M3

open MoT.Lev MoT.Pf.S27_F1 MoT.S32L6C

variable {𝓓 : Type*} [MeasurableSpace 𝓓] {p a : ℝ}

/-- The passages of the line, and of the circle of the point `(s, l)`. -/
def vL (p a : ℝ) (ρ : Rcd 𝓓) : Qu → ℝ≥0 := fun u => LT (pth p ρ) ρ.1 ((u : ℚ) * a)
def vC (p : ℝ) (ρ : Rcd 𝓓) (s : ℝ≥0) (l : ℝ) : Qu → ℝ≥0 := fun u => CT (pth p ρ) ρ.1 s ((u : ℚ) * l)

/-- The enlarged record, and the enlarged record of the reversal. -/
def enr (p a : ℝ) : Rcd 𝓓 → Measure (Vp × Cp 𝓓) :=
  root (fun ρ => (ρ.1, vL p a ρ)) fun x => (x.2.1, vC p x.1 x.2.1 x.2.2.1)
def refl (p a : ℝ) : Rcd 𝓓 → Measure (Vp × Cp 𝓓) :=
  root (fun ρ => (ρ.1, fun u : Qu => ρ.1 - LT (pth p ρ) ρ.1 ((1 - (u : ℚ)) * a)))
    fun x => (x.1.1 - CT (pth p x.1) x.1.1 x.2.1 0, fun u : Qu => x.1.1 - CT (pth p x.1) x.1.1 x.2.1 ((1 - (u : ℚ)) * x.2.2.1))

theorem meas_LT {X : Type*} [MeasurableSpace X] {ρ : X → Rcd 𝓓} {b : X → ℝ} (h : Measurable ρ) (hb : Measurable b) :
    Measurable fun x => LT (pth p (ρ x)) (ρ x).1 (b x) := by
  have h1 : Measurable fun x => (pth p (ρ x), (ρ x).1, b x) := ((measurable_pth p).comp h).prodMk ((measurable_fst.comp h).prodMk hb)
  have h2 := measurable_LT.comp h1
  exact h2

theorem meas_CT {X : Type*} [MeasurableSpace X] {ρ : X → Rcd 𝓓} {s : X → ℝ≥0} {b : X → ℝ} (h : Measurable ρ) (hs : Measurable s)
    (hb : Measurable b) : Measurable fun x => CT (pth p (ρ x)) (ρ x).1 (s x) (b x) := by
  have h1 : Measurable fun x => (pth p (ρ x), (ρ x).1, s x, b x) :=
    ((measurable_pth p).comp h).prodMk ((measurable_fst.comp h).prodMk (hs.prodMk hb))
  have h2 := measurable_CT.comp h1
  exact h2

theorem meas_Ll {X : Type*} [MeasurableSpace X] {ρ : X → Rcd 𝓓} {s : X → ℝ≥0} (h : Measurable ρ) (hs : Measurable s) :
    Measurable fun x => Ll (pth p (ρ x)) (s x) := by
  have h1 : Measurable fun x => (pth p (ρ x), s x) := ((measurable_pth p).comp h).prodMk hs
  have h2 := measurable_Ll.comp h1
  exact h2

theorem meas_Rr {X : Type*} [MeasurableSpace X] {ρ : X → Rcd 𝓓} {s : X → ℝ≥0} (h : Measurable ρ) (hs : Measurable s) :
    Measurable fun x => Rr (pth p (ρ x)) (s x) := by
  have h1 : Measurable fun x => (pth p (ρ x), s x) := ((measurable_pth p).comp h).prodMk hs
  have h2 := measurable_Rr.comp h1
  exact h2

theorem meas_val {X : Type*} [MeasurableSpace X] {ρ : X → Rcd 𝓓} (h : Measurable ρ) (t : ℝ≥0) : Measurable fun x => pth p (ρ x) t := by
  have h1 := (measurable_pi_iff.1 (measurable_pth (𝓓 := 𝓓) p) t).comp h
  exact h1

theorem measurable_enr : Measurable (enr p a : Rcd 𝓓 → _) :=
  measurable_root (measurable_fst.prodMk (measurable_pi_iff.2 fun _ => meas_LT measurable_id measurable_const))
    ((measurable_fst.comp measurable_snd).prodMk (measurable_pi_iff.2 fun _ => meas_CT measurable_fst (measurable_fst.comp measurable_snd)
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).const_mul _)))

theorem measurable_refl : Measurable (refl p a : Rcd 𝓓 → _) :=
  measurable_root (measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_fst.sub (meas_LT measurable_id measurable_const)))
    (((measurable_fst.comp measurable_fst).sub (meas_CT measurable_fst (measurable_fst.comp measurable_snd) measurable_const)).prodMk
      (measurable_pi_iff.2 fun _ => (measurable_fst.comp measurable_fst).sub (meas_CT measurable_fst (measurable_fst.comp measurable_snd)
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).const_mul _))))

/-! ## Good records -/

/-- The point `s` is a jump of its size, and is passed before the end. -/
def Ok (p : ℝ) (ρ : Rcd 𝓓) (s : ℝ≥0 × ℝ × 𝓓) : Prop :=
  (0 < s.1 ∧ s.1 < ρ.1 ∧ Rr (pth p ρ) s.1 - Ll (pth p ρ) s.1 = s.2.1) ∧
    ∃ k, s.1 ≤ q k ∧ q k < ρ.1 ∧ pth p ρ (q k) < Ll (pth p ρ) s.1

def Gd (p a : ℝ) (ρ : Rcd 𝓓) : Prop :=
  Ur p ρ ∧ ((∀ i, ρ.2 (Bd szA i) ≠ ⊤) ∧ ρ.2 {s | ¬ Ok p ρ s} = 0) ∧ ∀ u : Qu, ∃ k, q k < ρ.1 ∧ pth p ρ (q k) < -((u : ℚ) * a)

theorem measurableSet_Ok : MeasurableSet {x : Rcd 𝓓 × (ℝ≥0 × ℝ × 𝓓) | Ok p x.1 x.2} := by
  have hs : Measurable fun x : Rcd 𝓓 × (ℝ≥0 × ℝ × 𝓓) => x.2.1 := measurable_fst.comp measurable_snd
  have hd : Measurable fun x : Rcd 𝓓 × (ℝ≥0 × ℝ × 𝓓) => x.1.1 := measurable_fst.comp measurable_fst
  have hL : Measurable fun x : Rcd 𝓓 × (ℝ≥0 × ℝ × 𝓓) => Ll (pth p x.1) x.2.1 := meas_Ll measurable_fst hs
  have hR : Measurable fun x : Rcd 𝓓 × (ℝ≥0 × ℝ × 𝓓) => Rr (pth p x.1) x.2.1 := meas_Rr measurable_fst hs
  have a1 := (measurableSet_lt (measurable_const (a := (0 : ℝ≥0))) hs).inter ((measurableSet_lt hs hd).inter
    (measurableSet_eq_fun (hR.sub hL) (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have a2 := MeasurableSet.iUnion fun k => (measurableSet_le hs (measurable_const (a := q k))).inter
    ((measurableSet_lt (measurable_const (a := q k)) hd).inter (measurableSet_lt (meas_val (p := p) measurable_fst (q k)) hL))
  convert a1.inter a2 using 1
  ext x
  simp only [Ok, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
  rfl

theorem measurableSet_Gd : MeasurableSet {ρ : Rcd 𝓓 | Gd p a ρ} := by
  have h2 := measurableSet_ae_pts (measurable_szA (𝓓 := 𝓓)) (N := fun ρ : Rcd 𝓓 => ρ.2) measurable_snd (measurableSet_Ok (p := p))
  have h3 : MeasurableSet {ρ : Rcd 𝓓 | ∀ u : Qu, ∃ k, q k < ρ.1 ∧ pth p ρ (q k) < -((u : ℚ) * a)} := by
    have := MeasurableSet.iInter fun u : Qu => MeasurableSet.iUnion fun k => (measurableSet_lt (measurable_const (a := q k)) measurable_fst).inter
      (measurableSet_lt (meas_val (𝓓 := 𝓓) (p := p) measurable_id (q k)) (measurable_const (a := -(((u : ℚ) : ℝ) * a))))
    convert this using 1
    ext ρ
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter]
    rfl
  exact (measurableSet_Ur p).inter (h2.inter h3)

/-- For a family of points, "almost every point is as it should be" says it of every point. -/
theorem pts_ok {I : Type*} {s : I → ℝ≥0} {c : I → ℝ × 𝓓} (ρ : Rcd 𝓓) :
    pts s c {x | ¬ Ok p ρ x} = 0 ↔ ∀ i, Ok p ρ (s i, c i) := by
  have hS : MeasurableSet {x : ℝ≥0 × ℝ × 𝓓 | ¬ Ok p ρ x} := (measurable_prodMk_left (x := ρ) (measurableSet_Ok (p := p))).compl
  rw [pts, Measure.sum_apply _ hS, ENNReal.tsum_eq_zero]
  refine forall_congr' fun i => ?_
  rw [Measure.dirac_apply' _ hS, indicator_apply_eq_zero]
  simp

/-! ## Consistent enlarged records -/

variable [Nonempty 𝓓]

/-- The passage times which a point should have. -/
def Tg (p a : ℝ) (x : Measure (Vp × Cp 𝓓) × (Vp × Cp 𝓓)) : Qu → ℝ≥0 :=
  if x.2.2 ∈ range Sum.inl then vL p a (dec x.1) else vC p (dec x.1) x.2.1.1 (rgt x.2.2).1

def Cn (p a : ℝ) (M : Measure (Vp × Cp 𝓓)) : Prop :=
  (∀ i, M (Bd (fun x => szC x.2) i) ≠ ⊤) ∧ M {x | ¬ x.1.2 = Tg p a (M, x)} = 0

theorem measurableSet_pts : MeasurableSet {x : Measure (Vp × Cp 𝓓) × (Vp × Cp 𝓓) | x.2.1.2 = Tg p a x} := by
  have hd : Measurable fun x : Measure (Vp × Cp 𝓓) × (Vp × Cp 𝓓) => dec x.1 := measurable_dec.comp measurable_fst
  have h2 : Measurable fun x : Measure (Vp × Cp 𝓓) × (Vp × Cp 𝓓) => x.2.2 := measurable_snd.comp measurable_snd
  have h1 : Measurable fun x : Measure (Vp × Cp 𝓓) × (Vp × Cp 𝓓) => x.2.1 := measurable_fst.comp measurable_snd
  refine measurableSet_eq_fun (measurable_snd.comp h1) (Measurable.ite (h2 measurableSet_range_inl) ?_ ?_)
  · exact measurable_pi_iff.2 fun _ => meas_LT hd measurable_const
  · exact measurable_pi_iff.2 fun _ => meas_CT hd (measurable_fst.comp h1) ((measurable_fst.comp (measurable_rgt.comp h2)).const_mul _)

theorem measurableSet_Cn : MeasurableSet {M : Measure (Vp × Cp 𝓓) | Cn p a M} :=
  measurableSet_ae_pts (measurable_szC.comp measurable_snd) measurable_id measurableSet_pts

omit [Nonempty 𝓓] in
theorem rep_null {I : Type*} {v : Vp} {w : I → Vp} {c : I → ℝ × 𝓓} {S : Set (Vp × Cp 𝓓)} (hS : MeasurableSet S) :
    rep v w c S = 0 ↔ (v, Sum.inl ()) ∉ S ∧ ∀ i, (w i, Sum.inr (c i)) ∉ S := by
  have h1 : ∀ x : Vp × Cp 𝓓, (Measure.dirac x : Measure (Vp × Cp 𝓓)) S = 0 ↔ x ∉ S := fun x => by
    rw [Measure.dirac_apply' _ hS, indicator_apply_eq_zero]
    simp
  rw [rep_eq, Measure.add_apply, add_eq_zero, Measure.sum_apply _ hS, ENNReal.tsum_eq_zero, h1]
  exact and_congr_right fun _ => forall_congr' fun i => h1 _

theorem measurableSet_bad (M : Measure (Vp × Cp 𝓓)) : MeasurableSet {x : Vp × Cp 𝓓 | ¬ x.1.2 = Tg p a (M, x)} :=
  (measurable_prodMk_left (x := M) (measurableSet_pts (p := p) (a := a))).compl

theorem Tg_left (M : Measure (Vp × Cp 𝓓)) (v : Vp) : Tg p a (M, v, Sum.inl ()) = vL p a (dec M) := ite_eq_left ⟨(), rfl⟩

theorem Tg_right (M : Measure (Vp × Cp 𝓓)) (v : Vp) (c : ℝ × 𝓓) : Tg p a (M, v, Sum.inr c) = vC p (dec M) v.1 c.1 :=
  ite_eq_right (by simp)

/-- What consistency says for a family of points. -/
theorem Cn_iff {I : Type*} {v : Vp} {w : I → Vp} {c : I → ℝ × 𝓓} (hc : Fam c) : Cn p a (rep v w c) ↔
    v.2 = vL p a (v.1, pts (fun i => (w i).1) c) ∧ ∀ i, (w i).2 = vC p (v.1, pts (fun i => (w i).1) c) (w i).1 (c i).1 := by
  have h1 : ∀ i, rep v w c (Bd (fun x => szC x.2) i) ≠ ⊤ := fun j => by
    have := sum_nice (V := Vp) (z := fun i : Option I => i.elim v w) measurable_szC hc.option.1 hc.option.2 j
    refine ne_top_of_le_ne_top this (measure_mono fun x hx => ⟨mem_univ _, ?_⟩)
    rcases j with _ | j <;> exact hx
  have h2 := dec_rep v w c
  rw [Cn, and_iff_right h1, rep_null (measurableSet_bad _)]
  simp only [mem_ofPred_eq, not_not, Tg_left, Tg_right, h2]

/-! ## The limit -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The limit of the records.** All records `Rn n` have the law of `F`. Their points converge, with all passage times, to those of `refl F`.
Then the record inside `refl F` has the law of `F`, it is good, and its passage times are the limits. -/
theorem passage_limit {F : Ω → Rcd 𝓓} {Rn : ℕ → Ω → Rcd 𝓓} (hR : ∀ n, IdentDistrib (Rn n) F P P) (hG : ∀ᵐ ω ∂P, Gd p a (F ω))
    (hr : ∀ᵐ ω ∂P, ∃ (I : Type) (c : I → ℝ × 𝓓) (sn : ℕ → I → ℝ≥0) (s0 s : I → ℝ≥0) (v : Qu → ℝ≥0) (w : I → Qu → ℝ≥0), Fam c ∧
      (∀ n, Rn n ω = ((F ω).1, pts (sn n) c)) ∧ F ω = ((F ω).1, pts s0 c) ∧ (∀ i, Tendsto (fun n => sn n i) atTop (𝓝 (s i))) ∧
      (∀ u, Tendsto (fun n => vL p a (Rn n ω) u) atTop (𝓝 (v u))) ∧
      (∀ i u, Tendsto (fun n => vC p (Rn n ω) (sn n i) (c i).1 u) atTop (𝓝 (w i u))) ∧
      refl p a (F ω) = rep ((F ω).1, v) (fun i => (s i, w i)) c) :
    IdentDistrib (fun ω => dec (refl p a (F ω))) F P P ∧ (∀ᵐ ω ∂P, Gd p a (dec (refl p a (F ω)))) ∧ ∀ᵐ ω ∂P, Cn p a (refl p a (F ω)) := by
  have hF := (hR 0).aemeasurable_snd
  have hB : Measurable fun x : Rcd 𝓓 × (ℝ≥0 × ℝ × 𝓓) => ((x.2.1, vC p x.1 x.2.1 x.2.2.1) : Vp) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_pi_iff.2 fun _ => meas_CT measurable_fst (measurable_fst.comp measurable_snd)
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).const_mul _))
  let _ : PseudoMetricSpace Vp := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Vp
  have hlim : IdentDistrib (fun ω => refl p a (F ω)) (fun ω => enr p a (F ω)) P P := by
    refine lim_law (V := Vp) measurable_szC (Mn := fun n ω => enr p a (Rn n ω)) (fun n => (hR n).comp measurable_enr)
      (measurable_refl.comp_aemeasurable hF) ?_
    filter_upwards [hr] with ω hω
    obtain ⟨I, c, sn, s0, s, v, w, hc, h1, -, h3, h4, h5, h6⟩ := hω
    refine ⟨Option I, fun n i => i.elim ((F ω).1, vL p a (Rn n ω)) fun i => (sn n i, vC p (Rn n ω) (sn n i) (c i).1),
      fun i => i.elim ((F ω).1, v) fun i => (s i, w i), fun i => i.elim (Sum.inl ()) fun i => Sum.inr (c i),
      hc.option.1, hc.option.2, ?_, fun n => ?_, h6⟩
    · rintro (_ | i)
      · exact tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 h4)
      · exact (h3 i).prodMk_nhds (tendsto_pi_nhds.2 (h5 i))
    · have := root_pts (A := fun ρ => (ρ.1, vL p a ρ)) hB (d := (F ω).1) (s := sn n) hc
      rw [← h1 n] at this
      have e1 : (Rn n ω).1 = (F ω).1 := by rw [h1 n]
      have e2 : enr p a (Rn n ω) = rep ((F ω).1, vL p a (Rn n ω)) (fun i => (sn n i, vC p (Rn n ω) (sn n i) (c i).1)) c := by
        rw [← e1]
        exact this
      exact e2
  have hdec : ∀ᵐ ω ∂P, dec (enr p a (F ω)) = F ω ∧ Cn p a (enr p a (F ω)) := by
    filter_upwards [hr] with ω hω
    obtain ⟨I, c, -, s0, -, -, -, hc, -, h2, -⟩ := hω
    have := root_pts (A := fun ρ => (ρ.1, vL p a ρ)) hB (d := (F ω).1) (s := s0) hc
    rw [← h2] at this
    have e : enr p a (F ω) = rep ((F ω).1, vL p a (F ω)) (fun i => (s0 i, vC p (F ω) (s0 i) (c i).1)) c := this
    rw [e, dec_rep, Cn_iff hc]
    exact ⟨h2.symm, by rw [← h2], fun i => by rw [← h2]⟩
  have h1 : IdentDistrib (fun ω => dec (refl p a (F ω))) F P P :=
    (hlim.comp measurable_dec).trans (IdentDistrib.of_ae_eq ((measurable_dec.comp measurable_enr).comp_aemeasurable hF)
      (hdec.mono fun ω h => h.1))
  exact ⟨h1, h1.symm.ae_snd (p := Gd p a) measurableSet_Gd hG,
    hlim.symm.ae_snd (p := Cn p a) measurableSet_Cn (hdec.mono fun ω h => h.2)⟩

end MoT.S33M3
