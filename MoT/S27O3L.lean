import MoT.S33J2A
import MoT.S27F4G
import MoT.S32L6CG
import MoT.S32L6CJ
import MoT.S33M3L

/-!
# 27.O3, part L: a model of a marked stable process in `Type`

`model`: the pair of the path and the marks of its jumps, on (paths which are right continuous with left limits) × (sequences of marks).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S27O3

open MoT.Lev MoT.S33M3 MoT.Sec27 MoT.Pf.S27_F1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- The law of a stable process, on the space of its values. -/
theorem posStable_map {Z : Type*} [MeasurableSpace Z] {f : Ω → Z} (hf : Measurable f) {Y : ℝ≥0 → Z → ℝ} (hY : ∀ t, Measurable (Y t))
    (hc : ∀ z, IsCadlag (path Y z)) (hX : IsPosStable p 1 (fun t ω => Y t (f ω)) P) : IsPosStable p 1 Y (P.map f) := by
  have : IsProbabilityMeasure (P.map f) := ⟨by rw [Measure.map_apply hf .univ, preimage_univ, measure_univ]⟩
  refine { meas := fun t => (hY t).aemeasurable, zero := ?_, indep := fun n t ht => ?_, stat := fun s t hst => ?_, cadlag := .of_forall hc,
           laplace := fun t l hl => ?_ }
  · exact (ae_map_iff hf.aemeasurable (hY 0 (measurableSet_singleton 0))).2 hX.zero
  · have m2 : ∀ i : Fin n, Measurable (fun z => Y (t i.succ) z - Y (t i.castSucc) z) := fun i => (hY _).sub (hY _)
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i => (m2 i).aemeasurable).2 ?_
    have h3 := (iIndepFun_iff_map_fun_eq_pi_map (f := fun (i : Fin n) ω => Y (t i.succ) (f ω) - Y (t i.castSucc) (f ω))
      fun i => ((m2 i).comp hf).aemeasurable).1 (hX.indep n t ht)
    rw [Measure.map_map (measurable_pi_iff.2 m2) hf]
    refine Eq.trans h3 (congrArg Measure.pi (funext fun i => ?_))
    exact (Measure.map_map (m2 i) hf).symm
  · have m : Measurable fun z => Y t z - Y s z := (hY t).sub (hY s)
    refine ⟨m.aemeasurable, (hY _).aemeasurable, ?_⟩
    rw [Measure.map_map m hf, Measure.map_map (hY _) hf]
    exact (hX.stat s t hst).map_eq
  · rw [integral_map hf.aemeasurable (by have := hY t; fun_prop)]
    exact hX.laplace t l hl

variable {𝓓 : Type*} [MeasurableSpace 𝓓]

/-- Path and marks. -/
abbrev Md (𝓓 : Type*) : Type _ := {x : ℝ≥0 → ℝ // IsCadlag x} × (ℕ → 𝓓)

def nm (n : ℕ) (x : ℝ≥0 → ℝ) : ℝ≥0 := tm (lev (Nat.unpair n).1) (Nat.unpair n).2 x
theorem measurable_nm (n : ℕ) : Measurable (nm n) := measurable_tm _ _

theorem nm_surj {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {r : ℝ≥0} (hr : r ∈ jumps x) : ∃ n, r = nm n x := by
  obtain ⟨q, hq⟩ := exists_tm hx hr
  exact ⟨Nat.pair q.1 q.2, by rw [nm, Nat.unpair_pair]; exact hq⟩

def isNm (n : ℕ) (z : ℝ≥0 × Md 𝓓) : Prop := z.1 = nm n z.2.1.1 ∨ ¬ ∃ m, z.1 = nm m z.2.1.1

omit [MeasurableSpace 𝓓] in
theorem isNm_ex (z : ℝ≥0 × Md 𝓓) : ∃ n, isNm n z := by
  by_cases h : ∃ m, z.1 = nm m z.2.1.1
  · obtain ⟨m, hm⟩ := h; exact ⟨m, Or.inl hm⟩
  · exact ⟨0, Or.inr h⟩

/-- The mark at the time `r`. -/
def mk (r : ℝ≥0) (w : Md 𝓓) : 𝓓 := w.2 (Nat.find (isNm_ex (r, w)))

theorem measurable_mk : Measurable fun z : ℝ≥0 × Md 𝓓 => mk z.1 z.2 := by
  have hs : ∀ m, MeasurableSet {z : ℝ≥0 × Md 𝓓 | z.1 = nm m z.2.1.1} := fun m =>
    measurableSet_eq_fun measurable_fst ((measurable_nm m).comp (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)))
  refine Measurable.find (f := fun n (z : ℝ≥0 × Md 𝓓) => z.2.2 n) (p := isNm)
    (fun n => (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)) (fun n => ?_) isNm_ex
  refine (hs n).union (MeasurableSet.compl ?_)
  have h2 := MeasurableSet.iUnion hs
  rwa [show ⋃ m, {z : ℝ≥0 × Md 𝓓 | z.1 = nm m z.2.1.1} = {z | ∃ m, z.1 = nm m z.2.1.1} by ext z; simp] at h2

omit [MeasurableSpace 𝓓] in
theorem mk_eq {w : Md 𝓓} {d : ℝ≥0 → 𝓓} (h : ∀ n, w.2 n = d (nm n w.1.1)) {r : ℝ≥0} (hr : r ∈ jumps w.1.1) : mk r w = d r := by
  have h5 := (Nat.find_spec (isNm_ex (r, w))).resolve_right (not_not.2 (nm_surj w.1.2 hr))
  rw [mk, h]
  exact congrArg d h5.symm

/-- The process of the model. -/
def mX (t : ℝ≥0) (w : Md 𝓓) : ℝ := w.1.1 t

theorem model {K : Kernel ℝ 𝓓} {D : ℝ≥0 → Ω → 𝓓} (hX : IsPosStable p 1 X P) (hD : HasMarks K X D P) :
    ∃ Φ : Ω → Md 𝓓, Measurable Φ ∧ IsPosStable p 1 mX (P.map Φ) ∧ HasMarks K mX mk (P.map Φ) ∧
      ∀ᵐ ω ∂P, path X ω = (Φ ω).1.1 ∧ ∀ r ∈ jumps (path X ω), mk r (Φ ω) = D r ω := by
  obtain ⟨Y, hYm, hYc, -, hXY⟩ := S27F4.exists_regular hX
  have hYp : Measurable (path Y) := measurable_pi_iff.2 hYm
  let Φ : Ω → Md 𝓓 := fun ω => (⟨path Y ω, hYc ω⟩, fun n => D (nm n (path Y ω)) ω)
  have hΦ : Measurable Φ := (hYp.subtype_mk).prodMk
    (measurable_pi_iff.2 fun n => hD.1.comp (((measurable_nm n).comp hYp).prodMk measurable_id))
  have hmk : ∀ ω, ∀ r ∈ jumps (path Y ω), mk r (Φ ω) = D r ω := fun ω r hr =>
    mk_eq (w := Φ ω) (d := fun r => D r ω) (fun n => rfl) hr
  have hx : Measurable (path (mX (𝓓 := 𝓓))) := measurable_subtype_coe.comp measurable_fst
  have hYs : IsPosStable p 1 Y P := S32L6C.posStable_congr hX (hXY.mono fun ω h t => congrFun h t)
  have hDY : CondIndepMarks P (MeasurableSpace.comap (path Y) MeasurableSpace.pi) (fun ω => jumps (path Y ω)) D
      (fun r ω => K (jump (path Y ω) r)) :=
    S32L6C.marks_congr (J := jumps) (κ := fun r x => K (jump x r)) (hXY.mono fun ω h => h.symm) hD.2
  refine ⟨Φ, hΦ, posStable_map hΦ (fun t => (measurable_pi_apply t).comp hx) (fun w => w.1.2) hYs, ⟨measurable_mk, ?_⟩, ?_⟩
  · intro n V hV hVJ hVi G hG A hA
    choose v hv hVv using fun i => (hV i).exists_eq_measurable_comp
    obtain rfl : V = fun i => v i ∘ path mX := funext hVv
    obtain ⟨G, hG, rfl⟩ := hG
    have hE : MeasurableSet (path (mX (𝓓 := 𝓓)) ⁻¹' G ∩ {w | ∀ i, mk ((v i ∘ path mX) w) w ∈ A i}) := by
      refine (hx hG).inter ?_
      rw [ofPred_forall]
      exact .iInter fun i => (measurable_mk.comp (((hv i).comp hx).prodMk measurable_id)) (hA i)
    have hj := ae_of_ae_map hΦ.aemeasurable hVJ
    have h1 := hDY n (fun i => v i ∘ path Y) (fun i => (hv i).comp (comap_measurable _)) hj (ae_of_ae_map hΦ.aemeasurable hVi)
      (path Y ⁻¹' G) ⟨G, hG, rfl⟩ A hA
    have hf : Measurable fun w : Md 𝓓 => ∏ i, K (jump (path mX w) ((v i ∘ path mX) w)) (A i) := by
      refine Finset.measurable_fun_prod _ fun i _ => ?_
      have h2 : Measurable fun w : Md 𝓓 => K (S33J2.jm (path mX w) (v i (path mX w))) (A i) :=
        (K.measurable_coe (hA i)).comp (S33J2.meas_jm hx ((hv i).comp hx))
      have e : (fun w : Md 𝓓 => K (jump (path mX w) ((v i ∘ path mX) w)) (A i)) = fun w => K (S33J2.jm (path mX w) (v i (path mX w))) (A i) :=
        funext fun w => congrArg (fun l => K l (A i)) (S33J2.jm_eq w.1.2 _).symm
      rw [e]; exact h2
    rw [Measure.map_apply hΦ hE, setLIntegral_map (hx hG) hf hΦ]
    refine Eq.trans (measure_congr ?_) h1
    filter_upwards [hj] with ω hω
    refine propext (and_congr_right fun _ => forall_congr' fun i => ?_)
    have e : mk ((v i ∘ path mX) (Φ ω)) (Φ ω) = D ((v i ∘ path Y) ω) ω := hmk ω _ (hω i)
    rw [e]
  · filter_upwards [hXY] with ω h
    exact ⟨h, fun r hr => hmk ω r (by rw [← h]; exact hr)⟩

end MoT.S27O3
