import MoT.S33M2W
import MoT.S33M2Y
import MoT.S32L6CJ
import MoT.S32L6CG

/-!
# 33.M2: the rearrangement of a stopped marked path

The rearrangement is a composition of steps. Step `0` reverses the order of the `N` pieces between the passages of the line, step `n+1`
reverses the `N` pieces of the descent of the `n`-th large jump of the path which is there after the step `n`. Each step keeps the law of the
path (strong Markov property, exchangeable pieces), and after finitely many steps the path up to `S = τ_a` is the rearranged one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1 MoT.Zip MoT.Sk33

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type*} [MeasurableSpace 𝓓] {K : Kernel ℝ 𝓓} [IsMarkovKernel K] {D : ℝ≥0 → Ω → 𝓓}

/-- The point `((t, l), d)` as `(t, l, d)`, in the second coordinate of a record. -/
def asc (r : ℝ≥0 × Measure ((ℝ≥0 × ℝ) × 𝓓)) : ℝ≥0 × Measure (ℝ≥0 × ℝ × 𝓓) := (r.1, r.2.map fun q => (q.1.1, q.1.2, q.2))

theorem measurable_shift : Measurable fun q : (ℝ≥0 × ℝ) × 𝓓 => (q.1.1, q.1.2, q.2) := by fun_prop

theorem measurable_asc : Measurable (asc (𝓓 := 𝓓)) :=
  measurable_fst.prodMk ((Measure.measurable_map _ measurable_shift).comp measurable_snd)

/-- The marked record, read on the enumeration of the jumps. -/
theorem marked_eq {a : ℝ} {x : ℝ≥0 → ℝ} (hx : Reg x) {y : ℕ × ℕ → (ℝ≥0 → ℝ) → ℝ≥0 × ℝ} {m : ℕ × ℕ → Ω → 𝓓} {ω : Ω} (hω : path X ω = x)
    (hm : ∀ q, q ∈ idx x → m q ω = D (tm (lev q.1) q.2 x) ω) {f : ℝ≥0 → ℝ≥0}
    (h : ∀ q, q ∈ idx x → tm (lev q.1) q.2 x ∈ segJumps x 0 a → y q x = (f (tm (lev q.1) q.2 x), jump x (tm (lev q.1) q.2 x))) :
    asc (LT (path X ω) a, pts (fun q => path X ⁻¹' EE a q) (fun q ω => (y q (path X ω), m q ω)) ω) =
      (segDur x 0 a, Measure.sum fun r : segJumps x 0 a => Measure.dirac (f r, jump x r, D r ω)) := by
  refine Prod.ext ?_ ?_
  · show LT (path X ω) a = lineTime x (0 + a) - lineTime x 0
    rw [hω, LT_eq hx.cad, lineTime_zero hx, zero_add, tsub_zero]
  · show (pts _ _ ω).map _ = _
    have e1 : pts (fun q => path X ⁻¹' EE a q) (fun q ω => (y q (path X ω), m q ω)) ω =
        pts (EE a) (fun q x => (y q x, m q ω)) x := by
      rw [pts, pts]
      congr 1
      funext q
      by_cases hq : x ∈ EE a q
      · rw [indicator_of_mem hq, indicator_of_mem (show ω ∈ path X ⁻¹' EE a q by rw [mem_preimage, hω]; exact hq), hω]
      · rw [indicator_of_notMem hq, indicator_of_notMem (show ω ∉ path X ⁻¹' EE a q by rw [mem_preimage, hω]; exact hq)]
    rw [e1, pts_eq hx (g := fun r => ((f r, jump x r), D r ω)) fun q hq hq' => by rw [h q hq hq', hm q hq]]
    rw [Measure.map_sum measurable_shift.aemeasurable]
    congr 1
    funext r
    rw [Measure.map_dirac' measurable_shift]

/-- 33.M2 for a process with measurable coordinates. -/
theorem m2_meas [MeasurableSpace.CountablyGenerated 𝓓] (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t))
    (hD : CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) D
      (fun r ω => K (jump (path X ω) r))) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) :
    IdentDistrib (fun ω => rearrRec (path X ω) (path D ω) a ε N) (fun ω => fwdRec (path X ω) (path D ω) 0 a) P P := by
  have hpath : Measurable (path X) := measurable_pi_iff.2 hXm
  have hcm : Measurable[MeasurableSpace.comap (path X) MeasurableSpace.pi] (path X) := comap_measurable (path X)
  choose m hm hmD using mark_version hp hX hXm hD
  set K' : Kernel (ℝ≥0 × ℝ) 𝓓 := K.comap Prod.snd measurable_snd with hK'
  have hc : ∀ (F : Finset (ℕ × ℕ)) (A : ℕ × ℕ → Set 𝓓), (∀ i, MeasurableSet (A i)) →
      ∀ G, MeasurableSet[MeasurableSpace.comap (path X) MeasurableSpace.pi] G → (∀ i ∈ F, G ⊆ path X ⁻¹' EE a i) →
      P (G ∩ {ω | ∀ i ∈ F, m i ω ∈ A i}) = ∫⁻ ω in G, ∏ i ∈ F, K (sz (lev i.1) i.2 (path X ω)) (A i) ∂P := by
    intro F A hA G hG hGE
    have hGE' : ∀ q ∈ F, G ⊆ {ω | q ∈ idx (path X ω)} := fun q hq ω hω => (hGE q hq hω).1
    rw [← marks_fin hp hX hXm hD F A hA G hG hGE']
    refine measure_congr ?_
    filter_upwards [ae_all_iff.2 hmD] with ω h
    refine propext (and_congr_right fun hω => forall₂_congr fun q hq => ?_)
    rw [h q (hGE' q hq hω)]
  have hun : IdentDistrib (fun ω => (LT (path X ω) a, pts (fun q => path X ⁻¹' EE a q) (fun q ω => xr ε a N q (path X ω)) ω))
      (fun ω => (LT (path X ω) a, pts (fun q => path X ⁻¹' EE a q) (fun q ω => xx q (path X ω)) ω)) P P :=
    ⟨((measurable_Rw ε a N).comp hpath).aemeasurable, ((measurable_Fw a).comp hpath).aemeasurable, rec_law hp hX hXm hε ha hN⟩
  have hE : ∀ q, MeasurableSet[MeasurableSpace.comap (path X) MeasurableSpace.pi] (path X ⁻¹' EE a q) := fun q =>
    ⟨_, measurableSet_EE a q, rfl⟩
  have main := marks_law (K := K') hpath.comap_le hpath.comap_le hE (fun q => (measurable_xr ε a N q).comp hcm) hm hc
    hE (fun q => (measurable_xx q).comp hcm) hm hc ((measurable_LTa a).comp hcm) ((measurable_LTa a).comp hcm) hun
  have main2 := main.comp measurable_asc
  have good := ae_good hp hX hXm hε ha hN
  have hl := main2.aemeasurable_fst
  have hr := main2.aemeasurable_snd
  have e1 : (asc ∘ fun ω => (LT (path X ω) a, pts (fun q => path X ⁻¹' EE a q) (fun q ω => (xr ε a N q (path X ω), m q ω)) ω)) =ᵐ[P]
      fun ω => rearrRec (path X ω) (path D ω) a ε N := by
    filter_upwards [good, ae_all_iff.2 hmD] with ω G h
    exact marked_eq G.reg rfl h fun q hq hq' => by rw [xr, RR_eq hε ha hN G hq', (idx_jump G.reg.cad hq).2]
  have e2 : (asc ∘ fun ω => (LT (path X ω) a, pts (fun q => path X ⁻¹' EE a q) (fun q ω => (xx q (path X ω), m q ω)) ω)) =ᵐ[P]
      fun ω => fwdRec (path X ω) (path D ω) 0 a := by
    filter_upwards [good, ae_all_iff.2 hmD] with ω G h
    refine (marked_eq G.reg rfl h (f := fun r => r) fun q hq hq' => by rw [xx, (idx_jump G.reg.cad hq).2]).trans ?_
    simp only [fwdRec, lineTime_zero G.reg, tsub_zero]
    rfl
  exact ⟨hl.congr e1, hr.congr e2, (Measure.map_congr e1).symm.trans (main2.map_eq.trans (Measure.map_congr e2))⟩

/-- The path of the rearranged record, for a process with measurable coordinates. -/
theorem m2_path (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t)) (D : ℝ≥0 → Ω → 𝓓) {a ε : ℝ} (ha : 0 < a)
    (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) : ∀ᵐ ω ∂P, Good ε a N (path X ω) ∧ ∃ n, lineTime (path X ω) a < tm ε n (zs ε a N n (path X ω)) ∧
      ∀ t < lineTime (path X ω) a, compPath p (rearrRec (path X ω) (path D ω) a ε N).2 t = zs ε a N n (path X ω) t := by
  filter_upwards [ae_good hp hX hXm hε ha hN, ae_phi hp hX hXm hε ha hN] with ω G h
  obtain ⟨n, hn⟩ := (reach hε ha hN G).exists
  have I := inv_all hε ha hN G n
  refine ⟨G, n, hn, fun t ht => ?_⟩
  rw [h n t]
  exact compPath_eq p I.inj I.surj I.jmp (fun r hr => hr.1) (fun r hr hr' => (segJumps_iff G.reg).2 ⟨hr, (ph_lt hε ha hN G hr).1 hr'⟩)
    (fun r hr => start_eq hε ha hN G hn hr) (path D ω) ht

/-- **33.M2** (`S33M2.n33_M2`). -/
theorem n33_M2 : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ} {𝓓 : Type} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] (K : Kernel ℝ 𝓓) [IsMarkovKernel K] (hp : 1 < p ∧ p < 2) (hX : Lev.IsPosStable p 1 X P) (D : ℝ≥0 → Ω → 𝓓)
    (hD : Lev.CondIndepMarks P (MeasurableSpace.comap (Lev.path X) MeasurableSpace.pi) (fun ω => Lev.jumps (Lev.path X ω)) D
      (fun r ω => K (Lev.jump (Lev.path X ω) r))) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N),
    IdentDistrib (fun ω => rearrRec (Lev.path X ω) (Lev.path D ω) a ε N) (fun ω => fwdRec (Lev.path X ω) (Lev.path D ω) 0 a) P P ∧
    ∀ᵐ ω ∂P, let x := Lev.path X ω
      let x' := compPath p (rearrRec x (Lev.path D ω) a ε N).2
      let S := Lev.lineTime x a
      InjOn (rearrStart x a ε N) (segJumps x 0 a) ∧
      (∀ r ∈ segJumps x 0 a, rearrStart x a ε N r < S ∧ Lev.jump x' (rearrStart x a ε N r) = Lev.jump x r ∧
        Lev.circleTime x' (rearrStart x a ε N r) 0 = rearrStart x a ε N r + (Lev.circleTime x r 0 - r) ∧
        (ε < Lev.jump x r → ∀ j : ℕ, j ≤ N → Lev.circleTime x' (rearrStart x a ε N r) (j * Lev.jump x r / N) =
          rearrStart x a ε N r + (Lev.circleTime x r 0 - Lev.circleTime x r (Lev.jump x r - j * Lev.jump x r / N)))) ∧
      ∀ j : ℕ, j < N → Lev.lineTime x' (j * a / N) = S - Lev.lineTime x (a - j * a / N) := by
  intro Ω _ P _ p X 𝓓 _ _ K _ hp hX D hD a ε ha hε N hN
  obtain ⟨Y, hYm, hYX⟩ := MoT.S32L6C.exists_version hX.meas hX.cadlag
  have hY : IsPosStable p 1 Y P := MoT.S32L6C.posStable_congr hX (hYX.mono fun ω h t => (congrFun h t).symm)
  have hDY : CondIndepMarks P (MeasurableSpace.comap (path Y) MeasurableSpace.pi) (fun ω => jumps (path Y ω)) D
      (fun r ω => K (jump (path Y ω) r)) :=
    MoT.S32L6C.marks_congr (J := jumps) (κ := fun r x => K (jump x r)) hYX hD
  refine ⟨?_, ?_⟩
  · have h := m2_meas hp hY hYm hDY ha hε hN
    have e1 : (fun ω => rearrRec (path Y ω) (path D ω) a ε N) =ᵐ[P] fun ω => rearrRec (path X ω) (path D ω) a ε N :=
      hYX.mono fun ω h => by simp only [h]
    have e2 : (fun ω => fwdRec (path Y ω) (path D ω) 0 a) =ᵐ[P] fun ω => fwdRec (path X ω) (path D ω) 0 a :=
      hYX.mono fun ω h => by simp only [h]
    exact ⟨h.aemeasurable_fst.congr e1, h.aemeasurable_snd.congr e2, (Measure.map_congr e1).symm.trans (h.map_eq.trans (Measure.map_congr e2))⟩
  · filter_upwards [m2_path hp hY hYm D ha hε hN, hYX] with ω h h'
    rw [h'] at h
    obtain ⟨G, n, hn, ht⟩ := h
    exact path_eq hε ha hN G hn ht

end MoT.S33M2
